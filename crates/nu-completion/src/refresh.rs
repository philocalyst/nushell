//! What completion keeps of the tables its sources gave, and when it asks them again.
//!
//! A source (a provider an `extern` names, or the user's own pipeline before the cursor) is
//! kept by [`SourceKey`]: what it is, the values it was given, the directory it ran in and a
//! signature of the environment. How long its rows stay fresh is its [`Refresh`]; besides that,
//! every file the run was seen to read ([`FileReads`]: `open`, `ls`, `glob`) is stamped, and a
//! change to any of them makes the rows stale.
//!
//! Stale rows are still offered while a run fetches them again in the background
//! (stale-while-revalidate). A run that nobody asked for since a newer request began is
//! cancelled ([`TableCache::cancel_unwanted`]). Whoever answers a request may wait for the runs
//! it is owed ([`TableCache::wait_for_runs`]) and answer again with their rows.

use crate::router::Freshness;
use nu_utils::time::Instant;
use std::{
    collections::HashMap,
    fmt,
    hash::{DefaultHasher, Hash, Hasher},
    path::{Path, PathBuf},
    sync::{
        Arc, Condvar, Mutex, MutexGuard, PoisonError,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, SystemTime},
};

/// The most sources kept; the one fetched longest ago goes first.
const CAPACITY: usize = 256;
/// The most entries of a watched directory stamped, at any depth.
const DIRECTORY_ENTRIES: usize = 2_048;

/// When the rows a source gave go stale. Whatever it says, a change to a file the source was
/// seen to read makes them stale too.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum Refresh {
    /// Kept until what they were asked with changes (`@refresh once`).
    #[default]
    Once,
    /// Never kept from one request to the next (`@refresh live`).
    Live,
    /// Stale this long after they were fetched (`@refresh 30sec`).
    Ttl(Duration),
    /// Stale when one of `paths` changes (`@refresh --watch [..]`), and after `ttl` if given.
    Watch {
        paths: Vec<PathBuf>,
        ttl: Option<Duration>,
    },
}

impl Refresh {
    fn ttl(&self) -> Option<Duration> {
        match self {
            Self::Ttl(ttl) => Some(*ttl),
            Self::Watch { ttl, .. } => *ttl,
            Self::Once | Self::Live => None,
        }
    }

    fn paths(&self) -> &[PathBuf] {
        match self {
            Self::Watch { paths, .. } => paths,
            _ => &[],
        }
    }
}

impl fmt::Display for Refresh {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Once => f.write_str("once"),
            Self::Live => f.write_str("live"),
            Self::Ttl(ttl) => write!(f, "{ttl:?}"),
            Self::Watch { paths, ttl } => {
                f.write_str("--watch [")?;
                for (i, path) in paths.iter().enumerate() {
                    if i > 0 {
                        f.write_str(" ")?;
                    }
                    write!(f, "{}", path.display())?;
                }
                f.write_str("]")?;
                match ttl {
                    Some(ttl) => write!(f, " {ttl:?}"),
                    None => Ok(()),
                }
            }
        }
    }
}

/// What a source was asked with: the source itself (a provider and a fingerprint of its
/// definition, or the text of a pipeline), the values bound to its parameters, the directory it
/// runs in and a signature of the environment it runs in.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct SourceKey {
    pub source: String,
    pub params: Vec<(String, Vec<String>)>,
    pub cwd: Option<PathBuf>,
    pub env: u64,
}

impl fmt::Display for SourceKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.source)?;
        for (name, values) in &self.params {
            write!(f, " {name}={}", values.join(","))?;
        }
        Ok(())
    }
}

/// The files a run reads, as the commands that read them say (`open`, `ls`, `glob`).
#[derive(Debug, Clone, Default)]
pub struct FileReads(Arc<Mutex<Vec<PathBuf>>>);

impl FileReads {
    /// Note that `path` was read.
    pub fn record(&self, path: &Path) {
        let mut reads = lock(&self.0);
        if !reads.iter().any(|read| read == path) {
            reads.push(path.to_owned());
        }
    }

    /// The files read so far.
    pub fn paths(&self) -> Vec<PathBuf> {
        lock(&self.0).clone()
    }
}

/// A file or directory as it was when rows were fetched: its modification time and size, and
/// for a directory those of what it holds.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Stamp {
    path: PathBuf,
    seen: Option<u64>,
}

impl Stamp {
    fn of(path: &Path) -> Self {
        Self {
            path: path.to_owned(),
            seen: seen(path),
        }
    }

    fn changed(&self) -> bool {
        seen(&self.path) != self.seen
    }
}

/// A fingerprint of `path` as it is now, `None` if it is not there.
fn seen(path: &Path) -> Option<u64> {
    let metadata = std::fs::metadata(path).ok()?;
    let mut hasher = DefaultHasher::new();
    stamp_into(&metadata, &mut hasher);
    if metadata.is_dir() {
        let mut left = DIRECTORY_ENTRIES;
        let mut pending = vec![path.to_owned()];
        while let Some(dir) = pending.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else {
                continue;
            };
            let mut entries: Vec<_> = entries.flatten().map(|entry| entry.path()).collect();
            entries.sort();
            for entry in entries {
                if left == 0 {
                    return Some(hasher.finish());
                }
                left -= 1;
                entry.hash(&mut hasher);
                if let Ok(metadata) = std::fs::symlink_metadata(&entry) {
                    stamp_into(&metadata, &mut hasher);
                    if metadata.is_dir() {
                        pending.push(entry);
                    }
                }
            }
        }
    }
    Some(hasher.finish())
}

fn stamp_into(metadata: &std::fs::Metadata, hasher: &mut DefaultHasher) {
    metadata
        .modified()
        .ok()
        .and_then(|at| at.duration_since(SystemTime::UNIX_EPOCH).ok())
        .hash(hasher);
    metadata.len().hash(hasher);
}

/// What is kept for a source.
#[derive(Debug, Clone, PartialEq)]
pub enum Kept<V> {
    /// Rows still fresh.
    Fresh(V),
    /// Rows past their refresh: offered while they are fetched again.
    Stale(V),
    /// Nothing kept.
    Missing,
}

/// A run of a source started by [`TableCache::start`]: it ends with [`TableCache::finish`]
/// and stops early when `cancel` is set.
#[derive(Debug)]
pub struct Ticket {
    key: SourceKey,
    /// Set when no request wants the run any more; the run should stop.
    pub cancel: Arc<AtomicBool>,
}

/// A source's state, for `completion inspect`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CacheEntry {
    pub key: SourceKey,
    pub freshness: Freshness,
    pub refresh: Refresh,
    /// How long ago the rows were fetched; `None` while the first run is going.
    pub age: Option<Duration>,
    /// The files whose change makes the rows stale.
    pub watched: Vec<PathBuf>,
}

struct Entry<V> {
    value: V,
    fetched: Instant,
    refresh: Refresh,
    stamps: Vec<Stamp>,
    /// The request whose run fetched it: live rows serve only that request.
    request: u64,
}

impl<V> Entry<V> {
    fn is_fresh(&self, request: u64) -> bool {
        match &self.refresh {
            Refresh::Live => self.request == request,
            refresh => {
                refresh.ttl().is_none_or(|ttl| self.fetched.elapsed() < ttl)
                    && !self.stamps.iter().any(Stamp::changed)
            }
        }
    }
}

struct Run {
    cancel: Arc<AtomicBool>,
    /// The last request that wanted what the run fetches.
    wanted: u64,
}

struct Inner<V> {
    entries: HashMap<SourceKey, Entry<V>>,
    runs: HashMap<SourceKey, Run>,
    /// The request being answered.
    request: u64,
    /// How many runs have finished, so that waiting can tell whether one did.
    finished: u64,
}

struct Shared<V> {
    inner: Mutex<Inner<V>>,
    /// Signalled whenever a run finishes.
    finished: Condvar,
}

/// The rows completion's sources gave, kept by [`SourceKey`] and refreshed as their [`Refresh`]
/// says. Clones share what is kept.
pub struct TableCache<V> {
    shared: Arc<Shared<V>>,
}

impl<V> Clone for TableCache<V> {
    fn clone(&self) -> Self {
        Self {
            shared: Arc::clone(&self.shared),
        }
    }
}

impl<V> Default for TableCache<V> {
    fn default() -> Self {
        Self {
            shared: Arc::new(Shared {
                inner: Mutex::new(Inner {
                    entries: HashMap::new(),
                    runs: HashMap::new(),
                    request: 0,
                    finished: 0,
                }),
                finished: Condvar::new(),
            }),
        }
    }
}

impl<V> fmt::Debug for TableCache<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TableCache").finish_non_exhaustive()
    }
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl<V: Clone> TableCache<V> {
    fn inner(&self) -> MutexGuard<'_, Inner<V>> {
        lock(&self.shared.inner)
    }

    /// Begin a new request, such as a keystroke's completion: runs that no later lookup wants
    /// may be cancelled once it is answered. Returns the request.
    pub fn begin_request(&self) -> u64 {
        let mut inner = self.inner();
        inner.request += 1;
        inner.request
    }

    /// What is kept for `key`, and how fresh it is. A run for `key` in flight is wanted by the
    /// current request.
    pub fn kept(&self, key: &SourceKey) -> Kept<V> {
        let mut inner = self.inner();
        let request = inner.request;
        if let Some(run) = inner.runs.get_mut(key) {
            run.wanted = request;
        }
        match inner.entries.get(key) {
            Some(entry) if entry.is_fresh(request) => Kept::Fresh(entry.value.clone()),
            Some(entry) if entry.refresh == Refresh::Live => Kept::Missing,
            Some(entry) => Kept::Stale(entry.value.clone()),
            None => Kept::Missing,
        }
    }

    /// Start a run for `key`, unless one is running already. Either way the current request
    /// wants it.
    pub fn start(&self, key: &SourceKey) -> Option<Ticket> {
        let mut inner = self.inner();
        let request = inner.request;
        if let Some(run) = inner.runs.get_mut(key) {
            run.wanted = request;
            return None;
        }
        let cancel = Arc::new(AtomicBool::new(false));
        inner.runs.insert(
            key.clone(),
            Run {
                cancel: Arc::clone(&cancel),
                wanted: request,
            },
        );
        Some(Ticket {
            key: key.clone(),
            cancel,
        })
    }

    /// End the run of `ticket`, keeping what it fetched, if anything, as `refresh` says, with the
    /// files it `read` stamped. A cancelled run keeps nothing.
    pub fn finish(&self, ticket: Ticket, fetched: Option<(V, Refresh, Vec<PathBuf>)>) {
        let mut inner = self.inner();
        let wanted = match inner.runs.get(&ticket.key) {
            Some(run) if Arc::ptr_eq(&run.cancel, &ticket.cancel) => {
                let wanted = run.wanted;
                inner.runs.remove(&ticket.key);
                Some(wanted)
            }
            _ => None,
        };
        if let (Some(wanted), Some((value, refresh, read))) = (wanted, fetched)
            && !ticket.cancel.load(Ordering::Relaxed)
        {
            let stamps = (refresh.paths().iter())
                .chain(&read)
                .map(|path| Stamp::of(path))
                .collect();
            if inner.entries.len() >= CAPACITY && !inner.entries.contains_key(&ticket.key) {
                let oldest = (inner.entries.iter())
                    .min_by_key(|(_, entry)| entry.fetched)
                    .map(|(key, _)| key.clone());
                if let Some(oldest) = oldest {
                    inner.entries.remove(&oldest);
                }
            }
            let entry = Entry {
                value,
                fetched: Instant::now(),
                refresh,
                stamps,
                request: wanted,
            };
            inner.entries.insert(ticket.key, entry);
        }
        inner.finished += 1;
        drop(inner);
        self.shared.finished.notify_all();
    }

    /// Cancel the runs no lookup has wanted since `request` began.
    pub fn cancel_unwanted(&self, request: u64) {
        let mut inner = self.inner();
        inner.runs.retain(|_, run| {
            let wanted = run.wanted >= request;
            if !wanted {
                run.cancel.store(true, Ordering::Relaxed);
            }
            wanted
        });
        drop(inner);
        self.shared.finished.notify_all();
    }

    /// Whether a run that `request` wants is still going.
    pub fn owes(&self, request: u64) -> bool {
        self.inner().runs.values().any(|run| run.wanted >= request)
    }

    /// How many runs have finished so far, for [`Self::wait_for_runs`].
    pub fn runs_finished(&self) -> u64 {
        self.inner().finished
    }

    /// Wait until a run finishes after the `seen`th ([`Self::runs_finished`]), while one that
    /// `request` wants is going, `request` is the current one and `timeout` has not passed.
    /// Whether one finished.
    pub fn wait_for_runs(&self, request: u64, seen: u64, timeout: Duration) -> bool {
        let deadline = Instant::now() + timeout;
        let mut inner = self.inner();
        loop {
            if inner.finished != seen {
                return true;
            }
            let owed = inner.runs.values().any(|run| run.wanted >= request);
            let now = Instant::now();
            if !owed || inner.request != request || now >= deadline {
                return false;
            }
            inner = (self.shared.finished)
                .wait_timeout(inner, deadline - now)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
    }

    /// Wait until the run for `key` finishes or `timeout` passes. Whether it finished.
    pub fn wait_for(&self, key: &SourceKey, timeout: Duration) -> bool {
        let deadline = Instant::now() + timeout;
        let mut inner = self.inner();
        loop {
            if !inner.runs.contains_key(key) {
                return true;
            }
            let now = Instant::now();
            if now >= deadline {
                return false;
            }
            inner = (self.shared.finished)
                .wait_timeout(inner, deadline - now)
                .unwrap_or_else(PoisonError::into_inner)
                .0;
        }
    }

    /// How fresh what is kept for `key` is: [`Freshness::Refreshing`] while a run for it goes.
    pub fn freshness(&self, key: &SourceKey) -> Option<Freshness> {
        let inner = self.inner();
        let running = inner.runs.contains_key(key);
        match inner.entries.get(key) {
            _ if running => Some(Freshness::Refreshing),
            Some(entry) if entry.refresh == Refresh::Live => Some(Freshness::Live),
            Some(entry) if entry.is_fresh(inner.request) => Some(Freshness::Fresh),
            Some(_) => Some(Freshness::Stale),
            None => None,
        }
    }

    /// Every source kept or running, the most recently fetched first.
    pub fn entries(&self) -> Vec<CacheEntry> {
        let inner = self.inner();
        let mut out: Vec<CacheEntry> = (inner.entries.iter())
            .map(|(key, entry)| CacheEntry {
                key: key.clone(),
                freshness: match () {
                    _ if inner.runs.contains_key(key) => Freshness::Refreshing,
                    _ if entry.refresh == Refresh::Live => Freshness::Live,
                    _ if entry.is_fresh(inner.request) => Freshness::Fresh,
                    _ => Freshness::Stale,
                },
                refresh: entry.refresh.clone(),
                age: Some(entry.fetched.elapsed()),
                watched: entry.stamps.iter().map(|s| s.path.clone()).collect(),
            })
            .collect();
        out.sort_by_key(|entry| entry.age);
        for key in inner
            .runs
            .keys()
            .filter(|k| !inner.entries.contains_key(*k))
        {
            out.push(CacheEntry {
                key: key.clone(),
                freshness: Freshness::Refreshing,
                refresh: Refresh::Once,
                age: None,
                watched: Vec::new(),
            });
        }
        out
    }

    /// Forget everything kept, and cancel every run.
    pub fn clear(&self) {
        let mut inner = self.inner();
        inner.entries.clear();
        for run in inner.runs.values() {
            run.cancel.store(true, Ordering::Relaxed);
        }
        inner.runs.clear();
        drop(inner);
        self.shared.finished.notify_all();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(source: &str) -> SourceKey {
        SourceKey {
            source: source.into(),
            params: Vec::new(),
            cwd: None,
            env: 0,
        }
    }

    fn fetch(cache: &TableCache<u32>, key: &SourceKey, value: u32, refresh: Refresh) {
        let ticket = cache.start(key).expect("not running");
        cache.finish(ticket, Some((value, refresh, Vec::new())));
    }

    #[test]
    fn once_stays_fresh_and_live_serves_only_its_request() {
        let cache = TableCache::default();
        cache.begin_request();
        fetch(&cache, &key("once"), 1, Refresh::Once);
        fetch(&cache, &key("live"), 2, Refresh::Live);
        assert_eq!(cache.kept(&key("live")), Kept::Fresh(2));
        cache.begin_request();
        assert_eq!(cache.kept(&key("once")), Kept::Fresh(1));
        assert_eq!(cache.kept(&key("live")), Kept::Missing);
        assert_eq!(cache.freshness(&key("live")), Some(Freshness::Live));
    }

    #[test]
    fn a_time_to_live_goes_stale_and_is_refreshed() {
        let cache = TableCache::default();
        let ttl = Refresh::Ttl(Duration::from_millis(20));
        fetch(&cache, &key("ttl"), 1, ttl.clone());
        assert_eq!(cache.kept(&key("ttl")), Kept::Fresh(1));
        std::thread::sleep(Duration::from_millis(30));
        assert_eq!(cache.kept(&key("ttl")), Kept::Stale(1));
        let ticket = cache.start(&key("ttl")).expect("a refresh");
        assert_eq!(cache.freshness(&key("ttl")), Some(Freshness::Refreshing));
        // A second asker does not start another run.
        assert!(cache.start(&key("ttl")).is_none());
        cache.finish(ticket, Some((2, ttl, Vec::new())));
        assert_eq!(cache.kept(&key("ttl")), Kept::Fresh(2));
    }

    #[test]
    fn a_change_to_a_file_read_makes_the_rows_stale() {
        let dir =
            std::env::temp_dir().join(format!("nu-completion-refresh-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("refs")).expect("a directory");
        let file = dir.join("data.json");
        std::fs::write(&file, "1").expect("written");
        let cache = TableCache::default();
        let ticket = cache.start(&key("read")).expect("a run");
        cache.finish(ticket, Some((1, Refresh::Once, vec![file.clone()])));
        let watched = Refresh::Watch {
            paths: vec![dir.join("refs")],
            ttl: None,
        };
        fetch(&cache, &key("watch"), 1, watched);
        assert_eq!(cache.kept(&key("read")), Kept::Fresh(1));
        assert_eq!(cache.kept(&key("watch")), Kept::Fresh(1));
        std::fs::write(&file, "22").expect("written");
        std::fs::write(dir.join("refs").join("main"), "x").expect("written");
        assert_eq!(cache.kept(&key("read")), Kept::Stale(1));
        assert_eq!(cache.kept(&key("watch")), Kept::Stale(1));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn runs_no_request_wants_are_cancelled() {
        let cache: TableCache<u32> = TableCache::default();
        let first = cache.begin_request();
        let old = cache.start(&key("old")).expect("a run");
        let kept = cache.start(&key("kept")).expect("a run");
        assert!(cache.owes(first));
        let second = cache.begin_request();
        // The newer request still wants `kept`.
        assert!(matches!(cache.kept(&key("kept")), Kept::Missing));
        cache.cancel_unwanted(second);
        assert!(old.cancel.load(Ordering::Relaxed));
        assert!(!kept.cancel.load(Ordering::Relaxed));
        // What a cancelled run fetched is not kept.
        cache.finish(old, Some((1, Refresh::Once, Vec::new())));
        assert_eq!(cache.kept(&key("old")), Kept::Missing);
        // Waiting for what the request is owed ends when its run finishes.
        let seen = cache.runs_finished();
        let waiter = {
            let cache = cache.clone();
            std::thread::spawn(move || cache.wait_for_runs(second, seen, Duration::from_secs(5)))
        };
        std::thread::sleep(Duration::from_millis(20));
        cache.finish(kept, Some((2, Refresh::Once, Vec::new())));
        assert!(waiter.join().expect("joined"));
        assert_eq!(cache.kept(&key("kept")), Kept::Fresh(2));
        assert!(!cache.owes(second));
    }
}
