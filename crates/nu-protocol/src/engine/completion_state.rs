use std::{
    any::{Any, TypeId},
    collections::HashMap,
    fmt,
    path::Path,
    sync::{Arc, Mutex, PoisonError},
};

type Shared = Arc<dyn Any + Send + Sync>;

/// What completion keeps for a session, shared by every clone of the engine state, so that the
/// line editor and the `completion` commands see the same: one value of each type completion
/// keeps there (the rows its sources gave, the worlds destinations were admitted as), and a
/// memo of what it derives from the declarations in scope. The values are opaque here; the
/// crates that complete own their types.
#[derive(Clone, Default)]
pub struct CompletionState {
    shared: Arc<Mutex<HashMap<TypeId, Shared>>>,
    memo: Arc<Mutex<Option<Memo>>>,
}

/// A value derived from the declarations in scope, and the key of the scope it was derived in.
struct Memo {
    key: u64,
    value: Shared,
}

impl fmt::Debug for CompletionState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompletionState").finish_non_exhaustive()
    }
}

impl CompletionState {
    /// The session's value of type `T`, made with `T::default()` the first time it is asked for.
    pub fn shared<T: Any + Default + Send + Sync>(&self) -> Arc<T> {
        let mut shared = self.shared.lock().unwrap_or_else(PoisonError::into_inner);
        let value = shared
            .entry(TypeId::of::<T>())
            .or_insert_with(|| Arc::new(T::default()));
        Arc::clone(value)
            .downcast::<T>()
            .unwrap_or_else(|_| unreachable!("kept by its own type id"))
    }

    /// What `derive` makes of the declarations in scope, kept while their `key` stays the same:
    /// the externs written in the completion language, lowered, are worked out once, not on
    /// every keystroke.
    pub fn memo<T: Any + Send + Sync>(&self, key: u64, derive: impl FnOnce() -> T) -> Arc<T> {
        let mut memo = self.memo.lock().unwrap_or_else(PoisonError::into_inner);
        if let Some(kept) = memo.as_ref().filter(|memo| memo.key == key)
            && let Ok(value) = Arc::clone(&kept.value).downcast::<T>()
        {
            return value;
        }
        let value = Arc::new(derive());
        *memo = Some(Memo {
            key,
            value: Arc::clone(&value) as Shared,
        });
        value
    }
}

/// Where the files an engine state's runs read are noted (see
/// [`EngineState::watch_file_reads`](crate::engine::EngineState::watch_file_reads)): told each
/// path, and whether the whole tree below it was read (`glob **/*`) or only the file or what
/// the directory holds (`open`, `ls`).
pub type FileReadWatcher = Arc<dyn Fn(&Path, bool) + Send + Sync>;
