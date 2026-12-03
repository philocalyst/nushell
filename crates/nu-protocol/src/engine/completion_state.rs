use crate::Value;
pub use nu_completion::{FileRead, FileReads};
use std::{
    any::Any,
    fmt,
    sync::{Arc, Mutex, PoisonError},
};

/// What a completion source gave: its data, or why it failed.
pub type SourceRows = Result<Arc<Value>, String>;

/// What completion keeps for a session, shared by every clone of the engine state, so that the
/// line editor and the `completion` commands see the same: the rows its sources gave
/// ([`nu_completion::TableCache`]), and a memo of what it derives from the declarations in
/// scope.
#[derive(Clone, Default)]
pub struct CompletionState {
    /// The rows completion's sources gave: the providers externs name, and the pipelines whose
    /// data value completions read.
    pub tables: nu_completion::TableCache<SourceRows>,
    memo: Arc<Mutex<Option<Memo>>>,
}

/// A value derived from the declarations in scope, and the key of the scope it was derived in.
struct Memo {
    key: u64,
    value: Arc<dyn Any + Send + Sync>,
}

impl fmt::Debug for CompletionState {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompletionState").finish_non_exhaustive()
    }
}

impl CompletionState {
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
            value: Arc::clone(&value) as Arc<dyn Any + Send + Sync>,
        });
        value
    }
}
