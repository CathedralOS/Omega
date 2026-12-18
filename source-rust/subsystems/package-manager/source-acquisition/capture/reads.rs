// Invocation-scoped observation cache for overlapping local compilation captures; callers still re-verify file identity and charge full capture budgets.

use crate::source_acquisition::limits::{SOURCE_BYTE_ABSOLUTE_LIMIT, SOURCE_ENTRY_ABSOLUTE_LIMIT};
use crate::source_acquisition::tree::filesystem::require_unchanged_entry;
use platform_custody::capability::fs::Metadata;
use std::cell::RefCell;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

struct Observation {
    path: PathBuf,
    metadata: Metadata,
    text: Arc<str>,
}

#[derive(Default)]
struct Inventory {
    // Append metadata once. Keep only compact indices in path order so
    // parallel captures never shift entire metadata rows on insertion.
    files: Vec<Observation>,
    by_path: Vec<u32>, // Indices into `files`, kept sorted by `Observation::path` (`OsStr` order).
    bytes: u64,        // Cumulative retained bytes, capped by `SOURCE_BYTE_ABSOLUTE_LIMIT`.
}

impl Inventory {
    fn position(&self, path: &Path) -> Result<usize, usize> {
        self.by_path.binary_search_by(|&index| {
            self.files[index as usize]
                .path
                .as_os_str()
                .cmp(path.as_os_str())
        })
    }
}

#[derive(Default, Clone)]
pub(crate) struct SourceReads(Arc<Mutex<Inventory>>);

thread_local! {
    static CURRENT: RefCell<Option<SourceReads>> = const { RefCell::new(None) };
}

/// The coordinator owns the scope. Capture passes the handle explicitly to
/// its scoped workers. Neither later nor nested invocations inherit entries.
pub fn with_source_reads<T>(work: impl FnOnce() -> T) -> T {
    struct Restore(Option<SourceReads>);
    impl Drop for Restore {
        fn drop(&mut self) {
            CURRENT.set(self.0.take());
        }
    }
    let _restore = Restore(CURRENT.replace(Some(SourceReads::default())));
    work()
}

pub(crate) fn current() -> Option<SourceReads> {
    CURRENT.with_borrow(Clone::clone)
}

impl SourceReads {
    pub(crate) fn lookup(&self, path: &Path, metadata: &Metadata) -> Option<Arc<str>> {
        let inventory = self.0.lock().ok()?;
        let position = inventory.position(path).ok()?;
        let file = &inventory.files[inventory.by_path[position] as usize];
        require_unchanged_entry(&file.metadata, metadata, path).ok()?;
        Some(Arc::clone(&file.text))
    }

    pub(crate) fn retain(&self, path: &Path, metadata: &Metadata, text: &Arc<str>) {
        let Ok(mut inventory) = self.0.lock() else {
            return;
        };
        let Err(position) = inventory.position(path) else {
            return;
        };
        if inventory.files.len() >= SOURCE_ENTRY_ABSOLUTE_LIMIT
            || metadata.len() > SOURCE_BYTE_ABSOLUTE_LIMIT - inventory.bytes
        {
            return;
        }
        inventory.bytes += metadata.len();
        let index = u32::try_from(inventory.files.len()).expect("bounded source count");
        inventory.by_path.insert(position, index);
        inventory.files.push(Observation {
            path: path.to_owned(),
            metadata: metadata.clone(),
            text: text.clone(),
        });
    }
}

/// Discovery is advisory. Only bytes read through a stable regular file
/// handle can be reused later, after the capability walk selects that file.
pub fn discovery_text(path: &Path) -> std::io::Result<Arc<str>> {
    use std::io::Read;
    let Some(reads) = current() else {
        return std::fs::read_to_string(path).map(Arc::from);
    };
    let mut file = std::fs::File::open(path)?;
    let before = Metadata::from_file(&file)?;
    if let Some(text) = reads.lookup(path, &before) {
        return Ok(text);
    }
    let mut text = String::new();
    file.read_to_string(&mut text)?;
    let text: Arc<str> = text.into();
    if before.is_file()
        && before.len() == text.len() as u64
        && let Ok(after) = Metadata::from_file(&file)
        && require_unchanged_entry(&before, &after, path).is_ok()
    {
        reads.retain(path, &before, &text);
    }
    Ok(text)
}
