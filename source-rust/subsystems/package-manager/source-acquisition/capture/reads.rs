// Invocation-scoped observation cache for overlapping local compilation captures; callers still re-verify file identity and charge full capture budgets.

use crate::source_acquisition::limits::{SOURCE_BYTE_ABSOLUTE_LIMIT, SOURCE_ENTRY_ABSOLUTE_LIMIT};
use crate::source_acquisition::tree::filesystem::require_unchanged_entry;
use platform_custody::capability::{
    ambient_authority,
    fs::{Dir as CapabilityDir, FollowSymlinks, Metadata, OpenOptions as CapabilityOpenOptions},
};
use std::cell::RefCell;
use std::ffi::OsStr;
use std::io::{self, Read};
use std::path::{Component, Path, PathBuf};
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

fn split_parent_and_normal_file_name(path: &Path) -> io::Result<(&Path, &OsStr)> {
    let raw_text = path.to_str().unwrap_or("");
    if raw_text == "."
        || raw_text.ends_with(['/', '\\'])
        || raw_text.ends_with("/.")
        || raw_text.ends_with("\\.")
    {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "source discovery path must end in a normal file name",
        ));
    }
    let Some(Component::Normal(file_name)) = path.components().next_back() else {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "source discovery path must end in a normal file name",
        ));
    };
    let parent = path
        .parent()
        .filter(|dir| !dir.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    Ok((parent, file_name))
}

/// Discovery is advisory. Only bytes read through a stable regular non-symlink
/// file handle within `SOURCE_BYTE_ABSOLUTE_LIMIT` are read or cached, avoiding
/// hangs on named pipes and unbounded reads before capability capture runs.
pub fn discovery_text(path: &Path) -> io::Result<Arc<str>> {
    let (parent, file_name) = split_parent_and_normal_file_name(path)?;
    let parent_dir = CapabilityDir::open_ambient_dir(parent, ambient_authority())?;
    let link_meta = parent_dir.symlink_metadata(file_name)?;
    if link_meta.is_symlink() || !link_meta.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "source discovery requires a regular non-symlink file",
        ));
    }
    if link_meta.len() > SOURCE_BYTE_ABSOLUTE_LIMIT {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "source discovery file exceeds maximum byte limit",
        ));
    }
    let mut open_options = CapabilityOpenOptions::new();
    open_options
        .read(true)
        .follow(FollowSymlinks::No)
        .nonblock(true);
    let capability_file = parent_dir.open_with(file_name, &open_options)?;
    let before = capability_file.metadata()?;
    if !before.is_file() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "source discovery target changed to a non-regular file",
        ));
    }
    if before.len() > SOURCE_BYTE_ABSOLUTE_LIMIT {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "source discovery file exceeds maximum byte limit",
        ));
    }
    let reads = current();
    if let Some(reads) = &reads
        && let Some(text) = reads.lookup(path, &before)
    {
        return Ok(text);
    }
    let expected_len = usize::try_from(before.len()).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "source discovery file exceeds host addressable memory",
        )
    })?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(expected_len).map_err(|_| {
        io::Error::new(
            io::ErrorKind::OutOfMemory,
            "cannot reserve memory for source discovery file",
        )
    })?;
    let limit = SOURCE_BYTE_ABSOLUTE_LIMIT.saturating_add(1);
    let file = capability_file.into_std();
    (&file).take(limit).read_to_end(&mut bytes)?;
    if (bytes.len() as u64) > SOURCE_BYTE_ABSOLUTE_LIMIT {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "source discovery file exceeds maximum byte limit",
        ));
    }
    let text = String::from_utf8(bytes)
        .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
    let text: Arc<str> = text.into();
    if let Some(reads) = reads
        && before.len() == text.len() as u64
        && let Ok(after) = Metadata::from_file(&file)
        && require_unchanged_entry(&before, &after, path).is_ok()
    {
        reads.retain(path, &before, &text);
    }
    Ok(text)
}

#[cfg(test)]
mod tests {
    use super::{discovery_text, with_source_reads};
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::sync::Arc;

    #[test]
    fn discovery_text_caches_regular_files_and_rejects_symlinks_and_fifos() {
        let temp = TemporaryDirectory::create("discovery-reads", false).unwrap();
        let file_path = temp.path().join("main.omg");
        std::fs::write(&file_path, "machine Main::main() {}\n").unwrap();

        let outside = discovery_text(&file_path).unwrap();
        assert_eq!(&*outside, "machine Main::main() {}\n");

        with_source_reads(|| {
            let first = discovery_text(&file_path).unwrap();
            let second = discovery_text(&file_path).unwrap();
            assert!(Arc::ptr_eq(&first, &second));
        });

        #[cfg(unix)]
        {
            let link_path = temp.path().join("link.omg");
            std::os::unix::fs::symlink(&file_path, &link_path).unwrap();
            assert!(discovery_text(&link_path).is_err());

            let fifo_path = temp.path().join("pipe.omg");
            let status = std::process::Command::new("mkfifo")
                .arg(&fifo_path)
                .status()
                .unwrap();
            assert!(status.success());
            assert!(discovery_text(&fifo_path).is_err());
        }
    }
}
