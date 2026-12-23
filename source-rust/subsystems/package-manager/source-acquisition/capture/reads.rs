// Invocation-scoped observation table for overlapping local compilation captures; callers still re-verify file identity and charge full capture budgets.

use crate::source_acquisition::limits::{SOURCE_BYTE_ABSOLUTE_LIMIT, SOURCE_ENTRY_ABSOLUTE_LIMIT};
use crate::source_acquisition::tree::capture::FileBytes;
use crate::source_acquisition::tree::filesystem::require_unchanged_entry;
use platform_custody::capability::{
    ambient_authority,
    fs::{Dir as CapabilityDir, FollowSymlinks, Metadata, OpenOptions as CapabilityOpenOptions},
};
use std::cell::RefCell;
use std::ffi::OsStr;
use std::io::{self, Read};
use std::path::{Component, Path, PathBuf};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock, RwLock};

const SHARD_COUNT: usize = 64;

enum ObservedPayload {
    Text(Arc<str>),
    Bytes(Arc<[u8]>),
}

struct Observation {
    path: PathBuf,
    metadata: Metadata,
    payload: ObservedPayload,
    content_digest: Arc<OnceLock<[u8; 32]>>, // Lazily populated BLAKE3 content digest bound to `payload`.
}

#[derive(Default)]
struct ShardInventory {
    // Append metadata once. Keep only compact indices in path order so
    // parallel captures never shift entire metadata rows on insertion.
    files: Vec<Observation>,
    by_path: Vec<u32>, // Indices into `files`, kept sorted by `Observation::path` (`OsStr` order).
}

impl ShardInventory {
    fn position(&self, path: &Path) -> Result<usize, usize> {
        self.by_path.binary_search_by(|&index| {
            self.files[index as usize]
                .path
                .as_os_str()
                .cmp(path.as_os_str())
        })
    }
}

struct SharedSourceReads {
    shards: [RwLock<ShardInventory>; SHARD_COUNT],
    total_entries: AtomicUsize,
    total_bytes: AtomicU64,
}

impl Default for SharedSourceReads {
    fn default() -> Self {
        Self {
            shards: std::array::from_fn(|_| RwLock::new(ShardInventory::default())),
            total_entries: AtomicUsize::new(0),
            total_bytes: AtomicU64::new(0),
        }
    }
}

#[inline]
fn shard_index_for(path: &Path) -> usize {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for &byte in path.as_os_str().as_encoded_bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    ((hash ^ (hash >> 32)) as usize) & (SHARD_COUNT - 1)
}

#[derive(Default, Clone)]
pub(crate) struct SourceReads(Arc<SharedSourceReads>);

/// Opaque handle allowing a coordinator to propagate its active source-read
/// observation scope to scoped parallel capture workers.
#[derive(Clone)]
pub struct SourceReadScope(SourceReads);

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

/// Capture the current thread's observation scope so parallel multi-package
/// workers can share verified file observations within the same invocation.
/// Run `work` inside the current thread's observation scope if one is already
/// active, otherwise establish a fresh scope for the duration of `work`.
pub fn with_source_reads_or_current<T>(work: impl FnOnce() -> T) -> T {
    if CURRENT.with_borrow(Option::is_some) {
        work()
    } else {
        with_source_reads(work)
    }
}

pub fn current_scope() -> Option<SourceReadScope> {
    current().map(SourceReadScope)
}

impl SourceReadScope {
    /// Bind this observation scope on the current thread for the duration of `work`.
    pub fn enter<T>(&self, work: impl FnOnce() -> T) -> T {
        struct Restore(Option<SourceReads>);
        impl Drop for Restore {
            fn drop(&mut self) {
                CURRENT.set(self.0.take());
            }
        }
        let _restore = Restore(CURRENT.replace(Some(self.0.clone())));
        work()
    }
}

pub(crate) fn current() -> Option<SourceReads> {
    CURRENT.with_borrow(Clone::clone)
}

impl SourceReads {
    fn reserve_budget(&self, byte_length: u64) -> bool {
        let reserved_entries =
            self.0
                .total_entries
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
                    (current < SOURCE_ENTRY_ABSOLUTE_LIMIT).then_some(current + 1)
                });
        if reserved_entries.is_err() {
            return false;
        }
        let reserved_bytes =
            self.0
                .total_bytes
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
                    (byte_length <= SOURCE_BYTE_ABSOLUTE_LIMIT.saturating_sub(current))
                        .then_some(current + byte_length)
                });
        if reserved_bytes.is_err() {
            self.0.total_entries.fetch_sub(1, Ordering::Relaxed);
            return false;
        }
        true
    }

    fn release_budget(&self, byte_length: u64) {
        self.0.total_entries.fetch_sub(1, Ordering::Relaxed);
        self.0.total_bytes.fetch_sub(byte_length, Ordering::Relaxed);
    }

    pub(crate) fn lookup(&self, path: &Path, metadata: &Metadata) -> Option<Arc<str>> {
        let shard = self.0.shards[shard_index_for(path)].read().ok()?;
        let position = shard.position(path).ok()?;
        let file = &shard.files[shard.by_path[position] as usize];
        require_unchanged_entry(&file.metadata, metadata, path).ok()?;
        match &file.payload {
            ObservedPayload::Text(text) => Some(Arc::clone(text)),
            ObservedPayload::Bytes(_) => None,
        }
    }

    pub(crate) fn has_entry(&self, path: &Path) -> bool {
        let Ok(shard) = self.0.shards[shard_index_for(path)].read() else {
            return false;
        };
        shard.position(path).is_ok()
    }

    pub(crate) fn lookup_file(&self, path: &Path, metadata: &Metadata) -> Option<FileBytes> {
        let shard = self.0.shards[shard_index_for(path)].read().ok()?;
        let position = shard.position(path).ok()?;
        let file = &shard.files[shard.by_path[position] as usize];
        require_unchanged_entry(&file.metadata, metadata, path).ok()?;
        let digest = Arc::clone(&file.content_digest);
        Some(match &file.payload {
            ObservedPayload::Text(text) => FileBytes::Text {
                text: Arc::clone(text),
                digest,
            },
            ObservedPayload::Bytes(bytes) => FileBytes::Shared {
                bytes: Arc::clone(bytes),
                digest,
            },
        })
    }

    pub(crate) fn retain(&self, path: &Path, metadata: &Metadata, text: &Arc<str>) {
        self.retain_payload(
            path,
            metadata,
            ObservedPayload::Text(Arc::clone(text)),
            Arc::new(OnceLock::new()),
        );
    }

    /// Records this read, or returns the observation an overlapping capture
    /// recorded first when it holds the same unchanged file and bytes. Adopting
    /// that observation keeps one buffer and one content digest per file.
    pub(crate) fn retain_file(
        &self,
        path: &Path,
        metadata: &Metadata,
        bytes: FileBytes,
    ) -> FileBytes {
        let (payload, content_digest) = match &bytes {
            FileBytes::Text { text, digest } => {
                (ObservedPayload::Text(Arc::clone(text)), Arc::clone(digest))
            }
            FileBytes::Shared { bytes, digest } => (
                ObservedPayload::Bytes(Arc::clone(bytes)),
                Arc::clone(digest),
            ),
            FileBytes::Owned(_) => return bytes,
        };
        let shard_slot = shard_index_for(path);
        let Ok(mut shard) = self.0.shards[shard_slot].write() else {
            return bytes;
        };
        match shard.position(path) {
            Ok(position) => {
                let existing = &shard.files[shard.by_path[position] as usize];
                if require_unchanged_entry(&existing.metadata, metadata, path).is_ok() {
                    let existing_slice: &[u8] = match &existing.payload {
                        ObservedPayload::Text(text) => text.as_bytes(),
                        ObservedPayload::Bytes(existing_bytes) => existing_bytes,
                    };
                    if std::ptr::eq(existing_slice, &*bytes) || existing_slice == &*bytes {
                        let digest = Arc::clone(&existing.content_digest);
                        return match &existing.payload {
                            ObservedPayload::Text(text) => FileBytes::Text {
                                text: Arc::clone(text),
                                digest,
                            },
                            ObservedPayload::Bytes(existing_bytes) => FileBytes::Shared {
                                bytes: Arc::clone(existing_bytes),
                                digest,
                            },
                        };
                    }
                }
                bytes
            }
            Err(position) => {
                let byte_length = metadata.len();
                if !self.reserve_budget(byte_length) {
                    return bytes;
                }
                let index = u32::try_from(shard.files.len()).expect("bounded source count");
                shard.by_path.insert(position, index);
                shard.files.push(Observation {
                    path: path.to_owned(),
                    metadata: metadata.clone(),
                    payload,
                    content_digest,
                });
                bytes
            }
        }
    }

    fn retain_payload(
        &self,
        path: &Path,
        metadata: &Metadata,
        payload: ObservedPayload,
        content_digest: Arc<OnceLock<[u8; 32]>>,
    ) {
        let shard_slot = shard_index_for(path);
        {
            let Ok(shard) = self.0.shards[shard_slot].read() else {
                return;
            };
            if shard.position(path).is_ok() {
                return;
            }
        }
        let byte_length = metadata.len();
        if !self.reserve_budget(byte_length) {
            return;
        }
        let Ok(mut shard) = self.0.shards[shard_slot].write() else {
            self.release_budget(byte_length);
            return;
        };
        let Err(position) = shard.position(path) else {
            self.release_budget(byte_length);
            return;
        };
        let index = u32::try_from(shard.files.len()).expect("bounded source count");
        shard.by_path.insert(position, index);
        shard.files.push(Observation {
            path: path.to_owned(),
            metadata: metadata.clone(),
            payload,
            content_digest,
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

/// Discovery is advisory. Open the file without following symlinks and retain
/// bytes only when the handle stays unchanged across the read, so a symlink or
/// non-regular target cannot smuggle bytes into the observation table before
/// capability capture runs.
pub fn discovery_text(path: &Path) -> io::Result<Arc<str>> {
    let (parent, file_name) = split_parent_and_normal_file_name(path)?;
    let parent_dir = CapabilityDir::open_ambient_dir(parent, ambient_authority())?;
    discovery_text_in_dir(&parent_dir, file_name, path)
}

pub fn discovery_text_in_dir(
    parent_dir: &CapabilityDir,
    file_name: &OsStr,
    display_path: &Path,
) -> io::Result<Arc<str>> {
    // On Unix, probe `symlink_metadata` before opening so FIFOs and device
    // nodes are rejected without ever issuing `openat`. On Windows, opening
    // with `FollowSymlinks::No` (`FILE_FLAG_OPEN_REPARSE_POINT`) inspects the
    // handle metadata directly and avoids a redundant `CreateFileW` round-trip.
    #[cfg(not(windows))]
    {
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
    }
    let mut open_options = CapabilityOpenOptions::new();
    open_options
        .read(true)
        .follow(FollowSymlinks::No)
        .nonblock(true);
    let capability_file = parent_dir.open_with(file_name, &open_options)?;
    let before = capability_file.metadata()?;
    if before.is_symlink() || !before.is_file() {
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
        && let Some(text) = reads.lookup(display_path, &before)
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
        && require_unchanged_entry(&before, &after, display_path).is_ok()
    {
        reads.retain(display_path, &before, &text);
    }
    Ok(text)
}

/// Reuses no-follow capability handles rooted at a project directory while
/// reading BFS discovery waves, retaining verified observations in `SourceReads`.
pub struct LocalDiscoveryReader {
    root: PathBuf,
    root_dir: Option<Arc<CapabilityDir>>,
    subdirs: Vec<(String, Option<Arc<CapabilityDir>>)>, // Sorted by slash-separated relative dir path.
}

impl LocalDiscoveryReader {
    pub fn new(root: &Path) -> Self {
        let root_dir = CapabilityDir::open_ambient_dir(root, ambient_authority())
            .ok()
            .map(Arc::new);
        Self {
            root: root.to_path_buf(),
            root_dir,
            subdirs: Vec::new(),
        }
    }

    fn open_subdir(&mut self, relative_dir: &str) -> Option<Arc<CapabilityDir>> {
        if relative_dir.is_empty() {
            return self.root_dir.as_ref().map(Arc::clone);
        }
        if let Ok(slot) = self
            .subdirs
            .binary_search_by(|(existing, _)| existing.as_str().cmp(relative_dir))
        {
            return self.subdirs[slot].1.as_ref().map(Arc::clone);
        }
        let (parent_rel, leaf) = match relative_dir.rsplit_once('/') {
            Some((parent, leaf)) => (parent, leaf),
            None => ("", relative_dir),
        };
        let opened = self
            .open_subdir(parent_rel)
            .and_then(|parent| parent.open_dir_nofollow(leaf).ok())
            .map(Arc::new);
        if self.subdirs.len() < 256 {
            let insert_at = self
                .subdirs
                .binary_search_by(|(existing, _)| existing.as_str().cmp(relative_dir))
                .unwrap_or_else(|index| index);
            self.subdirs
                .insert(insert_at, (relative_dir.to_owned(), opened.clone()));
        }
        opened
    }

    pub fn is_regular_file(&mut self, relative_path: &str) -> bool {
        if self.root_dir.is_none() {
            return self.root.join(relative_path).is_file();
        }
        let (parent_rel, leaf) = match relative_path.rsplit_once('/') {
            Some((parent, leaf)) => (parent, leaf),
            None => ("", relative_path),
        };
        let Some(parent_dir) = self.open_subdir(parent_rel) else {
            return false;
        };
        parent_dir
            .symlink_metadata(leaf)
            .is_ok_and(|metadata| !metadata.is_symlink() && metadata.is_file())
    }

    pub fn read_wave(&mut self, relative_paths: &[String]) -> Vec<Option<Arc<str>>> {
        let mut requests: Vec<(Option<Arc<CapabilityDir>>, String, PathBuf)> =
            Vec::with_capacity(relative_paths.len());
        for relative_path in relative_paths {
            let (parent_rel, leaf) = match relative_path.rsplit_once('/') {
                Some((parent, leaf)) => (parent, leaf),
                None => ("", relative_path.as_str()),
            };
            let parent_dir = if self.root_dir.is_some() {
                self.open_subdir(parent_rel)
            } else {
                None
            };
            requests.push((parent_dir, leaf.to_owned(), self.root.join(relative_path)));
        }

        let read_one =
            |(parent_dir, leaf, display_path): &(Option<Arc<CapabilityDir>>, String, PathBuf)| {
                match parent_dir {
                    Some(dir) => discovery_text_in_dir(dir, OsStr::new(leaf), display_path).ok(),
                    None => None,
                }
            };

        if self.root_dir.is_none() {
            return requests
                .iter()
                .map(|(_, _, display_path)| discovery_text(display_path).ok())
                .collect();
        }

        if requests.len() >= 4
            && worker_budget::on_budget_worker()
            && worker_budget::current_workers() > 1
        {
            use worker_budget::prelude::*;
            let scope_handle = current_scope();
            return requests
                .par_iter()
                .map(|request| match &scope_handle {
                    Some(active) => active.enter(|| read_one(request)),
                    None => read_one(request),
                })
                .collect();
        }

        #[cfg(windows)]
        const MAX_DISCOVERY_WORKERS: usize = 4;
        #[cfg(not(windows))]
        const MAX_DISCOVERY_WORKERS: usize = 8;

        let workers = if requests.len() < 4 || worker_budget::on_budget_worker() {
            1
        } else {
            std::thread::available_parallelism()
                .map(usize::from)
                .unwrap_or(1)
                .clamp(1, MAX_DISCOVERY_WORKERS)
                .min(requests.len())
        };

        if workers <= 1 {
            return requests.iter().map(read_one).collect();
        }

        let scope_handle = current_scope();
        let next_index = AtomicUsize::new(0);
        let mut results: Vec<Option<Arc<str>>> = vec![None; requests.len()];
        let result_slots: Vec<std::sync::Mutex<Option<Arc<str>>>> = (0..requests.len())
            .map(|_| std::sync::Mutex::new(None))
            .collect();
        std::thread::scope(|scope| {
            for _ in 0..workers {
                let worker_scope = scope_handle.clone();
                let requests_ref = &requests;
                let next_ref = &next_index;
                let slots_ref = &result_slots;
                scope.spawn(move || {
                    let run = || loop {
                        let index = next_ref.fetch_add(1, Ordering::Relaxed);
                        if index >= requests_ref.len() {
                            break;
                        }
                        if let Some(text) = read_one(&requests_ref[index]) {
                            *slots_ref[index].lock().expect("discovery slot poisoned") = Some(text);
                        }
                    };
                    if let Some(active) = worker_scope {
                        active.enter(run);
                    } else {
                        run();
                    }
                });
            }
        });
        for (slot, mutex) in results.iter_mut().zip(result_slots) {
            *slot = mutex.into_inner().expect("discovery slot poisoned");
        }
        results
    }
}

#[cfg(test)]
mod tests {
    use super::{current_scope, discovery_text, with_source_reads};
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::sync::Arc;

    #[test]
    fn discovery_text_reuses_regular_files_and_rejects_symlinks_and_fifos() {
        let temp = TemporaryDirectory::create("discovery-reads", false).unwrap();
        let file_path = temp.path().join("main.omg");
        std::fs::write(&file_path, "machine Main::main() {}\n").unwrap();

        let outside = discovery_text(&file_path).unwrap();
        assert_eq!(&*outside, "machine Main::main() {}\n");

        with_source_reads(|| {
            let first = discovery_text(&file_path).unwrap();
            let second = discovery_text(&file_path).unwrap();
            assert!(Arc::ptr_eq(&first, &second));

            let scope = current_scope().expect("active source read scope");
            let worker_path = file_path.clone();
            let from_worker =
                std::thread::spawn(move || scope.enter(|| discovery_text(&worker_path).unwrap()))
                    .join()
                    .unwrap();
            assert!(Arc::ptr_eq(&first, &from_worker));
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

    /// Two captures that read one file at the same time each arrive with their
    /// own buffer. The later one adopts the first only when the bytes agree.
    #[test]
    fn a_racing_read_adopts_equal_bytes_and_keeps_different_ones() {
        use super::{FileBytes, Metadata, SourceReads};
        use std::sync::OnceLock;

        let temp = TemporaryDirectory::create("racing-reads", false).unwrap();
        let path = temp.path().join("main.omg");
        std::fs::write(&path, "alpha").unwrap();
        let metadata = Metadata::from_file(&std::fs::File::open(&path).unwrap()).unwrap();
        let observed = |text: &str| FileBytes::Text {
            text: Arc::from(text),
            digest: Arc::new(OnceLock::new()),
        };

        let reads = SourceReads::default();
        let first = reads.retain_file(&path, &metadata, observed("alpha"));
        let second = reads.retain_file(&path, &metadata, observed("alpha"));
        assert!(std::ptr::eq(&*first, &*second));

        let different = reads.retain_file(&path, &metadata, observed("omega"));
        assert_eq!(&*different, b"omega");
    }

    #[test]
    fn with_source_reads_or_current_preserves_outer_scope_and_shares_digests() {
        use super::with_source_reads_or_current;
        use crate::source_acquisition::limits::LocalSourceLimits;
        use crate::source_acquisition::local::capture_local_source_input;
        use std::path::Path;

        let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
            "omega-reads-shared-digest",
            false,
        )
        .unwrap();
        let file_path = temp.path().join("sample.omg");
        let content = "public machine sample() -> i32 { 42 }
";
        std::fs::write(&file_path, content).unwrap();

        with_source_reads_or_current(|| {
            let first =
                capture_local_source_input(temp.path(), LocalSourceLimits::default()).unwrap();
            let second = with_source_reads_or_current(|| {
                capture_local_source_input(temp.path(), LocalSourceLimits::default()).unwrap()
            });
            let first_digest = first
                .tree()
                .entries_slice()
                .iter()
                .enumerate()
                .find_map(|(index, (path, _))| {
                    (path == Path::new("sample.omg"))
                        .then(|| first.tree().content_digest_at(index))
                        .flatten()
                })
                .expect("first capture has verified digest");
            let second_digest = second
                .tree()
                .entries_slice()
                .iter()
                .enumerate()
                .find_map(|(index, (path, _))| {
                    (path == Path::new("sample.omg"))
                        .then(|| second.tree().content_digest_at(index))
                        .flatten()
                })
                .expect("second capture has verified digest");
            let expected =
                crate::source_acquisition::digest_encoder::content_identity(content.as_bytes());
            assert_eq!(first_digest.as_bytes(), expected);
            assert_eq!(second_digest.as_bytes(), expected);
        });
    }

    #[test]
    fn local_discovery_reader_reads_parallel_waves_reuses_dirs_and_rejects_directories() {
        use super::{LocalDiscoveryReader, with_source_reads};
        let temp = TemporaryDirectory::create("discovery-reader", false).unwrap();
        let nested = temp.path().join("sub");
        std::fs::create_dir(&nested).unwrap();
        for index in 0..6 {
            std::fs::write(
                nested.join(format!("unit_{index}.omg")),
                format!(
                    "public machine m_{index}() {{}}
"
                ),
            )
            .unwrap();
        }
        let paths: Vec<String> = (0..6)
            .map(|index| format!("sub/unit_{index}.omg"))
            .collect();
        with_source_reads(|| {
            let mut reader = LocalDiscoveryReader::new(temp.path());
            assert!(reader.is_regular_file("sub/unit_0.omg"));
            assert!(!reader.is_regular_file("sub"));
            let first = reader.read_wave(&paths);
            assert_eq!(first.len(), 6);
            for (index, item) in first.iter().enumerate() {
                assert_eq!(
                    item.as_deref(),
                    Some(
                        format!(
                            "public machine m_{index}() {{}}
"
                        )
                        .as_str()
                    )
                );
            }
            let second = reader.read_wave(&paths);
            for (left, right) in first.iter().zip(&second) {
                assert!(Arc::ptr_eq(left.as_ref().unwrap(), right.as_ref().unwrap()));
            }
            let dir_attempt = reader.read_wave(&["sub".to_owned()]);
            assert!(dir_attempt[0].is_none());
        });
    }
}
