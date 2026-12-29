// Invocation-scoped flat arena capturing each local workspace directory and file
// at most once per `open_products_with` call, with a single closing drift sweep
// before publication.
//
// All workspace directory names, file names, and canonical paths are packed into
// one contiguous `WorkspacePathSlab` addressed by 8-byte `ByteRange` handles.
// Retained directories keep owned capability handles so Linux scans directly via
// `getdents64` and Windows via `NtQueryDirectoryFile` into a reusable scratch
// buffer without per-directory `openat(".")`/`fcntl`/`fdopendir`/`OsString`
// churn. Parallel file reads and BLAKE3 content digests execute on a single lazy
// `ScopedWorkerPool` using direct zero-copy single-read OS transfers straight
// into one contiguous `WorkspaceSourceSlab` addressed by `SlabBytes` / `SlabStr`
// views.
//
// Outside an active workspace scope — or on entries containing symlinks that
// require containment verification — capture delegates directly to the
// standalone live path.

use std::cell::RefCell;
use std::ffi::OsStr;
use std::io;
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, DirScanBuffer, File as CapabilityFile, FollowSymlinks, Metadata,
    OpenOptions as CapabilityOpenOptions, ScannedEntryKind,
};
use platform_custody::source_slab::{
    ByteRange, ScopedWorkerPool, SlabStr, SlabWriteSlot, WorkspacePathSlab, WorkspaceSourceSlab,
};

use super::selection::{join_canonical_child_bytes, native_capture_path_is_canonical};
use super::traversal::excluded_from_capture;
use super::traversal_observations::{
    CapturedLocalEntry, CapturedLocalEntryKind, CapturedLocalTree, FileBytes, SourceTreePolicy,
};
use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::capture::reads;
use crate::source_acquisition::error::{local_source_changed, too_many_bytes, too_many_files};
use crate::source_acquisition::limits::{
    CANONICAL_DIRECTORY_MODE, LocalSourceLimits, SOURCE_BYTE_ABSOLUTE_LIMIT,
};
use crate::source_acquisition::selection::{
    SourceCaptureObligation, SourceCaptureRequest, SourceSelectionError,
};
use crate::source_acquisition::tree::ResolvedSourceTree;
use crate::source_acquisition::tree::filesystem::{
    CaptureScopeGuard, IoResultAt, active_capture_scopes, capability_metadata_is_executable,
    finish_slab_read_outcome, io_error, open_canonical_source_root_with_metadata,
    open_captured_directory_with_metadata, release_retained_directory_handles, require_same_entry,
    require_unchanged_source_file, retained_directory_handles,
    try_reserve_retained_directory_handle,
};
use crate::source_acquisition::tree::identity::SourceIdentityHasher;

const NO_PARENT: u32 = u32::MAX;
const INITIAL_PATH_SLAB_BYTES: usize = 256 * 1024;
const INITIAL_SCAN_BUFFER_BYTES: usize = 64 * 1024;
const MAX_IO_WORKERS: usize = 8;
const PARALLEL_READ_THRESHOLD: usize = 16;

struct DirNode {
    parent: u32,
    name: ByteRange, // Encoded `OsStr` bytes inside `WorkspaceTreeArena::path_slab`.
    canonical_path: ByteRange, // Encoded canonical `Path` bytes inside `path_slab`.
    handle: Option<CapabilityDirectory>,
    dir_cursor_dirty: bool, // True once `scan_entries_with_volume` advanced `handle`'s kernel cursor.
    metadata: Option<Metadata>, // `Some` once opened via `open_dir_nofollow` / anchor root.
    listed: bool,
    enumerated_depth_zero: bool,
    enumerated_nested: bool,
    has_scoped_children: bool, // True when explicit scoped captures selected children without enumerating siblings.
    included_in_slice: bool,
    verified_parent_step: bool, // True when `..` stepped out of this non-symlink directory during verbatim resolution.

    child_dirs_start: u32,
    child_dirs_len: u32,
    child_files_start: u32,
    child_files_len: u32,
}

struct FileEntry {
    name: ByteRange,                   // Encoded `OsStr` bytes inside `path_slab`.
    metadata: Option<Metadata>,        // Listing or `symlink_metadata` observation before open.
    opened_metadata: Option<Metadata>, // Authoritative handle metadata once read.
    executable: bool,
    payload: Option<FileBytes>,
    included_in_slice: bool,
    is_other: bool,
}

#[derive(Clone)]
enum SeenClosingEntry {
    Absent,
    PresentNoMeta,
    Present(Metadata),
}

enum AbsolutePathStep<'a> {
    Normal(&'a OsStr),
    ParentDir,
}

fn open_regular_file(
    directory: &CapabilityDirectory,
    name: &OsStr,
    listing_metadata: Option<&Metadata>,
    display: &Path,
) -> Result<(platform_custody::capability::fs::File, Metadata), SourceResolveError> {
    let mut options = CapabilityOpenOptions::new();
    options.read(true).follow(FollowSymlinks::No).nonblock(true);
    let file = directory.open_with(name, &options).map_err(|error| {
        if error.kind() == io::ErrorKind::NotFound {
            local_source_changed(display)
        } else {
            io_error(display, error)
        }
    })?;
    let metadata = file.metadata().at(display)?;
    if metadata.is_symlink() || !metadata.is_file() {
        return Err(SourceResolveError::UnsupportedFileType {
            path: display.to_owned(),
        });
    }
    if let Some(opening) = listing_metadata {
        require_unchanged_source_file(opening, &metadata, display)?;
    }
    Ok((file, metadata))
}

fn reserve_bytes_atomic(
    reserved: &AtomicU64,
    expected_len: u64,
    limit: u64,
) -> Result<u64, SourceResolveError> {
    let mut current = reserved.load(Ordering::Relaxed);
    loop {
        let next = current
            .checked_add(expected_len)
            .filter(|total| *total <= limit)
            .ok_or_else(|| too_many_bytes(limit))?;
        match reserved.compare_exchange_weak(current, next, Ordering::AcqRel, Ordering::Relaxed) {
            Ok(_) => return Ok(limit - current),
            Err(actual) => current = actual,
        }
    }
}

enum PreparedFileRead {
    AlreadyLoaded {
        metadata: Metadata,
        bytes: FileBytes,
    },
    NeedRead {
        display: PathBuf,
        file: CapabilityFile,
        metadata: Metadata,
        remaining: u64,
        expected_len: usize,
        expect_utf8: bool,
    },
    Failed(SourceResolveError),
}

fn prepare_file_read(
    directory: &CapabilityDirectory,
    entry: &FileEntry,
    name: &OsStr,
    display_dir: &Path,
    observations: Option<&reads::SourceReads>,
    reserved_bytes: &AtomicU64,
    limit: u64,
    force_utf8: bool,
) -> PreparedFileRead {
    let display = display_dir.join(name);
    let active_observations = observations.filter(|reads| !reads.is_empty());

    // Fast path when directory listing already supplied authoritative file metadata
    // and an outer `SourceReads` table already holds this exact unchanged file.
    if let Some(opening) = &entry.metadata {
        if opening.is_symlink() || !opening.is_file() {
            return PreparedFileRead::Failed(SourceResolveError::UnsupportedFileType {
                path: display,
            });
        }
        if let Some(reads) = active_observations
            && let Some(retained) = reads.lookup_file(&display, opening)
        {
            if let Err(error) = reserve_bytes_atomic(reserved_bytes, opening.len(), limit) {
                return PreparedFileRead::Failed(error);
            }
            let with_digest = ensure_inline_digest(retained);
            return PreparedFileRead::AlreadyLoaded {
                metadata: opening.clone(),
                bytes: with_digest,
            };
        }
    }

    let (file, metadata) =
        match open_regular_file(directory, name, entry.metadata.as_ref(), &display) {
            Ok(pair) => pair,
            Err(error) => return PreparedFileRead::Failed(error),
        };
    let remaining = match reserve_bytes_atomic(reserved_bytes, metadata.len(), limit) {
        Ok(remaining) => remaining,
        Err(error) => return PreparedFileRead::Failed(error),
    };

    if let Some(reads) = active_observations
        && let Some(retained) = reads.lookup_file(&display, &metadata)
    {
        let completed = match file.metadata().at(&display) {
            Ok(meta) => meta,
            Err(error) => return PreparedFileRead::Failed(error),
        };
        if completed.len() > remaining {
            return PreparedFileRead::Failed(too_many_bytes(limit));
        }
        if let Err(error) = require_unchanged_source_file(&metadata, &completed, &display) {
            return PreparedFileRead::Failed(error);
        }
        let with_digest = ensure_inline_digest(retained);
        return PreparedFileRead::AlreadyLoaded {
            metadata,
            bytes: with_digest,
        };
    }

    if metadata.len() > remaining {
        return PreparedFileRead::Failed(too_many_bytes(limit));
    }
    let expected_len = match usize::try_from(metadata.len()) {
        Ok(len) => len,
        Err(_) => return PreparedFileRead::Failed(too_many_bytes(limit)),
    };
    let expect_utf8 = force_utf8 || Path::new(name).extension().is_some_and(|ext| ext == "omg");
    PreparedFileRead::NeedRead {
        display,
        file,
        metadata,
        remaining,
        expected_len,
        expect_utf8,
    }
}

fn finish_prepared_slab_read(
    mut file: CapabilityFile,
    metadata: Metadata,
    display: &Path,
    remaining: u64,
    limit: u64,
    expect_utf8: bool,
    slot: SlabWriteSlot,
) -> Result<(Metadata, FileBytes), SourceResolveError> {
    let outcome = slot
        .read_exact_from_file(&mut file, expect_utf8)
        .at(display)?;
    let bytes = finish_slab_read_outcome(&file, &metadata, display, remaining, limit, outcome)?;
    drop(file);
    // Compute the independent BLAKE3 file commitment while the bytes are hot in cache.
    let with_digest = ensure_inline_digest(bytes);
    Ok((metadata, with_digest))
}

#[inline]
fn ensure_inline_digest(bytes: FileBytes) -> FileBytes {
    if bytes.digest().is_some() {
        bytes
    } else {
        let computed = crate::source_acquisition::digest_encoder::content_identity(&bytes);
        bytes.with_digest(computed)
    }
}

struct WorkspaceTreeArena {
    path_slab: WorkspacePathSlab,
    source_slab: WorkspaceSourceSlab,
    anchors: Vec<(ByteRange, u32)>, // Sorted by anchor root path (e.g. `/` or `\\?\C:\`).
    dirs: Vec<DirNode>,
    dir_children: Vec<u32>, // Contiguous slices of `DirNode` indices, sorted by child `name`.
    file_entries: Vec<FileEntry>, // Append-only table indexed by stable `file_id: u32`.
    file_children: Vec<u32>, // Contiguous slices of `file_id`s, sorted by child `name`.
    canonical_requests: Vec<(ByteRange, u32)>, // Requested spelling -> directory with the canonical path.
    handle_limit: usize,
    uses_shared_budget: bool,
    #[cfg(test)]
    shared_budget_override: Option<usize>,
    retained_handles: Vec<u32>, // Directories holding a `handle`; a ring once full.
    oldest_retained: usize,     // Ring slot replaced by the next retained handle.
    scan_buffer: DirScanBuffer,
    worker_pool: ScopedWorkerPool,
    verify_stack: Vec<(u32, PathBuf, Vec<u8>, usize)>,
}

thread_local! {
    static ACTIVE_WORKSPACE_TREE: RefCell<Option<Rc<RefCell<WorkspaceTreeArena>>>> =
        const { RefCell::new(None) };
}

/// Establish an invocation-scoped flat workspace tree arena (or reuse an enclosing one).
/// Callers establishing a top-level scope must call `verify_current_workspace_tree()`
/// before publishing results derived from local captures inside `work`.
pub fn with_workspace_tree_or_current<T>(work: impl FnOnce() -> T) -> T {
    if ACTIVE_WORKSPACE_TREE.with_borrow(Option::is_some) {
        return work();
    }
    struct Restore {
        _scope_guard: CaptureScopeGuard,
    }
    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE_WORKSPACE_TREE.set(None);
        }
    }
    let scope_guard = CaptureScopeGuard::enter();
    ACTIVE_WORKSPACE_TREE.set(Some(Rc::new(
        RefCell::new(WorkspaceTreeArena::new_shared()),
    )));
    let _restore = Restore {
        _scope_guard: scope_guard,
    };
    work()
}

pub(crate) fn has_active_workspace_tree() -> bool {
    ACTIVE_WORKSPACE_TREE.with_borrow(Option::is_some)
}

/// Verify all workspace directories and files observed in the active arena against
/// the live filesystem (one closing directory sweep per unique visited directory plus
/// one no-follow check per shared root and traversed parent-step component).
pub fn verify_current_workspace_tree() -> Result<(), SourceResolveError> {
    let Some(arena) = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone) else {
        return Ok(());
    };
    arena.borrow_mut().verify_all_visited()
}

/// Bind the request to the same no-follow directory that will supply its files.
/// Outside a workspace scope the caller owns canonicalization.
pub fn canonicalize_in_workspace(path: &Path) -> Result<Option<PathBuf>, SourceResolveError> {
    let Some(arena) = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone) else {
        return Ok(None);
    };
    arena
        .borrow_mut()
        .resolve_root(path)
        .map(|(root, _)| Some(root))
}

pub(super) fn try_capture_local_selected(
    requested_root: &Path,
    limits: LocalSourceLimits,
    selected: &SourceCaptureRequest,
) -> Result<Option<CapturedLocalTree>, SourceResolveError> {
    let Some(arena_rc) = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone) else {
        return Ok(None);
    };
    let mut arena = arena_rc.borrow_mut();
    if selected.is_entire_tree() {
        arena.capture_entire_tree(requested_root, limits)
    } else {
        arena.capture_selected(requested_root, limits, selected)
    }
}

pub(crate) fn try_discovery_read_file(
    parent: &Path,
    file_name: &OsStr,
) -> Option<io::Result<SlabStr>> {
    let arena_rc = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone)?;
    let mut arena = arena_rc.borrow_mut();
    arena.discovery_read_file(parent, file_name)
}

pub(crate) fn try_discovery_is_regular_file(root: &Path, relative_path: &str) -> Option<bool> {
    let arena_rc = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone)?;
    let mut arena = arena_rc.borrow_mut();
    arena.discovery_is_regular_file(root, relative_path)
}

pub(crate) fn try_discovery_read_wave(
    root: &Path,
    relative_paths: &[String],
) -> Option<Vec<Option<SlabStr>>> {
    let arena_rc = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone)?;
    let mut arena = arena_rc.borrow_mut();
    arena.discovery_read_wave(root, relative_paths)
}

/// Zero-syscall lookup of a file payload already verified and loaded in the
/// active workspace arena, used by `SourceFilesystem` for unmounted physical
/// reads without rejecting symlinks or absent files.
pub(crate) fn try_lookup_loaded_file(path: &Path) -> Option<FileBytes> {
    let arena_rc = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone)?;
    let parent = path.parent()?;
    let file_name = path.file_name()?;
    let mut arena = arena_rc.borrow_mut();
    let dir_id = arena.resolve_verbatim_root(parent)?;
    let file_id = arena.known_child_file(dir_id, file_name)?;
    let entry = &arena.file_entries[file_id as usize];
    if entry.is_other {
        return None;
    }
    entry.payload.clone()
}

fn split_normalized_absolute_path(path: &Path) -> Option<(PathBuf, Vec<&OsStr>)> {
    let mut anchor = PathBuf::new();
    let mut saw_root = false;
    let mut components = Vec::new();
    for component in path.components() {
        match component {
            Component::Prefix(prefix) => anchor.push(prefix.as_os_str()),
            Component::RootDir => {
                saw_root = true;
                anchor.push(component.as_os_str());
            }
            Component::Normal(name) => components.push(name),
            Component::CurDir | Component::ParentDir => return None,
        }
    }
    if !saw_root {
        return None;
    }
    Some((anchor, components))
}

fn split_absolute_path_steps(path: &Path) -> Option<(PathBuf, Vec<AbsolutePathStep<'_>>)> {
    let mut anchor = PathBuf::new();
    let mut saw_root = false;
    let mut steps = Vec::new();
    for component in path.components() {
        match component {
            Component::Prefix(prefix) => anchor.push(prefix.as_os_str()),
            Component::RootDir => {
                saw_root = true;
                anchor.push(component.as_os_str());
            }
            Component::CurDir => {}
            Component::Normal(name) => steps.push(AbsolutePathStep::Normal(name)),
            Component::ParentDir => steps.push(AbsolutePathStep::ParentDir),
        }
    }
    if !saw_root {
        return None;
    }
    Some((anchor, steps))
}

fn insert_sorted<T>(vec: &mut Vec<T>, index: usize, value: T) {
    vec.push(value);
    vec[index..].rotate_right(1);
}

fn selection_io_error(root: &Path, reason: SourceSelectionError) -> SourceResolveError {
    SourceResolveError::Io {
        path: root.to_path_buf(),
        message: reason.to_string(),
    }
}

fn path_is_excluded(path: &Path) -> bool {
    let mut components = path.components();
    let Some(first) = components.next() else {
        return false;
    };
    if excluded_from_capture(
        SourceTreePolicy::LocalPackage,
        Path::new(""),
        first.as_os_str(),
    ) {
        return true;
    }
    components.any(|component| component.as_os_str() == ".git")
}

#[cfg(unix)]
fn source_path_from_bytes(bytes: &[u8], _root: &Path) -> Result<PathBuf, SourceResolveError> {
    use std::os::unix::ffi::OsStringExt;
    Ok(std::ffi::OsString::from_vec(bytes.to_vec()).into())
}

#[cfg(not(unix))]
fn source_path_from_bytes(bytes: &[u8], root: &Path) -> Result<PathBuf, SourceResolveError> {
    String::from_utf8(bytes.to_vec())
        .map(PathBuf::from)
        .map_err(|error| io_error(root, io::Error::new(io::ErrorKind::InvalidData, error)))
}

#[cfg(unix)]
fn os_str_from_utf8_or_raw<'a>(
    bytes: &'a [u8],
    _root: &Path,
) -> Result<&'a OsStr, SourceResolveError> {
    use std::os::unix::ffi::OsStrExt;
    Ok(OsStr::from_bytes(bytes))
}

#[cfg(not(unix))]
fn os_str_from_utf8_or_raw<'a>(
    bytes: &'a [u8],
    root: &Path,
) -> Result<&'a OsStr, SourceResolveError> {
    std::str::from_utf8(bytes)
        .map(OsStr::new)
        .map_err(|error| io_error(root, io::Error::new(io::ErrorKind::InvalidData, error)))
}

fn require_unchanged_file_at(
    expected: &Metadata,
    observed: &Metadata,
    display_dir: &Path,
    name: &OsStr,
) -> Result<(), SourceResolveError> {
    if require_unchanged_source_file(expected, observed, Path::new("")).is_err() {
        let member_display = display_dir.join(name);
        require_unchanged_source_file(expected, observed, &member_display)?;
    }
    Ok(())
}

impl Drop for WorkspaceTreeArena {
    fn drop(&mut self) {
        if self.uses_shared_budget && !self.retained_handles.is_empty() {
            release_retained_directory_handles(self.retained_handles.len());
        }
    }
}

impl WorkspaceTreeArena {
    #[cfg(test)]
    fn new(handle_limit: usize) -> Self {
        Self::with_budget(handle_limit, false)
    }

    fn new_shared() -> Self {
        Self::with_budget(retained_directory_handles(), true)
    }

    fn with_budget(handle_limit: usize, uses_shared_budget: bool) -> Self {
        Self {
            path_slab: WorkspacePathSlab::with_capacity(INITIAL_PATH_SLAB_BYTES),
            source_slab: WorkspaceSourceSlab::new(),
            anchors: Vec::new(),
            dirs: Vec::new(),
            dir_children: Vec::new(),
            file_entries: Vec::new(),
            file_children: Vec::new(),
            canonical_requests: Vec::new(),
            handle_limit,
            uses_shared_budget,
            #[cfg(test)]
            shared_budget_override: None,
            retained_handles: Vec::new(),
            oldest_retained: 0,
            scan_buffer: DirScanBuffer::with_capacity_bytes(INITIAL_SCAN_BUFFER_BYTES),
            worker_pool: ScopedWorkerPool::new(MAX_IO_WORKERS),
            verify_stack: Vec::new(),
        }
    }

    fn evict_retained_handles_to(&mut self, target_limit: usize) {
        if self.retained_handles.len() <= target_limit {
            return;
        }
        if target_limit == 0 {
            let released_count = self.retained_handles.len();
            for dir_id in self.retained_handles.drain(..) {
                self.dirs[dir_id as usize].handle = None;
                self.dirs[dir_id as usize].dir_cursor_dirty = false;
            }
            if self.uses_shared_budget {
                release_retained_directory_handles(released_count);
            }
            self.oldest_retained = 0;
            return;
        }
        if self.oldest_retained < self.retained_handles.len() {
            self.retained_handles.rotate_left(self.oldest_retained);
        }
        let drop_count = self.retained_handles.len() - target_limit;
        for dir_id in self.retained_handles.drain(..drop_count) {
            self.dirs[dir_id as usize].handle = None;
            self.dirs[dir_id as usize].dir_cursor_dirty = false;
        }
        if self.uses_shared_budget {
            release_retained_directory_handles(drop_count);
        }
        self.oldest_retained = 0;
    }

    fn try_reserve_shared_slot(&self) -> bool {
        if !self.uses_shared_budget {
            return true;
        }
        #[cfg(test)]
        if let Some(budget) = self.shared_budget_override {
            return crate::source_acquisition::tree::filesystem::try_reserve_retained_directory_handle_within(budget);
        }
        try_reserve_retained_directory_handle()
    }

    /// Re-read the process-shared descriptor budget at safe wave-empty boundaries
    /// so arenas opened before concurrent threads arrive release excess directory
    /// handles before exhausting low host FD limits (e.g. macOS default 256).
    fn refresh_shared_handle_limit(&mut self) {
        if !self.uses_shared_budget {
            return;
        }
        #[cfg(test)]
        let target = match self.shared_budget_override {
            Some(budget) => budget / active_capture_scopes(),
            None => retained_directory_handles(),
        };
        #[cfg(not(test))]
        let target = retained_directory_handles();
        self.handle_limit = target;
        self.evict_retained_handles_to(target);
    }

    #[inline]
    fn dir_path(&self, dir_id: u32) -> &Path {
        self.path_slab
            .path(self.dirs[dir_id as usize].canonical_path)
    }

    #[inline]
    fn dir_name(&self, dir_id: u32) -> &OsStr {
        self.path_slab.os_str(self.dirs[dir_id as usize].name)
    }

    fn record_canonical_request(&mut self, requested: &Path, dir_id: u32) {
        if let Err(slot) = self.canonical_requests.binary_search_by(|(existing, _)| {
            self.path_slab.os_str(*existing).cmp(requested.as_os_str())
        }) {
            let range = self.path_slab.push_path(requested);
            insert_sorted(&mut self.canonical_requests, slot, (range, dir_id));
        }
    }

    /// Keep `handle` open for reuse, closing the oldest retained one at the limit
    /// when `allow_eviction` is true. Enforces both the arena limit and the
    /// process-wide shared descriptor ceiling so staggered concurrent scopes
    /// cannot exhaust `RLIMIT_NOFILE`.
    fn record_handle_inner(
        &mut self,
        dir_id: u32,
        handle: CapabilityDirectory,
        allow_eviction: bool,
    ) -> bool {
        if self.dirs[dir_id as usize].handle.is_some() {
            return true;
        }
        if self.handle_limit == 0 {
            return false;
        }
        if self.retained_handles.len() < self.handle_limit && self.try_reserve_shared_slot() {
            self.retained_handles.push(dir_id);
        } else if !allow_eviction || self.retained_handles.is_empty() {
            return false;
        } else {
            let slot_index = self.oldest_retained % self.retained_handles.len();
            let closed = std::mem::replace(&mut self.retained_handles[slot_index], dir_id);
            self.dirs[closed as usize].handle = None;
            self.dirs[closed as usize].dir_cursor_dirty = false;
            self.oldest_retained = (slot_index + 1) % self.retained_handles.len();
        }
        self.dirs[dir_id as usize].handle = Some(handle);
        self.dirs[dir_id as usize].dir_cursor_dirty = false;
        true
    }

    fn record_handle(&mut self, dir_id: u32, handle: CapabilityDirectory) {
        let _ = self.record_handle_inner(dir_id, handle, true);
    }

    fn restore_handle(
        &mut self,
        dir_id: u32,
        handle: CapabilityDirectory,
        was_retained: bool,
        cursor_dirty: bool,
    ) {
        if was_retained {
            self.dirs[dir_id as usize].handle = Some(handle);
            self.dirs[dir_id as usize].dir_cursor_dirty = cursor_dirty;
        } else {
            self.record_handle(dir_id, handle);
            if self.dirs[dir_id as usize].handle.is_some() {
                self.dirs[dir_id as usize].dir_cursor_dirty = cursor_dirty;
            }
        }
    }

    fn open_dir_handle_owned(
        &mut self,
        dir_id: u32,
    ) -> Result<CapabilityDirectory, SourceResolveError> {
        self.open_dir_handle_owned_with_policy(dir_id, true)
    }

    fn open_dir_handle_owned_with_policy(
        &mut self,
        dir_id: u32,
        allow_eviction: bool,
    ) -> Result<CapabilityDirectory, SourceResolveError> {
        let mut chain = Vec::new();
        let mut cursor = dir_id;
        let mut base_id: Option<u32> = None;
        while cursor != NO_PARENT {
            if self.dirs[cursor as usize].handle.is_some() {
                base_id = Some(cursor);
                break;
            }
            chain.push(cursor);
            cursor = self.dirs[cursor as usize].parent;
        }

        let (mut current_id, mut current_handle) = match base_id {
            Some(ancestor_id) => {
                let first_step = chain
                    .pop()
                    .expect("caller only invokes when handle is None");
                let first_name_range = self.dirs[first_step as usize].name;
                let first_path_range = self.dirs[first_step as usize].canonical_path;
                let first_name = self.path_slab.os_str(first_name_range);
                let first_display = self.path_slab.path(first_path_range);
                let ancestor_handle = self.dirs[ancestor_id as usize]
                    .handle
                    .as_ref()
                    .expect("ancestor handle checked above");
                let (child_dir, child_meta) = open_captured_directory_with_metadata(
                    ancestor_handle,
                    first_name,
                    first_display,
                )
                .map_err(|error| {
                    if matches!(
                        error.kind(),
                        io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                    ) {
                        local_source_changed(first_display)
                    } else {
                        io_error(first_display, error)
                    }
                })?;
                if let Some(existing_meta) = &self.dirs[first_step as usize].metadata {
                    require_same_entry(existing_meta, &child_meta, first_display)?;
                } else {
                    self.dirs[first_step as usize].metadata = Some(child_meta);
                }
                (first_step, child_dir)
            }
            None => {
                let anchor_id = chain.pop().unwrap_or(dir_id);
                let anchor_display = self
                    .path_slab
                    .path(self.dirs[anchor_id as usize].canonical_path);
                let (dir, meta) = open_canonical_source_root_with_metadata(anchor_display)?;
                if let Some(existing_meta) = &self.dirs[anchor_id as usize].metadata {
                    require_same_entry(existing_meta, &meta, anchor_display)?;
                } else {
                    self.dirs[anchor_id as usize].metadata = Some(meta);
                }
                (anchor_id, dir)
            }
        };

        while let Some(step_id) = chain.pop() {
            let step_name = self.path_slab.os_str(self.dirs[step_id as usize].name);
            let step_display = self
                .path_slab
                .path(self.dirs[step_id as usize].canonical_path);
            let (child_dir, child_meta) =
                open_captured_directory_with_metadata(&current_handle, step_name, step_display)
                    .map_err(|error| {
                        if matches!(
                            error.kind(),
                            io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                        ) {
                            local_source_changed(step_display)
                        } else {
                            io_error(step_display, error)
                        }
                    })?;
            if let Some(existing_meta) = &self.dirs[step_id as usize].metadata {
                require_same_entry(existing_meta, &child_meta, step_display)?;
            } else {
                self.dirs[step_id as usize].metadata = Some(child_meta);
            }
            let _ = self.record_handle_inner(current_id, current_handle, allow_eviction);
            current_id = step_id;
            current_handle = child_dir;
        }
        debug_assert_eq!(current_id, dir_id);
        Ok(current_handle)
    }

    fn take_or_open_dir_handle(
        &mut self,
        dir_id: u32,
    ) -> Result<(CapabilityDirectory, bool, bool), SourceResolveError> {
        if let Some(existing) = self.dirs[dir_id as usize].handle.take() {
            let cursor_dirty = self.dirs[dir_id as usize].dir_cursor_dirty;
            return Ok((existing, true, cursor_dirty));
        }
        let opened = self.open_dir_handle_owned(dir_id)?;
        Ok((opened, false, false))
    }

    fn ensure_dir_handle_for_wave(
        &mut self,
        dir_id: u32,
        allow_eviction: bool,
    ) -> Result<bool, SourceResolveError> {
        if self.dirs[dir_id as usize].handle.is_some() {
            return Ok(true);
        }
        let opened = self.open_dir_handle_owned_with_policy(dir_id, allow_eviction)?;
        Ok(self.record_handle_inner(dir_id, opened, allow_eviction))
    }

    fn missing_handle_ancestors(&self, dir_id: u32) -> usize {
        let mut count = 0usize;
        let mut cursor = dir_id;
        while cursor != NO_PARENT && self.dirs[cursor as usize].handle.is_none() {
            count += 1;
            cursor = self.dirs[cursor as usize].parent;
        }
        count
    }

    fn ensure_dir_opened(&mut self, dir_id: u32) -> Result<(), SourceResolveError> {
        if self.dirs[dir_id as usize].metadata.is_some() {
            return Ok(());
        }
        let (handle, was_retained, cursor_dirty) = self.take_or_open_dir_handle(dir_id)?;
        self.restore_handle(dir_id, handle, was_retained, cursor_dirty);
        Ok(())
    }

    fn resolve_root(
        &mut self,
        requested_root: &Path,
    ) -> Result<(PathBuf, u32), SourceResolveError> {
        if let Ok(slot) = self.canonical_requests.binary_search_by(|(existing, _)| {
            self.path_slab
                .os_str(*existing)
                .cmp(requested_root.as_os_str())
        }) {
            let dir_id = self.canonical_requests[slot].1;
            return Ok((self.dir_path(dir_id).to_path_buf(), dir_id));
        }

        // A root beneath a known anchor (including `.` and `..` traversing proved
        // non-symlink directories) needs no `canonicalize()` syscall.
        if let Some(dir_id) = self.resolve_verbatim_root(requested_root) {
            let canonical = self.dir_path(dir_id).to_path_buf();
            self.record_canonical_request(requested_root, dir_id);
            return Ok((canonical, dir_id));
        }

        let canonical = requested_root.canonicalize().at(requested_root)?;
        let dir_id = self.open_canonical_dir_node(&canonical)?;
        self.record_canonical_request(requested_root, dir_id);
        self.record_canonical_request(&canonical, dir_id);
        Ok((canonical, dir_id))
    }

    /// Walk `requested_root` through directories the arena opened without
    /// following links. A name first seen here comes from its parent's listing,
    /// which gives the host's exact spelling and classifies every symlink as a
    /// non-directory. `..` steps back to the parent only after proving the
    /// current node is a real non-symlink directory and marking it for closing
    /// re-verification. `None` leaves the path to `canonicalize()`.
    fn resolve_verbatim_root(&mut self, requested_root: &Path) -> Option<u32> {
        let (anchor, steps) = split_absolute_path_steps(requested_root)?;
        let slot = self
            .anchors
            .binary_search_by(|(existing, _)| self.path_slab.path(*existing).cmp(anchor.as_path()))
            .ok()?;
        let mut current = self.anchors[slot].1;
        for step in steps {
            match step {
                AbsolutePathStep::Normal(component) => {
                    let child_id = match self.known_child_dir(current, component) {
                        Some(child_id) => child_id,
                        None if self.dirs[current as usize].listed => return None,
                        None => {
                            self.ensure_listed(current).ok()?;
                            self.known_child_dir(current, component)?
                        }
                    };
                    self.ensure_dir_opened(child_id).ok()?;
                    current = child_id;
                }
                AbsolutePathStep::ParentDir => {
                    let parent = self.dirs[current as usize].parent;
                    if parent == NO_PARENT {
                        return None;
                    }
                    // Prove `current` stayed a real non-symlink directory across the invocation
                    // so `current/..` could never have hopped across a symlink target.
                    self.dirs[current as usize].verified_parent_step = true;
                    current = parent;
                }
            }
        }
        Some(current)
    }

    fn known_child_dir(&self, parent_id: u32, name: &OsStr) -> Option<u32> {
        let parent = &self.dirs[parent_id as usize];
        let start = parent.child_dirs_start as usize;
        let children = &self.dir_children[start..start + parent.child_dirs_len as usize];
        children
            .binary_search_by(|&child_id| self.dir_name(child_id).cmp(name))
            .ok()
            .map(|offset| children[offset])
    }

    fn known_child_file(&self, parent_id: u32, name: &OsStr) -> Option<u32> {
        let parent = &self.dirs[parent_id as usize];
        let start = parent.child_files_start as usize;
        let children = &self.file_children[start..start + parent.child_files_len as usize];
        children
            .binary_search_by(|&file_id| {
                self.path_slab
                    .os_str(self.file_entries[file_id as usize].name)
                    .cmp(name)
            })
            .ok()
            .map(|offset| children[offset])
    }

    fn open_canonical_dir_node(&mut self, canonical: &Path) -> Result<u32, SourceResolveError> {
        let (anchor, components) =
            split_normalized_absolute_path(canonical).ok_or_else(|| SourceResolveError::Io {
                path: canonical.to_path_buf(),
                message: "canonical directory is not absolute and normalized".to_owned(),
            })?;
        let mut current = match self
            .anchors
            .binary_search_by(|(existing, _)| self.path_slab.path(*existing).cmp(anchor.as_path()))
        {
            Ok(slot) => self.anchors[slot].1,
            Err(slot) => {
                let (directory, metadata) = open_canonical_source_root_with_metadata(&anchor)?;
                let anchor_id = u32::try_from(self.dirs.len()).expect("arena dir count fits u32");
                let anchor_range = self.path_slab.push_path(&anchor);
                self.dirs.push(DirNode {
                    parent: NO_PARENT,
                    name: ByteRange::EMPTY,
                    canonical_path: anchor_range,
                    handle: None,
                    dir_cursor_dirty: false,
                    metadata: Some(metadata),
                    listed: false,
                    enumerated_depth_zero: false,
                    enumerated_nested: false,
                    has_scoped_children: false,
                    included_in_slice: false,
                    verified_parent_step: false,

                    child_dirs_start: 0,
                    child_dirs_len: 0,
                    child_files_start: 0,
                    child_files_len: 0,
                });
                self.record_handle(anchor_id, directory);
                insert_sorted(&mut self.anchors, slot, (anchor_range, anchor_id));
                anchor_id
            }
        };

        for component in components {
            let next_id = self.ensure_child_dir_id(current, component)?;
            self.ensure_dir_opened(next_id)?;
            current = next_id;
        }
        Ok(current)
    }

    fn ensure_child_dir_id(
        &mut self,
        parent_id: u32,
        name: &OsStr,
    ) -> Result<u32, SourceResolveError> {
        let (start, len, listed, parent_path_range) = {
            let parent = &self.dirs[parent_id as usize];
            (
                parent.child_dirs_start as usize,
                parent.child_dirs_len as usize,
                parent.listed,
                parent.canonical_path,
            )
        };
        if let Ok(offset) = self.dir_children[start..start + len]
            .binary_search_by(|&child_id| self.dir_name(child_id).cmp(name))
        {
            return Ok(self.dir_children[start + offset]);
        }

        let (parent_handle, was_retained, cursor_dirty) =
            self.take_or_open_dir_handle(parent_id)?;
        let child_path_buf = self.path_slab.path(parent_path_range).join(name);
        let open_result =
            open_captured_directory_with_metadata(&parent_handle, name, &child_path_buf);
        self.restore_handle(parent_id, parent_handle, was_retained, cursor_dirty);
        let (child_handle, child_meta) = open_result.map_err(|error| {
            if error.kind() == io::ErrorKind::NotADirectory {
                SourceResolveError::NotDirectory {
                    path: child_path_buf.clone(),
                }
            } else {
                io_error(&child_path_buf, error)
            }
        })?;

        let child_id = u32::try_from(self.dirs.len()).expect("arena dir count fits u32");
        let name_range = self.path_slab.push_os_str(name);
        let child_path_range = self
            .path_slab
            .push_joined_ranges(parent_path_range, name_range);
        self.dirs.push(DirNode {
            parent: parent_id,
            name: name_range,
            canonical_path: child_path_range,
            handle: None,
            dir_cursor_dirty: false,
            metadata: Some(child_meta),
            listed: false,
            enumerated_depth_zero: false,
            enumerated_nested: false,
            has_scoped_children: false,
            included_in_slice: false,
            verified_parent_step: false,

            child_dirs_start: 0,
            child_dirs_len: 0,
            child_files_start: 0,
            child_files_len: 0,
        });
        self.record_handle(child_id, child_handle);

        // Only link into `parent.child_dirs` if `parent` is not yet listed; once listed,
        // `parent.child_dirs` is immutable.
        if !listed {
            let mut updated: Vec<u32> = self.dir_children[start..start + len].to_vec();
            let position = updated
                .binary_search_by(|&existing| self.dir_name(existing).cmp(name))
                .expect_err("absent child name");
            insert_sorted(&mut updated, position, child_id);
            let new_start =
                u32::try_from(self.dir_children.len()).expect("dir_children count fits u32");
            let new_len = u32::try_from(updated.len()).expect("dir children len fits u32");
            self.dir_children.extend(updated);
            let parent = &mut self.dirs[parent_id as usize];
            parent.child_dirs_start = new_start;
            parent.child_dirs_len = new_len;
        }
        Ok(child_id)
    }

    /// Record a regular file entry under an unlisted directory using a stable
    /// `file_id: u32` so subsequent pre-listed additions or `ensure_listed`
    /// never invalidate in-flight `file_id` handles or duplicate reads.
    fn ensure_prelisted_file_id(
        &mut self,
        parent_id: u32,
        name: &OsStr,
        listing_metadata: Option<Metadata>,
    ) -> u32 {
        if let Some(existing_id) = self.known_child_file(parent_id, name) {
            if self.file_entries[existing_id as usize].metadata.is_none() {
                self.file_entries[existing_id as usize].metadata = listing_metadata;
            }
            return existing_id;
        }
        debug_assert!(!self.dirs[parent_id as usize].listed);
        let (start, len) = {
            let parent = &self.dirs[parent_id as usize];
            (
                parent.child_files_start as usize,
                parent.child_files_len as usize,
            )
        };
        let file_id = u32::try_from(self.file_entries.len()).expect("arena file count fits u32");
        let name_range = self.path_slab.push_os_str(name);
        self.file_entries.push(FileEntry {
            name: name_range,
            metadata: listing_metadata,
            opened_metadata: None,
            executable: false,
            payload: None,
            included_in_slice: false,
            is_other: false,
        });
        let mut updated: Vec<u32> = self.file_children[start..start + len].to_vec();
        let position = updated
            .binary_search_by(|&existing_id| {
                self.path_slab
                    .os_str(self.file_entries[existing_id as usize].name)
                    .cmp(name)
            })
            .expect_err("absent pre-listed file name");
        insert_sorted(&mut updated, position, file_id);
        let new_start =
            u32::try_from(self.file_children.len()).expect("file_children count fits u32");
        let new_len = u32::try_from(updated.len()).expect("child_files_len fits u32");
        self.file_children.extend(updated);
        let parent = &mut self.dirs[parent_id as usize];
        parent.child_files_start = new_start;
        parent.child_files_len = new_len;
        file_id
    }

    fn ensure_listed(&mut self, dir_id: u32) -> Result<(), SourceResolveError> {
        if self.dirs[dir_id as usize].listed {
            return Ok(());
        }
        let (mut handle, was_retained, cursor_dirty) = self.take_or_open_dir_handle(dir_id)?;
        let (
            canonical_path_range,
            volume_serial,
            pre_dirs_start,
            pre_dirs_len,
            pre_files_start,
            pre_files_len,
        ) = {
            let node = &self.dirs[dir_id as usize];
            let vol = node
                .metadata
                .as_ref()
                .and_then(|meta| meta.volume_serial_number());
            (
                node.canonical_path,
                vol,
                node.child_dirs_start as usize,
                node.child_dirs_len as usize,
                node.child_files_start as usize,
                node.child_files_len as usize,
            )
        };

        let mut raw_dirs: Vec<ByteRange> = Vec::new();
        let mut raw_files: Vec<(ByteRange, Option<Metadata>, bool)> = Vec::new();
        let path_slab = &mut self.path_slab;
        let scan_buffer = &mut self.scan_buffer;
        let scan_result = handle.scan_entries_with_volume(
            volume_serial,
            cursor_dirty,
            scan_buffer,
            |name, kind, listing_meta| {
                let name_range = path_slab.push_os_str(name);
                match kind {
                    ScannedEntryKind::Directory => raw_dirs.push(name_range),
                    ScannedEntryKind::File => raw_files.push((name_range, listing_meta, false)),
                    ScannedEntryKind::Other => raw_files.push((name_range, listing_meta, true)),
                }
                Ok::<(), std::convert::Infallible>(())
            },
        );
        self.restore_handle(dir_id, handle, was_retained, true);
        let _ = scan_result.at(self.path_slab.path(canonical_path_range))?;

        raw_dirs.sort_unstable_by(|left, right| {
            self.path_slab
                .os_str(*left)
                .cmp(self.path_slab.os_str(*right))
        });
        raw_files.sort_unstable_by(|left, right| {
            self.path_slab
                .os_str(left.0)
                .cmp(self.path_slab.os_str(right.0))
        });

        let pre_existing_dirs: Vec<u32> =
            self.dir_children[pre_dirs_start..pre_dirs_start + pre_dirs_len].to_vec();
        let mut child_ids = Vec::with_capacity(raw_dirs.len());
        for name_range in raw_dirs {
            let name_slice = self.path_slab.os_str(name_range);
            if let Ok(offset) = pre_existing_dirs
                .binary_search_by(|&existing_id| self.dir_name(existing_id).cmp(name_slice))
            {
                child_ids.push(pre_existing_dirs[offset]);
            } else {
                let child_id = u32::try_from(self.dirs.len()).expect("arena dir count fits u32");
                let child_path_range = self
                    .path_slab
                    .push_joined_ranges(canonical_path_range, name_range);
                self.dirs.push(DirNode {
                    parent: dir_id,
                    name: name_range,
                    canonical_path: child_path_range,
                    handle: None,
                    dir_cursor_dirty: false,
                    metadata: None,
                    listed: false,
                    enumerated_depth_zero: false,
                    enumerated_nested: false,
                    has_scoped_children: false,
                    included_in_slice: false,
                    verified_parent_step: false,

                    child_dirs_start: 0,
                    child_dirs_len: 0,
                    child_files_start: 0,
                    child_files_len: 0,
                });
                child_ids.push(child_id);
            }
        }

        // Adopt pre-listed file IDs so discovery and scoped captures share
        // exact payloads and opening metadata with subsequent full captures.
        let pre_existing_files: Vec<u32> =
            self.file_children[pre_files_start..pre_files_start + pre_files_len].to_vec();
        let mut child_file_ids = Vec::with_capacity(raw_files.len());
        for (name_range, listing_meta, is_other) in raw_files {
            let name_slice = self.path_slab.os_str(name_range);
            if !is_other
                && let Ok(offset) = pre_existing_files.binary_search_by(|&existing_id| {
                    self.path_slab
                        .os_str(self.file_entries[existing_id as usize].name)
                        .cmp(name_slice)
                })
            {
                let existing_id = pre_existing_files[offset];
                if self.file_entries[existing_id as usize].metadata.is_none() {
                    self.file_entries[existing_id as usize].metadata = listing_meta;
                }
                child_file_ids.push(existing_id);
            } else {
                let file_id =
                    u32::try_from(self.file_entries.len()).expect("arena file count fits u32");
                self.file_entries.push(FileEntry {
                    name: name_range,
                    metadata: listing_meta,
                    opened_metadata: None,
                    executable: false,
                    payload: None,
                    included_in_slice: false,
                    is_other,
                });
                child_file_ids.push(file_id);
            }
        }

        let child_dirs_start =
            u32::try_from(self.dir_children.len()).expect("dir_children count fits u32");
        let child_dirs_len = u32::try_from(child_ids.len()).expect("child_dirs_len fits u32");
        self.dir_children.extend(child_ids);

        let child_files_start =
            u32::try_from(self.file_children.len()).expect("file_children count fits u32");
        let child_files_len =
            u32::try_from(child_file_ids.len()).expect("child_files_len fits u32");
        self.file_children.extend(child_file_ids);

        let node = &mut self.dirs[dir_id as usize];
        node.listed = true;
        node.child_dirs_start = child_dirs_start;
        node.child_dirs_len = child_dirs_len;
        node.child_files_start = child_files_start;
        node.child_files_len = child_files_len;
        Ok(())
    }

    fn read_one_into_slab(
        &mut self,
        directory: &CapabilityDirectory,
        dir_id: u32,
        file_id: u32,
        observations: Option<&reads::SourceReads>,
        reserved_bytes: &AtomicU64,
        limit: u64,
        force_utf8: bool,
    ) -> Result<(Metadata, FileBytes), SourceResolveError> {
        let prepared = {
            let entry = &self.file_entries[file_id as usize];
            let name = self.path_slab.os_str(entry.name);
            let display_dir = self
                .path_slab
                .path(self.dirs[dir_id as usize].canonical_path);
            prepare_file_read(
                directory,
                entry,
                name,
                display_dir,
                observations,
                reserved_bytes,
                limit,
                force_utf8,
            )
        };
        match prepared {
            PreparedFileRead::AlreadyLoaded {
                metadata, bytes, ..
            } => Ok((metadata, bytes)),
            PreparedFileRead::Failed(error) => Err(error),
            PreparedFileRead::NeedRead {
                display,
                file,
                metadata,
                remaining,
                expected_len,
                expect_utf8,
                ..
            } => {
                let slot = self.source_slab.reserve_one(expected_len).at(&display)?;
                finish_prepared_slab_read(
                    file,
                    metadata,
                    &display,
                    remaining,
                    limit,
                    expect_utf8,
                    slot,
                )
            }
        }
    }

    fn flush_retained_read_wave(
        &mut self,
        wave: &mut Vec<(u32, u32)>,
        charged_bytes: &mut u64,
        limit: u64,
        observations: Option<&reads::SourceReads>,
        force_utf8: bool,
        best_effort: bool,
    ) -> Result<(), SourceResolveError> {
        if wave.is_empty() {
            return Ok(());
        }
        let reserved_bytes = AtomicU64::new(*charged_bytes);
        let jobs = std::mem::take(wave);

        let run_sequential = jobs.len() < PARALLEL_READ_THRESHOLD
            || (self.uses_shared_budget && active_capture_scopes() > 1 && self.handle_limit <= 16);
        if run_sequential {
            for &(dir_id, file_id) in &jobs {
                let prepared = {
                    let dir_node = &self.dirs[dir_id as usize];
                    let directory = dir_node
                        .handle
                        .as_ref()
                        .expect("wave invariant guarantees retained dir handle");
                    let entry = &self.file_entries[file_id as usize];
                    let name = self.path_slab.os_str(entry.name);
                    let display_dir = self.path_slab.path(dir_node.canonical_path);
                    prepare_file_read(
                        directory,
                        entry,
                        name,
                        display_dir,
                        observations,
                        &reserved_bytes,
                        limit,
                        force_utf8,
                    )
                };
                let outcome = match prepared {
                    PreparedFileRead::AlreadyLoaded {
                        metadata, bytes, ..
                    } => Ok((metadata, bytes)),
                    PreparedFileRead::Failed(error) => Err(error),
                    PreparedFileRead::NeedRead {
                        display,
                        file,
                        metadata,
                        remaining,
                        expected_len,
                        expect_utf8,
                        ..
                    } => self
                        .source_slab
                        .reserve_one(expected_len)
                        .at(&display)
                        .and_then(|slot| {
                            finish_prepared_slab_read(
                                file,
                                metadata,
                                &display,
                                remaining,
                                limit,
                                expect_utf8,
                                slot,
                            )
                        }),
                };
                match outcome {
                    Ok((metadata, bytes)) => {
                        let entry = &mut self.file_entries[file_id as usize];
                        entry.executable = capability_metadata_is_executable(&metadata);
                        entry.opened_metadata = Some(metadata);
                        entry.payload = Some(bytes);
                    }
                    Err(error) if !best_effort => return Err(error),
                    Err(_) => {}
                }
            }
            *charged_bytes = reserved_bytes.load(Ordering::Acquire);
            return Ok(());
        }

        // Single-stage parallel wave: each worker opens one file, bumps the
        // workspace slab cursor under a ~10ns lock to claim its disjoint
        // `SlabWriteSlot`, reads directly from the OS descriptor, closes the
        // FD immediately (bounding live FDs to `<= worker_count`), and validates
        // UTF-8 + BLAKE3 in parallel with zero extra thread-pool barriers.
        let mut outcomes: Vec<Option<Result<(u32, Metadata, FileBytes), SourceResolveError>>> =
            (0..jobs.len()).map(|_| None).collect();
        {
            let dirs = &self.dirs;
            let file_entries = &self.file_entries;
            let path_slab = &self.path_slab;
            let slab_lock = std::sync::Mutex::new(&mut self.source_slab);
            self.worker_pool
                .run_scoped_mut(&mut outcomes, &|job_index, outcome_slot| {
                    let (dir_id, file_id) = jobs[job_index];
                    let dir_node = &dirs[dir_id as usize];
                    let directory = dir_node
                        .handle
                        .as_ref()
                        .expect("wave invariant guarantees retained dir handle");
                    let entry = &file_entries[file_id as usize];
                    let name = path_slab.os_str(entry.name);
                    let display_dir = path_slab.path(dir_node.canonical_path);
                    let prepared = prepare_file_read(
                        directory,
                        entry,
                        name,
                        display_dir,
                        observations,
                        &reserved_bytes,
                        limit,
                        force_utf8,
                    );
                    let outcome = match prepared {
                        PreparedFileRead::AlreadyLoaded {
                            metadata, bytes, ..
                        } => Ok((file_id, metadata, bytes)),
                        PreparedFileRead::Failed(error) => Err(error),
                        PreparedFileRead::NeedRead {
                            display,
                            file,
                            metadata,
                            remaining,
                            expected_len,
                            expect_utf8,
                            ..
                        } => {
                            let slot_result = if expected_len == 0 {
                                Ok(SlabWriteSlot::empty())
                            } else {
                                let mut guard = slab_lock
                                    .lock()
                                    .unwrap_or_else(|poison| poison.into_inner());
                                guard.reserve_one(expected_len)
                            };
                            slot_result
                                .at(&display)
                                .and_then(|slot| {
                                    finish_prepared_slab_read(
                                        file,
                                        metadata,
                                        &display,
                                        remaining,
                                        limit,
                                        expect_utf8,
                                        slot,
                                    )
                                })
                                .map(|(meta, bytes)| (file_id, meta, bytes))
                        }
                    };
                    *outcome_slot = Some(outcome);
                });
        }

        // Apply results in deterministic discovery order.
        for item in outcomes {
            let outcome = item.expect("worker populated outcome slot");
            match outcome {
                Ok((file_id, metadata, bytes)) => {
                    let entry = &mut self.file_entries[file_id as usize];
                    entry.executable = capability_metadata_is_executable(&metadata);
                    entry.opened_metadata = Some(metadata);
                    entry.payload = Some(bytes);
                }
                Err(error) if !best_effort => return Err(error),
                Err(_) => {}
            }
        }
        *charged_bytes = reserved_bytes.load(Ordering::Acquire);
        Ok(())
    }

    fn read_files_inner(
        &mut self,
        files: &[(u32, u32)],
        limit: u64,
        force_utf8: bool,
        best_effort: bool,
    ) -> Result<(), SourceResolveError> {
        self.refresh_shared_handle_limit();
        let mut charged_bytes = 0u64;
        let observations = reads::current();
        let active_observations = observations.as_ref().filter(|reads| !reads.is_empty());

        if self.handle_limit == 0 {
            let reserved_bytes = AtomicU64::new(0);
            for &(dir_id, file_id) in files {
                if let Some(bytes) = &self.file_entries[file_id as usize].payload {
                    let existing_len = bytes.len() as u64;
                    if !best_effort {
                        let _ = reserve_bytes_atomic(&reserved_bytes, existing_len, limit)?;
                    }
                    continue;
                }
                let (handle, was_retained, cursor_dirty) =
                    match self.take_or_open_dir_handle(dir_id) {
                        Ok(triple) => triple,
                        Err(error) if !best_effort => return Err(error),
                        Err(_) => continue,
                    };
                let outcome = self.read_one_into_slab(
                    &handle,
                    dir_id,
                    file_id,
                    active_observations,
                    &reserved_bytes,
                    limit,
                    force_utf8,
                );
                self.restore_handle(dir_id, handle, was_retained, cursor_dirty);
                match outcome {
                    Ok((metadata, bytes)) => {
                        let entry = &mut self.file_entries[file_id as usize];
                        entry.executable = capability_metadata_is_executable(&metadata);
                        entry.opened_metadata = Some(metadata);
                        entry.payload = Some(bytes);
                    }
                    Err(error) if !best_effort => return Err(error),
                    Err(_) => {}
                }
            }
            return Ok(());
        }

        let mut wave: Vec<(u32, u32)> = Vec::with_capacity(files.len());
        for &(dir_id, file_id) in files {
            if let Some(bytes) = &self.file_entries[file_id as usize].payload {
                if !best_effort {
                    charged_bytes = charged_bytes
                        .checked_add(bytes.len() as u64)
                        .filter(|total| *total <= limit)
                        .ok_or_else(|| too_many_bytes(limit))?;
                }
                continue;
            }
            if self.dirs[dir_id as usize].handle.is_none() {
                let needed_slots = self.missing_handle_ancestors(dir_id);
                if !wave.is_empty()
                    && self.retained_handles.len().saturating_add(needed_slots) > self.handle_limit
                {
                    self.flush_retained_read_wave(
                        &mut wave,
                        &mut charged_bytes,
                        limit,
                        active_observations,
                        force_utf8,
                        best_effort,
                    )?;
                    self.refresh_shared_handle_limit();
                } else if wave.is_empty() {
                    self.refresh_shared_handle_limit();
                }
                let mut retained_for_wave = false;
                if self.handle_limit > 0 && !wave.is_empty() {
                    match self.ensure_dir_handle_for_wave(dir_id, false) {
                        Ok(true) => retained_for_wave = true,
                        Ok(false) => {
                            self.flush_retained_read_wave(
                                &mut wave,
                                &mut charged_bytes,
                                limit,
                                active_observations,
                                force_utf8,
                                best_effort,
                            )?;
                            self.refresh_shared_handle_limit();
                        }
                        Err(error) if !best_effort => return Err(error),
                        Err(_) => continue,
                    }
                }
                if !retained_for_wave && self.handle_limit > 0 {
                    match self.ensure_dir_handle_for_wave(dir_id, true) {
                        Ok(retained) => retained_for_wave = retained,
                        Err(error) if !best_effort => return Err(error),
                        Err(_) => continue,
                    }
                }
                if !retained_for_wave {
                    let reserved_bytes = AtomicU64::new(charged_bytes);
                    let (handle, was_retained, cursor_dirty) =
                        match self.take_or_open_dir_handle(dir_id) {
                            Ok(triple) => triple,
                            Err(error) if !best_effort => return Err(error),
                            Err(_) => continue,
                        };
                    let outcome = self.read_one_into_slab(
                        &handle,
                        dir_id,
                        file_id,
                        active_observations,
                        &reserved_bytes,
                        limit,
                        force_utf8,
                    );
                    self.restore_handle(dir_id, handle, was_retained, cursor_dirty);
                    match outcome {
                        Ok((metadata, bytes)) => {
                            let entry = &mut self.file_entries[file_id as usize];
                            entry.executable = capability_metadata_is_executable(&metadata);
                            entry.opened_metadata = Some(metadata);
                            entry.payload = Some(bytes);
                            charged_bytes = reserved_bytes.load(Ordering::Acquire);
                        }
                        Err(error) if !best_effort => return Err(error),
                        Err(_) => {}
                    }
                    continue;
                }
            }
            wave.push((dir_id, file_id));
        }

        self.flush_retained_read_wave(
            &mut wave,
            &mut charged_bytes,
            limit,
            active_observations,
            force_utf8,
            best_effort,
        )
    }

    fn read_files(&mut self, files: &[(u32, u32)], limit: u64) -> Result<(), SourceResolveError> {
        self.read_files_inner(files, limit, false, false)
    }

    fn file_bytes(&self, file_id: u32) -> FileBytes {
        self.file_entries[file_id as usize]
            .payload
            .clone()
            .expect("successful workspace reads retain shared payloads")
    }

    fn finish_captured_tree(
        &mut self,
        root_path: PathBuf,
        selected: SourceCaptureRequest,
        limits: LocalSourceLimits,
        mut entries: Vec<CapturedLocalEntry>,
        files: Vec<(u32, u32)>,
        paths: Vec<(PathBuf, Vec<u8>)>,
    ) -> Result<CapturedLocalTree, SourceResolveError> {
        self.read_files(&files, limits.max_bytes)?;
        entries.reserve(files.len());
        for ((_, file_id), (relative_path, relative_bytes)) in files.into_iter().zip(paths) {
            self.file_entries[file_id as usize].included_in_slice = true;
            entries.push(CapturedLocalEntry {
                relative_path,
                relative_bytes,
                kind: CapturedLocalEntryKind::File {
                    bytes: self.file_bytes(file_id),
                    executable: self.file_entries[file_id as usize].executable,
                },
            });
        }
        if !entries.is_sorted_by(|left, right| left.relative_bytes <= right.relative_bytes) {
            entries.sort_unstable_by(|left, right| left.relative_bytes.cmp(&right.relative_bytes));
        }

        let mut identity = SourceIdentityHasher::new(entries.len());
        let mut file_count = 0usize;
        for entry in &entries {
            match &entry.kind {
                CapturedLocalEntryKind::Directory => {
                    identity.add_directory(&entry.relative_bytes, CANONICAL_DIRECTORY_MODE);
                }
                CapturedLocalEntryKind::File { bytes, executable } => {
                    identity.add_file(&entry.relative_bytes, *executable, bytes)?;
                    file_count += 1;
                }
                CapturedLocalEntryKind::Symlink { target_bytes } => {
                    identity.add_symlink(&entry.relative_bytes, target_bytes);
                    file_count += 1;
                }
            }
        }
        let (byte_count, tree_digest, content_identity) = identity.finish_with_digest();
        Ok(CapturedLocalTree {
            selected,
            normalized: ResolvedSourceTree {
                root: root_path,
                file_count,
                byte_count,
                content_identity,
            },
            entries,
            tree_digest,
        })
    }

    fn walk_queued_subtrees(
        &mut self,
        root_path: &Path,
        limits: LocalSourceLimits,
        row_limit: usize,
        path_byte_limit: usize,
        rows: &mut usize,
        path_bytes: &mut usize,
        entries: &mut Vec<CapturedLocalEntry>,
        files: &mut Vec<(u32, u32)>,
        paths: &mut Vec<(PathBuf, Vec<u8>)>,
        stack: &mut Vec<(u32, PathBuf, Vec<u8>, usize)>,
    ) -> Result<bool, SourceResolveError> {
        while let Some((dir_id, rel_path, rel_bytes, depth)) = stack.pop() {
            self.ensure_dir_opened(dir_id)?;
            self.ensure_listed(dir_id)?;
            if depth == 0 {
                self.dirs[dir_id as usize].enumerated_depth_zero = true;
            } else {
                self.dirs[dir_id as usize].enumerated_nested = true;
            }

            let (files_start, files_len, dirs_start, dirs_len) = {
                let node = &self.dirs[dir_id as usize];
                (
                    node.child_files_start as usize,
                    node.child_files_len as usize,
                    node.child_dirs_start as usize,
                    node.child_dirs_len as usize,
                )
            };

            for child_file_index in files_start..files_start + files_len {
                let file_id = self.file_children[child_file_index];
                let entry = &self.file_entries[file_id as usize];
                let name = self.path_slab.os_str(entry.name);
                if excluded_from_capture(SourceTreePolicy::LocalPackage, &rel_path, name) {
                    continue;
                }
                if entry.is_other {
                    // Symlink targets require the standalone capture's containment checks.
                    return Ok(false);
                }
                let child_path = rel_path.join(name);
                let child_bytes = join_canonical_child_bytes(&rel_bytes, &child_path, name);
                if *rows >= row_limit {
                    return Err(too_many_files(limits.max_entries));
                }
                *rows += 1;
                if !native_capture_path_is_canonical(&child_bytes) {
                    return Err(selection_io_error(
                        root_path,
                        SourceSelectionError::NoncanonicalPath { path: child_bytes },
                    ));
                }
                *path_bytes = path_bytes
                    .checked_add(child_bytes.len())
                    .filter(|total| *total <= path_byte_limit)
                    .ok_or_else(|| {
                        selection_io_error(
                            root_path,
                            SourceSelectionError::PathByteLimit {
                                limit: path_byte_limit,
                            },
                        )
                    })?;
                files.push((dir_id, file_id));
                paths.push((child_path, child_bytes));
            }

            for child_index in dirs_start..dirs_start + dirs_len {
                let child_id = self.dir_children[child_index];
                let name = self.path_slab.os_str(self.dirs[child_id as usize].name);
                if excluded_from_capture(SourceTreePolicy::LocalPackage, &rel_path, name) {
                    continue;
                }
                let child_depth = depth + 1;
                let child_path = rel_path.join(name);
                if child_depth > limits.max_depth {
                    return Err(SourceResolveError::TooDeep {
                        path: root_path.join(&child_path),
                        limit: limits.max_depth,
                    });
                }
                let child_bytes = join_canonical_child_bytes(&rel_bytes, &child_path, name);
                if *rows >= row_limit {
                    return Err(too_many_files(limits.max_entries));
                }
                *rows += 1;
                if !native_capture_path_is_canonical(&child_bytes) {
                    return Err(selection_io_error(
                        root_path,
                        SourceSelectionError::NoncanonicalPath { path: child_bytes },
                    ));
                }
                *path_bytes = path_bytes
                    .checked_add(child_bytes.len())
                    .filter(|total| *total <= path_byte_limit)
                    .ok_or_else(|| {
                        selection_io_error(
                            root_path,
                            SourceSelectionError::PathByteLimit {
                                limit: path_byte_limit,
                            },
                        )
                    })?;
                self.dirs[child_id as usize].included_in_slice = true;
                entries.push(CapturedLocalEntry {
                    relative_path: child_path.clone(),
                    relative_bytes: child_bytes.clone(),
                    kind: CapturedLocalEntryKind::Directory,
                });
                stack.push((child_id, child_path, child_bytes, child_depth));
            }
        }
        Ok(true)
    }

    fn capture_entire_tree(
        &mut self,
        requested_root: &Path,
        limits: LocalSourceLimits,
    ) -> Result<Option<CapturedLocalTree>, SourceResolveError> {
        self.refresh_shared_handle_limit();
        let (root_path, root_dir_id) = self.resolve_root(requested_root)?;
        self.ensure_dir_opened(root_dir_id)?;

        let mut entries = Vec::new();
        let mut rows: usize = 1;
        let mut path_bytes: usize = 0;
        let mut files = Vec::new();
        let mut paths = Vec::new();
        let row_limit = limits.max_entries.saturating_add(1);
        let path_byte_limit = SOURCE_BYTE_ABSOLUTE_LIMIT as usize;

        let mut stack = std::mem::take(&mut self.verify_stack);
        stack.clear();
        stack.push((root_dir_id, PathBuf::new(), Vec::new(), 0));

        let completed = self.walk_queued_subtrees(
            &root_path,
            limits,
            row_limit,
            path_byte_limit,
            &mut rows,
            &mut path_bytes,
            &mut entries,
            &mut files,
            &mut paths,
            &mut stack,
        );
        self.verify_stack = stack;
        if !completed? {
            return Ok(None);
        }

        self.finish_captured_tree(
            root_path,
            SourceCaptureRequest::entire_tree(),
            limits,
            entries,
            files,
            paths,
        )
        .map(Some)
    }

    fn capture_selected(
        &mut self,
        requested_root: &Path,
        limits: LocalSourceLimits,
        selected: &SourceCaptureRequest,
    ) -> Result<Option<CapturedLocalTree>, SourceResolveError> {
        self.refresh_shared_handle_limit();
        let (root_path, root_dir_id) = self.resolve_root(requested_root)?;
        self.ensure_dir_opened(root_dir_id)?;
        self.dirs[root_dir_id as usize].included_in_slice = true;

        let mut entries = Vec::new();
        let mut rows: usize = 1;
        let mut path_bytes: usize = 0;
        let mut files: Vec<(u32, u32)> = Vec::new();
        let mut paths: Vec<(PathBuf, Vec<u8>)> = Vec::new();
        let mut admitted_ancestors: Vec<u32> = Vec::new();
        let row_limit = limits.max_entries.saturating_add(1);
        let path_byte_limit = SOURCE_BYTE_ABSOLUTE_LIMIT as usize;

        let mut stack = std::mem::take(&mut self.verify_stack);
        stack.clear();

        let admit_path = |rows: &mut usize,
                          path_bytes: &mut usize,
                          relative_bytes: &[u8]|
         -> Result<(), SourceResolveError> {
            if *rows >= row_limit {
                return Err(too_many_files(limits.max_entries));
            }
            *rows += 1;
            if !native_capture_path_is_canonical(relative_bytes) {
                return Err(selection_io_error(
                    &root_path,
                    SourceSelectionError::NoncanonicalPath {
                        path: relative_bytes.to_vec(),
                    },
                ));
            }
            *path_bytes = path_bytes
                .checked_add(relative_bytes.len())
                .filter(|total| *total <= path_byte_limit)
                .ok_or_else(|| {
                    selection_io_error(
                        &root_path,
                        SourceSelectionError::PathByteLimit {
                            limit: path_byte_limit,
                        },
                    )
                })?;
            Ok(())
        };

        let result: Result<bool, SourceResolveError> = (|| {
            for (declared, obligation) in selected.entries() {
                if declared.is_empty() {
                    stack.push((root_dir_id, PathBuf::new(), Vec::new(), 0));
                    continue;
                }
                let declared_path = source_path_from_bytes(declared, &root_path)?;
                if path_is_excluded(&declared_path) {
                    if obligation == SourceCaptureObligation::Required {
                        return Err(selection_io_error(
                            &root_path,
                            SourceSelectionError::MissingRequired {
                                path: declared.to_vec(),
                            },
                        ));
                    }
                    continue;
                }

                let mut current_dir_id = root_dir_id;
                let mut ancestor_depth = 0usize;
                let mut reachable = true;
                let mut segment_start = 0usize;
                let mut ancestor_rel_path = PathBuf::new();

                for (byte_index, &byte) in declared.iter().enumerate() {
                    if byte != b'/' {
                        continue;
                    }
                    let segment_bytes = &declared[segment_start..byte_index];
                    let ancestor_bytes = &declared[..byte_index];
                    segment_start = byte_index + 1;
                    ancestor_depth += 1;
                    let segment_os = os_str_from_utf8_or_raw(segment_bytes, &root_path)?;
                    ancestor_rel_path.push(segment_os);

                    let next_dir_id = if let Some(child_id) =
                        self.known_child_dir(current_dir_id, segment_os)
                    {
                        self.ensure_dir_opened(child_id)?;
                        Some(child_id)
                    } else if self.dirs[current_dir_id as usize].listed {
                        None
                    } else {
                        let (parent_handle, was_retained, cursor_dirty) =
                            self.take_or_open_dir_handle(current_dir_id)?;
                        let meta_result = parent_handle.symlink_metadata(segment_os);
                        self.restore_handle(
                            current_dir_id,
                            parent_handle,
                            was_retained,
                            cursor_dirty,
                        );
                        match meta_result {
                            Ok(meta) if meta.is_dir() => {
                                let child_id =
                                    self.ensure_child_dir_id(current_dir_id, segment_os)?;
                                let opened_meta = self.dirs[child_id as usize]
                                    .metadata
                                    .as_ref()
                                    .expect("opened child metadata");
                                require_same_entry(&meta, opened_meta, self.dir_path(child_id))?;
                                Some(child_id)
                            }
                            Ok(_) => None,
                            Err(error) if error.kind() == io::ErrorKind::NotFound => None,
                            Err(error) => {
                                return Err(io_error(&root_path.join(&ancestor_rel_path), error));
                            }
                        }
                    };

                    let Some(child_id) = next_dir_id else {
                        reachable = false;
                        break;
                    };
                    if ancestor_depth > limits.max_depth {
                        return Err(SourceResolveError::TooDeep {
                            path: root_path.join(&ancestor_rel_path),
                            limit: limits.max_depth,
                        });
                    }
                    if let Err(insert_pos) = admitted_ancestors.binary_search(&child_id) {
                        admit_path(&mut rows, &mut path_bytes, ancestor_bytes)?;
                        insert_sorted(&mut admitted_ancestors, insert_pos, child_id);
                        self.dirs[current_dir_id as usize].has_scoped_children = true;
                        self.dirs[child_id as usize].included_in_slice = true;
                        entries.push(CapturedLocalEntry {
                            relative_path: ancestor_rel_path.clone(),
                            relative_bytes: ancestor_bytes.to_vec(),
                            kind: CapturedLocalEntryKind::Directory,
                        });
                    }
                    current_dir_id = child_id;
                }

                if !reachable {
                    if obligation == SourceCaptureObligation::Required {
                        return Err(selection_io_error(
                            &root_path,
                            SourceSelectionError::MissingRequired {
                                path: declared.to_vec(),
                            },
                        ));
                    }
                    continue;
                }

                let leaf_bytes = &declared[segment_start..];
                let leaf_os = os_str_from_utf8_or_raw(leaf_bytes, &root_path)?;
                let declared_depth = ancestor_depth + 1;

                if let Some(child_id) = self.known_child_dir(current_dir_id, leaf_os) {
                    self.ensure_dir_opened(child_id)?;
                    if declared_depth > limits.max_depth {
                        return Err(SourceResolveError::TooDeep {
                            path: root_path.join(&declared_path),
                            limit: limits.max_depth,
                        });
                    }
                    admit_path(&mut rows, &mut path_bytes, declared)?;
                    self.dirs[current_dir_id as usize].has_scoped_children = true;
                    self.dirs[child_id as usize].included_in_slice = true;
                    entries.push(CapturedLocalEntry {
                        relative_path: declared_path.clone(),
                        relative_bytes: declared.to_vec(),
                        kind: CapturedLocalEntryKind::Directory,
                    });
                    stack.push((child_id, declared_path, declared.to_vec(), declared_depth));
                    continue;
                }

                if let Some(file_id) = self.known_child_file(current_dir_id, leaf_os) {
                    if self.file_entries[file_id as usize].is_other {
                        return Ok(false);
                    }
                    admit_path(&mut rows, &mut path_bytes, declared)?;
                    self.dirs[current_dir_id as usize].has_scoped_children = true;
                    files.push((current_dir_id, file_id));
                    paths.push((declared_path, declared.to_vec()));
                    continue;
                }

                if self.dirs[current_dir_id as usize].listed {
                    if obligation == SourceCaptureObligation::Required {
                        return Err(selection_io_error(
                            &root_path,
                            SourceSelectionError::MissingRequired {
                                path: declared.to_vec(),
                            },
                        ));
                    }
                    continue;
                }

                let (parent_handle, was_retained, cursor_dirty) =
                    self.take_or_open_dir_handle(current_dir_id)?;
                let meta_result = parent_handle.symlink_metadata(leaf_os);
                self.restore_handle(current_dir_id, parent_handle, was_retained, cursor_dirty);
                match meta_result {
                    Err(error) if error.kind() == io::ErrorKind::NotFound => {
                        if obligation == SourceCaptureObligation::Required {
                            return Err(selection_io_error(
                                &root_path,
                                SourceSelectionError::MissingRequired {
                                    path: declared.to_vec(),
                                },
                            ));
                        }
                    }
                    Err(error) => return Err(io_error(&root_path.join(&declared_path), error)),
                    Ok(meta) if meta.is_symlink() => return Ok(false),
                    Ok(meta) if meta.is_dir() => {
                        if declared_depth > limits.max_depth {
                            return Err(SourceResolveError::TooDeep {
                                path: root_path.join(&declared_path),
                                limit: limits.max_depth,
                            });
                        }
                        let child_id = self.ensure_child_dir_id(current_dir_id, leaf_os)?;
                        let opened_meta = self.dirs[child_id as usize]
                            .metadata
                            .as_ref()
                            .expect("opened child metadata");
                        require_same_entry(&meta, opened_meta, self.dir_path(child_id))?;
                        admit_path(&mut rows, &mut path_bytes, declared)?;
                        self.dirs[current_dir_id as usize].has_scoped_children = true;
                        self.dirs[child_id as usize].included_in_slice = true;
                        entries.push(CapturedLocalEntry {
                            relative_path: declared_path.clone(),
                            relative_bytes: declared.to_vec(),
                            kind: CapturedLocalEntryKind::Directory,
                        });
                        stack.push((child_id, declared_path, declared.to_vec(), declared_depth));
                    }
                    Ok(meta) if meta.is_file() => {
                        admit_path(&mut rows, &mut path_bytes, declared)?;
                        let file_id =
                            self.ensure_prelisted_file_id(current_dir_id, leaf_os, Some(meta));
                        self.dirs[current_dir_id as usize].has_scoped_children = true;
                        files.push((current_dir_id, file_id));
                        paths.push((declared_path, declared.to_vec()));
                    }
                    Ok(_) => {
                        return Err(SourceResolveError::UnsupportedFileType {
                            path: root_path.join(&declared_path),
                        });
                    }
                }
            }

            self.walk_queued_subtrees(
                &root_path,
                limits,
                row_limit,
                path_byte_limit,
                &mut rows,
                &mut path_bytes,
                &mut entries,
                &mut files,
                &mut paths,
                &mut stack,
            )
        })();
        self.verify_stack = stack;
        if !result? {
            return Ok(None);
        }

        self.finish_captured_tree(root_path, selected.clone(), limits, entries, files, paths)
            .map(Some)
    }

    fn resolve_discovery_subdir(&mut self, root_dir_id: u32, relative_dir: &str) -> Option<u32> {
        let mut current = root_dir_id;
        if relative_dir.is_empty() {
            return Some(current);
        }
        for segment in relative_dir.split('/') {
            if segment.is_empty() || segment == "." || segment == ".." {
                return None;
            }
            let seg_os = OsStr::new(segment);
            if let Some(child_id) = self.known_child_dir(current, seg_os) {
                self.ensure_dir_opened(child_id).ok()?;
                current = child_id;
                continue;
            }
            if self.dirs[current as usize].listed {
                return None;
            }
            current = self.ensure_child_dir_id(current, seg_os).ok()?;
        }
        Some(current)
    }

    fn discovery_is_regular_file(&mut self, root: &Path, relative_path: &str) -> Option<bool> {
        let (_, root_dir_id) = self.resolve_root(root).ok()?;
        let (parent_rel, leaf) = match relative_path.rsplit_once('/') {
            Some((parent, leaf)) => (parent, leaf),
            None => ("", relative_path),
        };
        if leaf.is_empty() || leaf == "." || leaf == ".." {
            return Some(false);
        }
        let Some(parent_id) = self.resolve_discovery_subdir(root_dir_id, parent_rel) else {
            return Some(false);
        };
        let leaf_os = OsStr::new(leaf);
        if let Some(file_id) = self.known_child_file(parent_id, leaf_os) {
            return Some(!self.file_entries[file_id as usize].is_other);
        }
        if self.known_child_dir(parent_id, leaf_os).is_some()
            || self.dirs[parent_id as usize].listed
        {
            return Some(false);
        }
        let (parent_handle, was_retained, cursor_dirty) =
            self.take_or_open_dir_handle(parent_id).ok()?;
        let meta_result = parent_handle.symlink_metadata(leaf_os);
        self.restore_handle(parent_id, parent_handle, was_retained, cursor_dirty);
        match meta_result {
            Ok(meta) if !meta.is_symlink() && meta.is_file() => {
                let _ = self.ensure_prelisted_file_id(parent_id, leaf_os, Some(meta));
                Some(true)
            }
            Ok(_) | Err(_) => Some(false),
        }
    }

    fn discovery_read_file(
        &mut self,
        parent: &Path,
        file_name: &OsStr,
    ) -> Option<io::Result<SlabStr>> {
        let (_, parent_id) = self.resolve_root(parent).ok()?;
        let file_id = if let Some(file_id) = self.known_child_file(parent_id, file_name) {
            if self.file_entries[file_id as usize].is_other {
                return Some(Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "source discovery requires a regular non-symlink file",
                )));
            }
            file_id
        } else if self.known_child_dir(parent_id, file_name).is_some() {
            return Some(Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "source discovery requires a regular non-symlink file",
            )));
        } else if self.dirs[parent_id as usize].listed {
            return Some(Err(io::Error::new(
                io::ErrorKind::NotFound,
                "source discovery file not found",
            )));
        } else {
            let (parent_handle, was_retained, cursor_dirty) =
                match self.take_or_open_dir_handle(parent_id) {
                    Ok(triple) => triple,
                    Err(_) => return None,
                };
            let meta_result = parent_handle.symlink_metadata(file_name);
            self.restore_handle(parent_id, parent_handle, was_retained, cursor_dirty);
            let meta = match meta_result {
                Ok(meta) => meta,
                Err(error) => return Some(Err(error)),
            };
            if meta.is_symlink() || !meta.is_file() {
                return Some(Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "source discovery requires a regular non-symlink file",
                )));
            }
            if meta.len() > SOURCE_BYTE_ABSOLUTE_LIMIT {
                return Some(Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "source discovery file exceeds maximum byte limit",
                )));
            }
            self.ensure_prelisted_file_id(parent_id, file_name, Some(meta))
        };

        if self.file_entries[file_id as usize].payload.is_none()
            && let Err(error) = self.read_files_inner(
                &[(parent_id, file_id)],
                SOURCE_BYTE_ABSOLUTE_LIMIT,
                true,
                false,
            )
        {
            return Some(Err(io::Error::other(error.to_string())));
        }
        let payload = self.file_entries[file_id as usize].payload.as_ref()?;
        Some(payload.try_to_slab_str().map_err(|_| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                "source discovery file did not contain valid UTF-8",
            )
        }))
    }

    fn discovery_read_wave(
        &mut self,
        root: &Path,
        relative_paths: &[String],
    ) -> Option<Vec<Option<SlabStr>>> {
        let (_, root_dir_id) = self.resolve_root(root).ok()?;
        let mut resolved_ids: Vec<Option<u32>> = Vec::with_capacity(relative_paths.len());
        let mut to_read: Vec<(u32, u32)> = Vec::new();

        for relative_path in relative_paths {
            let (parent_rel, leaf) = match relative_path.rsplit_once('/') {
                Some((parent, leaf)) => (parent, leaf),
                None => ("", relative_path.as_str()),
            };
            if leaf.is_empty() || leaf == "." || leaf == ".." {
                resolved_ids.push(None);
                continue;
            }
            let Some(parent_id) = self.resolve_discovery_subdir(root_dir_id, parent_rel) else {
                resolved_ids.push(None);
                continue;
            };
            let leaf_os = OsStr::new(leaf);
            let file_id = if let Some(file_id) = self.known_child_file(parent_id, leaf_os) {
                if self.file_entries[file_id as usize].is_other {
                    None
                } else {
                    Some(file_id)
                }
            } else if self.known_child_dir(parent_id, leaf_os).is_some()
                || self.dirs[parent_id as usize].listed
            {
                None
            } else {
                let Ok((parent_handle, was_retained, cursor_dirty)) =
                    self.take_or_open_dir_handle(parent_id)
                else {
                    resolved_ids.push(None);
                    continue;
                };
                let meta_result = parent_handle.symlink_metadata(leaf_os);
                self.restore_handle(parent_id, parent_handle, was_retained, cursor_dirty);
                match meta_result {
                    Ok(meta)
                        if !meta.is_symlink()
                            && meta.is_file()
                            && meta.len() <= SOURCE_BYTE_ABSOLUTE_LIMIT =>
                    {
                        Some(self.ensure_prelisted_file_id(parent_id, leaf_os, Some(meta)))
                    }
                    Ok(_) | Err(_) => None,
                }
            };

            if let Some(resolved_file_id) = file_id
                && self.file_entries[resolved_file_id as usize]
                    .payload
                    .is_none()
            {
                to_read.push((parent_id, resolved_file_id));
            }
            resolved_ids.push(file_id);
        }

        if !to_read.is_empty() {
            // Deduplicate file IDs inside a single wave so duplicate paths never race.
            to_read.sort_unstable();
            to_read.dedup();
            let _ = self.read_files_inner(&to_read, SOURCE_BYTE_ABSOLUTE_LIMIT, true, true);
        }

        let mut texts = Vec::with_capacity(resolved_ids.len());
        for maybe_id in resolved_ids {
            let text = maybe_id.and_then(|file_id| {
                self.file_entries[file_id as usize]
                    .payload
                    .as_ref()?
                    .try_to_slab_str()
                    .ok()
            });
            texts.push(text);
        }
        Some(texts)
    }

    // Several package roots may share a deep path. Verify each no-follow edge
    // once from the volume anchor down, including ancestors outside the capture
    // and any directory traversed via `..` during verbatim root resolution.
    // Returns observed closing metadata for each root in `binding_targets`.
    fn verify_root_bindings(
        &mut self,
        binding_targets: &[u32],
    ) -> Result<Vec<Option<Metadata>>, SourceResolveError> {
        let mut needed = vec![false; self.dirs.len()];
        for &target in binding_targets {
            let mut current = target;
            while current != NO_PARENT && !needed[current as usize] {
                needed[current as usize] = true;
                current = self.dirs[current as usize].parent;
            }
        }
        let mut observed_by_dir: Vec<Option<Metadata>> = vec![None; self.dirs.len()];
        // Parents are allocated before children, including nodes from listings.
        for index in 0..self.dirs.len() {
            if !needed[index] {
                continue;
            }
            let parent = self.dirs[index].parent;
            let observed = if parent == NO_PARENT {
                let display = self.path_slab.path(self.dirs[index].canonical_path);
                open_canonical_source_root_with_metadata(display)?.1
            } else {
                let (parent_handle, was_retained, cursor_dirty) =
                    self.take_or_open_dir_handle(parent)?;
                let name = self.path_slab.os_str(self.dirs[index].name);
                let display = self.path_slab.path(self.dirs[index].canonical_path);
                let open_result =
                    open_captured_directory_with_metadata(&parent_handle, name, display);
                self.restore_handle(parent, parent_handle, was_retained, cursor_dirty);
                open_result
                    .at(self.path_slab.path(self.dirs[index].canonical_path))?
                    .1
            };
            let display = self.path_slab.path(self.dirs[index].canonical_path);
            let expected = self.dirs[index]
                .metadata
                .as_ref()
                .ok_or_else(|| local_source_changed(display))?;
            require_same_entry(expected, &observed, display)?;
            observed_by_dir[index] = Some(observed);
        }
        Ok(observed_by_dir)
    }

    fn verify_all_visited(&mut self) -> Result<(), SourceResolveError> {
        self.refresh_shared_handle_limit();
        let mut enumerated_roots = Vec::new();
        let mut binding_targets = Vec::new();
        let mut scoped_only_dirs = Vec::new();

        for (index, node) in self.dirs.iter().enumerate() {
            let dir_id = index as u32;
            let is_enumerated = node.enumerated_depth_zero || node.enumerated_nested;
            let parent_enumerated = node.parent != NO_PARENT
                && (self.dirs[node.parent as usize].enumerated_depth_zero
                    || self.dirs[node.parent as usize].enumerated_nested);

            if is_enumerated {
                if !parent_enumerated {
                    enumerated_roots.push(dir_id);
                    binding_targets.push(dir_id);
                }
            } else {
                if node.has_scoped_children {
                    scoped_only_dirs.push(dir_id);
                }
                let parent_checks_child = parent_enumerated
                    || (node.parent != NO_PARENT
                        && self.dirs[node.parent as usize].has_scoped_children
                        && node.included_in_slice);
                if (node.included_in_slice || node.has_scoped_children || node.verified_parent_step)
                    && !parent_checks_child
                {
                    binding_targets.push(dir_id);
                }
            }
        }

        let mut observed_by_dir = self.verify_root_bindings(&binding_targets)?;

        let mut pending: Vec<(u32, Option<Metadata>)> = enumerated_roots
            .into_iter()
            .map(|root| {
                let meta = observed_by_dir[root as usize].take();
                (root, meta)
            })
            .collect();
        let mut child_batch: Vec<(u32, Option<Metadata>)> = Vec::new();
        let mut seen_files: Vec<SeenClosingEntry> = Vec::new();
        let mut seen_dirs: Vec<SeenClosingEntry> = Vec::new();

        while let Some((dir_id, known_dir_meta)) = pending.pop() {
            let dir_index = dir_id as usize;
            let (mut handle, was_retained, cursor_dirty) = self.take_or_open_dir_handle(dir_id)?;
            let (display_range, enumerated_nested, files_start, files_len, dirs_start, dirs_len) = {
                let node = &self.dirs[dir_index];
                (
                    node.canonical_path,
                    node.enumerated_nested,
                    node.child_files_start as usize,
                    node.child_files_len as usize,
                    node.child_dirs_start as usize,
                    node.child_dirs_len as usize,
                )
            };

            let step_result: Result<(), SourceResolveError> = (|| {
                let display = self.path_slab.path(display_range);
                let opening_meta = self.dirs[dir_index]
                    .metadata
                    .as_ref()
                    .ok_or_else(|| local_source_changed(display))?;
                let closing_dir_meta = match known_dir_meta {
                    Some(meta) => meta,
                    None => handle.dir_metadata().at(display)?,
                };
                require_same_entry(opening_meta, &closing_dir_meta, display)?;

                seen_files.clear();
                seen_files.resize(files_len, SeenClosingEntry::Absent);
                seen_dirs.clear();
                seen_dirs.resize(dirs_len, SeenClosingEntry::Absent);

                let dirs = &self.dirs;
                let dir_children = &self.dir_children[dirs_start..dirs_start + dirs_len];
                let file_entries = &self.file_entries;
                let file_children = &self.file_children[files_start..files_start + files_len];
                let path_slab = &self.path_slab;
                let scan_buffer = &mut self.scan_buffer;

                let scan_outcome = handle.scan_entries_with_volume(
                    closing_dir_meta.volume_serial_number(),
                    cursor_dirty,
                    scan_buffer,
                    |name, _kind, listing_meta| {
                        if let Ok(dir_offset) = dir_children.binary_search_by(|&child_id| {
                            path_slab.os_str(dirs[child_id as usize].name).cmp(name)
                        }) {
                            seen_dirs[dir_offset] = match listing_meta {
                                Some(meta) => SeenClosingEntry::Present(meta),
                                None => SeenClosingEntry::PresentNoMeta,
                            };
                            return Ok(());
                        }
                        if let Ok(file_offset) = file_children.binary_search_by(|&file_id| {
                            path_slab
                                .os_str(file_entries[file_id as usize].name)
                                .cmp(name)
                        }) {
                            seen_files[file_offset] = match listing_meta {
                                Some(meta) => SeenClosingEntry::Present(meta),
                                None => SeenClosingEntry::PresentNoMeta,
                            };
                            return Ok(());
                        }
                        if enumerated_nested
                            || !excluded_from_capture(
                                SourceTreePolicy::LocalPackage,
                                Path::new(""),
                                name,
                            )
                        {
                            return Err(local_source_changed(path_slab.path(display_range)));
                        }
                        Ok(())
                    },
                );
                scan_outcome.at(self.path_slab.path(display_range))??;

                let display = self.path_slab.path(display_range);
                for (file_offset, &file_id) in self.file_children
                    [files_start..files_start + files_len]
                    .iter()
                    .enumerate()
                {
                    let entry = &self.file_entries[file_id as usize];
                    if !entry.included_in_slice {
                        continue;
                    }
                    let name = self.path_slab.os_str(entry.name);
                    let expected = entry
                        .opened_metadata
                        .as_ref()
                        .ok_or_else(|| local_source_changed(&display.join(name)))?;
                    match &seen_files[file_offset] {
                        SeenClosingEntry::Absent => {
                            return Err(local_source_changed(&display.join(name)));
                        }
                        SeenClosingEntry::Present(meta) => {
                            require_unchanged_file_at(expected, meta, display, name)?;
                        }
                        SeenClosingEntry::PresentNoMeta => {
                            let observed = match handle.symlink_metadata(name) {
                                Ok(meta) => meta,
                                Err(error) if error.kind() == io::ErrorKind::NotFound => {
                                    return Err(local_source_changed(&display.join(name)));
                                }
                                Err(error) => return Err(io_error(&display.join(name), error)),
                            };
                            require_unchanged_file_at(expected, &observed, display, name)?;
                        }
                    }
                }

                child_batch.clear();
                let mut newly_opened_children: Vec<(u32, CapabilityDirectory)> = Vec::new();
                for dir_offset in 0..dirs_len {
                    let child_id = self.dir_children[dirs_start + dir_offset];
                    let child = &self.dirs[child_id as usize];
                    let child_included = child.included_in_slice;
                    let child_enumerated = child.enumerated_depth_zero || child.enumerated_nested;
                    let child_has_handle = child.handle.is_some();
                    let child_name = self.path_slab.os_str(child.name);
                    let child_path = self.path_slab.path(child.canonical_path);

                    if !child_included {
                        if child_enumerated {
                            child_batch.push((child_id, None));
                        }
                        continue;
                    }
                    let expected = child
                        .metadata
                        .as_ref()
                        .ok_or_else(|| local_source_changed(child_path))?;

                    match &seen_dirs[dir_offset] {
                        SeenClosingEntry::Absent => {
                            return Err(local_source_changed(child_path));
                        }
                        SeenClosingEntry::Present(meta) => {
                            require_same_entry(expected, meta, child_path)?;
                            if child_enumerated {
                                child_batch.push((child_id, None));
                            }
                        }
                        SeenClosingEntry::PresentNoMeta => {
                            if !child_has_handle && child_enumerated {
                                let (child_handle, child_meta) =
                                    open_captured_directory_with_metadata(
                                        &handle, child_name, child_path,
                                    )
                                    .map_err(|error| {
                                        if matches!(
                                            error.kind(),
                                            io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                                        ) {
                                            local_source_changed(child_path)
                                        } else {
                                            io_error(child_path, error)
                                        }
                                    })?;
                                require_same_entry(expected, &child_meta, child_path)?;
                                let retained_meta = if self.handle_limit > 0 {
                                    newly_opened_children.push((child_id, child_handle));
                                    Some(child_meta)
                                } else {
                                    None
                                };
                                child_batch.push((child_id, retained_meta));
                            } else {
                                let observed = match handle.symlink_metadata(child_name) {
                                    Ok(meta) => meta,
                                    Err(error) if error.kind() == io::ErrorKind::NotFound => {
                                        return Err(local_source_changed(child_path));
                                    }
                                    Err(error) => return Err(io_error(child_path, error)),
                                };
                                require_same_entry(expected, &observed, child_path)?;
                                if child_enumerated {
                                    #[cfg(not(windows))]
                                    let retained_child_meta = Some(observed);
                                    #[cfg(windows)]
                                    let retained_child_meta = None;
                                    child_batch.push((child_id, retained_child_meta));
                                }
                            }
                        }
                    }
                }
                for (child_id, child_handle) in newly_opened_children {
                    self.record_handle(child_id, child_handle);
                }
                Ok(())
            })();

            self.restore_handle(dir_id, handle, was_retained, true);
            step_result?;

            for item in child_batch.drain(..).rev() {
                pending.push(item);
            }
        }

        // Verify selected files and partial ancestors beneath directories that were
        // only accessed by scoped requests (without enumerating unselected siblings).
        for dir_id in scoped_only_dirs {
            let dir_index = dir_id as usize;
            let (handle, was_retained, cursor_dirty) = self.take_or_open_dir_handle(dir_id)?;
            let step_result: Result<(), SourceResolveError> = (|| {
                let node = &self.dirs[dir_index];
                let display = self.path_slab.path(node.canonical_path);
                let opening_meta = node
                    .metadata
                    .as_ref()
                    .ok_or_else(|| local_source_changed(display))?;
                let closing_meta = match observed_by_dir[dir_index].take() {
                    Some(meta) => meta,
                    None => handle.dir_metadata().at(display)?,
                };
                require_same_entry(opening_meta, &closing_meta, display)?;

                let files_start = node.child_files_start as usize;
                let files_len = node.child_files_len as usize;
                let dirs_start = node.child_dirs_start as usize;
                let dirs_len = node.child_dirs_len as usize;

                for &file_id in &self.file_children[files_start..files_start + files_len] {
                    let entry = &self.file_entries[file_id as usize];
                    if !entry.included_in_slice {
                        continue;
                    }
                    let name = self.path_slab.os_str(entry.name);
                    let expected = entry
                        .opened_metadata
                        .as_ref()
                        .ok_or_else(|| local_source_changed(&display.join(name)))?;
                    let observed = match handle.symlink_metadata(name) {
                        Ok(meta) => meta,
                        Err(error) if error.kind() == io::ErrorKind::NotFound => {
                            return Err(local_source_changed(&display.join(name)));
                        }
                        Err(error) => return Err(io_error(&display.join(name), error)),
                    };
                    require_unchanged_file_at(expected, &observed, display, name)?;
                }

                for &child_id in &self.dir_children[dirs_start..dirs_start + dirs_len] {
                    let child = &self.dirs[child_id as usize];
                    if !child.included_in_slice {
                        continue;
                    }
                    let child_name = self.path_slab.os_str(child.name);
                    let child_path = self.path_slab.path(child.canonical_path);
                    let expected = child
                        .metadata
                        .as_ref()
                        .ok_or_else(|| local_source_changed(child_path))?;
                    let observed = match handle.symlink_metadata(child_name) {
                        Ok(meta) => meta,
                        Err(error) if error.kind() == io::ErrorKind::NotFound => {
                            return Err(local_source_changed(child_path));
                        }
                        Err(error) => return Err(io_error(child_path, error)),
                    };
                    require_same_entry(expected, &observed, child_path)?;
                }
                Ok(())
            })();
            self.restore_handle(dir_id, handle, was_retained, cursor_dirty);
            step_result?;
        }

        Ok(())
    }

    fn read_catalog_text(
        &mut self,
        root_dir_id: u32,
        limits: LocalSourceLimits,
    ) -> Result<SlabStr, String> {
        let catalog_name = OsStr::new("packages.tsv");
        let Some(file_id) = self.known_child_file(root_dir_id, catalog_name) else {
            return Err(
                "cannot read installed package catalog: packages.tsv is missing".to_owned(),
            );
        };
        if self.file_entries[file_id as usize].is_other {
            let path = self.dir_path(root_dir_id).join(catalog_name);
            return Err(format!(
                "toolchain library contains a symbolic link: {}",
                path.display()
            ));
        }
        self.read_files_inner(&[(root_dir_id, file_id)], limits.max_bytes, true, false)
            .map_err(|error| error.to_string())?;
        let bytes = self.file_bytes(file_id);
        let text = bytes
            .try_to_slab_str()
            .map_err(|error| format!("cannot read installed package catalog: {error}"))?;
        let (dir_handle, was_retained, cursor_dirty) = self
            .take_or_open_dir_handle(root_dir_id)
            .map_err(|error| error.to_string())?;
        let verify_result: Result<(), String> = (|| {
            let display = self.dir_path(root_dir_id).join(catalog_name);
            let expected = self.file_entries[file_id as usize]
                .opened_metadata
                .as_ref()
                .ok_or_else(|| local_source_changed(&display).to_string())?;
            let final_meta = dir_handle
                .symlink_metadata(catalog_name)
                .map_err(|error| io_error(&display, error).to_string())?;
            require_unchanged_source_file(expected, &final_meta, &display)
                .map_err(|error| error.to_string())
        })();
        self.restore_handle(root_dir_id, dir_handle, was_retained, cursor_dirty);
        verify_result?;
        Ok(text)
    }

    fn capture_bundled_library_inner(
        &mut self,
        library_root: &Path,
        initial_package_name: Option<&str>,
        limits: LocalSourceLimits,
        already_verified_identity: Option<&str>,
    ) -> Result<
        crate::source_acquisition::local::resolution_observations::BundledLibrarySnapshot,
        String,
    > {
        self.refresh_shared_handle_limit();
        use crate::source_acquisition::local::resolution_observations::BundledLibrarySnapshot;
        let (root_path, lib_root_id) = self
            .resolve_root(library_root)
            .map_err(|error| error.to_string())?;
        self.ensure_dir_opened(lib_root_id)
            .map_err(|error| error.to_string())?;
        self.ensure_listed(lib_root_id)
            .map_err(|error| error.to_string())?;
        let catalog_text = self.read_catalog_text(lib_root_id, limits)?;
        let member_dir_rel = initial_package_name
            .and_then(|requested| {
                catalog_text.lines().find_map(|line| {
                    let (name, directory) = line.split_once('\t')?;
                    (name == requested).then_some(directory)
                })
            })
            .filter(|dir| {
                !dir.is_empty()
                    && !dir.starts_with('/')
                    && !dir.ends_with('/')
                    && !dir
                        .split('/')
                        .any(|seg| seg.is_empty() || seg == "." || seg == "..")
            })
            .map(str::to_owned);

        // In a development tree the catalogue names the library. Each selected
        // member has its own immutable content digest, including members opened
        // transitively. The lineage must be independent of request order.
        if already_verified_identity.is_some() || initial_package_name.is_some() {
            let initial_member = if let Some(directory) = member_dir_rel {
                if directory.contains(['\\', ':'])
                    || self
                        .resolve_discovery_subdir(lib_root_id, &directory)
                        .is_none()
                {
                    return Err(format!(
                        "invalid or symbolic link in toolchain member: {directory}"
                    ));
                }
                let member_path = root_path.join(&directory);
                let captured = self
                    .capture_entire_tree(&member_path, limits)
                    .map_err(|error| error.to_string())?
                    .ok_or_else(|| {
                        format!(
                            "toolchain library contains a symbolic link: {}",
                            member_path.display()
                        )
                    })?;
                let member_source = build_local_source_from_tree(member_path, captured)
                    .map_err(|error| error.to_string())?;
                Some((directory, member_source))
            } else {
                None
            };
            return Ok(BundledLibrarySnapshot {
                normalized: ResolvedSourceTree {
                    root: root_path,
                    file_count: usize::from(already_verified_identity.is_none()),
                    byte_count: if already_verified_identity.is_some() {
                        0
                    } else {
                        catalog_text.len() as u64
                    },
                    content_identity: match already_verified_identity {
                        Some(identity) => identity.to_owned(),
                        None => {
                            let mut identity = SourceIdentityHasher::new(1);
                            identity
                                .add_file(b"packages.tsv", false, catalog_text.as_bytes())
                                .map_err(|error| error.to_string())?;
                            identity.finish().1
                        }
                    },
                },
                catalog_text,
                initial_member,
            });
        }

        // An explicit full-library request still verifies all entries.
        let captured = self
            .capture_entire_tree(&root_path, limits)
            .map_err(|error| error.to_string())?
            .ok_or_else(|| {
                format!(
                    "toolchain library contains a symbolic link: {}",
                    root_path.display()
                )
            })?;
        Ok(BundledLibrarySnapshot {
            normalized: captured.normalized,
            catalog_text,
            initial_member: None,
        })
    }
}

fn build_local_source_from_tree(
    requested_root: PathBuf,
    captured: CapturedLocalTree,
) -> Result<
    crate::source_acquisition::local::resolution_observations::CapturedLocalSource,
    SourceResolveError,
> {
    use crate::source_acquisition::capture::{CapturedSourceNode, CapturedSourceTree};
    use crate::source_acquisition::local::resolution_observations::CapturedLocalSource;
    let mut observed_entries = Vec::with_capacity(captured.entries.len());
    for entry in captured.entries {
        let (node, shared_digest) = match entry.kind {
            CapturedLocalEntryKind::Directory => (CapturedSourceNode::Directory, None),
            CapturedLocalEntryKind::File { bytes, executable } => {
                let (bytes, shared_digest) = bytes.into_parts();
                (
                    CapturedSourceNode::File { bytes, executable },
                    shared_digest,
                )
            }
            CapturedLocalEntryKind::Symlink { target_bytes } => {
                #[cfg(unix)]
                let target = {
                    use std::os::unix::ffi::OsStringExt;
                    PathBuf::from(std::ffi::OsString::from_vec(target_bytes))
                };
                #[cfg(not(unix))]
                let target =
                    String::from_utf8(target_bytes)
                        .map(PathBuf::from)
                        .map_err(|error| SourceResolveError::Io {
                            path: requested_root.clone(),
                            message: error.to_string(),
                        })?;
                (CapturedSourceNode::Symlink { target }, None)
            }
        };
        observed_entries.push((entry.relative_path, node, shared_digest));
    }
    let tree = CapturedSourceTree::from_observed_entries_with_digest(
        observed_entries,
        Some(captured.tree_digest),
    )
    .map_err(|error| io_error(&requested_root, error))?;
    Ok(CapturedLocalSource {
        requested_root,
        normalized: captured.normalized,
        tree: Arc::new(tree),
        selection_identity: crate::source_acquisition::local::entire_tree_selection_identity(),
    })
}

pub(crate) fn capture_bundled_library_for_member(
    library_root: &Path,
    initial_package_name: Option<&str>,
    limits: LocalSourceLimits,
    already_verified_identity: Option<&str>,
) -> Result<crate::source_acquisition::local::resolution_observations::BundledLibrarySnapshot, String>
{
    if let Some(arena_rc) = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone) {
        return arena_rc.borrow_mut().capture_bundled_library_inner(
            library_root,
            initial_package_name,
            limits,
            already_verified_identity,
        );
    }
    let _scope_guard = CaptureScopeGuard::enter();
    let mut local = WorkspaceTreeArena::new_shared();
    let snapshot = local.capture_bundled_library_inner(
        library_root,
        initial_package_name,
        limits,
        already_verified_identity,
    )?;
    local
        .verify_all_visited()
        .map_err(|error| error.to_string())?;
    Ok(snapshot)
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Workspace(PathBuf);

    impl Workspace {
        fn with_packages(label: &str, packages: [&str; 3]) -> Self {
            let root = crate::source_acquisition::test_support::temp_root(label);
            for package in packages {
                std::fs::create_dir_all(root.join(package)).unwrap();
            }
            Self(root.canonicalize().unwrap())
        }
    }

    impl Drop for Workspace {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn sibling_roots_resolve_from_their_parent_listing_like_canonicalize() {
        let fixture = Workspace::with_packages("arena-roots", ["first", "second", "Third"]);
        let workspace = &fixture.0;
        let mut arena = WorkspaceTreeArena::new(retained_directory_handles());
        // An empty arena has no anchor to walk from.
        assert_eq!(arena.resolve_verbatim_root(&workspace.join("first")), None);
        arena.resolve_root(&workspace.join("first")).unwrap();

        let second = workspace.join("second");
        let dir_id = arena.resolve_verbatim_root(&second).unwrap();
        assert_eq!(arena.dir_path(dir_id), second.as_path());
        assert_eq!(arena.resolve_root(&second).unwrap(), (second, dir_id));

        // A spelling the host does not use is left to `canonicalize()`.
        let respelled = workspace.join("THIRD");
        assert_eq!(arena.resolve_verbatim_root(&respelled), None);
        match respelled.canonicalize() {
            Ok(canonical) => assert_eq!(arena.resolve_root(&respelled).unwrap().0, canonical),
            Err(_) => assert!(arena.resolve_root(&respelled).is_err()),
        }
        assert!(arena.resolve_root(&workspace.join("absent")).is_err());
    }

    #[test]
    fn relative_parent_components_resolve_in_arena_without_canonicalize_and_verify_step() {
        let fixture = Workspace::with_packages("arena-parent-dots", ["first", "second", "other"]);
        let workspace = &fixture.0;
        let mut arena = WorkspaceTreeArena::new(retained_directory_handles());
        arena.resolve_root(&workspace.join("first")).unwrap();

        let via_parent = workspace.join("first").join("..").join("second");
        let resolved_id = arena.resolve_verbatim_root(&via_parent).unwrap();
        assert_eq!(arena.dir_path(resolved_id), workspace.join("second"));
        assert_eq!(
            arena.resolve_root(&via_parent).unwrap(),
            (workspace.join("second"), resolved_id)
        );
        arena.verify_all_visited().unwrap();

        #[cfg(unix)]
        {
            // A symlink before `..` must not be resolved verbatim; it falls back to `canonicalize()`.
            let linked = workspace.join("linked");
            std::os::unix::fs::symlink(workspace.join("other"), &linked).unwrap();
            assert_eq!(
                arena.resolve_verbatim_root(&linked.join("..").join("second")),
                None
            );

            // Replacing the `..`-traversed directory `first` before closing sweep must fail closed.
            let mut checked_arena = WorkspaceTreeArena::new(0);
            checked_arena
                .resolve_root(&workspace.join("first"))
                .unwrap();
            checked_arena.resolve_root(&via_parent).unwrap();
            std::fs::rename(workspace.join("first"), workspace.join("other/moved")).unwrap();
            std::os::unix::fs::symlink(workspace.join("other/moved"), workspace.join("first"))
                .unwrap();
            assert!(checked_arena.verify_all_visited().is_err());
        }
    }

    #[cfg(unix)]
    #[test]
    fn a_linked_root_resolves_to_its_target() {
        let fixture = Workspace::with_packages("arena-link", ["first", "second", "target"]);
        let workspace = &fixture.0;
        let linked = workspace.join("linked");
        std::os::unix::fs::symlink(workspace.join("target"), &linked).unwrap();
        let mut arena = WorkspaceTreeArena::new(retained_directory_handles());
        arena.resolve_root(&workspace.join("first")).unwrap();
        assert_eq!(arena.resolve_verbatim_root(&linked), None);
        assert_eq!(
            arena.resolve_root(&linked).unwrap().0,
            workspace.join("target")
        );
    }

    fn write_wide_package(package: &Path) {
        for directory in 0..12 {
            let nested = package.join(format!("area_{directory}")).join("inner");
            std::fs::create_dir_all(&nested).unwrap();
            std::fs::write(nested.join("unit.omg"), format!("// unit {directory}\n")).unwrap();
        }
    }

    fn open_handles(arena: &WorkspaceTreeArena) -> usize {
        arena.dirs.iter().filter(|dir| dir.handle.is_some()).count()
    }

    #[test]
    fn closing_old_handles_keeps_captures_and_the_closing_sweep_unchanged() {
        let fixture = Workspace::with_packages("arena-handles", ["first", "second", "third"]);
        let packages = ["first", "second", "third"].map(|name| fixture.0.join(name));
        for package in &packages {
            write_wide_package(package);
        }
        let mut unbounded = WorkspaceTreeArena::new(usize::MAX);
        for handle_limit in [0, 1, 3] {
            let mut bounded = WorkspaceTreeArena::new(handle_limit);
            for package in &packages {
                let limits = LocalSourceLimits::default();
                let expected = unbounded.capture_entire_tree(package, limits).unwrap();
                let observed = bounded.capture_entire_tree(package, limits).unwrap();
                let (expected, observed) = (expected.unwrap(), observed.unwrap());
                assert_eq!(expected.normalized.file_count, 12);
                assert_eq!(expected.normalized, observed.normalized);
                assert!(open_handles(&bounded) <= handle_limit);
            }
            assert!(open_handles(&unbounded) > 3);
            bounded.verify_all_visited().unwrap();
            assert!(open_handles(&bounded) <= handle_limit);
        }
    }

    #[test]
    fn a_directory_replaced_after_its_handle_closed_is_refused() {
        let fixture = Workspace::with_packages("arena-replaced", ["first", "second", "third"]);
        let package = fixture.0.join("first");
        write_wide_package(&package);
        // Windows refuses to rename a directory while a handle beneath it is open.
        let mut arena = WorkspaceTreeArena::new(0);
        arena
            .capture_entire_tree(&package, LocalSourceLimits::default())
            .unwrap();
        // The original stays on disk under another name, so its identity is not reused.
        let replaced = package.join("area_0");
        std::fs::rename(&replaced, fixture.0.join("second").join("moved")).unwrap();
        std::fs::create_dir_all(replaced.join("inner")).unwrap();
        std::fs::write(replaced.join("inner").join("unit.omg"), "// unit 0\n").unwrap();
        assert!(arena.verify_all_visited().is_err());
    }

    #[test]
    fn parallel_workspace_reads_match_standalone_capture_and_charge_reuse() {
        let fixture = Workspace::with_packages("arena-batch", ["first", "second", "third"]);
        let package = fixture.0.join("first");
        for index in 0..40 {
            let bytes = if index == 0 {
                vec![0xff; 64 * 1024 + 1]
            } else {
                format!("// unit {index}\n").into_bytes()
            };
            std::fs::write(package.join(format!("unit_{index}.omg")), bytes).unwrap();
        }
        let limits = LocalSourceLimits::default();
        let expected =
            super::super::capture_local_source(&package, limits, SourceTreePolicy::LocalPackage)
                .unwrap();
        let mut arena = WorkspaceTreeArena::new(retained_directory_handles());
        let observed = arena
            .capture_entire_tree(&package, limits)
            .unwrap()
            .unwrap();
        assert_eq!(observed.normalized, expected.normalized);
        assert_eq!(observed.tree_digest, expected.tree_digest);
        assert_eq!(observed.entries.len(), 40);
        for (actual, original) in observed.entries.iter().zip(&expected.entries) {
            assert_eq!(actual.relative_bytes, original.relative_bytes);
            let CapturedLocalEntryKind::File { bytes, .. } = &actual.kind else {
                panic!("missing file");
            };
            assert_eq!(
                bytes.digest(),
                Some(crate::source_acquisition::digest_encoder::content_identity(
                    bytes
                ))
            );
        }
        arena.verify_all_visited().unwrap();
        let too_small = LocalSourceLimits {
            max_bytes: expected.normalized.byte_count - 1,
            ..limits
        };
        assert!(matches!(
            arena.capture_entire_tree(&package, too_small),
            Err(SourceResolveError::TooManyBytes { .. })
        ));
        std::fs::write(package.join("unit_17.omg"), "changed").unwrap();
        assert!(arena.verify_all_visited().is_err());
    }

    #[test]
    fn scoped_capture_in_arena_preserves_unselected_drift_and_shares_payload_with_full_capture() {
        let fixture = Workspace::with_packages("arena-scoped", ["pkg", "other", "third"]);
        let package = fixture.0.join("pkg");
        std::fs::create_dir_all(package.join("private")).unwrap();
        std::fs::write(package.join("private/main.omg"), "public machine m() {}\n").unwrap();
        std::fs::write(package.join("private/unselected.txt"), "outside").unwrap();

        let request = SourceCaptureRequest::new([(
            b"private/main.omg".to_vec(),
            SourceCaptureObligation::Required,
        )])
        .unwrap();
        let limits = LocalSourceLimits::default();
        let mut arena = WorkspaceTreeArena::new(retained_directory_handles());
        let scoped = arena
            .capture_selected(&package, limits, &request)
            .unwrap()
            .unwrap();
        assert_eq!(scoped.normalized.file_count, 1);

        // Changing an unselected sibling does not invalidate the scoped capture.
        std::fs::write(package.join("private/unselected.txt"), "changed outside").unwrap();
        arena.verify_all_visited().unwrap();

        // A subsequent full capture adopts the already-read `private/main.omg` payload.
        let full = arena
            .capture_entire_tree(&package, limits)
            .unwrap()
            .unwrap();
        assert_eq!(full.normalized.file_count, 2);
        let scoped_text = scoped.entries.iter().find_map(|entry| {
            if entry.relative_bytes == b"private/main.omg"
                && let CapturedLocalEntryKind::File { bytes, .. } = &entry.kind
            {
                Some(bytes.try_to_slab_str().unwrap())
            } else {
                None
            }
        });
        let full_text = full.entries.iter().find_map(|entry| {
            if entry.relative_bytes == b"private/main.omg"
                && let CapturedLocalEntryKind::File { bytes, .. } = &entry.kind
            {
                Some(bytes.try_to_slab_str().unwrap())
            } else {
                None
            }
        });
        assert!(SlabStr::ptr_eq(&scoped_text.unwrap(), &full_text.unwrap()));

        // Mutating the selected file must fail closing verification.
        std::fs::write(package.join("private/main.omg"), "drifted").unwrap();
        assert!(arena.verify_all_visited().is_err());
    }

    #[test]
    fn discovery_reader_shares_arena_payloads_with_subsequent_capture() {
        let fixture = Workspace::with_packages("arena-discovery", ["pkg", "other", "third"]);
        let package = fixture.0.join("pkg");
        std::fs::create_dir_all(package.join("sub")).unwrap();
        std::fs::write(package.join("build.omg"), "machine build() {}\n").unwrap();
        std::fs::write(package.join("sub/unit.omg"), "const VALUE: u64 = 7;\n").unwrap();
        std::fs::write(package.join("sub/extra.omg"), "const EXTRA: u64 = 8;\n").unwrap();
        std::fs::write(package.join("sub/third.omg"), "const THIRD: u64 = 9;\n").unwrap();

        with_workspace_tree_or_current(|| {
            let direct = reads::discovery_text(&package.join("build.omg")).unwrap();
            let mut reader = reads::LocalDiscoveryReader::new(&package);
            assert!(reader.is_regular_file("sub/unit.omg"));
            assert!(!reader.is_regular_file("sub"));
            let wave = reader.read_wave(&[
                "sub/unit.omg".to_owned(),
                "sub/extra.omg".to_owned(),
                "sub/third.omg".to_owned(),
                "sub".to_owned(),
                "missing.omg".to_owned(),
            ]);
            assert_eq!(wave.len(), 5);
            assert!(wave[3].is_none());
            assert!(wave[4].is_none());
            let unit_text = wave[0].as_ref().unwrap();
            let extra_text = wave[1].as_ref().unwrap();
            let third_text = wave[2].as_ref().unwrap();

            let captured = crate::source_acquisition::local::capture_local_source_input(
                &package,
                LocalSourceLimits::default(),
            )
            .unwrap();
            assert!(SlabStr::ptr_eq(
                &direct,
                &captured
                    .tree()
                    .read_to_string(Path::new("build.omg"))
                    .unwrap()
            ));
            assert!(SlabStr::ptr_eq(
                unit_text,
                &captured
                    .tree()
                    .read_to_string(Path::new("sub/unit.omg"))
                    .unwrap()
            ));
            assert!(SlabStr::ptr_eq(
                extra_text,
                &captured
                    .tree()
                    .read_to_string(Path::new("sub/extra.omg"))
                    .unwrap()
            ));
            assert!(SlabStr::ptr_eq(
                third_text,
                &captured
                    .tree()
                    .read_to_string(Path::new("sub/third.omg"))
                    .unwrap()
            ));
            // Distinct workspace files pack contiguously inside one shared slab chunk.
            assert!(SlabStr::shares_slab(&direct, unit_text));
            assert!(SlabStr::shares_slab(unit_text, extra_text));
            assert!(SlabStr::shares_slab(extra_text, third_text));
            let looked_up = try_lookup_loaded_file(&package.join("sub/extra.omg")).unwrap();
            assert_eq!(&*looked_up, b"const EXTRA: u64 = 8;\n");
            verify_current_workspace_tree().unwrap();
        });
    }

    #[test]
    fn closing_sweep_rejects_replaced_shared_ancestor() {
        let fixture =
            Workspace::with_packages("arena-ancestor", ["shared/first", "shared/second", "other"]);
        let mut arena = WorkspaceTreeArena::new(0);
        for package in ["shared/first", "shared/second"] {
            arena
                .capture_entire_tree(&fixture.0.join(package), LocalSourceLimits::default())
                .unwrap()
                .unwrap();
        }
        arena.verify_all_visited().unwrap();
        std::fs::rename(fixture.0.join("shared"), fixture.0.join("other/saved")).unwrap();
        for package in ["shared/first", "shared/second"] {
            std::fs::create_dir_all(fixture.0.join(package)).unwrap();
        }
        assert!(arena.verify_all_visited().is_err());
    }

    #[test]
    fn bundled_member_matches_full_projection_and_checks_only_selected_symlinks() {
        let fixture = Workspace::with_packages("arena-bundled", ["core", "system", "audio"]);
        let library = &fixture.0;
        std::fs::write(
            library.join("packages.tsv"),
            "audio\taudio\ncore\tcore\nsystem\tsystem\n",
        )
        .unwrap();
        std::fs::write(library.join("README.md"), "library docs\n").unwrap();
        std::fs::write(library.join("core/main.omg"), "const CORE: u64 = 1;\n").unwrap();
        std::fs::create_dir_all(library.join("system/sub")).unwrap();
        std::fs::write(library.join("system/build.omg"), "machine build() {}\n").unwrap();
        std::fs::write(
            library.join("system/sub/part.omg"),
            "const PART: u64 = 2;\n",
        )
        .unwrap();
        std::fs::write(library.join("audio/unused.omg"), "const UNUSED: u64 = 3;\n").unwrap();

        let limits = LocalSourceLimits::default();
        let full =
            crate::source_acquisition::local::capture_local_source_input(library, limits).unwrap();
        let expected_member = full
            .workspace_member(
                Path::new("system"),
                &crate::source_acquisition::selection::SourceCaptureRequest::entire_tree(),
            )
            .unwrap();
        let snapshot =
            capture_bundled_library_for_member(library, Some("system"), limits, None).unwrap();
        let whole = capture_bundled_library_for_member(library, None, limits, None).unwrap();
        assert_eq!(whole.normalized, *full.normalized());
        let other =
            capture_bundled_library_for_member(library, Some("audio"), limits, None).unwrap();
        assert_eq!(snapshot.normalized, other.normalized);
        assert_eq!(snapshot.normalized.file_count, 1);
        let (dir_name, member) = snapshot.initial_member.expect("captured system member");
        assert_eq!(dir_name, "system");
        assert_eq!(member, expected_member);
        assert_eq!(
            member.tree().tree_digest(),
            expected_member.tree().tree_digest()
        );

        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(
                library.join("core/main.omg"),
                library.join("audio/linked.omg"),
            )
            .unwrap();
            let selected =
                capture_bundled_library_for_member(library, Some("system"), limits, None).unwrap();
            assert_eq!(selected.initial_member.unwrap().1, member);
            let err = capture_bundled_library_for_member(library, Some("audio"), limits, None)
                .unwrap_err();
            assert!(err.contains("symbolic link"), "{err}");
        }
    }

    #[test]
    fn shared_workspace_budget_evicts_excess_handles_under_concurrent_scopes() {
        let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
            "workspace-arena-shared-budget",
            false,
        )
        .unwrap();
        for index in 0..8 {
            let sub = temp.path().join(format!("dir_{index}"));
            std::fs::create_dir_all(&sub).unwrap();
            std::fs::write(
                sub.join("mod.omg"),
                format!(
                    "// file {index}
"
                ),
            )
            .unwrap();
        }

        let mut arena = WorkspaceTreeArena::new(16);
        let captured = arena
            .capture_entire_tree(temp.path(), LocalSourceLimits::default())
            .unwrap()
            .expect("capture must succeed");
        assert_eq!(
            captured
                .entries
                .iter()
                .filter(|entry| matches!(entry.kind, CapturedLocalEntryKind::File { .. }))
                .count(),
            8
        );
        assert!(arena.retained_handles.len() >= 8);

        arena.evict_retained_handles_to(3);
        assert_eq!(arena.retained_handles.len(), 3);
        let retained_open = arena
            .dirs
            .iter()
            .filter(|node| node.handle.is_some())
            .count();
        assert_eq!(retained_open, 3);

        arena.evict_retained_handles_to(0);
        assert!(arena.retained_handles.is_empty());
        assert!(arena.dirs.iter().all(|node| node.handle.is_none()));
        arena.verify_all_visited().unwrap();

        let workers: Vec<_> = (0..8)
            .map(|_| {
                let root = temp.path().to_path_buf();
                std::thread::spawn(move || {
                    with_workspace_tree_or_current(|| {
                        let captured = try_capture_local_selected(
                            &root,
                            LocalSourceLimits::default(),
                            &SourceCaptureRequest::entire_tree(),
                        )
                        .unwrap()
                        .expect("shared capture must succeed");
                        verify_current_workspace_tree().unwrap();
                        captured.entries.len()
                    })
                })
            })
            .collect();
        for worker in workers {
            assert_eq!(worker.join().unwrap(), captured.entries.len());
        }
    }

    #[test]
    fn staggered_shared_arenas_never_exceed_process_handle_budget() {
        use crate::source_acquisition::tree::filesystem::live_retained_directory_handles;
        use std::sync::{Arc, Barrier};

        let temp = platform_custody::temporary_directory::TemporaryDirectory::create(
            "omega-staggered-fd-budget",
            false,
        )
        .unwrap();
        for directory_index in 0..10 {
            let sub = temp.path().join(format!("dir_{directory_index:02}"));
            std::fs::create_dir_all(&sub).unwrap();
            std::fs::write(sub.join("mod.omg"), format!("// file {directory_index}\n")).unwrap();
        }

        // Thread 1 arrives solo and captures the entire tree, saturating a tight
        // synthetic process-wide budget (`6` handles) and staying parked while
        // concurrent workers arrive and capture the same tree.
        let baseline = live_retained_directory_handles();
        let synthetic_budget = baseline + 6;
        let ready = Arc::new(Barrier::new(5));
        let finished = Arc::new(Barrier::new(5));

        let holder_root = temp.path().to_path_buf();
        let holder_ready = Arc::clone(&ready);
        let holder_finished = Arc::clone(&finished);
        let holder = std::thread::spawn(move || {
            let _scope = CaptureScopeGuard::enter();
            let mut arena = WorkspaceTreeArena::with_budget(synthetic_budget, true);
            arena.shared_budget_override = Some(synthetic_budget);
            let captured = arena
                .capture_entire_tree(&holder_root, LocalSourceLimits::default())
                .unwrap()
                .expect("holder capture must succeed");
            assert!(live_retained_directory_handles() <= synthetic_budget);
            holder_ready.wait();
            holder_finished.wait();
            arena.verify_all_visited().unwrap();
            captured.entries.len()
        });

        let workers: Vec<_> = (0..4)
            .map(|_| {
                let worker_root = temp.path().to_path_buf();
                let worker_ready = Arc::clone(&ready);
                let worker_finished = Arc::clone(&finished);
                std::thread::spawn(move || {
                    worker_ready.wait();
                    let _scope = CaptureScopeGuard::enter();
                    let mut arena = WorkspaceTreeArena::with_budget(synthetic_budget, true);
                    arena.shared_budget_override = Some(synthetic_budget);
                    let captured = arena
                        .capture_entire_tree(&worker_root, LocalSourceLimits::default())
                        .unwrap()
                        .expect("concurrent worker capture must succeed");
                    assert!(
                        live_retained_directory_handles() <= synthetic_budget,
                        "global retained handles {} exceeded process ceiling {}",
                        live_retained_directory_handles(),
                        synthetic_budget
                    );
                    arena.verify_all_visited().unwrap();
                    worker_finished.wait();
                    captured.entries.len()
                })
            })
            .collect();

        let expected = holder.join().unwrap();
        for worker in workers {
            assert_eq!(worker.join().unwrap(), expected);
        }
        assert!(live_retained_directory_handles() <= baseline);
    }
}
