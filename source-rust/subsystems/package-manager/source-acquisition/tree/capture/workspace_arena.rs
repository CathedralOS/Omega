// Invocation-scoped flat arena capturing each local workspace directory and file
// at most once per `open_products_with` call, with a single closing drift sweep
// before publication. Outside that scope (or on symlinks, non-regular entries, or
// scoped requests), capture falls back directly to the standalone live path.

use std::cell::RefCell;
use std::ffi::{OsStr, OsString};
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

use platform_custody::capability::fs::{
    Dir as CapabilityDirectory, FollowSymlinks, Metadata, OpenOptions as CapabilityOpenOptions,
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
use crate::source_acquisition::selection::{SourceCaptureRequest, SourceSelectionError};
use crate::source_acquisition::tree::ResolvedLocalSource;
use crate::source_acquisition::tree::filesystem::{
    FILE_READ_BUFFER_BYTES, IoResultAt, RETAINED_DIRECTORY_HANDLES, ReadFileOptions,
    capability_metadata_is_executable, io_error, open_canonical_source_root_with_metadata,
    open_captured_directory_with_metadata, read_opened_file_bytes, require_same_entry,
    require_unchanged_source_file,
};
use crate::source_acquisition::tree::identity::SourceIdentityHasher;

const NO_PARENT: u32 = u32::MAX;

struct DirNode {
    parent: u32,
    name: OsString,
    canonical_path: PathBuf,
    handle: Option<Arc<CapabilityDirectory>>,
    metadata: Option<Metadata>, // `Some` once opened via `open_dir_nofollow` / anchor root.
    listed: bool,
    enumerated_depth_zero: bool,
    enumerated_nested: bool,
    included_in_slice: bool,

    child_dirs_start: u32,
    child_dirs_len: u32,
    child_files_start: u32,
    child_files_len: u32,
}

struct FileEntry {
    name: OsString,
    metadata: Option<Metadata>, // Listing metadata from class-38 when present.
    opened_metadata: Option<Metadata>, // Authoritative handle metadata once read.
    executable: bool,
    payload: Option<FileBytes>,
    included_in_slice: bool,
    is_other: bool,
}

// A directory listing can supply an identity and byte length on Windows.
// Otherwise open the file once to reserve its exact length before scheduling.
// In both cases bytes come from the checked, no-follow handle.
enum ReadSource {
    Listed(Arc<CapabilityDirectory>),
    Opened(platform_custody::capability::fs::File, Metadata),
}

struct FileRead {
    slot: usize,
    display: PathBuf,
    source: ReadSource,
}

fn open_regular_file(
    directory: &CapabilityDirectory,
    entry: &FileEntry,
    display: &Path,
) -> Result<(platform_custody::capability::fs::File, Metadata), SourceResolveError> {
    let mut options = CapabilityOpenOptions::new();
    options.read(true).follow(FollowSymlinks::No).nonblock(true);
    let file = directory
        .open_with(&entry.name, &options)
        .map_err(|error| {
            if error.kind() == std::io::ErrorKind::NotFound {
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
    if let Some(opening) = &entry.metadata {
        require_unchanged_source_file(opening, &metadata, display)?;
    }
    Ok((file, metadata))
}

impl FileRead {
    fn read(
        self,
        entries: &[FileEntry],
        observations: Option<&reads::SourceReads>,
        scratch: &mut Vec<u8>,
        limit: u64,
    ) -> Result<(usize, Metadata, FileBytes), SourceResolveError> {
        let Self {
            slot,
            display,
            source,
        } = self;
        let entry = &entries[slot];
        let opening = match &source {
            ReadSource::Listed(_) => entry.metadata.as_ref().expect("listed file metadata"),
            ReadSource::Opened(_, metadata) => metadata,
        };
        let (metadata, bytes) = if let Some(retained) =
            observations.and_then(|reads| reads.lookup_file(&display, opening))
        {
            (opening.clone(), retained)
        } else {
            let (mut file, metadata) = match source {
                ReadSource::Listed(directory) => open_regular_file(&directory, entry, &display)?,
                ReadSource::Opened(file, metadata) => (file, metadata),
            };
            if scratch.is_empty() {
                scratch.resize(FILE_READ_BUFFER_BYTES, 0);
            }
            let bytes = read_opened_file_bytes(
                &mut file,
                &metadata,
                &display,
                metadata.len(),
                limit,
                scratch,
                ReadFileOptions {
                    share_payload: true,
                    is_omega_source: display.extension().is_some_and(|ext| ext == "omg"),
                    verify_after_read: true,
                },
            )?;
            let bytes = match observations {
                Some(reads) => reads.retain_file(&display, &metadata, bytes),
                None => bytes,
            };
            (metadata, bytes)
        };
        // The tree hash still consumes the canonical byte stream in path order.
        // Only the independent, shared file commitments are computed here.
        match &bytes {
            FileBytes::Text { digest, .. } | FileBytes::Shared { digest, .. } => {
                digest.get_or_init(|| {
                    crate::source_acquisition::digest_encoder::content_identity(&bytes)
                });
            }
            FileBytes::Owned(_) => return Err(local_source_changed(&display)),
        }
        Ok((slot, metadata, bytes))
    }
}

struct WorkspaceTreeArena {
    anchors: Vec<(PathBuf, u32)>, // Sorted by anchor root path (e.g. `\\?\C:\`).
    dirs: Vec<DirNode>,
    dir_children: Vec<u32>, // Contiguous slices of `DirNode` indices, sorted by child `name`.
    file_entries: Vec<FileEntry>, // Contiguous slices sorted by `name`.
    canonical_requests: Vec<(PathBuf, u32)>, // Requested spelling -> directory with the canonical path.
    handle_limit: usize,
    retained_handles: Vec<u32>, // Directories holding a `handle`; a ring once full.
    oldest_retained: usize,     // Ring slot replaced by the next retained handle.
    read_scratch: Vec<u8>,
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
    struct Restore;
    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE_WORKSPACE_TREE.set(None);
        }
    }
    ACTIVE_WORKSPACE_TREE.set(Some(Rc::new(RefCell::new(WorkspaceTreeArena::new(
        RETAINED_DIRECTORY_HANDLES,
    )))));
    let _restore = Restore;
    work()
}

/// Verify all workspace directories and files observed in the active arena against
/// the live filesystem (one closing class-38 sweep per unique visited directory plus
/// one no-follow check per shared root component).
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

pub(super) fn try_capture_local_entire_tree(
    requested_root: &Path,
    limits: LocalSourceLimits,
) -> Result<Option<CapturedLocalTree>, SourceResolveError> {
    let Some(arena_rc) = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone) else {
        return Ok(None);
    };
    let mut arena = arena_rc.borrow_mut();
    arena.capture_entire_tree(requested_root, limits)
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

fn share_file_bytes(bytes: &FileBytes) -> Option<FileBytes> {
    match bytes {
        FileBytes::Owned(_) => None,
        FileBytes::Shared { bytes, digest } => Some(FileBytes::Shared {
            bytes: Arc::clone(bytes),
            digest: Arc::clone(digest),
        }),
        FileBytes::Text { text, digest } => Some(FileBytes::Text {
            text: Arc::clone(text),
            digest: Arc::clone(digest),
        }),
    }
}

fn insert_sorted<T>(vec: &mut Vec<T>, index: usize, value: T) {
    vec.push(value);
    vec[index..].rotate_right(1);
}

impl WorkspaceTreeArena {
    fn new(handle_limit: usize) -> Self {
        Self {
            anchors: Vec::new(),
            dirs: Vec::new(),
            dir_children: Vec::new(),
            file_entries: Vec::new(),
            canonical_requests: Vec::new(),
            handle_limit,
            retained_handles: Vec::new(),
            oldest_retained: 0,
            read_scratch: Vec::new(),
            verify_stack: Vec::new(),
        }
    }

    fn record_canonical_request(&mut self, requested: &Path, dir_id: u32) {
        if let Err(slot) = self
            .canonical_requests
            .binary_search_by(|(existing, _)| existing.as_os_str().cmp(requested.as_os_str()))
        {
            self.canonical_requests
                .insert(slot, (requested.to_owned(), dir_id));
        }
    }

    /// Keep `handle` open for reuse, closing the oldest retained one at the limit.
    /// `get_or_open_dir_handle` reopens a closed directory without following links
    /// and requires it to be the same entry the arena first observed.
    fn record_handle(&mut self, dir_id: u32, handle: Arc<CapabilityDirectory>) {
        if self.dirs[dir_id as usize].handle.is_some() {
            return;
        }
        if self.retained_handles.len() < self.handle_limit {
            self.retained_handles.push(dir_id);
        } else {
            let Some(slot) = self.retained_handles.get_mut(self.oldest_retained) else {
                return;
            };
            let closed = std::mem::replace(slot, dir_id);
            self.dirs[closed as usize].handle = None;
            self.oldest_retained = (self.oldest_retained + 1) % self.handle_limit;
        }
        self.dirs[dir_id as usize].handle = Some(handle);
    }

    fn resolve_root(
        &mut self,
        requested_root: &Path,
    ) -> Result<(PathBuf, u32), SourceResolveError> {
        if let Ok(slot) = self
            .canonical_requests
            .binary_search_by(|(existing, _)| existing.as_os_str().cmp(requested_root.as_os_str()))
        {
            let dir_id = self.canonical_requests[slot].1;
            return Ok((self.dirs[dir_id as usize].canonical_path.clone(), dir_id));
        }

        // A root that sits verbatim beneath a known anchor needs no `canonicalize()`
        // when the arena can prove each component is a real directory spelled as the
        // host spells it.
        if let Some(dir_id) = self.resolve_verbatim_root(requested_root) {
            let canonical = self.dirs[dir_id as usize].canonical_path.clone();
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
    /// which gives the host's exact spelling and files every link as a non-directory.
    /// Sibling packages share that listing. `None` leaves the path to `canonicalize()`.
    fn resolve_verbatim_root(&mut self, requested_root: &Path) -> Option<u32> {
        let (anchor, components) = split_normalized_absolute_path(requested_root)?;
        let slot = self
            .anchors
            .binary_search_by(|(existing, _)| existing.as_path().cmp(anchor.as_path()))
            .ok()?;
        let mut current = self.anchors[slot].1;
        for component in components {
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
        Some(current)
    }

    fn known_child_dir(&self, parent_id: u32, name: &OsStr) -> Option<u32> {
        let parent = &self.dirs[parent_id as usize];
        let start = parent.child_dirs_start as usize;
        let children = &self.dir_children[start..start + parent.child_dirs_len as usize];
        children
            .binary_search_by(|&child_id| self.dirs[child_id as usize].name.as_os_str().cmp(name))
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
            .binary_search_by(|(existing, _)| existing.as_path().cmp(anchor.as_path()))
        {
            Ok(slot) => self.anchors[slot].1,
            Err(slot) => {
                let (directory, metadata) = open_canonical_source_root_with_metadata(&anchor)?;
                let anchor_id = u32::try_from(self.dirs.len()).expect("arena dir count fits u32");
                self.dirs.push(DirNode {
                    parent: NO_PARENT,
                    name: OsString::new(),
                    canonical_path: anchor.clone(),
                    handle: None,
                    metadata: Some(metadata),
                    listed: false,
                    enumerated_depth_zero: false,
                    enumerated_nested: false,
                    included_in_slice: false,

                    child_dirs_start: 0,
                    child_dirs_len: 0,
                    child_files_start: 0,
                    child_files_len: 0,
                });
                self.record_handle(anchor_id, Arc::new(directory));
                insert_sorted(&mut self.anchors, slot, (anchor.clone(), anchor_id));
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
        // Look inside listed child slice first.
        let (start, len, listed) = {
            let parent = &self.dirs[parent_id as usize];
            (
                parent.child_dirs_start as usize,
                parent.child_dirs_len as usize,
                parent.listed,
            )
        };
        if let Ok(offset) = self.dir_children[start..start + len]
            .binary_search_by(|&child_id| self.dirs[child_id as usize].name.as_os_str().cmp(name))
        {
            return Ok(self.dir_children[start + offset]);
        }
        // When `parent` has already been listed via class-38 and `name` is absent,
        // verify against the live filesystem by falling through to `open_captured_directory_with_metadata`.
        let parent_handle = self.get_or_open_dir_handle(parent_id)?;
        let child_path = self.dirs[parent_id as usize].canonical_path.join(name);
        let (child_handle, child_meta) =
            open_captured_directory_with_metadata(&parent_handle, name, &child_path).map_err(
                |error| {
                    if error.kind() == std::io::ErrorKind::NotADirectory {
                        SourceResolveError::NotDirectory {
                            path: child_path.clone(),
                        }
                    } else {
                        io_error(&child_path, error)
                    }
                },
            )?;
        let child_id = u32::try_from(self.dirs.len()).expect("arena dir count fits u32");
        self.dirs.push(DirNode {
            parent: parent_id,
            name: name.to_os_string(),
            canonical_path: child_path,
            handle: None,
            metadata: Some(child_meta),
            listed: false,
            enumerated_depth_zero: false,
            enumerated_nested: false,
            included_in_slice: false,

            child_dirs_start: 0,
            child_dirs_len: 0,
            child_files_start: 0,
            child_files_len: 0,
        });
        self.record_handle(child_id, Arc::new(child_handle));
        // Only link into `parent.child_dirs` if `parent` is not yet listed; once listed,
        // `parent.child_dirs` is immutable.
        if !listed {
            let mut updated: Vec<u32> = self.dir_children[start..start + len].to_vec();
            let position = updated
                .binary_search_by(|&existing| {
                    self.dirs[existing as usize].name.as_os_str().cmp(name)
                })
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

    fn get_or_open_dir_handle(
        &mut self,
        dir_id: u32,
    ) -> Result<Arc<CapabilityDirectory>, SourceResolveError> {
        if let Some(handle) = self.dirs[dir_id as usize].handle.as_ref() {
            return Ok(Arc::clone(handle));
        }
        let mut chain = Vec::new();
        let mut cursor = dir_id;
        let mut base_handle: Option<Arc<CapabilityDirectory>> = None;
        while cursor != NO_PARENT {
            if let Some(handle) = self.dirs[cursor as usize].handle.as_ref() {
                base_handle = Some(Arc::clone(handle));
                break;
            }
            chain.push(cursor);
            cursor = self.dirs[cursor as usize].parent;
        }
        let mut current_handle = match base_handle {
            Some(handle) => handle,
            None => {
                let anchor_path = self.dirs[chain.last().copied().unwrap_or(dir_id) as usize]
                    .canonical_path
                    .clone();
                let (dir, meta) = open_canonical_source_root_with_metadata(&anchor_path)?;
                let target_id = chain.last().copied().unwrap_or(dir_id);
                if let Some(existing_meta) = &self.dirs[target_id as usize].metadata {
                    require_same_entry(existing_meta, &meta, &anchor_path)?;
                } else {
                    self.dirs[target_id as usize].metadata = Some(meta);
                }
                let arc = Arc::new(dir);
                self.record_handle(target_id, Arc::clone(&arc));
                let _ = chain.pop();
                arc
            }
        };
        while let Some(step_id) = chain.pop() {
            let (name, display) = {
                let node = &self.dirs[step_id as usize];
                (node.name.clone(), node.canonical_path.clone())
            };
            let (child_dir, child_meta) =
                open_captured_directory_with_metadata(&current_handle, &name, &display).map_err(
                    |error| {
                        if matches!(
                            error.kind(),
                            std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                        ) {
                            local_source_changed(&display)
                        } else {
                            io_error(&display, error)
                        }
                    },
                )?;
            if let Some(existing_meta) = &self.dirs[step_id as usize].metadata {
                require_same_entry(existing_meta, &child_meta, &display)?;
            } else {
                self.dirs[step_id as usize].metadata = Some(child_meta);
            }
            let arc = Arc::new(child_dir);
            self.record_handle(step_id, Arc::clone(&arc));
            current_handle = arc;
        }
        Ok(current_handle)
    }

    fn ensure_dir_opened(&mut self, dir_id: u32) -> Result<(), SourceResolveError> {
        if self.dirs[dir_id as usize].metadata.is_some() {
            return Ok(());
        }
        let _ = self.get_or_open_dir_handle(dir_id)?;
        Ok(())
    }

    fn ensure_listed(&mut self, dir_id: u32) -> Result<(), SourceResolveError> {
        if self.dirs[dir_id as usize].listed {
            return Ok(());
        }
        let handle = self.get_or_open_dir_handle(dir_id)?;
        let (display, volume_serial, pre_start, pre_len) = {
            let node = &self.dirs[dir_id as usize];
            let vol = node
                .metadata
                .as_ref()
                .and_then(|meta| meta.volume_serial_number());
            (
                node.canonical_path.clone(),
                vol,
                node.child_dirs_start as usize,
                node.child_dirs_len as usize,
            )
        };
        let mut raw_dirs: Vec<OsString> = Vec::new();
        let mut raw_files: Vec<FileEntry> = Vec::new();

        for member in handle.entries_with_volume(volume_serial).at(&display)? {
            let entry = member.at(&display)?;
            let name = entry.file_name();
            let file_type = entry.file_type().at(&display)?;
            if file_type.is_dir() && !file_type.is_symlink() {
                raw_dirs.push(name);
            } else {
                let is_other = file_type.is_symlink() || !file_type.is_file();

                raw_files.push(FileEntry {
                    name,
                    metadata: entry.listing_metadata(),
                    opened_metadata: None,
                    executable: false,
                    payload: None,
                    included_in_slice: false,
                    is_other,
                });
            }
        }
        raw_dirs.sort_unstable();
        raw_files.sort_unstable_by(|left, right| left.name.cmp(&right.name));

        let pre_existing: Vec<u32> = self.dir_children[pre_start..pre_start + pre_len].to_vec();
        let mut child_ids = Vec::with_capacity(raw_dirs.len());
        for name in raw_dirs {
            if let Ok(offset) = pre_existing
                .binary_search_by(|&existing_id| self.dirs[existing_id as usize].name.cmp(&name))
            {
                child_ids.push(pre_existing[offset]);
            } else {
                let child_id = u32::try_from(self.dirs.len()).expect("arena dir count fits u32");
                let child_path = display.join(&name);
                self.dirs.push(DirNode {
                    parent: dir_id,
                    name,
                    canonical_path: child_path,
                    handle: None,
                    metadata: None,
                    listed: false,
                    enumerated_depth_zero: false,
                    enumerated_nested: false,
                    included_in_slice: false,

                    child_dirs_start: 0,
                    child_dirs_len: 0,
                    child_files_start: 0,
                    child_files_len: 0,
                });
                child_ids.push(child_id);
            }
        }

        let child_dirs_start =
            u32::try_from(self.dir_children.len()).expect("dir_children count fits u32");
        let child_dirs_len = u32::try_from(child_ids.len()).expect("child_dirs_len fits u32");
        self.dir_children.extend(child_ids);

        let child_files_start =
            u32::try_from(self.file_entries.len()).expect("file_entries count fits u32");
        let child_files_len = u32::try_from(raw_files.len()).expect("child_files_len fits u32");
        self.file_entries.extend(raw_files);

        let node = &mut self.dirs[dir_id as usize];
        node.listed = true;

        node.child_dirs_start = child_dirs_start;
        node.child_dirs_len = child_dirs_len;
        node.child_files_start = child_files_start;
        node.child_files_len = child_files_len;
        Ok(())
    }

    fn read_files(&mut self, files: &[(u32, usize)], limit: u64) -> Result<(), SourceResolveError> {
        let mut remaining = limit;
        let observations = reads::current();
        // Bound live descriptors even when listing metadata is unavailable.
        let batch_size = RETAINED_DIRECTORY_HANDLES.min(256);
        for batch in files.chunks(batch_size) {
            let mut jobs = Vec::with_capacity(batch.len());
            for &(dir_id, slot) in batch {
                if let Some(bytes) = &self.file_entries[slot].payload {
                    remaining = remaining
                        .checked_sub(bytes.len() as u64)
                        .ok_or_else(|| too_many_bytes(limit))?;
                    continue;
                }
                let directory = self.get_or_open_dir_handle(dir_id)?;
                let entry = &self.file_entries[slot];
                let display = self.dirs[dir_id as usize].canonical_path.join(&entry.name);
                let (length, source) = match &entry.metadata {
                    Some(metadata) if metadata.is_file() && !metadata.is_symlink() => {
                        (metadata.len(), ReadSource::Listed(directory))
                    }
                    Some(_) => {
                        return Err(SourceResolveError::UnsupportedFileType { path: display });
                    }
                    None => {
                        let (file, metadata) = open_regular_file(&directory, entry, &display)?;
                        (metadata.len(), ReadSource::Opened(file, metadata))
                    }
                };
                remaining = remaining
                    .checked_sub(length)
                    .ok_or_else(|| too_many_bytes(limit))?;
                jobs.push(FileRead {
                    slot,
                    display,
                    source,
                });
            }
            let entries = &self.file_entries;
            let reads = observations.as_ref();
            let run = |jobs: Vec<FileRead>, scratch: &mut Vec<u8>| {
                jobs.into_iter()
                    .map(|job| job.read(entries, reads, scratch, limit))
                    .collect::<Result<Vec<_>, _>>()
            };
            let results = if jobs.len() < 16 {
                run(jobs, &mut self.read_scratch)?
            } else {
                let available = std::thread::available_parallelism()
                    .map_err(|error| io_error(&jobs[0].display, error))?;
                let workers = available.get().min(8).min(jobs.len().div_ceil(8));
                let width = jobs.len().div_ceil(workers);
                std::thread::scope(|scope| {
                    let mut tasks = Vec::with_capacity(workers);
                    let mut pending = jobs.into_iter();
                    while pending.len() > width {
                        let group = pending.by_ref().take(width).collect();
                        tasks.push(scope.spawn(move || run(group, &mut Vec::new())));
                    }
                    let last = run(pending.collect(), &mut self.read_scratch);
                    // Join in discovery order, including failures. No worker writes the arena.
                    let mut results = Vec::with_capacity(batch.len());
                    for task in tasks {
                        results.extend(task.join().expect("file reader panicked")?);
                    }
                    results.extend(last?);
                    Ok::<_, SourceResolveError>(results)
                })?
            };
            for (slot, metadata, bytes) in results {
                let entry = &mut self.file_entries[slot];
                entry.executable = capability_metadata_is_executable(&metadata);
                entry.opened_metadata = Some(metadata);
                entry.payload = Some(bytes);
            }
        }
        Ok(())
    }

    fn file_bytes(&self, slot: usize) -> FileBytes {
        self.file_entries[slot]
            .payload
            .as_ref()
            .and_then(share_file_bytes)
            .expect("successful workspace reads retain shared payloads")
    }

    fn capture_entire_tree(
        &mut self,
        requested_root: &Path,
        limits: LocalSourceLimits,
    ) -> Result<Option<CapturedLocalTree>, SourceResolveError> {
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

        let result: Result<bool, SourceResolveError> = (|| {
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

                for (slot, entry) in self
                    .file_entries
                    .iter()
                    .enumerate()
                    .skip(files_start)
                    .take(files_len)
                {
                    let name = &entry.name;
                    if excluded_from_capture(SourceTreePolicy::LocalPackage, &rel_path, name) {
                        continue;
                    }
                    if entry.is_other {
                        // Link targets require the standalone capture's containment checks.
                        return Ok(false);
                    }
                    let child_path = rel_path.join(name);
                    let child_bytes = join_canonical_child_bytes(&rel_bytes, &child_path, name);
                    if rows >= row_limit {
                        return Err(too_many_files(limits.max_entries));
                    }
                    rows += 1;
                    if !native_capture_path_is_canonical(&child_bytes) {
                        return Err(SourceResolveError::Io {
                            path: root_path.clone(),
                            message: SourceSelectionError::NoncanonicalPath { path: child_bytes }
                                .to_string(),
                        });
                    }
                    path_bytes = path_bytes
                        .checked_add(child_bytes.len())
                        .filter(|total| *total <= path_byte_limit)
                        .ok_or_else(|| SourceResolveError::Io {
                            path: root_path.clone(),
                            message: SourceSelectionError::PathByteLimit {
                                limit: path_byte_limit,
                            }
                            .to_string(),
                        })?;
                    files.push((dir_id, slot));
                    paths.push((child_path, child_bytes));
                }

                for child_index in dirs_start..dirs_start + dirs_len {
                    let child_id = self.dir_children[child_index];
                    let name = &self.dirs[child_id as usize].name;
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
                    if rows >= row_limit {
                        return Err(too_many_files(limits.max_entries));
                    }
                    rows += 1;
                    if !native_capture_path_is_canonical(&child_bytes) {
                        return Err(SourceResolveError::Io {
                            path: root_path.clone(),
                            message: SourceSelectionError::NoncanonicalPath { path: child_bytes }
                                .to_string(),
                        });
                    }
                    path_bytes = path_bytes
                        .checked_add(child_bytes.len())
                        .filter(|total| *total <= path_byte_limit)
                        .ok_or_else(|| SourceResolveError::Io {
                            path: root_path.clone(),
                            message: SourceSelectionError::PathByteLimit {
                                limit: path_byte_limit,
                            }
                            .to_string(),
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
        })();
        self.verify_stack = stack;
        if !result? {
            return Ok(None);
        }

        self.read_files(&files, limits.max_bytes)?;
        entries.reserve(files.len());
        for ((_, slot), (relative_path, relative_bytes)) in files.into_iter().zip(paths) {
            self.file_entries[slot].included_in_slice = true;
            entries.push(CapturedLocalEntry {
                relative_path,
                relative_bytes,
                kind: CapturedLocalEntryKind::File {
                    bytes: self.file_bytes(slot),
                    executable: self.file_entries[slot].executable,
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
        Ok(Some(CapturedLocalTree {
            selected: SourceCaptureRequest::entire_tree(),
            normalized: ResolvedLocalSource {
                root: root_path,
                file_count,
                byte_count,
                content_identity,
            },
            entries,
            tree_digest,
        }))
    }

    // Several package roots may share a deep path. Verify each no-follow edge
    // once from the volume anchor down, including ancestors outside the capture.
    // A retained parent is usable only after its live binding has been checked.
    fn verify_root_bindings(&mut self, roots: &[u32]) -> Result<(), SourceResolveError> {
        let mut needed = vec![false; self.dirs.len()];
        for &root in roots {
            let mut current = root;
            while current != NO_PARENT && !needed[current as usize] {
                needed[current as usize] = true;
                current = self.dirs[current as usize].parent;
            }
        }
        // Parents are allocated before children, including nodes from listings.
        for (index, needed) in needed.into_iter().enumerate() {
            if !needed {
                continue;
            }
            let parent = self.dirs[index].parent;
            let observed = if parent == NO_PARENT {
                open_canonical_source_root_with_metadata(&self.dirs[index].canonical_path)?.1
            } else {
                let directory = self.get_or_open_dir_handle(parent)?;
                let node = &self.dirs[index];
                open_captured_directory_with_metadata(&directory, &node.name, &node.canonical_path)
                    .at(&node.canonical_path)?
                    .1
            };
            let node = &self.dirs[index];
            let expected = node
                .metadata
                .as_ref()
                .ok_or_else(|| local_source_changed(&node.canonical_path))?;
            require_same_entry(expected, &observed, &node.canonical_path)?;
        }
        Ok(())
    }

    fn verify_all_visited(&mut self) -> Result<(), SourceResolveError> {
        let mut roots = Vec::new();
        for (index, node) in self.dirs.iter().enumerate() {
            if !node.enumerated_depth_zero && !node.enumerated_nested {
                continue;
            }
            let parent_enumerated = node.parent != NO_PARENT
                && (self.dirs[node.parent as usize].enumerated_depth_zero
                    || self.dirs[node.parent as usize].enumerated_nested);
            if !parent_enumerated {
                roots.push(index as u32);
            }
        }
        self.verify_root_bindings(&roots)?;
        let mut pending: Vec<(u32, Option<Metadata>)> =
            roots.into_iter().map(|root| (root, None)).collect();
        let mut child_batch: Vec<(u32, Option<Metadata>)> = Vec::new();
        while let Some((dir_id, known_dir_meta)) = pending.pop() {
            let dir_index = dir_id as usize;
            let handle = self.get_or_open_dir_handle(dir_id)?;
            let (
                display,
                opening_meta,
                enumerated_nested,
                files_start,
                files_len,
                dirs_start,
                dirs_len,
            ) = {
                let node = &self.dirs[dir_index];
                (
                    node.canonical_path.clone(),
                    node.metadata.clone(),
                    node.enumerated_nested,
                    node.child_files_start as usize,
                    node.child_files_len as usize,
                    node.child_dirs_start as usize,
                    node.child_dirs_len as usize,
                )
            };
            let opening_meta = opening_meta.ok_or_else(|| local_source_changed(&display))?;
            let closing_dir_meta = match known_dir_meta {
                Some(meta) => meta,
                None => handle.dir_metadata().at(&display)?,
            };
            require_same_entry(&opening_meta, &closing_dir_meta, &display)?;

            let mut closed_listings: Vec<(OsString, Option<Metadata>)> =
                Vec::with_capacity(files_len + dirs_len);
            for member in handle
                .entries_with_volume(closing_dir_meta.volume_serial_number())
                .at(&display)?
            {
                let entry = member.at(&display)?;
                let name = entry.file_name();
                let known = self.known_child_dir(dir_id, &name).is_some()
                    || self.file_entries[files_start..files_start + files_len]
                        .binary_search_by(|file| file.name.cmp(&name))
                        .is_ok();
                if !known {
                    if enumerated_nested
                        || !excluded_from_capture(
                            SourceTreePolicy::LocalPackage,
                            Path::new(""),
                            &name,
                        )
                    {
                        return Err(local_source_changed(&display));
                    }
                    continue;
                }
                closed_listings.push((name, entry.listing_metadata()));
            }
            closed_listings.sort_unstable_by(|left, right| left.0.cmp(&right.0));

            for entry in &self.file_entries[files_start..files_start + files_len] {
                if !entry.included_in_slice {
                    continue;
                }
                let expected = entry
                    .opened_metadata
                    .as_ref()
                    .ok_or_else(|| local_source_changed(&display.join(&entry.name)))?;
                let found_meta = closed_listings
                    .binary_search_by(|(name, _)| name.cmp(&entry.name))
                    .ok()
                    .and_then(|position| closed_listings[position].1.as_ref());
                let fallback_meta;
                let observed = if let Some(meta) = found_meta {
                    meta
                } else {
                    let member_display = display.join(&entry.name);
                    fallback_meta = match handle.symlink_metadata(&entry.name) {
                        Ok(meta) => meta,
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                            return Err(local_source_changed(&member_display));
                        }
                        Err(error) => return Err(io_error(&member_display, error)),
                    };
                    &fallback_meta
                };
                let member_display = display.join(&entry.name);
                require_unchanged_source_file(expected, observed, &member_display)?;
            }

            child_batch.clear();
            for child_index in dirs_start..dirs_start + dirs_len {
                let child_id = self.dir_children[child_index];
                let (
                    child_included,
                    child_enumerated,
                    child_has_handle,
                    child_name,
                    child_path,
                    expected,
                ) = {
                    let child = &self.dirs[child_id as usize];
                    (
                        child.included_in_slice,
                        child.enumerated_depth_zero || child.enumerated_nested,
                        child.handle.is_some(),
                        child.name.clone(),
                        child.canonical_path.clone(),
                        child.metadata.clone(),
                    )
                };
                if !child_included {
                    if child_enumerated {
                        child_batch.push((child_id, None));
                    }
                    continue;
                }
                let expected = expected.ok_or_else(|| local_source_changed(&child_path))?;
                let found_meta = closed_listings
                    .binary_search_by(|(name, _)| name.cmp(&child_name))
                    .ok()
                    .and_then(|position| closed_listings[position].1.as_ref());
                if let Some(meta) = found_meta {
                    require_same_entry(&expected, meta, &child_path)?;
                    if child_enumerated {
                        child_batch.push((child_id, None));
                    }
                } else if !child_has_handle && child_enumerated {
                    let (child_handle, child_meta) =
                        open_captured_directory_with_metadata(&handle, &child_name, &child_path)
                            .map_err(|error| {
                                if matches!(
                                    error.kind(),
                                    std::io::ErrorKind::NotFound
                                        | std::io::ErrorKind::NotADirectory
                                ) {
                                    local_source_changed(&child_path)
                                } else {
                                    io_error(&child_path, error)
                                }
                            })?;
                    require_same_entry(&expected, &child_meta, &child_path)?;
                    let retained_meta = if self.handle_limit > 0 {
                        self.record_handle(child_id, Arc::new(child_handle));
                        Some(child_meta)
                    } else {
                        None
                    };
                    child_batch.push((child_id, retained_meta));
                } else {
                    let fallback_meta = match handle.symlink_metadata(&child_name) {
                        Ok(meta) => meta,
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                            return Err(local_source_changed(&child_path));
                        }
                        Err(error) => return Err(io_error(&child_path, error)),
                    };
                    require_same_entry(&expected, &fallback_meta, &child_path)?;
                    if child_enumerated {
                        #[cfg(not(windows))]
                        let retained_child_meta = Some(fallback_meta);
                        #[cfg(windows)]
                        let retained_child_meta = None;
                        child_batch.push((child_id, retained_child_meta));
                    }
                }
            }
            for item in child_batch.drain(..).rev() {
                pending.push(item);
            }
        }
        Ok(())
    }

    fn read_catalog_text(
        &mut self,
        root_dir_id: u32,
        limits: LocalSourceLimits,
    ) -> Result<Arc<str>, String> {
        let (files_start, files_len) = {
            let node = &self.dirs[root_dir_id as usize];
            (
                node.child_files_start as usize,
                node.child_files_len as usize,
            )
        };
        let catalog_name = OsStr::new("packages.tsv");
        let Some(offset) = self.file_entries[files_start..files_start + files_len]
            .binary_search_by(|entry| entry.name.as_os_str().cmp(catalog_name))
            .ok()
        else {
            return Err(
                "cannot read installed package catalog: packages.tsv is missing".to_owned(),
            );
        };
        let file_slot = files_start + offset;
        if self.file_entries[file_slot].is_other {
            let path = self.dirs[root_dir_id as usize]
                .canonical_path
                .join(catalog_name);
            return Err(format!(
                "toolchain library contains a symbolic link: {}",
                path.display()
            ));
        }
        self.read_files(&[(root_dir_id, file_slot)], limits.max_bytes)
            .map_err(|error| error.to_string())?;
        let bytes = self.file_bytes(file_slot);
        let text = match &bytes {
            FileBytes::Text { text, .. } => Arc::clone(text),
            FileBytes::Shared { bytes, .. } => std::str::from_utf8(bytes)
                .map(Arc::from)
                .map_err(|error| format!("cannot read installed package catalog: {error}"))?,
            FileBytes::Owned(bytes) => std::str::from_utf8(bytes)
                .map(Arc::from)
                .map_err(|error| format!("cannot read installed package catalog: {error}"))?,
        };
        let dir_handle = self
            .get_or_open_dir_handle(root_dir_id)
            .map_err(|error| error.to_string())?;
        let display = self.dirs[root_dir_id as usize]
            .canonical_path
            .join(catalog_name);
        {
            let expected = self.file_entries[file_slot]
                .opened_metadata
                .as_ref()
                .ok_or_else(|| local_source_changed(&display).to_string())?;
            let final_meta = dir_handle
                .symlink_metadata(catalog_name)
                .map_err(|error| io_error(&display, error).to_string())?;
            require_unchanged_source_file(expected, &final_meta, &display)
                .map_err(|error| error.to_string())?;
        }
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

        if let Some(expected_identity) = already_verified_identity {
            let initial_member = if let Some(directory) = member_dir_rel {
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
                normalized: ResolvedLocalSource {
                    root: root_path,
                    file_count: 0,
                    byte_count: 0,
                    content_identity: expected_identity.to_owned(),
                },
                catalog_text,
                initial_member,
            });
        }

        // The catalog, whole-library identity and projected member share the same
        // verified file slots. Later members reuse those payloads as well.
        let captured = self
            .capture_entire_tree(&root_path, limits)
            .map_err(|error| error.to_string())?
            .ok_or_else(|| {
                format!(
                    "toolchain library contains a symbolic link: {}",
                    root_path.display()
                )
            })?;
        let normalized = captured.normalized.clone();
        let initial_member = if let Some(directory) = member_dir_rel {
            let whole = build_local_source_from_tree(root_path, captured)
                .map_err(|error| error.to_string())?;
            let member = Path::new(&directory);
            if whole.tree().is_dir(member) {
                let source = whole
                    .workspace_member(member, &SourceCaptureRequest::entire_tree())
                    .map_err(|error| error.to_string())?;
                Some((directory, source))
            } else {
                None
            }
        } else {
            None
        };
        Ok(BundledLibrarySnapshot {
            normalized,
            catalog_text,
            initial_member,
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
        let (node, text_view, shared_digest) = match entry.kind {
            CapturedLocalEntryKind::Directory => (CapturedSourceNode::Directory, None, None),
            CapturedLocalEntryKind::File { bytes, executable } => {
                let (bytes, text_view, shared_digest) = match bytes {
                    FileBytes::Owned(bytes) => (bytes.into(), None, None),
                    FileBytes::Shared { bytes, digest } => (bytes, None, Some(digest)),
                    FileBytes::Text { text, digest } => {
                        let shared_text = Arc::clone(&text);
                        (text.into(), Some(shared_text), Some(digest))
                    }
                };
                (
                    CapturedSourceNode::File { bytes, executable },
                    text_view,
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
                (CapturedSourceNode::Symlink { target }, None, None)
            }
        };
        observed_entries.push((entry.relative_path, node, text_view, shared_digest));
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
    let mut local = WorkspaceTreeArena::new(RETAINED_DIRECTORY_HANDLES);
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
        let mut arena = WorkspaceTreeArena::new(RETAINED_DIRECTORY_HANDLES);
        // An empty arena has no anchor to walk from.
        assert_eq!(arena.resolve_verbatim_root(&workspace.join("first")), None);
        arena.resolve_root(&workspace.join("first")).unwrap();

        let second = workspace.join("second");
        let dir_id = arena.resolve_verbatim_root(&second).unwrap();
        assert_eq!(arena.dirs[dir_id as usize].canonical_path, second);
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

    #[cfg(unix)]
    #[test]
    fn a_linked_root_resolves_to_its_target() {
        let fixture = Workspace::with_packages("arena-link", ["first", "second", "target"]);
        let workspace = &fixture.0;
        let linked = workspace.join("linked");
        std::os::unix::fs::symlink(workspace.join("target"), &linked).unwrap();
        let mut arena = WorkspaceTreeArena::new(RETAINED_DIRECTORY_HANDLES);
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
                vec![0xff; FILE_READ_BUFFER_BYTES + 1]
            } else {
                format!("// unit {index}\n").into_bytes()
            };
            std::fs::write(package.join(format!("unit_{index}.omg")), bytes).unwrap();
        }
        let limits = LocalSourceLimits::default();
        let expected =
            super::super::capture_local_source(&package, limits, SourceTreePolicy::LocalPackage)
                .unwrap();
        let mut arena = WorkspaceTreeArena::new(RETAINED_DIRECTORY_HANDLES);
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
            let digest = match bytes {
                FileBytes::Shared { digest, .. } | FileBytes::Text { digest, .. } => digest,
                FileBytes::Owned(_) => panic!("unshared workspace file"),
            };
            assert_eq!(
                digest.get(),
                Some(&crate::source_acquisition::digest_encoder::content_identity(bytes))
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
    fn capture_bundled_library_matches_full_capture_and_rejects_symlinks() {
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
        assert_eq!(snapshot.normalized, *full.normalized());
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
            let err = capture_bundled_library_for_member(library, Some("system"), limits, None)
                .unwrap_err();
            assert!(err.contains("symbolic link"), "{err}");
        }
    }
}
