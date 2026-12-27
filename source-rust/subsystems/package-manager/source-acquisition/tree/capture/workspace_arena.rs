// Invocation-scoped flat arena capturing each local workspace directory and file
// at most once per `open_products_with` call, with a single closing drift sweep
// before publication. Outside that scope (or on symlinks, non-regular entries, or
// scoped requests), capture falls back directly to the standalone live path.

use std::cell::RefCell;
use std::ffi::{OsStr, OsString};
use std::io::Read;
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
    has_non_regular_entry: bool,
    child_dirs_start: u32,
    child_dirs_len: u32,
    child_files_start: u32,
    child_files_len: u32,
    all_names_start: u32,
    all_names_len: u32,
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

struct WorkspaceTreeArena {
    anchors: Vec<(PathBuf, u32)>, // Sorted by anchor root path (e.g. `\\?\C:\`).
    dirs: Vec<DirNode>,
    dir_children: Vec<u32>, // Contiguous slices of `DirNode` indices, sorted by child `name`.
    file_entries: Vec<FileEntry>, // Contiguous slices sorted by `name`.
    raw_names: Vec<OsString>, // Contiguous slices sorted by name.
    canonical_requests: Vec<(PathBuf, PathBuf, u32)>, // Sorted by requested path -> (canonical, dir_id).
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
/// one anchor re-open per root-most visited directory).
pub fn verify_current_workspace_tree() -> Result<(), SourceResolveError> {
    let Some(arena) = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone) else {
        return Ok(());
    };
    arena.borrow_mut().verify_all_visited()
}

/// Resolve `path` to its canonical spelling using already-verified arena nodes
/// with zero filesystem syscalls when every component is already present.
pub fn canonicalize_in_workspace(path: &Path) -> Option<PathBuf> {
    let arena_rc = ACTIVE_WORKSPACE_TREE.with_borrow(Clone::clone)?;
    let arena = arena_rc.borrow();
    if let Ok(slot) = arena
        .canonical_requests
        .binary_search_by(|(requested, _, _)| requested.as_path().cmp(path))
    {
        return Some(arena.canonical_requests[slot].1.clone());
    }
    let (anchor, components) = split_normalized_absolute_path(path)?;
    let slot = arena
        .anchors
        .binary_search_by(|(existing, _)| existing.as_path().cmp(anchor.as_path()))
        .ok()?;
    let mut current = arena.anchors[slot].1;
    for component in components {
        let dir = &arena.dirs[current as usize];
        let start = dir.child_dirs_start as usize;
        let end = start + dir.child_dirs_len as usize;
        let found = arena.dir_children[start..end]
            .binary_search_by(|&child_id| {
                arena.dirs[child_id as usize]
                    .name
                    .as_os_str()
                    .cmp(component)
            })
            .ok()?;
        let child_id = arena.dir_children[start + found];
        arena.dirs[child_id as usize].metadata.as_ref()?;
        current = child_id;
    }
    Some(arena.dirs[current as usize].canonical_path.clone())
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
            raw_names: Vec::new(),
            canonical_requests: Vec::new(),
            handle_limit,
            retained_handles: Vec::new(),
            oldest_retained: 0,
            read_scratch: Vec::new(),
            verify_stack: Vec::new(),
        }
    }

    fn record_canonical_request(&mut self, requested: &Path, canonical: &Path, dir_id: u32) {
        if let Err(slot) = self
            .canonical_requests
            .binary_search_by(|(existing, _, _)| existing.as_path().cmp(requested))
        {
            insert_sorted(
                &mut self.canonical_requests,
                slot,
                (requested.to_path_buf(), canonical.to_path_buf(), dir_id),
            );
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
            .binary_search_by(|(existing, _, _)| existing.as_path().cmp(requested_root))
        {
            let (_, canonical, dir_id) = &self.canonical_requests[slot];
            return Ok((canonical.clone(), *dir_id));
        }

        // A root that sits verbatim beneath a known anchor needs no `canonicalize()`
        // when the arena can prove each component is a real directory spelled as the
        // host spells it.
        if let Some(dir_id) = self.resolve_verbatim_root(requested_root) {
            let canonical = self.dirs[dir_id as usize].canonical_path.clone();
            self.record_canonical_request(requested_root, &canonical, dir_id);
            return Ok((canonical, dir_id));
        }

        let canonical = requested_root.canonicalize().at(requested_root)?;
        let dir_id = self.open_canonical_dir_node(&canonical)?;
        self.record_canonical_request(requested_root, &canonical, dir_id);
        self.record_canonical_request(&canonical, &canonical, dir_id);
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
                    has_non_regular_entry: false,
                    child_dirs_start: 0,
                    child_dirs_len: 0,
                    child_files_start: 0,
                    child_files_len: 0,
                    all_names_start: 0,
                    all_names_len: 0,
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
            has_non_regular_entry: false,
            child_dirs_start: 0,
            child_dirs_len: 0,
            child_files_start: 0,
            child_files_len: 0,
            all_names_start: 0,
            all_names_len: 0,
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
        let mut raw_names: Vec<OsString> = Vec::new();
        let mut has_other = false;

        for member in handle.entries_with_volume(volume_serial).at(&display)? {
            let entry = member.at(&display)?;
            let name = entry.file_name();
            let file_type = entry.file_type().ok();
            let listing_metadata = entry.listing_metadata();
            match file_type {
                Some(ft) if ft.is_symlink() => {
                    has_other = true;
                    raw_names.push(name.clone());
                    raw_files.push(FileEntry {
                        name,
                        metadata: listing_metadata,
                        opened_metadata: None,
                        executable: false,
                        payload: None,
                        included_in_slice: false,
                        is_other: true,
                    });
                }
                Some(ft) if ft.is_dir() => {
                    raw_names.push(name.clone());
                    raw_dirs.push(name);
                }
                Some(ft) if ft.is_file() => {
                    raw_names.push(name.clone());
                    let executable = listing_metadata
                        .as_ref()
                        .is_some_and(capability_metadata_is_executable);
                    raw_files.push(FileEntry {
                        name,
                        metadata: listing_metadata,
                        opened_metadata: None,
                        executable,
                        payload: None,
                        included_in_slice: false,
                        is_other: false,
                    });
                }
                Some(_) | None => {
                    has_other = true;
                    raw_names.push(name.clone());
                    raw_files.push(FileEntry {
                        name,
                        metadata: listing_metadata,
                        opened_metadata: None,
                        executable: false,
                        payload: None,
                        included_in_slice: false,
                        is_other: true,
                    });
                }
            }
        }
        raw_names.sort_unstable();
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
                    has_non_regular_entry: false,
                    child_dirs_start: 0,
                    child_dirs_len: 0,
                    child_files_start: 0,
                    child_files_len: 0,
                    all_names_start: 0,
                    all_names_len: 0,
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

        let all_names_start =
            u32::try_from(self.raw_names.len()).expect("raw_names count fits u32");
        let all_names_len = u32::try_from(raw_names.len()).expect("all_names_len fits u32");
        self.raw_names.extend(raw_names);

        let node = &mut self.dirs[dir_id as usize];
        node.listed = true;
        node.has_non_regular_entry = has_other;
        node.child_dirs_start = child_dirs_start;
        node.child_dirs_len = child_dirs_len;
        node.child_files_start = child_files_start;
        node.child_files_len = child_files_len;
        node.all_names_start = all_names_start;
        node.all_names_len = all_names_len;
        Ok(())
    }

    fn ensure_file_bytes(
        &mut self,
        dir_id: u32,
        file_slot: usize,
        remaining: u64,
        limit: u64,
    ) -> Result<(FileBytes, bool), SourceResolveError> {
        if let Some(payload) = self.file_entries[file_slot].payload.as_ref()
            && let Some(shared) = share_file_bytes(payload)
        {
            if (shared.len() as u64) > remaining {
                return Err(too_many_bytes(limit));
            }
            return Ok((shared, self.file_entries[file_slot].executable));
        }

        let dir_handle = self.get_or_open_dir_handle(dir_id)?;
        let (name, display, expected_opening) = {
            let entry = &self.file_entries[file_slot];
            let display = self.dirs[dir_id as usize].canonical_path.join(&entry.name);
            (entry.name.clone(), display, entry.metadata.clone())
        };

        let active_reads = reads::current();
        if let Some(opening) = expected_opening.as_ref()
            && !opening.is_symlink()
            && opening.is_file()
            && let Some(active) = active_reads.as_ref()
            && let Some(retained) = active.lookup_file(&display, opening)
        {
            if opening.len() > remaining {
                return Err(too_many_bytes(limit));
            }
            let executable = capability_metadata_is_executable(opening);
            let cloned = share_file_bytes(&retained);
            let entry = &mut self.file_entries[file_slot];
            entry.opened_metadata = Some(opening.clone());
            entry.executable = executable;
            entry.payload = cloned;
            return Ok((retained, executable));
        }

        let mut options = CapabilityOpenOptions::new();
        options.read(true).follow(FollowSymlinks::No).nonblock(true);
        let mut file = match dir_handle.open_with(&name, &options) {
            Ok(file) => file,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                return Err(local_source_changed(&display));
            }
            Err(error) => return Err(io_error(&display, error)),
        };
        let metadata = file.metadata().at(&display)?;
        if let Some(opening) = expected_opening.as_ref() {
            require_unchanged_source_file(opening, &metadata, &display)?;
        }
        if !metadata.is_file() {
            return Err(SourceResolveError::UnsupportedFileType { path: display });
        }
        if metadata.len() > remaining {
            return Err(too_many_bytes(limit));
        }
        let is_omega_source = display.extension().is_some_and(|ext| ext == "omg");
        let retained = active_reads
            .as_ref()
            .and_then(|active| active.lookup_file(&display, &metadata));
        let missing = retained.is_none();
        let bytes = if let Some(retained_bytes) = retained {
            let completed = file.metadata().at(&display)?;
            require_unchanged_source_file(&metadata, &completed, &display)?;
            retained_bytes
        } else {
            if self.read_scratch.is_empty() {
                self.read_scratch.resize(FILE_READ_BUFFER_BYTES, 0);
            }
            read_opened_file_bytes(
                &mut file,
                &metadata,
                &display,
                remaining,
                limit,
                &mut self.read_scratch,
                ReadFileOptions {
                    share_payload: true,
                    is_omega_source,
                    verify_after_read: false,
                },
            )?
        };
        let bytes = match active_reads.as_ref() {
            Some(active) if missing => active.retain_file(&display, &metadata, bytes),
            Some(_) | None => bytes,
        };
        let executable = capability_metadata_is_executable(&metadata);
        let stored = share_file_bytes(&bytes);
        let entry = &mut self.file_entries[file_slot];
        entry.opened_metadata = Some(metadata);
        entry.executable = executable;
        entry.payload = stored;
        Ok((bytes, executable))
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
        let mut captured_bytes: u64 = 0;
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

                let (files_start, files_len, dirs_start, dirs_len, has_other) = {
                    let node = &self.dirs[dir_id as usize];
                    (
                        node.child_files_start as usize,
                        node.child_files_len as usize,
                        node.child_dirs_start as usize,
                        node.child_dirs_len as usize,
                        node.has_non_regular_entry,
                    )
                };

                if has_other {
                    for entry in &self.file_entries[files_start..files_start + files_len] {
                        if entry.is_other
                            && !excluded_from_capture(
                                SourceTreePolicy::LocalPackage,
                                &rel_path,
                                &entry.name,
                            )
                        {
                            return Ok(false);
                        }
                    }
                }

                for slot in files_start..files_start + files_len {
                    if self.file_entries[slot].is_other {
                        continue;
                    }
                    let name = self.file_entries[slot].name.clone();
                    if excluded_from_capture(SourceTreePolicy::LocalPackage, &rel_path, &name) {
                        continue;
                    }
                    let child_path = rel_path.join(&name);
                    let child_bytes = join_canonical_child_bytes(&rel_bytes, &child_path, &name);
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
                    let remaining = limits.max_bytes.saturating_sub(captured_bytes);
                    let (bytes, executable) =
                        self.ensure_file_bytes(dir_id, slot, remaining, limits.max_bytes)?;
                    captured_bytes = captured_bytes
                        .checked_add(bytes.len() as u64)
                        .filter(|total| *total <= limits.max_bytes)
                        .ok_or(SourceResolveError::TooManyBytes {
                            limit: limits.max_bytes,
                        })?;
                    self.file_entries[slot].included_in_slice = true;
                    entries.push(CapturedLocalEntry {
                        relative_path: child_path,
                        relative_bytes: child_bytes,
                        kind: CapturedLocalEntryKind::File { bytes, executable },
                    });
                }

                for child_index in dirs_start..dirs_start + dirs_len {
                    let child_id = self.dir_children[child_index];
                    let name = self.dirs[child_id as usize].name.clone();
                    if excluded_from_capture(SourceTreePolicy::LocalPackage, &rel_path, &name) {
                        continue;
                    }
                    let child_depth = depth + 1;
                    let child_path = rel_path.join(&name);
                    if child_depth > limits.max_depth {
                        return Err(SourceResolveError::TooDeep {
                            path: root_path.join(&child_path),
                            limit: limits.max_depth,
                        });
                    }
                    let child_bytes = join_canonical_child_bytes(&rel_bytes, &child_path, &name);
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

        if entries.len() > limits.max_entries {
            return Err(too_many_files(limits.max_entries));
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

    fn verify_all_visited(&mut self) -> Result<(), SourceResolveError> {
        let dir_count = self.dirs.len();
        let mut pending: Vec<(u32, bool, Option<Metadata>)> = Vec::new();
        for dir_id in 0..dir_count {
            let node = &self.dirs[dir_id];
            let enumerated = node.enumerated_depth_zero || node.enumerated_nested;
            if !enumerated {
                continue;
            }
            let parent_enumerated = node.parent != NO_PARENT
                && (self.dirs[node.parent as usize].enumerated_depth_zero
                    || self.dirs[node.parent as usize].enumerated_nested);
            if !parent_enumerated {
                pending.push((dir_id as u32, true, None));
            }
        }
        let mut child_batch: Vec<(u32, bool, Option<Metadata>)> = Vec::new();
        while let Some((dir_id, is_root_listed, known_dir_meta)) = pending.pop() {
            let dir_index = dir_id as usize;
            let handle = self.get_or_open_dir_handle(dir_id)?;
            let (
                display,
                opening_meta,
                enumerated_nested,
                names_start,
                names_len,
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
                    node.all_names_start as usize,
                    node.all_names_len as usize,
                    node.child_files_start as usize,
                    node.child_files_len as usize,
                    node.child_dirs_start as usize,
                    node.child_dirs_len as usize,
                )
            };
            let Some(opening_meta) = opening_meta else {
                continue;
            };
            if is_root_listed {
                let (_, closing_root_meta) = open_canonical_source_root_with_metadata(&display)?;
                require_same_entry(&opening_meta, &closing_root_meta, &display)?;
            }
            let closing_dir_meta = match known_dir_meta {
                Some(meta) => meta,
                None => handle.dir_metadata().at(&display)?,
            };
            require_same_entry(&opening_meta, &closing_dir_meta, &display)?;

            let mut closed_listings: Vec<(OsString, Option<Metadata>)> =
                Vec::with_capacity(names_len);
            for member in handle
                .entries_with_volume(closing_dir_meta.volume_serial_number())
                .at(&display)?
            {
                let entry = member.at(&display)?;
                let name = entry.file_name();
                let known = self.raw_names[names_start..names_start + names_len]
                    .binary_search(&name)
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
                let Some(expected) = entry.opened_metadata.as_ref() else {
                    continue;
                };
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
                        child_batch.push((child_id, false, None));
                    }
                    continue;
                }
                let Some(expected) = expected else {
                    if child_enumerated {
                        child_batch.push((child_id, false, None));
                    }
                    continue;
                };
                let found_meta = closed_listings
                    .binary_search_by(|(name, _)| name.cmp(&child_name))
                    .ok()
                    .and_then(|position| closed_listings[position].1.as_ref());
                if let Some(meta) = found_meta {
                    require_same_entry(&expected, meta, &child_path)?;
                    if child_enumerated {
                        child_batch.push((child_id, false, None));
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
                    child_batch.push((child_id, false, retained_meta));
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
                        child_batch.push((child_id, false, retained_child_meta));
                    }
                }
            }
            for item in child_batch.drain(..).rev() {
                pending.push(item);
            }
        }
        Ok(())
    }

    fn stream_file_into_hasher(
        &mut self,
        dir_id: u32,
        file_slot: usize,
        relative_bytes: &[u8],
        hasher: &mut SourceIdentityHasher,
        remaining: u64,
        limit: u64,
    ) -> Result<u64, SourceResolveError> {
        if let Some(payload) = self.file_entries[file_slot].payload.as_ref() {
            let bytes: &[u8] = payload;
            if (bytes.len() as u64) > remaining {
                return Err(too_many_bytes(limit));
            }
            let executable = self.file_entries[file_slot].executable;
            hasher.add_file(relative_bytes, executable, bytes)?;
            return Ok(bytes.len() as u64);
        }

        let (name, display, expected_opening) = {
            let entry = &self.file_entries[file_slot];
            let display = self.dirs[dir_id as usize].canonical_path.join(&entry.name);
            (entry.name.clone(), display, entry.metadata.clone())
        };
        let active_reads = reads::current();
        if let Some(opening) = expected_opening.as_ref()
            && !opening.is_symlink()
            && opening.is_file()
            && let Some(active) = active_reads.as_ref()
            && let Some(retained) = active.lookup_file(&display, opening)
        {
            if opening.len() > remaining {
                return Err(too_many_bytes(limit));
            }
            let executable = capability_metadata_is_executable(opening);
            hasher.add_file(relative_bytes, executable, &retained)?;
            return Ok(retained.len() as u64);
        }

        let dir_handle = self.get_or_open_dir_handle(dir_id)?;
        let mut options = CapabilityOpenOptions::new();
        options.read(true).follow(FollowSymlinks::No).nonblock(true);
        let mut file = match dir_handle.open_with(&name, &options) {
            Ok(file) => file,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                return Err(local_source_changed(&display));
            }
            Err(error) => return Err(io_error(&display, error)),
        };
        let metadata = file.metadata().at(&display)?;
        if let Some(opening) = expected_opening.as_ref() {
            require_unchanged_source_file(opening, &metadata, &display)?;
        }
        if !metadata.is_file() {
            return Err(SourceResolveError::Io {
                path: display.clone(),
                message: format!(
                    "toolchain library contains a symbolic link: {}",
                    display.display()
                ),
            });
        }
        let expected_len = metadata.len();
        if expected_len > remaining {
            return Err(too_many_bytes(limit));
        }
        let executable = capability_metadata_is_executable(&metadata);
        if let Some(retained) = active_reads
            .as_ref()
            .and_then(|active| active.lookup_file(&display, &metadata))
        {
            let completed = file.metadata().at(&display)?;
            require_unchanged_source_file(&metadata, &completed, &display)?;
            hasher.add_file(relative_bytes, executable, &retained)?;
            return Ok(retained.len() as u64);
        }
        hasher.begin_file(relative_bytes, executable, expected_len)?;
        if self.read_scratch.is_empty() {
            self.read_scratch.resize(FILE_READ_BUFFER_BYTES, 0);
        }
        let mut total_read = 0u64;
        if expected_len < self.read_scratch.len() as u64 {
            let first_count = loop {
                match file.read(&mut self.read_scratch) {
                    Ok(count) => break count,
                    Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(error) => return Err(io_error(&display, error)),
                }
            };
            let first_len = first_count as u64;
            if first_len > remaining || first_len > expected_len {
                return Err(local_source_changed(&display));
            }
            hasher.feed_file_chunk(&self.read_scratch[..first_count]);
            total_read = first_len;
        }
        if total_read != expected_len {
            loop {
                let count = match file.read(&mut self.read_scratch) {
                    Ok(count) => count,
                    Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                    Err(error) => return Err(io_error(&display, error)),
                };
                if count == 0 {
                    break;
                }
                total_read = total_read
                    .checked_add(count as u64)
                    .ok_or_else(|| too_many_bytes(limit))?;
                if total_read > remaining || total_read > expected_len {
                    return Err(local_source_changed(&display));
                }
                hasher.feed_file_chunk(&self.read_scratch[..count]);
            }
        }
        if total_read != expected_len {
            return Err(local_source_changed(&display));
        }
        let completed = file.metadata().at(&display)?;
        require_unchanged_source_file(&metadata, &completed, &display)?;
        Ok(total_read)
    }

    fn read_catalog_text(
        &mut self,
        root_dir_id: u32,
        limits: LocalSourceLimits,
    ) -> Result<(usize, Arc<str>), String> {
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
        let (bytes, _) = self
            .ensure_file_bytes(root_dir_id, file_slot, limits.max_bytes, limits.max_bytes)
            .map_err(|error| error.to_string())?;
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
        if let Some(expected) = self.file_entries[file_slot].opened_metadata.as_ref() {
            let final_meta = dir_handle
                .symlink_metadata(catalog_name)
                .map_err(|error| io_error(&display, error).to_string())?;
            require_unchanged_source_file(expected, &final_meta, &display)
                .map_err(|error| error.to_string())?;
        }
        Ok((file_slot, text))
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
        use crate::source_acquisition::capture::CapturedSourceNode;
        use crate::source_acquisition::local::resolution_observations::{
            BundledLibrarySnapshot, CapturedLocalSource,
        };
        let (root_path, lib_root_id) = self
            .resolve_root(library_root)
            .map_err(|error| error.to_string())?;
        self.ensure_dir_opened(lib_root_id)
            .map_err(|error| error.to_string())?;
        self.ensure_listed(lib_root_id)
            .map_err(|error| error.to_string())?;
        let (catalog_slot, catalog_text) = self.read_catalog_text(lib_root_id, limits)?;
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

        let member_prefix_path = member_dir_rel.as_deref().map(Path::new);
        let member_prefix_bytes = member_dir_rel.as_deref().map(str::as_bytes);
        struct MetaEntry {
            dir_id: u32,
            file_slot: u32,
            rel_start: u32,
            rel_len: u32,
            member_rel_offset: u32,
            member_rel_path: Option<PathBuf>,
            is_dir: bool,
            is_catalog: bool,
        }

        let mut meta_rel_bytes: Vec<u8> = Vec::new();
        let mut meta_entries: Vec<MetaEntry> = Vec::new();
        let mut rows: usize = 1;
        let mut path_bytes: usize = 0;
        let row_limit = limits.max_entries.saturating_add(1);
        let path_byte_limit = SOURCE_BYTE_ABSOLUTE_LIMIT as usize;
        let mut member_root_id: Option<u32> = None;
        let mut member_dir_ids: Vec<(u32, bool)> = Vec::new();
        let mut stack: Vec<(u32, PathBuf, Vec<u8>, usize)> =
            vec![(lib_root_id, PathBuf::new(), Vec::new(), 0)];

        while let Some((dir_id, rel_path, rel_bytes, depth)) = stack.pop() {
            if dir_id != lib_root_id {
                self.ensure_dir_opened(dir_id)
                    .map_err(|error| error.to_string())?;
                self.ensure_listed(dir_id)
                    .map_err(|error| error.to_string())?;
            }
            let (files_start, files_len, dirs_start, dirs_len, has_other) = {
                let node = &self.dirs[dir_id as usize];
                (
                    node.child_files_start as usize,
                    node.child_files_len as usize,
                    node.child_dirs_start as usize,
                    node.child_dirs_len as usize,
                    node.has_non_regular_entry,
                )
            };
            if has_other {
                for entry in &self.file_entries[files_start..files_start + files_len] {
                    if entry.is_other
                        && !excluded_from_capture(
                            SourceTreePolicy::LocalPackage,
                            &rel_path,
                            &entry.name,
                        )
                    {
                        let link_path = rel_path.join(&entry.name);
                        return Err(format!(
                            "toolchain library contains a symbolic link: {}",
                            link_path.display()
                        ));
                    }
                }
            }
            for (slot, entry) in self
                .file_entries
                .iter()
                .enumerate()
                .skip(files_start)
                .take(files_len)
            {
                if entry.is_other {
                    continue;
                }
                let name = entry.name.clone();
                if excluded_from_capture(SourceTreePolicy::LocalPackage, &rel_path, &name) {
                    continue;
                }
                let child_path = rel_path.join(&name);
                let child_bytes = join_canonical_child_bytes(&rel_bytes, &child_path, &name);
                if rows >= row_limit {
                    return Err(too_many_files(limits.max_entries).to_string());
                }
                rows += 1;
                if !native_capture_path_is_canonical(&child_bytes) {
                    return Err(
                        SourceSelectionError::NoncanonicalPath { path: child_bytes }.to_string()
                    );
                }
                path_bytes = path_bytes
                    .checked_add(child_bytes.len())
                    .filter(|total| *total <= path_byte_limit)
                    .ok_or_else(|| {
                        SourceSelectionError::PathByteLimit {
                            limit: path_byte_limit,
                        }
                        .to_string()
                    })?;
                let (member_rel_path, member_rel_offset) =
                    if let (Some(prefix), Some(prefix_bytes)) =
                        (member_prefix_path, member_prefix_bytes)
                    {
                        member_relative_parts(&child_path, &child_bytes, prefix, prefix_bytes)
                    } else {
                        (None, u32::MAX)
                    };
                let rel_start = u32::try_from(meta_rel_bytes.len())
                    .expect("bundled library path bytes fit u32");
                let rel_len =
                    u32::try_from(child_bytes.len()).expect("bundled entry path fits u32");
                meta_rel_bytes.extend_from_slice(&child_bytes);
                meta_entries.push(MetaEntry {
                    dir_id,
                    file_slot: slot as u32,
                    rel_start,
                    rel_len,
                    member_rel_offset,
                    member_rel_path,
                    is_dir: false,
                    is_catalog: dir_id == lib_root_id && slot == catalog_slot,
                });
            }
            for child_index in dirs_start..dirs_start + dirs_len {
                let child_id = self.dir_children[child_index];
                let name = self.dirs[child_id as usize].name.clone();
                if excluded_from_capture(SourceTreePolicy::LocalPackage, &rel_path, &name) {
                    continue;
                }
                let child_depth = depth + 1;
                let child_path = rel_path.join(&name);
                if child_depth > limits.max_depth {
                    return Err(SourceResolveError::TooDeep {
                        path: root_path.join(&child_path),
                        limit: limits.max_depth,
                    }
                    .to_string());
                }
                let child_bytes = join_canonical_child_bytes(&rel_bytes, &child_path, &name);
                if rows >= row_limit {
                    return Err(too_many_files(limits.max_entries).to_string());
                }
                rows += 1;
                if !native_capture_path_is_canonical(&child_bytes) {
                    return Err(
                        SourceSelectionError::NoncanonicalPath { path: child_bytes }.to_string()
                    );
                }
                path_bytes = path_bytes
                    .checked_add(child_bytes.len())
                    .filter(|total| *total <= path_byte_limit)
                    .ok_or_else(|| {
                        SourceSelectionError::PathByteLimit {
                            limit: path_byte_limit,
                        }
                        .to_string()
                    })?;
                if member_prefix_bytes == Some(child_bytes.as_slice()) {
                    member_root_id = Some(child_id);
                    member_dir_ids.push((child_id, true));
                }
                let (member_rel_path, member_rel_offset) =
                    if let (Some(prefix), Some(prefix_bytes)) =
                        (member_prefix_path, member_prefix_bytes)
                    {
                        member_relative_parts(&child_path, &child_bytes, prefix, prefix_bytes)
                    } else {
                        (None, u32::MAX)
                    };
                if member_rel_path.is_some() {
                    member_dir_ids.push((child_id, false));
                }
                let rel_start = u32::try_from(meta_rel_bytes.len())
                    .expect("bundled library path bytes fit u32");
                let rel_len =
                    u32::try_from(child_bytes.len()).expect("bundled entry path fits u32");
                meta_rel_bytes.extend_from_slice(&child_bytes);
                meta_entries.push(MetaEntry {
                    dir_id: child_id,
                    file_slot: u32::MAX,
                    rel_start,
                    rel_len,
                    member_rel_offset,
                    member_rel_path,
                    is_dir: true,
                    is_catalog: false,
                });
                stack.push((child_id, child_path, child_bytes, child_depth));
            }
        }

        if meta_entries.len() > limits.max_entries {
            return Err(too_many_files(limits.max_entries).to_string());
        }
        let slice_of = |entry: &MetaEntry| -> &[u8] {
            let start = entry.rel_start as usize;
            &meta_rel_bytes[start..start + entry.rel_len as usize]
        };
        if !meta_entries.is_sorted_by(|left, right| slice_of(left) <= slice_of(right)) {
            meta_entries.sort_unstable_by(|left, right| slice_of(left).cmp(slice_of(right)));
        }

        let member_entry_count = meta_entries
            .iter()
            .filter(|entry| entry.member_rel_path.is_some())
            .count();
        let mut whole_hasher = SourceIdentityHasher::new(meta_entries.len());
        let mut member_hasher =
            member_root_id.map(|_| SourceIdentityHasher::new(member_entry_count));
        let mut member_observed = Vec::with_capacity(if member_root_id.is_some() {
            member_entry_count
        } else {
            0
        });
        let mut total_file_count = 0usize;
        let mut total_bytes = 0u64;
        let mut member_file_count = 0usize;

        for entry in meta_entries {
            let rel_start = entry.rel_start as usize;
            let rel_bytes = &meta_rel_bytes[rel_start..rel_start + entry.rel_len as usize];
            if entry.is_dir {
                whole_hasher.add_directory(rel_bytes, CANONICAL_DIRECTORY_MODE);
                if let (Some(hasher), Some(member_path)) =
                    (member_hasher.as_mut(), entry.member_rel_path)
                {
                    let member_bytes = &rel_bytes[entry.member_rel_offset as usize..];
                    hasher.add_directory(member_bytes, CANONICAL_DIRECTORY_MODE);
                    member_observed.push((member_path, CapturedSourceNode::Directory, None, None));
                }
                continue;
            }
            let remaining = limits.max_bytes.saturating_sub(total_bytes);
            if entry.member_rel_path.is_some() || entry.is_catalog {
                let (file_bytes, executable) = self
                    .ensure_file_bytes(
                        entry.dir_id,
                        entry.file_slot as usize,
                        remaining,
                        limits.max_bytes,
                    )
                    .map_err(|error| error.to_string())?;
                whole_hasher
                    .add_file(rel_bytes, executable, &file_bytes)
                    .map_err(|error| error.to_string())?;
                total_bytes = total_bytes
                    .checked_add(file_bytes.len() as u64)
                    .filter(|total| *total <= limits.max_bytes)
                    .ok_or_else(|| too_many_bytes(limits.max_bytes).to_string())?;
                total_file_count += 1;
                if let (Some(hasher), Some(member_path)) =
                    (member_hasher.as_mut(), entry.member_rel_path)
                {
                    let member_bytes = &rel_bytes[entry.member_rel_offset as usize..];
                    hasher
                        .add_file(member_bytes, executable, &file_bytes)
                        .map_err(|error| error.to_string())?;
                    self.file_entries[entry.file_slot as usize].included_in_slice = true;
                    let (bytes, text_view, shared_digest) = match file_bytes {
                        FileBytes::Owned(bytes) => (bytes.into(), None, None),
                        FileBytes::Shared { bytes, digest } => (bytes, None, Some(digest)),
                        FileBytes::Text { text, digest } => {
                            let shared_text = Arc::clone(&text);
                            (text.into(), Some(shared_text), Some(digest))
                        }
                    };
                    member_observed.push((
                        member_path,
                        CapturedSourceNode::File { bytes, executable },
                        text_view,
                        shared_digest,
                    ));
                    member_file_count += 1;
                }
            } else {
                let read_len = self
                    .stream_file_into_hasher(
                        entry.dir_id,
                        entry.file_slot as usize,
                        rel_bytes,
                        &mut whole_hasher,
                        remaining,
                        limits.max_bytes,
                    )
                    .map_err(|error| error.to_string())?;
                total_bytes = total_bytes
                    .checked_add(read_len)
                    .filter(|total| *total <= limits.max_bytes)
                    .ok_or_else(|| too_many_bytes(limits.max_bytes).to_string())?;
                total_file_count += 1;
            }
        }

        if let Some(opening_root) = self.dirs[lib_root_id as usize].metadata.clone() {
            let (_, closing_root) = open_canonical_source_root_with_metadata(&root_path)
                .map_err(|error| error.to_string())?;
            require_same_entry(&opening_root, &closing_root, &root_path)
                .map_err(|error| error.to_string())?;
        }

        let (byte_count, _whole_digest, content_identity) = whole_hasher.finish_with_digest();
        let initial_member = if let (Some(directory), Some(_), Some(hasher)) =
            (member_dir_rel, member_root_id, member_hasher)
        {
            for (dir_id, is_member_root) in member_dir_ids {
                let node = &mut self.dirs[dir_id as usize];
                if is_member_root {
                    node.enumerated_depth_zero = true;
                } else {
                    node.enumerated_nested = true;
                    node.included_in_slice = true;
                }
            }
            let (member_byte_count, member_tree_digest, member_identity) =
                hasher.finish_with_digest();
            let member_root = root_path.join(&directory);
            let tree = crate::source_acquisition::capture::CapturedSourceTree::from_observed_entries_with_digest(
                member_observed,
                Some(member_tree_digest),
            )
            .map_err(|error| io_error(&member_root, error).to_string())?;
            Some((
                directory,
                CapturedLocalSource {
                    requested_root: member_root.clone(),
                    normalized: ResolvedLocalSource {
                        root: member_root,
                        file_count: member_file_count,
                        byte_count: member_byte_count,
                        content_identity: member_identity,
                    },
                    tree: Arc::new(tree),
                    selection_identity:
                        crate::source_acquisition::local::entire_tree_selection_identity(),
                },
            ))
        } else {
            None
        };

        Ok(BundledLibrarySnapshot {
            normalized: ResolvedLocalSource {
                root: root_path,
                file_count: total_file_count,
                byte_count,
                content_identity,
            },
            catalog_text,
            initial_member,
        })
    }
}

fn member_relative_parts(
    child_path: &Path,
    child_bytes: &[u8],
    member_prefix_path: &Path,
    member_prefix_bytes: &[u8],
) -> (Option<PathBuf>, u32) {
    let Some(rest_bytes) = child_bytes
        .strip_prefix(member_prefix_bytes)
        .and_then(|tail| tail.strip_prefix(b"/"))
    else {
        return (None, u32::MAX);
    };
    let Ok(member_rel) = child_path.strip_prefix(member_prefix_path) else {
        return (None, u32::MAX);
    };
    let Some(first) = member_rel.components().next() else {
        return (None, u32::MAX);
    };
    if excluded_from_capture(
        SourceTreePolicy::LocalPackage,
        Path::new(""),
        first.as_os_str(),
    ) {
        return (None, u32::MAX);
    }
    let offset = u32::try_from(child_bytes.len() - rest_bytes.len())
        .expect("bundled member path offset fits u32");
    (Some(member_rel.to_owned()), offset)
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
    if snapshot.initial_member.is_some() {
        local
            .verify_all_visited()
            .map_err(|error| error.to_string())?;
    }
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
