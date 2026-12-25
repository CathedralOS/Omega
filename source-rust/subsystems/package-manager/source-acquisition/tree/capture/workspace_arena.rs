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
    FILE_READ_BUFFER_BYTES, IoResultAt, RETAINED_DIRECTORY_HANDLES,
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
                true,
                is_omega_source,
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
                    self.ensure_dir_opened(child_id)?;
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
        let (byte_count, content_identity) = identity.finish();
        Ok(Some(CapturedLocalTree {
            selected: SourceCaptureRequest::entire_tree(),
            normalized: ResolvedLocalSource {
                root: root_path,
                file_count,
                byte_count,
                content_identity,
            },
            entries,
        }))
    }

    fn verify_all_visited(&mut self) -> Result<(), SourceResolveError> {
        let dir_count = self.dirs.len();
        for dir_id in 0..dir_count {
            let (is_root_listed, enumerated_depth_zero, enumerated_nested) = {
                let node = &self.dirs[dir_id];
                let parent_enumerated = node.parent != NO_PARENT
                    && (self.dirs[node.parent as usize].enumerated_depth_zero
                        || self.dirs[node.parent as usize].enumerated_nested);
                (
                    (node.enumerated_depth_zero || node.enumerated_nested) && !parent_enumerated,
                    node.enumerated_depth_zero,
                    node.enumerated_nested,
                )
            };
            if !enumerated_depth_zero && !enumerated_nested {
                continue;
            }
            let handle = self.get_or_open_dir_handle(dir_id as u32)?;
            let (
                display,
                opening_meta,
                names_start,
                names_len,
                files_start,
                files_len,
                dirs_start,
                dirs_len,
            ) = {
                let node = &self.dirs[dir_id];
                (
                    node.canonical_path.clone(),
                    node.metadata.clone(),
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
            let closing_dir_meta = handle.dir_metadata().at(&display)?;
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

            for child_index in dirs_start..dirs_start + dirs_len {
                let child_id = self.dir_children[child_index] as usize;
                let child = &self.dirs[child_id];
                if !child.included_in_slice {
                    continue;
                }
                let Some(expected) = child.metadata.as_ref() else {
                    continue;
                };
                let found_meta = closed_listings
                    .binary_search_by(|(name, _)| name.cmp(&child.name))
                    .ok()
                    .and_then(|position| closed_listings[position].1.as_ref());
                let fallback_meta;
                let observed = if let Some(meta) = found_meta {
                    meta
                } else {
                    fallback_meta = match handle.symlink_metadata(&child.name) {
                        Ok(meta) => meta,
                        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                            return Err(local_source_changed(&child.canonical_path));
                        }
                        Err(error) => return Err(io_error(&child.canonical_path, error)),
                    };
                    &fallback_meta
                };
                require_same_entry(expected, observed, &child.canonical_path)?;
            }
        }
        Ok(())
    }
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
}
