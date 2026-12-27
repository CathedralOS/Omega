// Parent-delegated in-memory and directory-backed filesystem views for child Builds in `filesystem_scope`.

use super::runtime_directory::{BuildDirectory, FileReader};
use build_consent::filesystem_authority::{
    FilesystemObservationProvider, filesystem_root_relative_path_is_canonical,
};
use build_model::accounting::EvaluationInvocationAccount;
use platform_custody::directory_mappings::DirectoryAccess;
use platform_custody::source_slab::SlabBytes;
use std::io::{self, Cursor, ErrorKind};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

static NEXT_DELEGATED_ID: AtomicU64 = AtomicU64::new(1);

fn next_id() -> u64 {
    NEXT_DELEGATED_ID.fetch_add(1, Ordering::Relaxed)
}

#[derive(Debug, Default, Clone)]
pub struct MemoryFilesystemTree {
    files: Vec<(Vec<u8>, SlabBytes)>, // Sorted by canonical relative path bytes.
    directories: Vec<Vec<u8>>, // Sorted by canonical relative path bytes; includes implicit ancestors of `files`.
}

impl MemoryFilesystemTree {
    pub fn new() -> Self {
        Self::default()
    }

    fn contains_dir(&self, path: &[u8]) -> bool {
        lookup_sorted_by(&self.directories, |existing| existing.as_slice().cmp(path)).is_some()
    }

    fn contains_file(&self, path: &[u8]) -> bool {
        lookup_sorted_by(&self.files, |(existing, _)| existing.as_slice().cmp(path)).is_some()
    }

    fn insert_dir(&mut self, path: &[u8]) {
        if let Some(last) = self.directories.last() {
            match last.as_slice().cmp(path) {
                std::cmp::Ordering::Less => {
                    self.directories.push(path.to_vec());
                    return;
                }
                std::cmp::Ordering::Equal => return,
                std::cmp::Ordering::Greater => {}
            }
        } else {
            self.directories.push(path.to_vec());
            return;
        }
        let last_index = self.directories.len() - 1;
        if let Err(index) = search_sorted_by(&self.directories[..last_index], |existing| {
            existing.as_slice().cmp(path)
        }) {
            self.directories.insert(index, path.to_vec());
        }
    }

    pub fn write_file(&mut self, path: &[u8], bytes: &[u8]) -> Result<(), ErrorKind> {
        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Err(ErrorKind::InvalidInput);
        }
        if self.contains_dir(path) {
            return Err(ErrorKind::IsADirectory);
        }
        // Reject if any ancestor component is an existing file.
        for (byte_index, &byte) in path.iter().enumerate() {
            if byte == b'/' {
                let ancestor = &path[..byte_index];
                if self.contains_file(ancestor) {
                    return Err(ErrorKind::InvalidInput);
                }
            }
        }
        // Ensure parent directories are recorded so directory lookups agree.
        for (byte_index, &byte) in path.iter().enumerate() {
            if byte == b'/' {
                self.insert_dir(&path[..byte_index]);
            }
        }
        let content = SlabBytes::from(bytes);
        if let Some((last_path, last_content)) = self.files.last_mut() {
            match last_path.as_slice().cmp(path) {
                std::cmp::Ordering::Less => {
                    self.files.push((path.to_vec(), content));
                    return Ok(());
                }
                std::cmp::Ordering::Equal => {
                    *last_content = content;
                    return Ok(());
                }
                std::cmp::Ordering::Greater => {}
            }
        } else {
            self.files.push((path.to_vec(), content));
            return Ok(());
        }
        let last_index = self.files.len() - 1;
        match search_sorted_by(&self.files[..last_index], |(existing, _)| {
            existing.as_slice().cmp(path)
        }) {
            Ok(index) => self.files[index].1 = content,
            Err(index) => self.files.insert(index, (path.to_vec(), content)),
        }
        Ok(())
    }

    pub fn create_dir(&mut self, path: &[u8]) -> Result<(), ErrorKind> {
        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Err(ErrorKind::InvalidInput);
        }
        if self.contains_file(path) {
            return Err(ErrorKind::AlreadyExists);
        }
        for (byte_index, &byte) in path.iter().enumerate() {
            if byte == b'/' {
                let ancestor = &path[..byte_index];
                if self.contains_file(ancestor) {
                    return Err(ErrorKind::InvalidInput);
                }
            }
        }
        // Record every intermediate ancestor directory so a later `write_file`
        // cannot place a file at a prefix of an already-created subdirectory.
        for (separator_index, &byte) in path.iter().enumerate() {
            if byte == b'/' {
                self.insert_dir(&path[..separator_index]);
            }
        }
        self.insert_dir(path);
        Ok(())
    }

    pub fn read_file(&self, path: &[u8]) -> Result<SlabBytes, ErrorKind> {
        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Err(ErrorKind::InvalidInput);
        }
        if self.contains_dir(path) {
            return Err(ErrorKind::IsADirectory);
        }
        lookup_sorted_by(&self.files, |(existing, _)| existing.as_slice().cmp(path))
            .map(|index| self.files[index].1.clone())
            .ok_or(ErrorKind::NotFound)
    }
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Some(last_index),
        std::cmp::Ordering::Less => None,
        std::cmp::Ordering::Greater => (last_index > 1)
            .then(|| {
                slice[1..last_index]
                    .binary_search_by(compare)
                    .ok()
                    .map(|offset| 1 + offset)
            })
            .flatten(),
    }
}

fn search_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Result<usize, usize> {
    let Some(first) = slice.first() else {
        return Err(0);
    };
    match compare(first) {
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => return Err(0),
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => Ok(last_index),
        std::cmp::Ordering::Less => Err(slice.len()),
        std::cmp::Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match slice[1..last_index].binary_search_by(compare) {
                Ok(offset) => Ok(1 + offset),
                Err(offset) => Err(1 + offset),
            }
        }
    }
}

// An explicit filesystem view delegated from a parent Build to one child Build,
// replacing the child's default package snapshot and private staging.
#[derive(Clone, Debug)]
pub struct DelegatedFilesystem {
    id: u64, // Monotonic instance identity; memory backings are mutable behind a `Mutex` so equality uses `id`.
    backing: DelegatedBacking,
}

#[derive(Clone, Debug)]
enum DelegatedBacking {
    Memory {
        tree: Arc<Mutex<MemoryFilesystemTree>>,
        writable: bool,
    },
    Directory {
        directory: BuildDirectory,
        access: DirectoryAccess,
    },
}

impl PartialEq for DelegatedFilesystem {
    fn eq(&self, other: &Self) -> bool {
        if self.id == other.id {
            return true;
        }
        match (&self.backing, &other.backing) {
            (
                DelegatedBacking::Directory {
                    directory: a,
                    access: aa,
                },
                DelegatedBacking::Directory {
                    directory: b,
                    access: ba,
                },
            ) => a == b && aa == ba,
            _ => false,
        }
    }
}

impl Eq for DelegatedFilesystem {}

impl DelegatedFilesystem {
    pub fn from_memory(tree: Arc<Mutex<MemoryFilesystemTree>>, writable: bool) -> Self {
        Self {
            id: next_id(),
            backing: DelegatedBacking::Memory { tree, writable },
        }
    }

    pub fn from_directory(directory: BuildDirectory, access: DirectoryAccess) -> Self {
        Self {
            id: next_id(),
            backing: DelegatedBacking::Directory { directory, access },
        }
    }

    pub fn is_writable(&self) -> bool {
        match &self.backing {
            DelegatedBacking::Memory { writable, .. } => *writable,
            DelegatedBacking::Directory { access, .. } => *access == DirectoryAccess::ReadWrite,
        }
    }

    pub(super) fn provider(&self) -> FilesystemObservationProvider {
        match &self.backing {
            DelegatedBacking::Memory { .. } => FilesystemObservationProvider::Virtual,
            DelegatedBacking::Directory { directory, .. } => directory.provider(),
        }
    }

    pub(super) fn open_read(&self, path: &[u8]) -> io::Result<FileReader> {
        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Err(ErrorKind::InvalidInput.into());
        }
        match &self.backing {
            DelegatedBacking::Memory { tree, .. } => {
                let guard = tree
                    .lock()
                    .map_err(|_| io::Error::other("delegated memory filesystem lock poisoned"))?;
                let bytes = guard.read_file(path).map_err(io::Error::from)?;
                Ok(FileReader::Captured(Cursor::new(bytes)))
            }
            DelegatedBacking::Directory { directory, .. } => directory.open_read(path),
        }
    }

    pub(super) fn write_file(
        &self,
        account: &EvaluationInvocationAccount,
        path: &[u8],
        bytes: &[u8],
    ) -> Result<Result<(), ErrorKind>, String> {
        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Ok(Err(ErrorKind::InvalidInput));
        }
        match &self.backing {
            DelegatedBacking::Memory { tree, writable } => {
                if !*writable {
                    return Ok(Err(ErrorKind::PermissionDenied));
                }
                let mut guard = tree
                    .lock()
                    .map_err(|_| "delegated memory filesystem lock poisoned".to_owned())?;
                Ok(guard.write_file(path, bytes))
            }
            DelegatedBacking::Directory { directory, access } => {
                if *access != DirectoryAccess::ReadWrite {
                    return Ok(Err(ErrorKind::PermissionDenied));
                }
                Ok(directory
                    .write(account, path, bytes)?
                    .map(|_| ())
                    .map_err(|error| error.kind()))
            }
        }
    }

    pub(super) fn create_dir(
        &self,
        account: &EvaluationInvocationAccount,
        path: &[u8],
    ) -> Result<Result<(), ErrorKind>, String> {
        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Ok(Err(ErrorKind::InvalidInput));
        }
        match &self.backing {
            DelegatedBacking::Memory { tree, writable } => {
                if !*writable {
                    return Ok(Err(ErrorKind::PermissionDenied));
                }
                let mut guard = tree
                    .lock()
                    .map_err(|_| "delegated memory filesystem lock poisoned".to_owned())?;
                Ok(guard.create_dir(path))
            }
            DelegatedBacking::Directory { directory, access } => {
                if *access != DirectoryAccess::ReadWrite {
                    return Ok(Err(ErrorKind::PermissionDenied));
                }
                Ok(directory
                    .create_dir(account, path)?
                    .map(|_| ())
                    .map_err(|error| error.kind()))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn memory_filesystem_tree_handles_ascending_out_of_order_overwrites_and_dir_rules() {
        let mut tree = MemoryFilesystemTree::new();
        tree.write_file(b"a/one.txt", b"first").unwrap();
        tree.write_file(b"b/two.txt", b"second").unwrap();
        tree.write_file(b"b/two.txt", b"updated").unwrap();
        tree.write_file(b"a/alpha.txt", b"earlier").unwrap();

        assert_eq!(tree.read_file(b"a/alpha.txt").unwrap().as_ref(), b"earlier");
        assert_eq!(tree.read_file(b"a/one.txt").unwrap().as_ref(), b"first");
        assert_eq!(tree.read_file(b"b/two.txt").unwrap().as_ref(), b"updated");
        assert_eq!(tree.read_file(b"a").unwrap_err(), ErrorKind::IsADirectory);
        assert_eq!(
            tree.write_file(b"a", b"nope").unwrap_err(),
            ErrorKind::IsADirectory
        );
        assert_eq!(
            tree.write_file(b"a/one.txt/child", b"nope").unwrap_err(),
            ErrorKind::InvalidInput
        );

        tree.create_dir(b"c/sub").unwrap();
        tree.create_dir(b"c/sub").unwrap();
        assert_eq!(
            tree.write_file(b"c", b"collides with ancestor dir")
                .unwrap_err(),
            ErrorKind::IsADirectory
        );
        assert_eq!(tree.read_file(b"c").unwrap_err(), ErrorKind::IsADirectory);
        assert_eq!(
            tree.create_dir(b"a/one.txt").unwrap_err(),
            ErrorKind::AlreadyExists
        );
        assert_eq!(
            tree.create_dir(b"a/one.txt/dir").unwrap_err(),
            ErrorKind::InvalidInput
        );
        assert_eq!(
            tree.read_file(b"c/sub").unwrap_err(),
            ErrorKind::IsADirectory
        );
    }
}
