//! Delegated filesystem views supplied by a parent Build to a child Build
//! (`wiki/spec/build/scoped_execution.md#supplying-a-filesystem-to-a-child-build`).
//!
//! A parent may populate an in-memory tree and move or borrow a read-only or
//! read-write view into a child's `DependencyDescription`, or grant a scoped
//! view of a directory the parent holds. When installed on a child Build's
//! scope, a `DelegatedFilesystem` replaces the child's default package snapshot
//! and private staging for all runtime filesystem operations.

use super::runtime_directory::{BuildDirectory, FileReader};
use build_model::accounting::EvaluationInvocationAccount;
use build_consent::filesystem_authority::{
    FilesystemObservationProvider, filesystem_root_relative_path_is_canonical,
};
use platform_custody::directory_mappings::DirectoryAccess;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Cursor, ErrorKind};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex};

static NEXT_DELEGATED_ID: AtomicU64 = AtomicU64::new(1);

fn next_id() -> u64 {
    NEXT_DELEGATED_ID.fetch_add(1, Ordering::Relaxed)
}

#[derive(Debug, Default, Clone)]
pub struct MemoryFilesystemTree {
    files: BTreeMap<Vec<u8>, Arc<[u8]>>,
    directories: BTreeSet<Vec<u8>>,
}

impl MemoryFilesystemTree {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn write_file(&mut self, path: &[u8], bytes: &[u8]) -> Result<(), ErrorKind> {
        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Err(ErrorKind::InvalidInput);
        }
        if self.directories.contains(path) {
            return Err(ErrorKind::IsADirectory);
        }
        // Reject if any ancestor component is an existing file.
        for (idx, &byte) in path.iter().enumerate() {
            if byte == b'/' {
                let ancestor = &path[..idx];
                if self.files.contains_key(ancestor) {
                    return Err(ErrorKind::InvalidInput);
                }
            }
        }
        // Ensure parent directories are recorded so directory lookups agree.
        for (idx, &byte) in path.iter().enumerate() {
            if byte == b'/' {
                self.directories.insert(path[..idx].to_vec());
            }
        }
        self.files.insert(path.to_vec(), Arc::from(bytes));
        Ok(())
    }

    pub fn create_dir(&mut self, path: &[u8]) -> Result<(), ErrorKind> {
        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Err(ErrorKind::InvalidInput);
        }
        if self.files.contains_key(path) {
            return Err(ErrorKind::AlreadyExists);
        }
        for (idx, &byte) in path.iter().enumerate() {
            if byte == b'/' {
                let ancestor = &path[..idx];
                if self.files.contains_key(ancestor) {
                    return Err(ErrorKind::InvalidInput);
                }
            }
        }
        self.directories.insert(path.to_vec());
        Ok(())
    }

    pub fn read_file(&self, path: &[u8]) -> Result<Arc<[u8]>, ErrorKind> {
        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Err(ErrorKind::InvalidInput);
        }
        if self.directories.contains(path) {
            return Err(ErrorKind::IsADirectory);
        }
        self.files
            .get(path)
            .map(Arc::clone)
            .ok_or(ErrorKind::NotFound)
    }
}

/// An explicit filesystem view delegated from a parent Build to one child Build.
#[derive(Clone, Debug)]
pub struct DelegatedFilesystem {
    id: u64,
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
                    .map_err(|e| e.kind()))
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
                    .map_err(|e| e.kind()))
            }
        }
    }
}
