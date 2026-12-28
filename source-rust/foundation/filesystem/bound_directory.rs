// Handle-anchored directory operations (`BoundDirectory`) for `filesystem`,
// walking relative paths component-by-component without following symlinks.

use crate::capability::ambient_authority;
use crate::capability::fs::{Dir, File as CapabilityFile, FollowSymlinks, OpenOptions};
use std::io;
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::sync::Arc;

enum BoundParentDir<'a> {
    Root(&'a Dir),
    Owned(Dir),
}

impl Deref for BoundParentDir<'_> {
    type Target = Dir;

    #[inline]
    fn deref(&self) -> &Dir {
        match self {
            Self::Root(directory) => directory,
            Self::Owned(directory) => directory,
        }
    }
}

impl BoundParentDir<'_> {
    fn into_owned(self) -> io::Result<Dir> {
        match self {
            Self::Root(directory) => directory.try_clone(),
            Self::Owned(directory) => Ok(directory),
        }
    }
}

#[derive(Debug, Clone)]
pub struct BoundDirectory {
    dir: Arc<Dir>, // Retained directory handle; immune to host-side renames after bind.
    host_root: Arc<PathBuf>, // Canonical host path at bind time; used to verify `resolve_regular_file_path` stays inside the grant.
}

// Equality compares grant identity (the shared directory handle), not path spelling.
impl PartialEq for BoundDirectory {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.dir, &other.dir)
    }
}
impl Eq for BoundDirectory {}

impl BoundDirectory {
    pub fn bind(root: &Path) -> io::Result<Self> {
        let host_root = std::fs::canonicalize(root)?;
        Ok(Self {
            dir: Arc::new(Dir::open_ambient_dir(&host_root, ambient_authority())?),
            host_root: Arc::new(host_root),
        })
    }

    pub fn host_root(&self) -> &Path {
        self.host_root.as_path()
    }

    /// Retain this directory or one of its children without reopening a host pathname.
    pub fn subtree(&self, path: &[u8]) -> io::Result<Self> {
        if path.is_empty() {
            return Ok(self.clone());
        }
        let (parent, spelling, leaf) = self.parent(path)?;
        Ok(Self {
            dir: Arc::new(parent.open_dir_nofollow(leaf)?),
            host_root: Arc::new(self.host_root.join(spelling)),
        })
    }

    fn parent<'path>(
        &self,
        path: &'path [u8],
    ) -> io::Result<(BoundParentDir<'_>, &'path str, &'path str)> {
        let relative_path_text = std::str::from_utf8(path)
            .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "file path is not UTF-8"))?;
        if !crate::directory_mappings::valid_components(relative_path_text) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a canonical relative filename",
            ));
        }
        let mut path_components = relative_path_text.split('/');
        let leaf_name = path_components
            .next_back()
            .ok_or(io::ErrorKind::InvalidInput)?;
        let Some(first_component) = path_components.next() else {
            return Ok((
                BoundParentDir::Root(&self.dir),
                relative_path_text,
                leaf_name,
            ));
        };
        let mut parent_directory = self.dir.open_dir_nofollow(first_component)?;
        for path_component in path_components {
            parent_directory = parent_directory.open_dir_nofollow(path_component)?;
        }
        Ok((
            BoundParentDir::Owned(parent_directory),
            relative_path_text,
            leaf_name,
        ))
    }

    #[cfg(unix)]
    pub(crate) fn bound_parent<'a>(
        &self,
        relative: &'a [u8],
    ) -> io::Result<(std::fs::File, &'a str)> {
        if relative.is_empty() {
            return Ok((self.dir.try_clone()?.into_std_file(), "."));
        }
        let (directory, _, leaf) = self.parent(relative)?;
        Ok((directory.into_owned()?.into_std_file(), leaf))
    }

    #[cfg(windows)]
    pub(crate) fn bound_parent<'a>(
        &self,
        relative: &'a [u8],
    ) -> io::Result<(std::fs::File, &'a str)> {
        use std::os::windows::io::OwnedHandle;
        if relative.is_empty() {
            return Ok((
                std::fs::File::from(OwnedHandle::from(self.dir.try_clone()?)),
                "",
            ));
        }
        let (directory, _, leaf) = self.parent(relative)?;
        Ok((
            std::fs::File::from(OwnedHandle::from(directory.into_owned()?)),
            leaf,
        ))
    }

    pub fn open_read(&self, path: &[u8]) -> io::Result<std::fs::File> {
        let (file, _) = self.open_read_with_spelling(path)?;
        Ok(file)
    }

    fn open_read_with_spelling<'path>(
        &self,
        path: &'path [u8],
    ) -> io::Result<(std::fs::File, &'path str)> {
        let (directory, spelling, name) = self.parent(path)?;
        if !directory.symlink_metadata(name)?.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "Build directory reads require a regular file",
            ));
        }
        // `nonblock(true)` prevents hanging if a FIFO is raced into place
        // between `symlink_metadata` and `open_with`, before the post-open `is_file` check.
        let mut options = OpenOptions::new();
        options.read(true).follow(FollowSymlinks::No).nonblock(true);
        let file = directory.open_with(name, &options)?;
        if !file.metadata()?.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "Build directory reads require a regular file",
            ));
        }
        Ok((file.into_std(), spelling))
    }

    /// Open a regular file inside this bound directory without following symlinks,
    /// then verify that its canonical host pathname stays inside `host_root` and
    /// refers to the exact same OS file identity.
    pub fn resolve_regular_file_path(&self, path: &[u8]) -> io::Result<(std::fs::File, PathBuf)> {
        let (file, spelling) = self.open_read_with_spelling(path)?;
        let candidate = self.host_root.join(spelling);
        let canonical = std::fs::canonicalize(&candidate)?;
        if !canonical.starts_with(&*self.host_root) {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "resolved host path escapes bound directory",
            ));
        }
        // Reopen the canonical host path without following a raced symlink or
        // blocking on a raced FIFO, verify it is still a regular file, and
        // compare OS file identities so a host-side rename after `bind()`
        // cannot silently redirect the returned path.
        let mut reopen_options = std::fs::OpenOptions::new();
        reopen_options.read(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            reopen_options.custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK);
        }
        #[cfg(windows)]
        {
            use std::os::windows::fs::OpenOptionsExt;
            const FILE_FLAG_OPEN_REPARSE_POINT: u32 = 0x0020_0000;
            reopen_options.custom_flags(FILE_FLAG_OPEN_REPARSE_POINT);
        }
        let reopened = reopen_options.open(&canonical)?;
        let reopened_metadata = reopened.metadata()?;
        #[cfg(windows)]
        let is_reparse_point = {
            use std::os::windows::fs::MetadataExt;
            const FILE_ATTRIBUTE_REPARSE_POINT: u32 = 0x0000_0400;
            reopened_metadata.file_attributes() & FILE_ATTRIBUTE_REPARSE_POINT != 0
        };
        #[cfg(not(windows))]
        let is_reparse_point = false;
        if is_reparse_point || !reopened_metadata.is_file() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "Build directory reads require a regular file",
            ));
        }
        if crate::filesystem_handle_identity(&file)?
            != crate::filesystem_handle_identity(&reopened)?
        {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "bound directory host path changed after grant creation",
            ));
        }
        Ok((file, canonical))
    }

    /// Open the file before replacing its contents, so an unsuccessful type
    /// or symlink check cannot truncate an unrelated object.
    pub fn open_write(&self, path: &[u8]) -> io::Result<std::fs::File> {
        let (directory, _, name) = self.parent(path)?;
        match directory.symlink_metadata(name) {
            Ok(metadata) if !metadata.is_file() => return Err(io::ErrorKind::InvalidInput.into()),
            Err(error) if error.kind() != io::ErrorKind::NotFound => return Err(error),
            _ => {}
        }
        // Open without `O_TRUNC` and verify `is_file()` on the opened handle
        // before calling `set_len(0)` so a raced non-regular target cannot be truncated.
        let mut options = OpenOptions::new();
        options
            .write(true)
            .create(true)
            .nonblock(true)
            .follow(FollowSymlinks::No);
        let file = directory.open_with(name, &options)?;
        if !file.metadata()?.is_file() {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        file.set_len(0)?;
        Ok(file.into_std())
    }

    pub fn is_directory(&self, path: &[u8]) -> io::Result<bool> {
        if path.is_empty() {
            return Ok(true);
        }
        let (directory, _, name) = self.parent(path)?;
        Ok(directory.symlink_metadata(name)?.is_dir())
    }

    /// List direct children of this bound directory in deterministic UTF-8 order.
    /// Rejects symlinks and non-file/non-directory entries so staged directory
    /// walks never follow links or open device nodes.
    pub fn list_entries(&self) -> io::Result<Vec<(String, bool)>> {
        let mut entries = Vec::new();
        for entry in self.dir.entries()? {
            let entry = entry?;
            let name = entry.file_name().into_string().map_err(|_| {
                io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "staged directory entry name is not UTF-8",
                )
            })?;
            let entry_file_type = entry.file_type()?;
            if entry_file_type.is_symlink() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("staged directory contains symbolic link `{name}`"),
                ));
            }
            if entry_file_type.is_dir() {
                entries.push((name, true));
            } else if entry_file_type.is_file() {
                entries.push((name, false));
            } else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    format!("staged directory entry `{name}` is not a regular file or directory"),
                ));
            }
        }
        if !entries.is_sorted_by(|left, right| left.0 <= right.0) {
            entries.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        }
        Ok(entries)
    }

    pub fn create_dir(&self, path: &[u8]) -> io::Result<()> {
        let (directory, _, name) = self.parent(path)?;
        directory.create_dir(name)
    }

    pub fn create_new(&self, path: &[u8]) -> io::Result<std::fs::File> {
        let (directory, _, name) = self.parent(path)?;
        let mut options = OpenOptions::new();
        options
            .write(true)
            .create_new(true)
            .follow(FollowSymlinks::No);
        directory
            .open_with(name, &options)
            .map(CapabilityFile::into_std)
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::BoundDirectory;
    use std::io::{Read, Write};
    use std::{fs, os::unix::fs::symlink};

    #[test]
    fn creation_uses_the_bound_directory_when_its_host_name_is_replaced() {
        let temporary_directory = crate::temporary_directory::TemporaryDirectory::create(
            "bound-staging-directory",
            false,
        )
        .unwrap();
        let named = temporary_directory.path().join("staging");
        let original = temporary_directory.path().join("original");
        let outside = temporary_directory.path().join("outside");
        fs::create_dir(&named).unwrap();
        fs::create_dir(&outside).unwrap();
        let bound = BoundDirectory::bind(&named).unwrap();
        fs::rename(&named, &original).unwrap();
        symlink(&outside, &named).unwrap();
        symlink(&outside, original.join("linked")).unwrap();
        bound.create_new(b"result").unwrap();
        assert!(original.join("result").is_file());
        assert!(!outside.join("result").exists());
        assert!(bound.create_new(b"linked/escape").is_err());
        bound.create_dir(b"generated").unwrap();
        assert!(original.join("generated").is_dir());
        assert!(!bound.is_directory(b"linked").unwrap());
        assert!(bound.create_dir(b"linked/escape").is_err());
        assert!(!outside.join("escape").exists());
    }

    #[test]
    fn single_and_nested_reads_writes_and_subtrees_avoid_root_cloning() {
        let temporary_directory =
            crate::temporary_directory::TemporaryDirectory::create("bound-nested-ops", false)
                .unwrap();
        let bound = BoundDirectory::bind(temporary_directory.path()).unwrap();
        bound.create_dir(b"a").unwrap();
        bound.create_dir(b"a/b").unwrap();

        let mut top = bound.open_write(b"root.txt").unwrap();
        top.write_all(b"top").unwrap();
        drop(top);

        let mut nested = bound.open_write(b"a/b/leaf.txt").unwrap();
        nested.write_all(b"nested").unwrap();
        drop(nested);

        let (mut file, canonical) = bound.resolve_regular_file_path(b"a/b/leaf.txt").unwrap();
        assert!(canonical.ends_with("a/b/leaf.txt"));
        let mut content = String::new();
        file.read_to_string(&mut content).unwrap();
        assert_eq!(content, "nested");

        let sub = bound.subtree(b"a/b").unwrap();
        assert!(sub.is_directory(b"").unwrap());
        let entries = sub.list_entries().unwrap();
        assert_eq!(entries, vec![("leaf.txt".to_owned(), false)]);
    }

    #[test]
    fn resolve_regular_file_path_rejects_symlinks_and_fifos_without_blocking() {
        use std::ffi::CString;
        use std::os::unix::ffi::OsStrExt;

        let temporary_directory =
            crate::temporary_directory::TemporaryDirectory::create("bound-resolve-nofollow", false)
                .unwrap();
        let target = temporary_directory.path().join("real.txt");
        fs::write(&target, b"real").unwrap();
        symlink(&target, temporary_directory.path().join("link.txt")).unwrap();
        let fifo = temporary_directory.path().join("pipe");
        let fifo_c_string = CString::new(fifo.as_os_str().as_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(fifo_c_string.as_ptr(), 0o600) }, 0);

        let bound = BoundDirectory::bind(temporary_directory.path()).unwrap();
        assert!(bound.resolve_regular_file_path(b"link.txt").is_err());
        assert!(bound.resolve_regular_file_path(b"pipe").is_err());
        let (mut file, canonical) = bound.resolve_regular_file_path(b"real.txt").unwrap();
        assert!(canonical.ends_with("real.txt"));
        let mut content = String::new();
        file.read_to_string(&mut content).unwrap();
        assert_eq!(content, "real");
    }
}
