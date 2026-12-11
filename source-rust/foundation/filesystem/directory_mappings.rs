//! Guest paths resolve against the directory handles granted for this invocation.
//! A more specific mount owns its subtree, including missing files.

use crate::bound_directory::BoundDirectory;
use std::io;
use std::path::Path;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectoryAccess {
    ReadOnly,
    ReadWrite,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectoryMappings<B = BoundDirectory>(Vec<(String, DirectoryMapping<B>)>);

impl<B> Default for DirectoryMappings<B> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectoryMapping<B = BoundDirectory> {
    backing: B,
    access: DirectoryAccess,
}

impl DirectoryMappings {
    /// Bind the host directory now. A subsequent rename cannot redirect the grant.
    pub fn grant(&mut self, host: &Path, guest: &str, access: DirectoryAccess) -> io::Result<()> {
        self.insert(guest, BoundDirectory::bind(host)?, access)
    }
}

impl<B> DirectoryMappings<B> {
    fn get(&self, guest: &str) -> Option<&DirectoryMapping<B>> {
        self.0
            .binary_search_by(|(existing, _)| existing.as_str().cmp(guest))
            .ok()
            .map(|mount_index| &self.0[mount_index].1)
    }

    pub fn map_backings<C>(self, mut convert: impl FnMut(B) -> C) -> DirectoryMappings<C> {
        DirectoryMappings(
            self.0
                .into_iter()
                .map(|(guest, mapping)| {
                    (
                        guest,
                        DirectoryMapping {
                            backing: convert(mapping.backing),
                            access: mapping.access,
                        },
                    )
                })
                .collect(),
        )
    }

    pub fn insert(&mut self, guest: &str, backing: B, access: DirectoryAccess) -> io::Result<()> {
        let guest_path = guest.strip_prefix('/').ok_or(io::ErrorKind::InvalidInput)?;
        if !guest_path.is_empty() && !valid_components(guest_path) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "guest directory must be an absolute canonical path",
            ));
        }
        match self
            .0
            .binary_search_by(|(existing, _)| existing.as_str().cmp(guest))
        {
            Ok(_) => Err(io::Error::new(
                io::ErrorKind::AlreadyExists,
                "duplicate guest directory",
            )),
            Err(insert_index) => {
                self.0.insert(
                    insert_index,
                    (guest.into(), DirectoryMapping { backing, access }),
                );
                Ok(())
            }
        }
    }

    /// Re-root an existing grant, preserving every mount that shadows part of
    /// its subtree. A read-only projection attenuates all of its descendants.
    pub fn remount(
        &self,
        from: &str,
        to: &str,
        access: DirectoryAccess,
        subtree: impl FnOnce(&B, &[u8]) -> io::Result<B>,
    ) -> io::Result<Self>
    where
        B: Clone,
    {
        let (root, relative) = self.resolve_entry(from.as_bytes())?;
        if access == DirectoryAccess::ReadWrite && root.access == DirectoryAccess::ReadOnly {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        let mut result = Self::default();
        result.insert(to, subtree(&root.backing, relative)?, access)?;
        let target_prefix = to.trim_end_matches('/');
        let mut guest_path_buffer = String::new();
        for (suffix, child) in self.descendants(from) {
            guest_path_buffer.clear();
            guest_path_buffer.reserve(target_prefix.len() + 1 + suffix.len());
            guest_path_buffer.push_str(target_prefix);
            guest_path_buffer.push('/');
            guest_path_buffer.push_str(suffix);
            let child_access = if access == DirectoryAccess::ReadOnly {
                access
            } else {
                child.access
            };
            result.insert(&guest_path_buffer, child.backing.clone(), child_access)?;
        }
        Ok(result)
    }

    pub fn descendants<'a>(
        &'a self,
        from: &'a str,
    ) -> impl Iterator<Item = (&'a str, &'a DirectoryMapping<B>)> + 'a {
        let mount_prefix = from.trim_end_matches('/');
        let first_candidate_index = self
            .0
            .partition_point(|(mount_name, _)| mount_name.as_str() < mount_prefix);
        self.0[first_candidate_index..]
            .iter()
            .take_while(move |(mount_name, _)| mount_name.starts_with(mount_prefix))
            .filter_map(move |(mount_name, child_mapping)| {
                let relative_mount_suffix =
                    mount_name.strip_prefix(mount_prefix)?.strip_prefix('/')?;
                (!relative_mount_suffix.is_empty())
                    .then_some((relative_mount_suffix, child_mapping))
            })
    }

    pub fn entries(&self) -> impl Iterator<Item = (&str, &DirectoryMapping<B>)> {
        self.0.iter().map(|(guest, item)| (guest.as_str(), item))
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn resolve_file<'path>(
        &self,
        path: &'path [u8],
    ) -> io::Result<(&DirectoryMapping<B>, &'path [u8])> {
        let (mapping, relative) = self.resolve_entry(path)?;
        if relative.is_empty() {
            return Err(io::ErrorKind::IsADirectory.into());
        }
        Ok((mapping, relative))
    }

    /// An empty suffix selects the root of the issued directory.
    pub fn resolve_entry<'path>(
        &self,
        guest_path_bytes: &'path [u8],
    ) -> io::Result<(&DirectoryMapping<B>, &'path [u8])> {
        let guest_path_text =
            std::str::from_utf8(guest_path_bytes).map_err(|_| io::ErrorKind::InvalidInput)?;
        let relative_guest_path = guest_path_text
            .strip_prefix('/')
            .ok_or(io::ErrorKind::InvalidInput)?;
        if !relative_guest_path.is_empty() && !valid_components(relative_guest_path) {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        if let Some(mapping) = self.get(guest_path_text) {
            return Ok((mapping, &[]));
        }
        for (separator_byte_index, _) in guest_path_text.rmatch_indices('/') {
            let mount_path = if separator_byte_index == 0 {
                "/"
            } else {
                &guest_path_text[..separator_byte_index]
            };
            if let Some(mapping) = self.get(mount_path) {
                return Ok((
                    mapping,
                    &guest_path_text.as_bytes()[separator_byte_index + 1..],
                ));
            }
        }
        Err(io::ErrorKind::PermissionDenied.into())
    }
}

impl<B> DirectoryMapping<B> {
    pub fn backing(&self) -> &B {
        &self.backing
    }

    pub fn access(&self) -> DirectoryAccess {
        self.access
    }
}

impl DirectoryMapping {
    /// Hand the matching-host filesystem adapter a retained parent and one leaf.
    /// The adapter must enforce this mapping's access and avoid following the leaf.
    #[cfg(any(unix, windows))]
    pub fn bound_parent<'a>(&self, relative: &'a [u8]) -> io::Result<(std::fs::File, &'a str)> {
        self.backing.bound_parent(relative)
    }

    pub fn open_read(&self, relative: &[u8]) -> io::Result<std::fs::File> {
        self.backing.open_read(relative)
    }

    pub fn resolve_regular_file_path(
        &self,
        relative: &[u8],
    ) -> io::Result<(std::fs::File, std::path::PathBuf)> {
        self.backing.resolve_regular_file_path(relative)
    }

    pub fn is_directory(&self, relative: &[u8]) -> io::Result<bool> {
        self.backing.is_directory(relative)
    }

    pub fn subtree(&self, relative: &[u8]) -> io::Result<BoundDirectory> {
        self.backing.subtree(relative)
    }
    pub fn create_dir(&self, relative: &[u8]) -> io::Result<()> {
        self.require_write()?;
        self.backing.create_dir(relative)
    }

    pub fn open_write(&self, relative: &[u8]) -> io::Result<std::fs::File> {
        self.require_write()?;
        self.backing.open_write(relative)
    }

    fn require_write(&self) -> io::Result<()> {
        if self.access == DirectoryAccess::ReadOnly {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        Ok(())
    }
}

pub(super) fn valid_components(spelling: &str) -> bool {
    !spelling.as_bytes().contains(&0)
        && !spelling.contains('\\')
        && spelling.split('/').all(|part| {
            !part.is_empty()
                && part != "."
                && part != ".."
                && (!cfg!(windows) || !part.contains(':'))
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{
        fs,
        io::{Read, Write},
    };

    #[test]
    fn a_read_only_subtree_preserves_nested_mounts_and_attenuates_every_entry() {
        let mut incoming = DirectoryMappings::default();
        incoming
            .insert("/", "source", DirectoryAccess::ReadWrite)
            .unwrap();
        incoming
            .insert("/sdk/headers", "headers", DirectoryAccess::ReadWrite)
            .unwrap();
        incoming
            .insert("/sdk/bin", "tools", DirectoryAccess::ReadOnly)
            .unwrap();
        incoming
            .insert("/sdk-next", "sibling", DirectoryAccess::ReadWrite)
            .unwrap();
        let child = incoming
            .remount("/sdk", "/", DirectoryAccess::ReadOnly, |root, relative| {
                assert_eq!(relative, b"sdk");
                Ok(*root)
            })
            .unwrap();
        assert_eq!(child.entries().count(), 3);
        for (path, label) in [
            ("/root", "source"),
            ("/headers/name", "headers"),
            ("/bin/tool", "tools"),
        ] {
            let (mapping, _) = child.resolve_file(path.as_bytes()).unwrap();
            assert_eq!(mapping.access(), DirectoryAccess::ReadOnly);
            assert_eq!(*mapping.backing(), label);
        }
        let same_root = child
            .remount("/", "/again", DirectoryAccess::ReadOnly, |root, tail| {
                assert!(tail.is_empty());
                Ok(*root)
            })
            .unwrap();
        assert_eq!(same_root.entries().count(), 3);
        assert_eq!(
            *same_root.resolve_entry(b"/again/bin").unwrap().0.backing(),
            "tools"
        );
    }

    #[test]
    fn nested_directory_owns_the_path_even_if_only_the_parent_contains_the_file() {
        let temp =
            crate::temporary_directory::TemporaryDirectory::create("mapped-directories", false)
                .unwrap();
        let parent = temp.path().join("parent");
        let child = temp.path().join("child");
        fs::create_dir_all(parent.join("sdk")).unwrap();
        fs::create_dir(&child).unwrap();
        fs::write(parent.join("sdk/parent-only"), b"wrong").unwrap();
        let mut mounts = DirectoryMappings::default();
        mounts
            .grant(&parent, "/", DirectoryAccess::ReadWrite)
            .unwrap();
        mounts
            .grant(&child, "/sdk", DirectoryAccess::ReadOnly)
            .unwrap();
        let (nested, path) = mounts.resolve_file(b"/sdk/parent-only").unwrap();
        assert_eq!(
            nested.open_read(path).unwrap_err().kind(),
            io::ErrorKind::NotFound
        );
        assert_eq!(
            nested.open_write(path).unwrap_err().kind(),
            io::ErrorKind::PermissionDenied
        );
        fs::write(child.join("config"), b"first").unwrap();
        let (nested, path) = mounts.resolve_file(b"/sdk/config").unwrap();
        fs::write(child.join("config"), b"second").unwrap();
        let mut text = String::new();
        nested
            .open_read(path)
            .unwrap()
            .read_to_string(&mut text)
            .unwrap();
        assert_eq!(text, "second");
        let (writable, path) = mounts.resolve_file(b"/file").unwrap();
        writable
            .open_write(path)
            .unwrap()
            .write_all(b"first")
            .unwrap();
        writable
            .open_write(path)
            .unwrap()
            .write_all(b"two")
            .unwrap();
        assert_eq!(fs::read(parent.join("file")).unwrap(), b"two");
        assert!(mounts.resolve_file(b"/sdk/../file").is_err());
    }
}
