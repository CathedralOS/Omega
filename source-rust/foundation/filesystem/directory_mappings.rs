// Sorted guest-path mount table (`DirectoryMappings`) for `filesystem`, where
// the most specific mount owns its entire subtree including missing files.

use crate::bound_directory::BoundDirectory;
use std::io;
use std::path::Path;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DirectoryAccess {
    ReadOnly,
    ReadWrite,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectoryMappings<B = BoundDirectory>(
    Vec<(String, DirectoryMapping<B>)>, // Always sorted lexicographically by canonical guest path (`/`-prefixed, no trailing `/` except `/`).
);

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
        match search_sorted_by(&self.0, |(existing, _)| existing.as_str().cmp(guest)) {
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
        for (suffix, child) in self.descendants(from) {
            let mut guest_path = String::with_capacity(target_prefix.len() + 1 + suffix.len());
            guest_path.push_str(target_prefix);
            guest_path.push('/');
            guest_path.push_str(suffix);
            let child_access = if access == DirectoryAccess::ReadOnly {
                access
            } else {
                child.access
            };
            // `descendants` yields entries in sorted guest-path order and
            // prepending a fixed `target_prefix` preserves that order, so we
            // can push directly without re-sorting.
            debug_assert!(
                result
                    .0
                    .last()
                    .is_none_or(|(previous, _)| previous.as_str() < guest_path.as_str())
            );
            result.0.push((
                guest_path,
                DirectoryMapping {
                    backing: child.backing.clone(),
                    access: child_access,
                },
            ));
        }
        Ok(result)
    }

    pub fn descendants<'a>(
        &'a self,
        from: &'a str,
    ) -> impl Iterator<Item = (&'a str, &'a DirectoryMapping<B>)> + 'a {
        let mount_prefix = from.trim_end_matches('/');
        let first_candidate_index = if mount_prefix.is_empty() {
            0
        } else {
            first_sorted_index_by(&self.0, |(mount_name, _)| {
                mount_name.as_str() < mount_prefix
            })
        };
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
        // Fast path: check the lexicographic predecessor of `guest_path_text`.
        // When it is a sibling prefix like `/sdk-next` (because ASCII `'-'`
        // 0x2D sorts before `'/'` 0x2F, placing `/sdk-next` between `/sdk` and
        // `/sdk/headers`), fall back to walking ancestor `/` boundaries.
        let mut upper_bound = first_sorted_index_by(&self.0, |(existing, _)| {
            existing.as_str() <= guest_path_text
        });
        if upper_bound == 0 {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        let (candidate_mount, candidate_mapping) = &self.0[upper_bound - 1];
        if candidate_mount == guest_path_text {
            return Ok((candidate_mapping, &[]));
        }
        if candidate_mount == "/" {
            return Ok((candidate_mapping, &guest_path_text.as_bytes()[1..]));
        }
        if let Some(suffix) = guest_path_text
            .strip_prefix(candidate_mount.as_str())
            .and_then(|rest| rest.strip_prefix('/'))
        {
            return Ok((candidate_mapping, suffix.as_bytes()));
        }
        if upper_bound == 1 {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        upper_bound -= 1;
        for (separator_byte_index, _) in guest_path_text.rmatch_indices('/') {
            let mount_path = if separator_byte_index == 0 {
                "/"
            } else {
                &guest_path_text[..separator_byte_index]
            };
            match search_sorted_by(&self.0[..upper_bound], |(existing, _)| {
                existing.as_str().cmp(mount_path)
            }) {
                Ok(mount_index) => {
                    return Ok((
                        &self.0[mount_index].1,
                        &guest_path_text.as_bytes()[separator_byte_index + 1..],
                    ));
                }
                Err(next_upper_bound) => {
                    upper_bound = next_upper_bound;
                    if upper_bound == 0 {
                        break;
                    }
                }
            }
        }
        Err(io::ErrorKind::PermissionDenied.into())
    }
}

// Check endpoints before binary search because mount tables are typically
// small and lookups frequently hit the root mount or the last entry.
#[inline]
fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

#[inline]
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

// Rejects empty segments, `.`, `..`, NUL, `\`, and (on Windows) `:` so neither
// drive prefixes nor NTFS alternate data streams can sneak into relative paths.
pub(super) fn valid_components(spelling: &str) -> bool {
    let bytes = spelling.as_bytes();
    let mut segment_start = 0usize;
    for (byte_index, &byte) in bytes.iter().enumerate() {
        if byte == 0 || byte == b'\\' || (cfg!(windows) && byte == b':') {
            return false;
        }
        if byte == b'/' {
            let segment = &bytes[segment_start..byte_index];
            if segment.is_empty() || segment == b"." || segment == b".." {
                return false;
            }
            segment_start = byte_index + 1;
        }
    }
    let last_segment = &bytes[segment_start..];
    !last_segment.is_empty() && last_segment != b"." && last_segment != b".."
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
        let temporary_directory =
            crate::temporary_directory::TemporaryDirectory::create("mapped-directories", false)
                .unwrap();
        let parent = temporary_directory.path().join("parent");
        let child = temporary_directory.path().join("child");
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

    #[test]
    fn resolve_entry_and_valid_components_cover_single_and_multi_mount_boundaries() {
        let mut single_root = DirectoryMappings::default();
        single_root
            .insert("/", "root", DirectoryAccess::ReadOnly)
            .unwrap();
        assert_eq!(single_root.resolve_entry(b"/").unwrap().1, b"");
        assert_eq!(single_root.resolve_entry(b"/a/b/c").unwrap().1, b"a/b/c");

        let mut single_subdir = DirectoryMappings::default();
        single_subdir
            .insert("/sdk", "sdk", DirectoryAccess::ReadOnly)
            .unwrap();
        assert_eq!(single_subdir.resolve_entry(b"/sdk").unwrap().1, b"");
        assert_eq!(
            single_subdir.resolve_entry(b"/sdk/inc/a.h").unwrap().1,
            b"inc/a.h"
        );
        assert_eq!(
            single_subdir
                .resolve_entry(b"/sdk-next/a.h")
                .unwrap_err()
                .kind(),
            io::ErrorKind::PermissionDenied
        );
        assert_eq!(
            single_subdir.resolve_entry(b"/other").unwrap_err().kind(),
            io::ErrorKind::PermissionDenied
        );

        assert!(!valid_components(""));
        assert!(!valid_components("."));
        assert!(!valid_components(".."));
        assert!(!valid_components("a//b"));
        assert!(!valid_components("a/./b"));
        assert!(!valid_components("a/../b"));
        assert!(!valid_components("a\\b"));
        assert!(!valid_components("a\0b"));
        assert!(valid_components("a/b/c"));

        // Multi-mount predecessor fast path and hyphenated-sibling fallback (`'-' < '/'`).
        let mut multi = DirectoryMappings::default();
        multi
            .insert("/", "root", DirectoryAccess::ReadOnly)
            .unwrap();
        multi
            .insert("/sdk", "sdk", DirectoryAccess::ReadOnly)
            .unwrap();
        multi
            .insert("/sdk-next", "sibling", DirectoryAccess::ReadOnly)
            .unwrap();
        multi
            .insert("/sdk/headers", "headers", DirectoryAccess::ReadOnly)
            .unwrap();
        assert_eq!(
            multi.resolve_entry(b"/sdk/headers/a.h").unwrap(),
            (&multi.0[3].1, &b"a.h"[..])
        );
        assert_eq!(
            multi.resolve_entry(b"/sdk/a/b").unwrap(),
            (&multi.0[1].1, &b"a/b"[..])
        );
        assert_eq!(
            multi.resolve_entry(b"/sdk-next/x").unwrap(),
            (&multi.0[2].1, &b"x"[..])
        );
        assert_eq!(
            multi.resolve_entry(b"/top").unwrap(),
            (&multi.0[0].1, &b"top"[..])
        );
    }
}
