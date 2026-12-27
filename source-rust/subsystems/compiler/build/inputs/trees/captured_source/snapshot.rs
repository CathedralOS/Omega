// Non-following path lookup, bounded byte reads, inert symlink inspection, and
// direct-child directory listing over a `CapturedBuildSourceInput`.

use super::{CapturedBuildSourceInput, CapturedSourceEntry};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceSnapshotEntry<'storage> {
    Directory,
    File(&'storage [u8]),
    Symlink(&'storage [u8]),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceSnapshotMetadata {
    Directory,
    File { byte_length: u64 },
    Symlink { target_byte_length: u64 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceSnapshotError {
    InvalidPath,
    NotFound,
    NotDirectory,
    SymlinkTraversal,
    NotFile,
    NotSymlink,
    InvalidRange,
}

fn snapshot_entry(entry: &CapturedSourceEntry) -> SourceSnapshotEntry<'_> {
    match entry {
        CapturedSourceEntry::Directory => SourceSnapshotEntry::Directory,
        CapturedSourceEntry::File { bytes, .. } => SourceSnapshotEntry::File(bytes),
        CapturedSourceEntry::Symlink { target, .. } => SourceSnapshotEntry::Symlink(target),
    }
}

impl CapturedBuildSourceInput {
    pub fn lookup(&self, path: &[u8]) -> Result<SourceSnapshotEntry<'_>, SourceSnapshotError> {
        self.entry_at(path).map(snapshot_entry)
    }

    fn entry_at(&self, path: &[u8]) -> Result<&CapturedSourceEntry, SourceSnapshotError> {
        if !crate::filesystem_authority::source_snapshot_path_is_canonical(path, true) {
            return Err(SourceSnapshotError::InvalidPath);
        }
        if path.is_empty() {
            return Ok(&CapturedSourceEntry::Directory);
        }
        if let Some(entry) = self.retained_entry(path) {
            return Ok(entry);
        }
        for (byte_index, byte) in path.iter().enumerate() {
            if *byte == b'/' {
                match self.retained_entry(&path[..byte_index]) {
                    Some(CapturedSourceEntry::Directory) => {}
                    Some(CapturedSourceEntry::Symlink { .. }) => {
                        return Err(SourceSnapshotError::SymlinkTraversal);
                    }
                    Some(CapturedSourceEntry::File { .. }) => {
                        return Err(SourceSnapshotError::NotDirectory);
                    }
                    None => return Err(SourceSnapshotError::NotFound),
                }
            }
        }
        Err(SourceSnapshotError::NotFound)
    }

    pub fn metadata(&self, path: &[u8]) -> Result<SourceSnapshotMetadata, SourceSnapshotError> {
        Ok(match self.lookup(path)? {
            SourceSnapshotEntry::Directory => SourceSnapshotMetadata::Directory,
            SourceSnapshotEntry::File(bytes) => SourceSnapshotMetadata::File {
                byte_length: bytes.len() as u64,
            },
            SourceSnapshotEntry::Symlink(target) => SourceSnapshotMetadata::Symlink {
                target_byte_length: target.len() as u64,
            },
        })
    }

    /// Open the retained backing so independent readers can share its bytes.
    pub fn open_file(
        &self,
        path: &[u8],
    ) -> Result<&platform_custody::source_slab::SlabBytes, SourceSnapshotError> {
        match self.entry_at(path)? {
            CapturedSourceEntry::File { bytes, .. } => Ok(bytes),
            CapturedSourceEntry::Directory => Err(SourceSnapshotError::NotFile),
            CapturedSourceEntry::Symlink { .. } => Err(SourceSnapshotError::SymlinkTraversal),
        }
    }

    pub fn read(&self, path: &[u8], offset: u64, count: u64) -> Result<&[u8], SourceSnapshotError> {
        let bytes = self.open_file(path)?;
        offset
            .checked_add(count)
            .ok_or(SourceSnapshotError::InvalidRange)?;
        let offset = usize::try_from(offset).map_err(|_| SourceSnapshotError::InvalidRange)?;
        if offset > bytes.len() {
            return Err(SourceSnapshotError::InvalidRange);
        }
        let count = usize::try_from(count)
            .unwrap_or(usize::MAX)
            .min(bytes.len() - offset);
        Ok(&bytes[offset..offset + count])
    }

    pub fn read_link(&self, path: &[u8]) -> Result<&[u8], SourceSnapshotError> {
        match self.lookup(path)? {
            SourceSnapshotEntry::Symlink(target) => Ok(target),
            SourceSnapshotEntry::Directory | SourceSnapshotEntry::File(_) => {
                Err(SourceSnapshotError::NotSymlink)
            }
        }
    }

    pub fn list(
        &self,
        path: &[u8],
    ) -> Result<Vec<(&[u8], SourceSnapshotEntry<'_>)>, SourceSnapshotError> {
        if self.lookup(path)? != SourceSnapshotEntry::Directory {
            return Err(SourceSnapshotError::NotDirectory);
        }
        let mut children = Vec::new();
        if path.is_empty() {
            for (member, entry) in self.retained_entries() {
                if !member.is_empty() && !member.contains(&b'/') {
                    children.push((member, snapshot_entry(entry)));
                }
            }
            return Ok(children);
        }
        let prefix_len = path.len();
        // In unsigned byte order, `'-'` (0x2D) and `'.'` (0x2E) sort before `'/'`
        // (0x2F), so sibling entries like `dir-a` or `dir.b` sit between `dir`
        // and `dir/...` and must be skipped before scanning direct children.
        let start = first_sorted_index_by(&self.entries, |(member, _)| {
            let member = member.as_slice();
            match member.get(..prefix_len) {
                Some(head) => match head.cmp(path) {
                    std::cmp::Ordering::Less => true,
                    std::cmp::Ordering::Greater => false,
                    std::cmp::Ordering::Equal => {
                        member.get(prefix_len).is_none_or(|&byte| byte < b'/')
                    }
                },
                None => member < path,
            }
        });
        for (member, entry) in &self.entries[start..] {
            let member = member.as_slice();
            let Some(rest) = member.strip_prefix(path) else {
                break;
            };
            let Some(suffix) = rest.strip_prefix(b"/") else {
                break;
            };
            if !suffix.is_empty() && !suffix.contains(&b'/') {
                children.push((suffix, snapshot_entry(entry)));
            }
        }
        Ok(children)
    }
}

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
