// Target-specific `struct stat` and directory entry (`getdents64`,
// `getdirentries64`) serializers for `private_filesystem`.
use super::*;

impl PrivateLinuxFilesystem {
    pub(super) fn stat(&self, node: NodeId, buffer: &mut [u8]) -> Result<(), i64> {
        let entry = self.node(node)?;
        let (kind, size, links) = match &entry.contents {
            Contents::File(bytes) => (S_IFREG, bytes.len() as i64, entry.links),
            Contents::Directory { entries, .. } => {
                let subdirectories = entries
                    .iter()
                    .filter(|(_, child)| self.is_directory(*child))
                    .count() as u64;
                (
                    S_IFDIR,
                    (entries.len() as i64 + 2) * DIRECTORY_ENTRY_SIZE,
                    2 + subdirectories,
                )
            }
            Contents::Symlink(target) => (S_IFLNK, target.len() as i64, entry.links),
        };
        let blocks = match &entry.contents {
            Contents::File(bytes) => (bytes.len() as u64).div_ceil(PAGE) * (PAGE / 512),
            Contents::Directory { .. } | Contents::Symlink(_) => 0,
        };
        let mode = kind | entry.permissions;
        let inode = node as u64 + 1;
        if buffer.len() < self.metadata_extent() {
            return Err(EINVAL);
        }
        buffer.fill(0);
        let mut put = |offset: usize, bytes: &[u8]| {
            buffer[offset..offset + bytes.len()].copy_from_slice(bytes);
        };
        // @Volatile: byte offsets below must match target `struct stat` ABI
        // layouts (Linux arm64: 128B, Linux x86-64: 144B, Darwin LP64: 144B).
        match self.abi {
            PrivatePosixAbi::LinuxArm64 => {
                put(8, &inode.to_le_bytes());
                put(16, &mode.to_le_bytes());
                put(20, &(links as u32).to_le_bytes());
                put(24, &entry.uid.to_le_bytes());
                put(28, &entry.gid.to_le_bytes());
                put(48, &size.to_le_bytes());
                put(56, &(PAGE as i32).to_le_bytes());
                put(64, &(blocks as i64).to_le_bytes());
                for (offset, time) in [
                    (72, entry.accessed),
                    (88, entry.modified),
                    (104, entry.changed),
                ] {
                    put(offset, &time.seconds.to_le_bytes());
                    put(offset + 8, &time.nanoseconds.to_le_bytes());
                }
            }
            PrivatePosixAbi::LinuxX64 => {
                put(8, &inode.to_le_bytes());
                put(16, &links.to_le_bytes());
                put(24, &mode.to_le_bytes());
                put(28, &entry.uid.to_le_bytes());
                put(32, &entry.gid.to_le_bytes());
                put(48, &size.to_le_bytes());
                put(56, &(PAGE as i64).to_le_bytes());
                put(64, &(blocks as i64).to_le_bytes());
                for (offset, time) in [
                    (72, entry.accessed),
                    (88, entry.modified),
                    (104, entry.changed),
                ] {
                    put(offset, &time.seconds.to_le_bytes());
                    put(offset + 8, &time.nanoseconds.to_le_bytes());
                }
            }
            PrivatePosixAbi::DarwinArm64 => {
                // DarwinStatRecord (144 bytes, LP64).
                put(4, &(mode as u16).to_le_bytes());
                put(6, &(links as u16).to_le_bytes());
                put(8, &inode.to_le_bytes());
                put(16, &entry.uid.to_le_bytes());
                put(20, &entry.gid.to_le_bytes());
                for (offset, time) in [
                    (32, entry.accessed),
                    (48, entry.modified),
                    (64, entry.changed),
                    (80, entry.changed),
                ] {
                    put(offset, &time.seconds.to_le_bytes());
                    put(offset + 8, &time.nanoseconds.to_le_bytes());
                }
                put(96, &size.to_le_bytes());
                put(104, &(blocks as i64).to_le_bytes());
                put(112, &(PAGE as i32).to_le_bytes());
            }
        }
        Ok(())
    }

    // Emit `linux_dirent64` records from the description's position: `.` and
    // `..` first, then sorted entries. Stop before overflowing `buffer`; if not
    // even one record fits, report `EINVAL`.
    pub(super) fn getdents64(&mut self, guest: i32, buffer: &mut [u8]) -> Result<i64, i64> {
        let description = self.description_of(guest)?;
        let open = self.descriptions[description].as_ref().ok_or(EBADF)?;
        if !open.readable {
            return Err(EBADF);
        }
        let (node, mut position) = (
            open.node,
            usize::try_from(open.offset).unwrap_or(usize::MAX),
        );
        let Contents::Directory { parent, entries } = &self.node(node)?.contents else {
            return Err(ENOTDIR);
        };
        let mut written = 0usize;
        loop {
            let (name, child): (&[u8], NodeId) = match position {
                0 => (b".", node),
                1 => (b"..", *parent),
                index => match entries.get(index - 2) {
                    Some((name, child)) => (name, *child),
                    None => break,
                },
            };
            let length = (19 + name.len() + 1).next_multiple_of(8);
            if written.saturating_add(length) > buffer.len() {
                if written == 0 {
                    return Err(EINVAL);
                }
                break;
            }
            let next_position = position.checked_add(1).ok_or(EINVAL)?;
            let next_offset = i64::try_from(next_position).map_err(|_| EINVAL)?;
            let kind: u8 = match self.node(child).map(|entry| &entry.contents) {
                Ok(Contents::Directory { .. }) => 4,
                Ok(Contents::Symlink(_)) => 10,
                _ => 8,
            };
            let record = &mut buffer[written..written + length];
            record.fill(0);
            record[0..8].copy_from_slice(&(child as u64 + 1).to_le_bytes());
            record[8..16].copy_from_slice(&next_offset.to_le_bytes());
            record[16..18].copy_from_slice(&(length as u16).to_le_bytes());
            record[18] = kind;
            record[19..19 + name.len()].copy_from_slice(name);
            written += length;
            position = next_position;
        }
        self.description_mut(description)?.offset = position as u64;
        Ok(written as i64)
    }

    /// Emit Darwin 64-bit `struct dirent` records for `___getdirentries64`,
    /// returning `(bytes_written, updated_position)`.
    pub fn getdirentries64(&mut self, guest: i32, buffer: &mut [u8]) -> Result<(i64, i64), i64> {
        let description = self.description_of(guest)?;
        let open = self.descriptions[description].as_ref().ok_or(EBADF)?;
        if !open.readable {
            return Err(EBADF);
        }
        let (node, mut position) = (
            open.node,
            usize::try_from(open.offset).unwrap_or(usize::MAX),
        );
        let Contents::Directory { parent, entries } = &self.node(node)?.contents else {
            return Err(ENOTDIR);
        };
        let mut written = 0usize;
        loop {
            let (name, child): (&[u8], NodeId) = match position {
                0 => (b".", node),
                1 => (b"..", *parent),
                index => match entries.get(index - 2) {
                    Some((name, child)) => (name, *child),
                    None => break,
                },
            };
            let length = (21 + name.len() + 1).next_multiple_of(8);
            if written.saturating_add(length) > buffer.len() {
                if written == 0 {
                    return Err(EINVAL);
                }
                break;
            }
            let next_position = position.checked_add(1).ok_or(EINVAL)?;
            let next_offset = u64::try_from(next_position).map_err(|_| EINVAL)?;
            let kind: u8 = match self.node(child).map(|entry| &entry.contents) {
                Ok(Contents::Directory { .. }) => 4,
                Ok(Contents::Symlink(_)) => 10,
                _ => 8,
            };
            let record = &mut buffer[written..written + length];
            record.fill(0);
            record[0..8].copy_from_slice(&(child as u64 + 1).to_le_bytes());
            record[8..16].copy_from_slice(&next_offset.to_le_bytes());
            record[16..18].copy_from_slice(&(length as u16).to_le_bytes());
            record[18..20].copy_from_slice(&(name.len() as u16).to_le_bytes());
            record[20] = kind;
            record[21..21 + name.len()].copy_from_slice(name);
            written += length;
            position = next_position;
        }
        self.description_mut(description)?.offset = position as u64;
        let reported_position = i64::try_from(position).unwrap_or(i64::MAX);
        Ok((written as i64, reported_position))
    }
}
