// File, directory, link, permission, timestamp, and `flock` syscall
// implementations for `private_filesystem`.
use super::{paths::FinalSymlink, *};

impl PrivateLinuxFilesystem {
    pub(super) fn has_free_guest_slot(&self) -> bool {
        self.guests.len() < DESCRIPTOR_LIMIT
            || self.guests.iter().any(|guest| matches!(guest, Guest::Free))
    }

    pub(super) fn allocate_guest(&mut self, description: usize) -> Result<i64, i64> {
        let index = match self
            .guests
            .iter()
            .position(|guest| matches!(guest, Guest::Free))
        {
            Some(index) => index,
            None if self.guests.len() < DESCRIPTOR_LIMIT => {
                self.guests.push(Guest::Free);
                self.guests.len() - 1
            }
            None => {
                self.close_description(description);
                return Err(EMFILE);
            }
        };
        self.guests[index] = Guest::Open(description);
        Ok(index as i64)
    }

    pub(super) fn open_description(
        &mut self,
        node: NodeId,
        readable: bool,
        writable: bool,
        append: bool,
    ) -> Result<i64, i64> {
        self.node_mut(node)?.descriptions += 1;
        let description = Description {
            node,
            readable,
            writable,
            append,
            offset: 0,
            references: 1,
        };
        let index = if let Some(free) = self.free_descriptions.pop() {
            self.descriptions[free] = Some(description);
            free
        } else {
            self.descriptions.push(Some(description));
            self.descriptions.len() - 1
        };
        self.allocate_guest(index)
    }

    pub(super) fn close_description(&mut self, description: usize) {
        let Some(open) = self
            .descriptions
            .get_mut(description)
            .and_then(Option::as_mut)
        else {
            return;
        };
        open.references -= 1;
        if open.references != 0 {
            return;
        }
        let node = open.node;
        self.descriptions[description] = None;
        self.free_descriptions.push(description);
        if let Ok(entry) = self.node_mut(node) {
            entry.descriptions -= 1;
            if let Some((_, holders)) = &mut entry.flock {
                holders.retain(|holder| *holder != description);
                if holders.is_empty() {
                    entry.flock = None;
                }
            }
        }
        self.release(node);
    }

    pub(super) fn close_guest(&mut self, guest: i32) -> Result<(), i64> {
        let index = usize::try_from(guest).map_err(|_| EBADF)?;
        match self.guests.get(index) {
            Some(Guest::ModeledStandard) => {
                self.guests[index] = Guest::Free;
                Ok(())
            }
            Some(Guest::Open(description)) => {
                let description = *description;
                self.guests[index] = Guest::Free;
                self.close_description(description);
                Ok(())
            }
            _ => Err(EBADF),
        }
    }

    pub(super) fn openat(
        &mut self,
        at: i32,
        path: &[u8],
        flags: i64,
        mode: i64,
    ) -> Result<i64, i64> {
        // @Volatile: `O_DIRECTORY` and `O_NOFOLLOW` bit positions differ
        // between Linux arm64 and Linux x86-64 (Darwin flags are translated to
        // Linux x86-64 bits by `darwin_open_flags`).
        let (directory_flag, nofollow_flag) = match self.abi {
            PrivatePosixAbi::LinuxArm64 => (0o40000, 0o100000),
            PrivatePosixAbi::LinuxX64 | PrivatePosixAbi::DarwinArm64 => (0o200000, 0o400000),
        };
        let access = flags & O_ACCMODE;
        if access == O_ACCMODE {
            return Err(EINVAL);
        }
        let readable = access != O_WRONLY;
        let writable = access == O_WRONLY || access == O_RDWR;
        let create = flags & O_CREAT != 0;
        let exclusive = create && flags & O_EXCL != 0;
        let final_symlink = if flags & nofollow_flag == 0 && !exclusive {
            FinalSymlink::Follow
        } else {
            FinalSymlink::NoFollow
        };
        let lookup = self.lookup(at, path, final_symlink)?;
        let node = match lookup.node {
            Some(node) => {
                if exclusive {
                    return Err(EEXIST);
                }
                node
            }
            None if create => {
                if lookup.trailing_slash {
                    return Err(EISDIR);
                }
                if flags & directory_flag != 0 {
                    return Err(ENOTDIR);
                }
                self.creatable(&lookup)?;
                if !self.has_free_guest_slot() {
                    return Err(EMFILE);
                }
                self.can_insert_node()?;
                self.can_link_entry(lookup.parent, &lookup.name)?;
                let permissions = (mode as u32) & 0o7777 & !UMASK;
                let node = self.insert_node(Contents::File(Vec::new()), permissions)?;
                self.link_entry(lookup.parent, &lookup.name, node)?;
                return self.open_description(node, readable, writable, flags & O_APPEND != 0);
            }
            None => return Err(ENOENT),
        };
        match self.node(node)?.contents {
            Contents::Symlink(_) => return Err(ELOOP),
            Contents::Directory { .. } => {
                if writable || create || flags & O_TRUNC != 0 {
                    return Err(EISDIR);
                }
            }
            Contents::File(_) => {
                if lookup.trailing_slash || flags & directory_flag != 0 {
                    return Err(ENOTDIR);
                }
            }
        }
        if (readable && !self.permits(node, 4)) || (writable && !self.permits(node, 2)) {
            return Err(EACCES);
        }
        if !self.has_free_guest_slot() {
            return Err(EMFILE);
        }
        if writable && flags & O_TRUNC != 0 {
            self.resize(node, 0)?;
        }
        self.open_description(node, readable, writable, flags & O_APPEND != 0)
    }

    pub(super) fn resize(&mut self, node: NodeId, length: usize) -> Result<(), i64> {
        let stored = self.stored;
        let entry = self.node_mut(node)?;
        let Contents::File(bytes) = &mut entry.contents else {
            return Err(EINVAL);
        };
        if length > CAPACITY {
            return Err(EFBIG);
        }
        let grown = stored
            .checked_sub(bytes.len())
            .and_then(|base| base.checked_add(length))
            .ok_or(EFBIG)?;
        if grown > CAPACITY {
            return Err(ENOSPC);
        }
        bytes.resize(length, 0);
        let now = now();
        entry.modified = now;
        entry.changed = now;
        self.stored = grown;
        Ok(())
    }

    pub(super) fn lseek(&mut self, guest: i32, offset: i64, whence: i64) -> Result<i64, i64> {
        let description = self.description_of(guest)?;
        let open = self.descriptions[description].as_ref().ok_or(EBADF)?;
        let (node, current) = (open.node, open.offset as i64);
        let end = match &self.node(node)?.contents {
            Contents::File(bytes) => bytes.len() as i64,
            Contents::Directory { .. } | Contents::Symlink(_) => 0,
        };
        let base = match whence {
            0 => 0,
            1 => current,
            2 => end,
            _ => return Err(EINVAL),
        };
        let next = base
            .checked_add(offset)
            .filter(|next| *next >= 0)
            .ok_or(EINVAL)?;
        self.description_mut(description)?.offset = next as u64;
        Ok(next)
    }

    pub(super) fn transfer_in(
        &mut self,
        guest: i32,
        buffer: &mut [u8],
        at: Option<u64>,
    ) -> Result<i64, i64> {
        let description = self.description_of(guest)?;
        let open = self.descriptions[description].as_ref().ok_or(EBADF)?;
        if !open.readable {
            return Err(EBADF);
        }
        let (node, offset) = (open.node, at.unwrap_or(open.offset));
        let now = now();
        let entry = self.node_mut(node)?;
        let Contents::File(bytes) = &entry.contents else {
            return Err(EISDIR);
        };
        let start = usize::try_from(offset)
            .unwrap_or(usize::MAX)
            .min(bytes.len());
        let count = (bytes.len() - start).min(buffer.len());
        buffer[..count].copy_from_slice(&bytes[start..start + count]);
        entry.accessed = now;
        if at.is_none() {
            self.description_mut(description)?.offset = offset.saturating_add(count as u64);
        }
        Ok(count as i64)
    }

    pub(super) fn transfer_out(
        &mut self,
        guest: i32,
        input: &[u8],
        at: Option<u64>,
    ) -> Result<i64, i64> {
        let description = self.description_of(guest)?;
        let open = self.descriptions[description].as_ref().ok_or(EBADF)?;
        if !open.writable {
            return Err(EBADF);
        }
        let (node, append, offset) = (open.node, open.append, open.offset);
        let length = match &self.node(node)?.contents {
            Contents::File(bytes) => bytes.len(),
            Contents::Directory { .. } | Contents::Symlink(_) => return Err(EISDIR),
        };
        // Like Linux, an append-mode description writes at the end even for
        // a positioned write.
        let start = if append {
            length
        } else {
            usize::try_from(at.unwrap_or(offset)).map_err(|_| EFBIG)?
        };
        if input.is_empty() {
            return Ok(0);
        }
        let end = start.checked_add(input.len()).ok_or(EFBIG)?;
        if end > length {
            self.resize(node, end)?;
        }
        let now = now();
        let entry = self.node_mut(node)?;
        if let Contents::File(bytes) = &mut entry.contents {
            bytes[start..end].copy_from_slice(input);
        }
        entry.modified = now;
        entry.changed = now;
        if at.is_none() {
            self.description_mut(description)?.offset = end as u64;
        }
        Ok(input.len() as i64)
    }

    pub(super) fn mkdirat(&mut self, at: i32, path: &[u8], mode: i64) -> Result<(), i64> {
        let lookup = self.lookup(at, path, FinalSymlink::NoFollow)?;
        if lookup.node.is_some() {
            return Err(EEXIST);
        }
        self.creatable(&lookup)?;
        self.can_insert_node()?;
        self.can_link_entry(lookup.parent, &lookup.name)?;
        let node = self.insert_node(
            Contents::Directory {
                parent: lookup.parent,
                entries: Vec::new(),
            },
            (mode as u32) & 0o7777 & !UMASK,
        )?;
        self.link_entry(lookup.parent, &lookup.name, node)
    }

    pub(super) fn unlinkat(&mut self, at: i32, path: &[u8], flags: i64) -> Result<(), i64> {
        if flags & !AT_REMOVEDIR != 0 {
            return Err(EINVAL);
        }
        let lookup = self.lookup(at, path, FinalSymlink::NoFollow)?;
        let Some(node) = lookup.node else {
            return Err(ENOENT);
        };
        let remove_directory = flags & AT_REMOVEDIR != 0;
        if lookup.name.is_empty() {
            return Err(if node == ROOT { EBUSY } else { EINVAL });
        }
        match &self.node(node)?.contents {
            Contents::Directory { entries, .. } => {
                if !remove_directory {
                    return Err(EISDIR);
                }
                if !entries.is_empty() {
                    return Err(ENOTEMPTY);
                }
            }
            Contents::File(_) | Contents::Symlink(_) => {
                if remove_directory || lookup.trailing_slash {
                    return Err(ENOTDIR);
                }
            }
        }
        self.creatable(&lookup)?;
        self.unlink_entry(lookup.parent, &lookup.name)?;
        let now = now();
        let entry = self.node_mut(node)?;
        entry.links = entry.links.saturating_sub(1);
        entry.changed = now;
        self.release(node);
        Ok(())
    }

    pub(super) fn chmod(&mut self, node: NodeId, mode: i64) -> Result<(), i64> {
        let now = now();
        let entry = self.node_mut(node)?;
        entry.permissions = (mode as u32) & 0o7777;
        entry.changed = now;
        Ok(())
    }

    // Without CAP_CHOWN an owner may keep its own uid and gid; `-1` keeps one.
    pub(super) fn chown(&mut self, node: NodeId, uid: i64, gid: i64) -> Result<(), i64> {
        let keeps = |id: i64| id == -1 || id == 0 || id == i64::from(u32::MAX);
        if !keeps(uid) || !keeps(gid) {
            return Err(EPERM);
        }
        let now = now();
        let entry = self.node_mut(node)?;
        entry.changed = now;
        Ok(())
    }

    pub(super) fn renameat(
        &mut self,
        from_at: i32,
        from: &[u8],
        to_at: i32,
        to: &[u8],
    ) -> Result<(), i64> {
        let source = self.lookup(from_at, from, FinalSymlink::NoFollow)?;
        let destination = self.lookup(to_at, to, FinalSymlink::NoFollow)?;
        let Some(node) = source.node else {
            return Err(ENOENT);
        };
        if source.name.is_empty() || destination.name.is_empty() {
            return Err(EBUSY);
        }
        self.creatable(&source)?;
        self.creatable(&destination)?;
        let moving_directory = self.is_directory(node);
        if !moving_directory && (source.trailing_slash || destination.trailing_slash) {
            return Err(ENOTDIR);
        }
        if destination.trailing_slash
            && destination
                .node
                .is_some_and(|replaced| !self.is_directory(replaced))
        {
            return Err(ENOTDIR);
        }
        if destination.node == Some(node) {
            return Ok(());
        }
        if moving_directory {
            // A directory cannot move beneath itself.
            let mut ancestor = destination.parent;
            loop {
                if ancestor == node {
                    return Err(EINVAL);
                }
                let Contents::Directory { parent, .. } = &self.node(ancestor)?.contents else {
                    break;
                };
                if ancestor == ROOT {
                    break;
                }
                ancestor = *parent;
            }
        }
        if destination.node.is_none() && destination.parent != source.parent {
            self.can_link_entry(destination.parent, &destination.name)?;
        }
        if let Some(replaced) = destination.node {
            match (&self.node(replaced)?.contents, moving_directory) {
                (Contents::Directory { entries, .. }, true) => {
                    if !entries.is_empty() {
                        return Err(ENOTEMPTY);
                    }
                }
                (Contents::Directory { .. }, false) => return Err(EISDIR),
                (_, true) => return Err(ENOTDIR),
                _ => {}
            }
            self.unlink_entry(destination.parent, &destination.name)?;
            let now = now();
            let entry = self.node_mut(replaced)?;
            entry.links = entry.links.saturating_sub(1);
            entry.changed = now;
            self.release(replaced);
        }
        self.unlink_entry(source.parent, &source.name)?;
        self.link_entry(destination.parent, &destination.name, node)?;
        let now = now();
        let entry = self.node_mut(node)?;
        entry.changed = now;
        if let Contents::Directory { parent, .. } = &mut entry.contents {
            *parent = destination.parent;
        }
        Ok(())
    }

    pub(super) fn linkat(
        &mut self,
        from_at: i32,
        from: &[u8],
        to_at: i32,
        to: &[u8],
        flags: i64,
    ) -> Result<(), i64> {
        if flags & !AT_SYMLINK_FOLLOW != 0 {
            return Err(EINVAL);
        }
        let node = self.existing(from_at, from, flags & AT_SYMLINK_FOLLOW != 0)?;
        if self.is_directory(node) {
            return Err(EPERM);
        }
        let destination = self.lookup(to_at, to, FinalSymlink::NoFollow)?;
        if destination.trailing_slash {
            return Err(match destination.node {
                Some(existing) if self.is_directory(existing) => EEXIST,
                Some(_) => ENOTDIR,
                None => ENOENT,
            });
        }
        if destination.node.is_some() {
            return Err(EEXIST);
        }
        self.creatable(&destination)?;
        let next_links = self
            .node(node)?
            .links
            .checked_add(1)
            .filter(|links| *links <= LINK_LIMIT)
            .ok_or(EMLINK)?;
        self.can_link_entry(destination.parent, &destination.name)?;
        self.link_entry(destination.parent, &destination.name, node)?;
        let now = now();
        let entry = self.node_mut(node)?;
        entry.links = next_links;
        entry.changed = now;
        Ok(())
    }

    pub(super) fn symlinkat(&mut self, target: &[u8], at: i32, link: &[u8]) -> Result<(), i64> {
        if target.is_empty() {
            return Err(ENOENT);
        }
        if target.len() >= PATH_MAX {
            return Err(ENAMETOOLONG);
        }
        let lookup = self.lookup(at, link, FinalSymlink::NoFollow)?;
        if lookup.trailing_slash {
            return Err(match lookup.node {
                Some(existing) if self.is_directory(existing) => EEXIST,
                Some(_) => ENOTDIR,
                None => ENOENT,
            });
        }
        if lookup.node.is_some() {
            return Err(EEXIST);
        }
        self.creatable(&lookup)?;
        self.can_insert_node()?;
        self.can_link_entry(lookup.parent, &lookup.name)?;
        let grown = self
            .stored
            .checked_add(target.len())
            .filter(|grown| *grown <= CAPACITY)
            .ok_or(ENOSPC)?;
        let node = self.insert_node(Contents::Symlink(target.to_vec()), 0o777)?;
        self.link_entry(lookup.parent, &lookup.name, node)?;
        self.stored = grown;
        Ok(())
    }

    pub(super) fn ftruncate(&mut self, guest: i32, length: i64) -> Result<(), i64> {
        let description = self.description_of(guest)?;
        let open = self.descriptions[description].as_ref().ok_or(EBADF)?;
        if !open.writable || length < 0 {
            return Err(EINVAL);
        }
        let length = usize::try_from(length).map_err(|_| EFBIG)?;
        self.resize(open.node, length)
    }

    pub(super) fn utimens(&mut self, guest: i32, times: &[u8]) -> Result<(), i64> {
        let node = self.node_of(guest)?;
        let field = |index: usize| {
            let mut bytes = [0u8; 8];
            bytes.copy_from_slice(&times[index * 8..index * 8 + 8]);
            i64::from_le_bytes(bytes)
        };
        if times.len() < 32 {
            return Err(EINVAL);
        }
        let now = now();
        let resolve = |seconds: i64, nanoseconds: i64| -> Result<Option<Time>, i64> {
            match nanoseconds {
                UTIME_OMIT => Ok(None),
                UTIME_NOW => Ok(Some(now)),
                0..=999_999_999 => Ok(Some(Time {
                    seconds,
                    nanoseconds,
                })),
                _ => Err(EINVAL),
            }
        };
        let accessed = resolve(field(0), field(1))?;
        let modified = resolve(field(2), field(3))?;
        let entry = self.node_mut(node)?;
        if let Some(accessed) = accessed {
            entry.accessed = accessed;
        }
        if let Some(modified) = modified {
            entry.modified = modified;
        }
        entry.changed = now;
        Ok(())
    }

    // BSD locks belong to the open file description. A conflicting request from
    // another description fails with `EAGAIN` when nonblocking; a blocking one
    // could never be released in this single-threaded guest, so we report
    // `EDEADLK` instead of hanging the runner.
    pub(super) fn flock(&mut self, guest: i32, operation: i64) -> Result<(), i64> {
        let description = self.description_of(guest)?;
        let node = self.descriptions[description].as_ref().ok_or(EBADF)?.node;
        let entry = self.node_mut(node)?;
        let requested = match operation & !LOCK_NB {
            LOCK_SH => LockKind::Shared,
            LOCK_EX => LockKind::Exclusive,
            LOCK_UN => {
                if let Some((_, holders)) = &mut entry.flock {
                    holders.retain(|holder| *holder != description);
                    if holders.is_empty() {
                        entry.flock = None;
                    }
                }
                return Ok(());
            }
            _ => return Err(EINVAL),
        };
        let conflict = entry.flock.as_ref().is_some_and(|(kind, holders)| {
            holders.iter().any(|holder| *holder != description)
                && (*kind == LockKind::Exclusive || requested == LockKind::Exclusive)
        });
        if conflict {
            return Err(if operation & LOCK_NB != 0 {
                EAGAIN
            } else {
                EDEADLK
            });
        }
        match &mut entry.flock {
            Some((kind, holders)) => {
                *kind = requested;
                if !holders.contains(&description) {
                    holders.push(description);
                }
            }
            None => entry.flock = Some((requested, vec![description])),
        }
        Ok(())
    }
}
