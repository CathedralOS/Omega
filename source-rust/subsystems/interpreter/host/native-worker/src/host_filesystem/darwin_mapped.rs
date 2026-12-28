// macOS (`libSystem`) mapped-directory backend for `host_filesystem`, enforcing
// retained directory mounts over an instance-private guest descriptor table.

use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMapping, DirectoryMappings};
use std::{
    ffi::{CStr, CString},
    fs::File,
    io,
    os::fd::{AsRawFd, FromRawFd, IntoRawFd, OwnedFd},
};

unsafe extern "C" {
    fn __getdirentries64(
        fd: libc::c_int,
        buf: *mut libc::c_void,
        nbytes: libc::size_t,
        basep: *mut libc::off_t,
    ) -> libc::ssize_t;
    fn fdatasync(fd: libc::c_int) -> libc::c_int;
}

const DESCRIPTOR_LIMIT: usize = 1024;

enum DescriptorSlot {
    Free,
    Open(IssuedDescriptor),
    /// Tombstone left when `close` fails after retiring an OS fd.
    Uncertain,
}

pub struct DarwinFilesystem {
    roots: DirectoryMappings,
    /// Which of descriptors 0, 1 and 2 still name the modeled standard streams.
    modeled_standard: [bool; 3],
    descriptors: Vec<DescriptorSlot>, // Indexed by guest fd number.
    first_free_slot: usize,           // Lower bound on the next lowest free guest fd.
}

struct IssuedDescriptor {
    fd: OwnedFd,
    access: DirectoryAccess,
    guest_path: Vec<u8>, // Canonical guest path used to re-resolve relative directory operations.
}

struct Entry {
    guest_path: Vec<u8>,
    parent: File, // Retained host directory handle for the resolved parent.
    leaf: CString,
    mapping: DirectoryMapping,
    root: bool, // True when this entry names a mount root itself (cannot be unlinked/renamed).
}

impl Entry {
    fn writable(&self) -> io::Result<()> {
        if self.mapping.access() == DirectoryAccess::ReadOnly {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        Ok(())
    }

    fn mutable_name(&self) -> io::Result<()> {
        self.writable()?;
        if self.root {
            return Err(io::Error::from_raw_os_error(libc::EBUSY));
        }
        Ok(())
    }

    fn fd(&self) -> i32 {
        self.parent.as_raw_fd()
    }

    fn lstat(&self) -> io::Result<libc::stat> {
        let mut metadata = std::mem::MaybeUninit::<libc::stat>::zeroed();
        status(unsafe {
            libc::fstatat(
                self.fd(),
                self.leaf.as_ptr(),
                metadata.as_mut_ptr(),
                libc::AT_SYMLINK_NOFOLLOW,
            )
        })?;
        Ok(unsafe { metadata.assume_init() })
    }

    // macOS has no `O_PATH`, so we `lstat`, open with `O_NOFOLLOW | O_NONBLOCK`
    // (preventing a racing FIFO from blocking), `fstat` the opened fd to verify
    // it is still a regular file or directory, clear `O_NONBLOCK` if unwanted,
    // and apply `ftruncate` only after the kind check passes.
    fn open(&self, flags: i32, mode: u16) -> io::Result<OwnedFd> {
        let existing = match self.lstat() {
            Ok(metadata) => metadata,
            Err(error) if error.kind() == io::ErrorKind::NotFound && flags & libc::O_CREAT != 0 => {
                if flags & libc::O_DIRECTORY != 0 {
                    return Err(io::ErrorKind::NotADirectory.into());
                }
                // O_EXCL guarantees a newly created regular file. A concurrent creator
                // may win the name; re-enter through the checked existing-object path.
                let fd = unsafe {
                    libc::openat(
                        self.fd(),
                        self.leaf.as_ptr(),
                        flags | libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_EXCL,
                        libc::c_uint::from(mode),
                    )
                };
                if fd >= 0 {
                    return Ok(unsafe { OwnedFd::from_raw_fd(fd) });
                }
                let error = io::Error::last_os_error();
                if error.kind() == io::ErrorKind::AlreadyExists && flags & libc::O_EXCL == 0 {
                    return self.open(flags & !libc::O_CREAT, mode);
                }
                return Err(error);
            }
            Err(error) => return Err(error),
        };
        if flags & libc::O_CREAT != 0 && flags & libc::O_EXCL != 0 {
            return Err(io::ErrorKind::AlreadyExists.into());
        }
        let kind = existing.st_mode & libc::S_IFMT;
        if kind != libc::S_IFREG && kind != libc::S_IFDIR {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        if flags & libc::O_DIRECTORY != 0 && kind != libc::S_IFDIR {
            return Err(io::ErrorKind::NotADirectory.into());
        }
        let want_trunc = flags & libc::O_TRUNC != 0;
        let want_nonblock = flags & libc::O_NONBLOCK != 0;
        let open_flags = (flags & !(libc::O_CREAT | libc::O_EXCL | libc::O_TRUNC))
            | libc::O_NOFOLLOW
            | libc::O_CLOEXEC
            | libc::O_NONBLOCK;
        let fd = unsafe { libc::openat(self.fd(), self.leaf.as_ptr(), open_flags) };
        if fd < 0 {
            let error = io::Error::last_os_error();
            if error.raw_os_error() == Some(libc::ELOOP) {
                return Err(io::ErrorKind::PermissionDenied.into());
            }
            return Err(error);
        }
        let owned = unsafe { OwnedFd::from_raw_fd(fd) };
        let mut opened_stat = std::mem::MaybeUninit::<libc::stat>::zeroed();
        status(unsafe { libc::fstat(owned.as_raw_fd(), opened_stat.as_mut_ptr()) })?;
        let opened_kind = unsafe { (*opened_stat.as_ptr()).st_mode } & libc::S_IFMT;
        if opened_kind != libc::S_IFREG && opened_kind != libc::S_IFDIR {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        if !want_nonblock {
            let current = unsafe { libc::fcntl(owned.as_raw_fd(), libc::F_GETFL) };
            if current < 0 {
                return Err(io::Error::last_os_error());
            }
            status(unsafe {
                libc::fcntl(
                    owned.as_raw_fd(),
                    libc::F_SETFL,
                    current & !libc::O_NONBLOCK,
                )
            })?;
        }
        if want_trunc {
            if opened_kind != libc::S_IFREG {
                return Err(io::ErrorKind::IsADirectory.into());
            }
            status(unsafe { libc::ftruncate(owned.as_raw_fd(), 0) })?;
        }
        Ok(owned)
    }
}

impl DarwinFilesystem {
    pub const ENAMETOOLONG: i32 = libc::ENAMETOOLONG;

    pub fn mapped(roots: DirectoryMappings) -> Self {
        Self {
            roots,
            modeled_standard: [true; 3],
            descriptors: Vec::new(),
            first_free_slot: 0,
        }
    }

    fn open_descriptor(&self, guest: i32) -> Option<&IssuedDescriptor> {
        match usize::try_from(guest)
            .ok()
            .and_then(|index| self.descriptors.get(index))
        {
            Some(DescriptorSlot::Open(issued)) => Some(issued),
            _ => None,
        }
    }

    pub fn models_standard(&self, guest: i32) -> bool {
        usize::try_from(guest)
            .ok()
            .and_then(|index| self.modeled_standard.get(index))
            .copied()
            .unwrap_or(false)
    }

    pub fn errno_code(error: &io::Error) -> i32 {
        // `std::io::ErrorKind` is `#[non_exhaustive]`.
        #[allow(clippy::wildcard_enum_match_arm)]
        error.raw_os_error().unwrap_or(match error.kind() {
            io::ErrorKind::PermissionDenied => libc::EACCES,
            io::ErrorKind::NotFound => libc::ENOENT,
            io::ErrorKind::AlreadyExists => libc::EEXIST,
            io::ErrorKind::NotADirectory => libc::ENOTDIR,
            io::ErrorKind::IsADirectory => libc::EISDIR,
            io::ErrorKind::InvalidInput => libc::EINVAL,
            io::ErrorKind::Unsupported => libc::EOPNOTSUPP,
            _ => libc::EIO,
        })
    }

    fn descriptor(&self, guest: i32) -> io::Result<i32> {
        self.open_descriptor(guest)
            .map(|issued| issued.fd.as_raw_fd())
            .ok_or_else(|| io::Error::from_raw_os_error(libc::EBADF))
    }

    fn write_allowed(&self, guest: i32) -> io::Result<i32> {
        match self.open_descriptor(guest) {
            Some(issued) if issued.access == DirectoryAccess::ReadWrite => {
                Ok(issued.fd.as_raw_fd())
            }
            Some(_) => Err(io::ErrorKind::PermissionDenied.into()),
            None => Err(io::Error::from_raw_os_error(libc::EBADF)),
        }
    }

    fn has_free_slot(&self) -> bool {
        (self.first_free_slot..DESCRIPTOR_LIMIT).any(|guest_index| {
            !self.models_standard(guest_index as i32)
                && matches!(
                    self.descriptors.get(guest_index),
                    None | Some(DescriptorSlot::Free)
                )
        })
    }

    fn issue(
        &mut self,
        fd: OwnedFd,
        access: DirectoryAccess,
        guest_path: Vec<u8>,
    ) -> io::Result<i32> {
        let mut guest_index = self.first_free_slot;
        while guest_index < DESCRIPTOR_LIMIT {
            if !self.models_standard(guest_index as i32)
                && matches!(
                    self.descriptors.get(guest_index),
                    None | Some(DescriptorSlot::Free)
                )
            {
                if guest_index >= self.descriptors.len() {
                    self.descriptors
                        .resize_with(guest_index + 1, || DescriptorSlot::Free);
                }
                self.descriptors[guest_index] = DescriptorSlot::Open(IssuedDescriptor {
                    fd,
                    access,
                    guest_path,
                });
                self.first_free_slot = guest_index + 1;
                return Ok(guest_index as i32);
            }
            guest_index += 1;
        }
        Err(io::Error::from_raw_os_error(libc::EMFILE))
    }

    fn entry(&self, dir: i32, path: &CStr) -> io::Result<Entry> {
        let bytes = path.to_bytes();
        if bytes.starts_with(b"/") {
            return self.absolute_entry(bytes);
        }
        if dir != libc::AT_FDCWD {
            return self.entry_beneath(dir, bytes);
        }
        if bytes.is_empty() {
            return Err(io::ErrorKind::NotFound.into());
        }
        let mut relative = Vec::with_capacity(bytes.len() + 1);
        relative.push(b'/');
        relative.extend_from_slice(bytes);
        self.absolute_entry_owned(relative)
    }

    fn absolute_entry(&self, path: &[u8]) -> io::Result<Entry> {
        let (mapping, suffix) = self.roots.resolve_entry(path)?;
        let (parent, leaf) = mapping.bound_parent(suffix)?;
        Ok(Entry {
            guest_path: path.to_vec(),
            parent,
            leaf: CString::new(leaf)?,
            mapping: mapping.clone(),
            root: suffix.is_empty(),
        })
    }

    fn absolute_entry_owned(&self, guest_path: Vec<u8>) -> io::Result<Entry> {
        let (mapping, suffix) = self.roots.resolve_entry(&guest_path)?;
        let (parent, leaf) = mapping.bound_parent(suffix)?;
        let root = suffix.is_empty();
        let mapping = mapping.clone();
        let leaf = CString::new(leaf)?;
        Ok(Entry {
            guest_path,
            parent,
            leaf,
            mapping,
            root,
        })
    }

    /// Resolve the child through the guest mounts again. A renamed directory
    /// or a child mount must never expose the backing hidden by a grant.
    fn entry_beneath(&self, dir: i32, name: &[u8]) -> io::Result<Entry> {
        use std::os::unix::fs::MetadataExt;
        let issued = self
            .open_descriptor(dir)
            .ok_or_else(|| io::Error::from_raw_os_error(libc::EBADF))?;
        if name.is_empty() || name == b"." || name == b".." || name.contains(&b'/') {
            return Err(io::ErrorKind::Unsupported.into());
        }
        let base = issued
            .guest_path
            .strip_suffix(b"/")
            .unwrap_or(&issued.guest_path);
        if base.len().saturating_add(name.len()).saturating_add(1) >= libc::PATH_MAX as usize {
            return Err(io::Error::from_raw_os_error(libc::ENAMETOOLONG));
        }
        let mut joined = Vec::with_capacity(base.len() + 1 + name.len());
        joined.extend_from_slice(base);
        joined.push(b'/');
        joined.extend_from_slice(name);
        let entry = self.absolute_entry_owned(joined)?;
        if entry.root {
            return Err(io::ErrorKind::Unsupported.into());
        }
        let mut stat = std::mem::MaybeUninit::<libc::stat>::uninit();
        status(unsafe { libc::fstat(issued.fd.as_raw_fd(), stat.as_mut_ptr()) })?;
        let stat = unsafe { stat.assume_init() };
        let parent = entry.parent.metadata()?;
        if parent.dev() != u64::try_from(stat.st_dev).unwrap_or(u64::MAX)
            || parent.ino() != stat.st_ino
        {
            return Err(io::Error::from_raw_os_error(libc::ESTALE));
        }
        Ok(entry)
    }

    pub fn open_cwd(&mut self, path: &CStr, flags: i32, mode: u16) -> io::Result<i32> {
        self.open(libc::AT_FDCWD, path, flags, mode)
    }

    pub fn create(&mut self, path: &CStr, mode: u16) -> io::Result<i32> {
        self.open(
            libc::AT_FDCWD,
            path,
            libc::O_WRONLY | libc::O_CREAT | libc::O_TRUNC,
            mode,
        )
    }

    pub fn unlink(&self, path: &CStr) -> io::Result<()> {
        self.unlinkat(libc::AT_FDCWD, path, 0)
    }

    pub fn rmdir(&self, path: &CStr) -> io::Result<()> {
        self.unlinkat(libc::AT_FDCWD, path, libc::AT_REMOVEDIR)
    }

    pub fn open(&mut self, dir: i32, path: &CStr, flags: i32, mode: u16) -> io::Result<i32> {
        let supported = libc::O_ACCMODE
            | libc::O_CREAT
            | libc::O_EXCL
            | libc::O_APPEND
            | libc::O_TRUNC
            | libc::O_DIRECTORY
            | libc::O_NOFOLLOW
            | libc::O_CLOEXEC
            | libc::O_NONBLOCK
            | libc::O_SYNC
            | libc::O_DSYNC;
        if flags & !supported != 0 {
            return Err(io::ErrorKind::Unsupported.into());
        }
        if flags & libc::O_ACCMODE == libc::O_ACCMODE {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        let entry = self.entry(dir, path)?;
        if flags & (libc::O_ACCMODE | libc::O_CREAT | libc::O_TRUNC | libc::O_APPEND) != 0 {
            entry.writable()?;
        }
        if !self.has_free_slot() {
            return Err(io::Error::from_raw_os_error(libc::EMFILE));
        }
        let fd = entry.open(flags, mode)?;
        self.issue(fd, entry.mapping.access(), entry.guest_path)
    }

    pub fn close(&mut self, guest: i32) -> io::Result<()> {
        if let Ok(index) = usize::try_from(guest)
            && let Some(standard) = self.modeled_standard.get_mut(index)
            && *standard
        {
            *standard = false;
            self.first_free_slot = self.first_free_slot.min(index);
            return Ok(());
        }
        let Ok(index) = usize::try_from(guest) else {
            return Err(io::Error::from_raw_os_error(libc::EBADF));
        };
        let Some(slot) = self.descriptors.get_mut(index) else {
            return Err(io::Error::from_raw_os_error(libc::EBADF));
        };
        let issued = match std::mem::replace(slot, DescriptorSlot::Uncertain) {
            DescriptorSlot::Open(issued) => issued,
            DescriptorSlot::Free => {
                *slot = DescriptorSlot::Free;
                return Err(io::Error::from_raw_os_error(libc::EBADF));
            }
            DescriptorSlot::Uncertain => return Err(io::Error::from_raw_os_error(libc::EBADF)),
        };
        let raw = issued.fd.into_raw_fd();
        let rc = unsafe { libc::close(raw) };
        if rc == 0 {
            self.descriptors[index] = DescriptorSlot::Free;
            self.first_free_slot = self.first_free_slot.min(index);
            Ok(())
        } else {
            // Keep the Uncertain tombstone so OS fd reuse cannot revive this guest fd.
            Err(io::Error::last_os_error())
        }
    }

    pub fn dup(&mut self, original: i32) -> io::Result<i32> {
        let (native, access, guest_path) = {
            let issued = self
                .open_descriptor(original)
                .ok_or_else(|| io::Error::from_raw_os_error(libc::EBADF))?;
            (
                issued.fd.as_raw_fd(),
                issued.access,
                issued.guest_path.clone(),
            )
        };
        if !self.has_free_slot() {
            return Err(io::Error::from_raw_os_error(libc::EMFILE));
        }
        let duplicated = unsafe { libc::fcntl(native, libc::F_DUPFD_CLOEXEC, 0) };
        if duplicated < 0 {
            return Err(io::Error::last_os_error());
        }
        let owned = unsafe { OwnedFd::from_raw_fd(duplicated) };
        self.issue(owned, access, guest_path)
    }

    pub fn read(&self, guest: i32, output_bytes: &mut [u8]) -> io::Result<isize> {
        let fd = self.descriptor(guest)?;
        let count = unsafe { libc::read(fd, output_bytes.as_mut_ptr().cast(), output_bytes.len()) };
        if count < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(count)
        }
    }

    pub fn write(&self, guest: i32, bytes: &[u8]) -> io::Result<isize> {
        let fd = self.write_allowed(guest)?;
        let count = unsafe { libc::write(fd, bytes.as_ptr().cast(), bytes.len()) };
        if count < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(count)
        }
    }

    pub fn pread(&self, guest: i32, output_bytes: &mut [u8], offset: i64) -> io::Result<isize> {
        let fd = self.descriptor(guest)?;
        let count = unsafe {
            libc::pread(
                fd,
                output_bytes.as_mut_ptr().cast(),
                output_bytes.len(),
                offset,
            )
        };
        if count < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(count)
        }
    }

    pub fn pwrite(&self, guest: i32, bytes: &[u8], offset: i64) -> io::Result<isize> {
        let fd = self.write_allowed(guest)?;
        let count = unsafe { libc::pwrite(fd, bytes.as_ptr().cast(), bytes.len(), offset) };
        if count < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(count)
        }
    }

    pub fn lseek(&self, guest: i32, offset: i64, whence: i32) -> io::Result<i64> {
        let fd = self.descriptor(guest)?;
        let new_offset = unsafe { libc::lseek(fd, offset, whence) };
        if new_offset < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(new_offset)
        }
    }

    pub fn unlinkat(&self, dir: i32, path: &CStr, flags: i32) -> io::Result<()> {
        if flags & !libc::AT_REMOVEDIR != 0 {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        let entry = self.entry(dir, path)?;
        entry.mutable_name()?;
        status(unsafe { libc::unlinkat(entry.fd(), entry.leaf.as_ptr(), flags) })
    }

    pub fn mkdir(&self, path: &CStr, mode: u16) -> io::Result<()> {
        let entry = self.entry(libc::AT_FDCWD, path)?;
        entry.writable()?;
        if entry.root {
            return Err(io::Error::from_raw_os_error(libc::EEXIST));
        }
        status(unsafe { libc::mkdirat(entry.fd(), entry.leaf.as_ptr(), mode) })
    }

    pub fn rename(&self, from: &CStr, to: &CStr) -> io::Result<()> {
        let from_entry = self.entry(libc::AT_FDCWD, from)?;
        from_entry.mutable_name()?;
        let to_entry = self.entry(libc::AT_FDCWD, to)?;
        to_entry.mutable_name()?;
        if from_entry.mapping != to_entry.mapping {
            return Err(io::Error::from_raw_os_error(libc::EXDEV));
        }
        status(unsafe {
            libc::renameat(
                from_entry.fd(),
                from_entry.leaf.as_ptr(),
                to_entry.fd(),
                to_entry.leaf.as_ptr(),
            )
        })
    }

    pub fn link(&self, from: &CStr, to: &CStr) -> io::Result<()> {
        let from_entry = self.entry(libc::AT_FDCWD, from)?;
        from_entry.mutable_name()?;
        let to_entry = self.entry(libc::AT_FDCWD, to)?;
        to_entry.mutable_name()?;
        if from_entry.mapping != to_entry.mapping {
            return Err(io::Error::from_raw_os_error(libc::EXDEV));
        }
        status(unsafe {
            libc::linkat(
                from_entry.fd(),
                from_entry.leaf.as_ptr(),
                to_entry.fd(),
                to_entry.leaf.as_ptr(),
                0,
            )
        })
    }

    pub fn symlink(&self, _target: &CStr, _link: &CStr) -> io::Result<()> {
        Err(io::ErrorKind::Unsupported.into())
    }

    pub fn readlink(&self, path: &CStr, output_bytes: &mut [u8]) -> io::Result<isize> {
        let entry = self.entry(libc::AT_FDCWD, path)?;
        let count = unsafe {
            libc::readlinkat(
                entry.fd(),
                entry.leaf.as_ptr(),
                output_bytes.as_mut_ptr().cast(),
                output_bytes.len(),
            )
        };
        if count < 0 {
            Err(io::Error::last_os_error())
        } else {
            Ok(count)
        }
    }

    pub fn fstat(&self, guest: i32, output_bytes: &mut [u8]) -> io::Result<()> {
        if output_bytes.len() < size_of::<libc::stat>() {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        let fd = self.descriptor(guest)?;
        let mut metadata = std::mem::MaybeUninit::<libc::stat>::zeroed();
        status(unsafe { libc::fstat(fd, metadata.as_mut_ptr()) })?;
        unsafe {
            std::ptr::copy_nonoverlapping(
                metadata.as_ptr().cast::<u8>(),
                output_bytes.as_mut_ptr(),
                size_of::<libc::stat>(),
            );
        }
        Ok(())
    }

    pub fn fstatat(
        &self,
        dir: i32,
        path: &CStr,
        output_bytes: &mut [u8],
        flags: i32,
    ) -> io::Result<()> {
        if output_bytes.len() < size_of::<libc::stat>() || flags & !libc::AT_SYMLINK_NOFOLLOW != 0 {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        let entry = self.entry(dir, path)?;
        let metadata = entry.lstat()?;
        // Following a leaf symlink would let it leave the granted tree.
        if flags == 0 && metadata.st_mode & libc::S_IFMT == libc::S_IFLNK {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        unsafe {
            std::ptr::copy_nonoverlapping(
                (&raw const metadata).cast::<u8>(),
                output_bytes.as_mut_ptr(),
                size_of::<libc::stat>(),
            );
        }
        Ok(())
    }

    pub fn chmod(&self, path: &CStr, mode: u16) -> io::Result<()> {
        let entry = self.entry(libc::AT_FDCWD, path)?;
        entry.writable()?;
        let metadata = entry.lstat()?;
        let kind = metadata.st_mode & libc::S_IFMT;
        if kind != libc::S_IFREG && kind != libc::S_IFDIR {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        status(unsafe {
            libc::fchmodat(
                entry.fd(),
                entry.leaf.as_ptr(),
                mode,
                libc::AT_SYMLINK_NOFOLLOW,
            )
        })
    }

    pub fn fchmod(&self, guest: i32, mode: u16) -> io::Result<()> {
        let fd = self.write_allowed(guest)?;
        status(unsafe { libc::fchmod(fd, mode) })
    }

    pub fn chown(&self, path: &CStr, uid: u32, gid: u32, follow: bool) -> io::Result<()> {
        let entry = self.entry(libc::AT_FDCWD, path)?;
        entry.writable()?;
        let metadata = entry.lstat()?;
        let kind = metadata.st_mode & libc::S_IFMT;
        if follow && kind == libc::S_IFLNK {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        if kind != libc::S_IFREG && kind != libc::S_IFDIR && kind != libc::S_IFLNK {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        status(unsafe {
            libc::fchownat(
                entry.fd(),
                entry.leaf.as_ptr(),
                uid,
                gid,
                libc::AT_SYMLINK_NOFOLLOW,
            )
        })
    }

    pub fn fchown(&self, guest: i32, uid: u32, gid: u32) -> io::Result<()> {
        let fd = self.write_allowed(guest)?;
        status(unsafe { libc::fchown(fd, uid, gid) })
    }

    pub fn ftruncate(&self, guest: i32, length: i64) -> io::Result<()> {
        let fd = self.write_allowed(guest)?;
        status(unsafe { libc::ftruncate(fd, length) })
    }

    pub fn futimens(&self, guest: i32, times: &[u8]) -> io::Result<()> {
        if times.len() != 2 * size_of::<libc::timespec>() {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        let fd = self.write_allowed(guest)?;
        let mut aligned = [
            libc::timespec {
                tv_sec: 0,
                tv_nsec: 0,
            },
            libc::timespec {
                tv_sec: 0,
                tv_nsec: 0,
            },
        ];
        unsafe {
            std::ptr::copy_nonoverlapping(
                times.as_ptr(),
                aligned.as_mut_ptr().cast::<u8>(),
                2 * size_of::<libc::timespec>(),
            );
        }
        status(unsafe { libc::futimens(fd, aligned.as_ptr()) })
    }

    pub fn fsync(&self, guest: i32) -> io::Result<()> {
        let fd = self.descriptor(guest)?;
        status(unsafe { libc::fsync(fd) })
    }

    pub fn fdatasync(&self, guest: i32) -> io::Result<()> {
        let fd = self.descriptor(guest)?;
        status(unsafe { fdatasync(fd) })
    }

    pub fn flock(&self, guest: i32, operation: i32) -> io::Result<()> {
        let fd = self.descriptor(guest)?;
        status(unsafe { libc::flock(fd, operation) })
    }

    pub fn getdirentries64(
        &self,
        guest: i32,
        output_bytes: &mut [u8],
        basep: &mut i64,
    ) -> io::Result<isize> {
        let fd = self.descriptor(guest)?;
        let mut position = *basep as libc::off_t;
        let count = unsafe {
            __getdirentries64(
                fd,
                output_bytes.as_mut_ptr().cast(),
                output_bytes.len(),
                &raw mut position,
            )
        };
        if count < 0 {
            Err(io::Error::last_os_error())
        } else {
            *basep = position;
            Ok(count)
        }
    }

    pub fn realpath(&self, path: &CStr) -> io::Result<Vec<u8>> {
        let entry = self.entry(libc::AT_FDCWD, path)?;
        let metadata = entry.lstat()?;
        let kind = metadata.st_mode & libc::S_IFMT;
        if kind != libc::S_IFREG && kind != libc::S_IFDIR {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        Ok(entry.guest_path)
    }
}

fn status(value: i32) -> io::Result<()> {
    if value < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::os::unix::fs::PermissionsExt;

    #[test]
    fn a_readonly_fd_does_not_authorize_metadata_writes_or_symlink_escape() {
        let temp = TemporaryDirectory::create("darwin-guest-fd-access", false).unwrap();
        let directory = temp.path().join("directory");
        let other = temp.path().join("other");
        std::fs::create_dir(&directory).unwrap();
        std::fs::write(directory.join("inside"), b"mapped").unwrap();
        std::fs::write(&other, b"outside").unwrap();
        std::os::unix::fs::symlink(&other, directory.join("escape")).unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(&directory, "/view", DirectoryAccess::ReadOnly)
            .unwrap();
        let mut fs = DarwinFilesystem::mapped(grants);

        let fd = fs
            .open(libc::AT_FDCWD, c"/view/inside", libc::O_RDONLY, 0o600)
            .unwrap();
        assert!(fd >= 3);
        let mut bytes = [0; 6];
        assert_eq!(fs.read(fd, &mut bytes).unwrap(), 6);
        assert_eq!(&bytes, b"mapped");
        assert_eq!(
            DarwinFilesystem::errno_code(&fs.fchmod(fd, 0).unwrap_err()),
            libc::EACCES
        );
        let duplicate = fs.dup(fd).unwrap();
        assert!(duplicate >= 3 && duplicate != fd);
        assert_eq!(
            DarwinFilesystem::errno_code(&fs.ftruncate(duplicate, 1).unwrap_err()),
            libc::EACCES
        );
        assert_eq!(
            DarwinFilesystem::errno_code(&fs.write(fd, b"x").unwrap_err()),
            libc::EACCES
        );
        assert_eq!(
            DarwinFilesystem::errno_code(
                &fs.open(libc::AT_FDCWD, c"/view/escape", libc::O_RDONLY, 0)
                    .unwrap_err()
            ),
            libc::EACCES
        );
        let ambient = CString::new(other.as_os_str().as_encoded_bytes()).unwrap();
        assert_eq!(
            DarwinFilesystem::errno_code(
                &fs.open(libc::AT_FDCWD, &ambient, libc::O_RDONLY, 0)
                    .unwrap_err()
            ),
            libc::EACCES
        );
        assert_eq!(
            DarwinFilesystem::errno_code(
                &fs.open(
                    libc::AT_FDCWD,
                    c"/view/inside",
                    libc::O_WRONLY | libc::O_TRUNC,
                    0
                )
                .unwrap_err()
            ),
            libc::EACCES
        );
        assert_eq!(std::fs::read(directory.join("inside")).unwrap(), b"mapped");
        assert_eq!(
            DarwinFilesystem::errno_code(&fs.chmod(c"/view/inside", 0o777).unwrap_err()),
            libc::EACCES
        );
        fs.close(duplicate).unwrap();
        fs.close(fd).unwrap();
    }

    #[test]
    fn a_mapped_chmod_changes_only_the_granted_object() {
        let temp = TemporaryDirectory::create("darwin-guest-chmod", false).unwrap();
        let directory = temp.path().join("directory");
        let other = temp.path().join("other");
        std::fs::create_dir(&directory).unwrap();
        std::fs::write(directory.join("inside"), b"mapped").unwrap();
        std::fs::write(&other, b"outside").unwrap();
        std::fs::set_permissions(&other, std::fs::Permissions::from_mode(0o600)).unwrap();
        std::os::unix::fs::symlink(&other, directory.join("escape")).unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(&directory, "/", DirectoryAccess::ReadWrite)
            .unwrap();
        let fs = DarwinFilesystem::mapped(grants);

        fs.chmod(c"/inside", 0o640).unwrap();
        let mode = |path: &std::path::Path| {
            std::fs::symlink_metadata(path)
                .unwrap()
                .permissions()
                .mode()
                & 0o777
        };
        assert_eq!(mode(&directory.join("inside")), 0o640);
        assert_eq!(
            DarwinFilesystem::errno_code(&fs.chmod(c"/escape", 0o777).unwrap_err()),
            libc::EACCES
        );
        assert_eq!(mode(&other), 0o600);
    }

    #[test]
    fn a_directory_descriptor_names_only_its_own_children() {
        let temp = TemporaryDirectory::create("darwin-guest-dir-relative", false).unwrap();
        let directory = temp.path().join("directory");
        std::fs::create_dir_all(directory.join("tree")).unwrap();
        std::fs::write(directory.join("tree/leaf"), b"x").unwrap();
        std::fs::write(temp.path().join("outside"), b"keep").unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(&directory, "/", DirectoryAccess::ReadWrite)
            .unwrap();
        let mounted = temp.path().join("mounted");
        std::fs::create_dir(&mounted).unwrap();
        std::fs::write(directory.join("tree/shadow"), b"hidden").unwrap();
        grants
            .grant(&mounted, "/tree/shadow", DirectoryAccess::ReadOnly)
            .unwrap();
        let mut fs = DarwinFilesystem::mapped(grants);

        let tree = fs
            .open(libc::AT_FDCWD, c"/tree", libc::O_DIRECTORY, 0)
            .unwrap();
        assert!(tree >= 3);
        assert_eq!(
            DarwinFilesystem::errno_code(
                &fs.unlinkat(tree, c"..", libc::AT_REMOVEDIR).unwrap_err()
            ),
            libc::EOPNOTSUPP
        );
        assert_eq!(
            DarwinFilesystem::errno_code(&fs.unlinkat(tree, c"../../outside", 0).unwrap_err()),
            libc::EOPNOTSUPP
        );
        assert!(fs.unlinkat(tree, c"shadow", 0).is_err());
        assert_eq!(
            std::fs::read(directory.join("tree/shadow")).unwrap(),
            b"hidden"
        );
        fs.unlinkat(tree, c"leaf", 0).unwrap();
        let moved = temp.path().join("moved");
        std::fs::rename(directory.join("tree"), &moved).unwrap();
        std::fs::create_dir(directory.join("tree")).unwrap();
        std::fs::write(directory.join("tree/other"), b"keep").unwrap();
        assert_eq!(
            DarwinFilesystem::errno_code(&fs.unlinkat(tree, c"other", 0).unwrap_err()),
            libc::ESTALE
        );
        assert!(directory.join("tree/other").exists());
        assert!(!directory.join("tree/leaf").exists());
        assert_eq!(std::fs::read(temp.path().join("outside")).unwrap(), b"keep");
        assert_eq!(
            DarwinFilesystem::errno_code(&fs.unlinkat(tree + 100, c"leaf", 0).unwrap_err()),
            libc::EBADF
        );
    }

    #[test]
    fn opening_the_mount_root_lists_the_retained_directory() {
        let temp = TemporaryDirectory::create("darwin-guest-dir-list", false).unwrap();
        std::fs::write(temp.path().join("ledger-entry"), b"content").unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(temp.path(), "/ledger", DirectoryAccess::ReadOnly)
            .unwrap();
        let mut fs = DarwinFilesystem::mapped(grants);

        let directory = fs
            .open(libc::AT_FDCWD, c"/ledger", libc::O_DIRECTORY, 0)
            .unwrap();
        assert!(directory >= 3);
        let mut entries = [0u8; 512];
        let mut position = 0i64;
        let count = fs
            .getdirentries64(directory, &mut entries, &mut position)
            .unwrap();
        assert!(count > 0);
        assert!(
            entries[..count as usize]
                .windows(b"ledger-entry\0".len())
                .any(|name| name == b"ledger-entry\0")
        );
    }

    #[test]
    fn guest_descriptor_issue_reuses_closed_slots_including_freed_standard_streams() {
        let temp = TemporaryDirectory::create("darwin-guest-fd-reuse", false).unwrap();
        std::fs::write(temp.path().join("alpha"), b"a").unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(temp.path(), "/", DirectoryAccess::ReadOnly)
            .unwrap();
        let mut fs = DarwinFilesystem::mapped(grants);

        let first = fs
            .open(libc::AT_FDCWD, c"/alpha", libc::O_RDONLY, 0)
            .unwrap();
        let second = fs
            .open(libc::AT_FDCWD, c"/alpha", libc::O_RDONLY, 0)
            .unwrap();
        assert_eq!(first, 3);
        assert_eq!(second, 4);
        fs.close(first).unwrap();
        let reused = fs
            .open(libc::AT_FDCWD, c"/alpha", libc::O_RDONLY, 0)
            .unwrap();
        assert_eq!(reused, 3);

        // Closing modeled stdout (1) releases descriptor 1 for lowest-FD reuse.
        fs.close(1).unwrap();
        let std_reused = fs
            .open(libc::AT_FDCWD, c"/alpha", libc::O_RDONLY, 0)
            .unwrap();
        assert_eq!(std_reused, 1);
        let next = fs
            .open(libc::AT_FDCWD, c"/alpha", libc::O_RDONLY, 0)
            .unwrap();
        assert_eq!(next, 5);
    }

    #[test]
    fn guest_descriptor_table_enforces_descriptor_limit_with_emfile() {
        let temp = TemporaryDirectory::create("darwin-guest-fd-limit", false).unwrap();
        std::fs::write(temp.path().join("alpha"), b"a").unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(temp.path(), "/", DirectoryAccess::ReadOnly)
            .unwrap();
        let mut fs = DarwinFilesystem::mapped(grants);

        // Fill all guest slots below `DESCRIPTOR_LIMIT` except slot 3 so the
        // limit check is deterministic regardless of the host process RLIMIT_NOFILE.
        fs.descriptors
            .resize_with(DESCRIPTOR_LIMIT, || DescriptorSlot::Uncertain);
        fs.descriptors[3] = DescriptorSlot::Free;
        fs.first_free_slot = 0;

        let last = fs
            .open(libc::AT_FDCWD, c"/alpha", libc::O_RDONLY, 0)
            .unwrap();
        assert_eq!(last, 3);

        let error = fs
            .open(libc::AT_FDCWD, c"/alpha", libc::O_RDONLY, 0)
            .unwrap_err();
        assert_eq!(DarwinFilesystem::errno_code(&error), libc::EMFILE);

        fs.close(last).unwrap();
        let reused = fs
            .open(libc::AT_FDCWD, c"/alpha", libc::O_RDONLY, 0)
            .unwrap();
        assert_eq!(reused, 3);
    }

    #[test]
    fn open_emfile_is_atomic_and_rejects_invalid_access_and_create_directory() {
        let temp = TemporaryDirectory::create("darwin-guest-emfile-atomic", false).unwrap();
        std::fs::write(temp.path().join("keep"), b"preserved").unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(temp.path(), "/", DirectoryAccess::ReadWrite)
            .unwrap();
        let mut fs = DarwinFilesystem::mapped(grants);

        // Invalid O_ACCMODE == 3 is refused with EINVAL.
        let invalid_access = fs
            .open(libc::AT_FDCWD, c"/keep", libc::O_ACCMODE, 0o600)
            .unwrap_err();
        assert_eq!(DarwinFilesystem::errno_code(&invalid_access), libc::EINVAL);

        // O_CREAT | O_DIRECTORY on a nonexistent path fails with ENOTDIR without creating a file.
        let creat_dir = fs
            .open(
                libc::AT_FDCWD,
                c"/no_such_dir",
                libc::O_CREAT | libc::O_DIRECTORY | libc::O_WRONLY,
                0o600,
            )
            .unwrap_err();
        assert_eq!(DarwinFilesystem::errno_code(&creat_dir), libc::ENOTDIR);
        assert!(!temp.path().join("no_such_dir").exists());

        // Keep one valid descriptor open in slot 3 and fill all remaining slots.
        let existing = fs
            .open(libc::AT_FDCWD, c"/keep", libc::O_RDONLY, 0)
            .unwrap();
        assert_eq!(existing, 3);
        fs.descriptors
            .resize_with(DESCRIPTOR_LIMIT, || DescriptorSlot::Uncertain);
        fs.first_free_slot = 0;

        // O_CREAT under EMFILE must not create a stray file on disk.
        let creat_err = fs
            .open(
                libc::AT_FDCWD,
                c"/stray",
                libc::O_CREAT | libc::O_WRONLY,
                0o600,
            )
            .unwrap_err();
        assert_eq!(DarwinFilesystem::errno_code(&creat_err), libc::EMFILE);
        assert!(!temp.path().join("stray").exists());

        // O_TRUNC under EMFILE must not wipe the existing file on disk.
        let trunc_err = fs
            .open(
                libc::AT_FDCWD,
                c"/keep",
                libc::O_WRONLY | libc::O_TRUNC,
                0o600,
            )
            .unwrap_err();
        assert_eq!(DarwinFilesystem::errno_code(&trunc_err), libc::EMFILE);
        assert_eq!(
            std::fs::read(temp.path().join("keep")).unwrap(),
            b"preserved"
        );

        // dup under EMFILE fails cleanly with EMFILE.
        let dup_err = fs.dup(existing).unwrap_err();
        assert_eq!(DarwinFilesystem::errno_code(&dup_err), libc::EMFILE);

        fs.close(existing).unwrap();
    }
}
