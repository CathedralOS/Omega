// Linux mapped-directory backend for `host_filesystem`, resolving guest paths
// under retained directory handles and enforcing mount access modes.
use super::{KernelOperand as Arg, KernelResult, LINUX_AT_FDCWD, LinuxFilesystem};
use platform_custody::directory_mappings::{DirectoryAccess, DirectoryMapping, DirectoryMappings};
use std::{
    ffi::{CStr, CString},
    fs::File,
    io,
    os::fd::{AsRawFd, FromRawFd, OwnedFd},
};
use target::LinuxFilesystemOperation as Op;

pub(super) struct Filesystem {
    roots: DirectoryMappings,
    fd_directory: std::os::fd::BorrowedFd<'static>, // Retained `/proc/self/fd` handle for reopening `O_PATH` pins.
    descriptors: Vec<Option<IssuedDescriptor>>, // Parallel to `LinuxFilesystem::descriptors`; tracks mount grant per guest fd.
}

#[derive(Clone)]
struct IssuedDescriptor {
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

    fn open(
        &self,
        fd_directory: std::os::fd::BorrowedFd<'_>,
        flags: i32,
        mode: libc::mode_t,
    ) -> io::Result<File> {
        let pinned = match self.pinned(flags) {
            Ok(file) => file,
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
                        mode,
                    )
                };
                if fd >= 0 {
                    return Ok(unsafe { File::from_raw_fd(fd) });
                }
                let error = io::Error::last_os_error();
                if error.kind() == io::ErrorKind::AlreadyExists && flags & libc::O_EXCL == 0 {
                    return self.open(fd_directory, flags & !libc::O_CREAT, mode);
                }
                return Err(error);
            }
            Err(error) => return Err(error),
        };
        let mut fd_name_buffer = [0u8; 16];
        let fd_path_pointer = format_raw_fd_cstr(pinned.as_raw_fd(), &mut fd_name_buffer)?;
        let flags = (flags & !(libc::O_NOFOLLOW | libc::O_CREAT | libc::O_EXCL)) | libc::O_CLOEXEC;
        let fd = unsafe { libc::openat(fd_directory.as_raw_fd(), fd_path_pointer, flags) };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(unsafe { File::from_raw_fd(fd) })
    }

    /// The exact regular file or directory this entry names, held by an
    /// `O_PATH` handle. A symbolic link, device or FIFO is refused.
    fn pinned(&self, flags: i32) -> io::Result<File> {
        let fd = unsafe {
            libc::openat(
                self.fd(),
                self.leaf.as_ptr(),
                libc::O_PATH | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        let pinned = unsafe { File::from_raw_fd(fd) };
        if flags & libc::O_EXCL != 0 && flags & libc::O_CREAT != 0 {
            return Err(io::ErrorKind::AlreadyExists.into());
        }
        let kind = pinned.metadata()?;
        if !kind.is_file() && !kind.is_dir() {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        if flags & libc::O_DIRECTORY != 0 && !kind.is_dir() {
            return Err(io::ErrorKind::NotADirectory.into());
        }
        Ok(pinned)
    }

    fn fd(&self) -> i32 {
        self.parent.as_raw_fd()
    }
}

// Format a raw fd as a NUL-terminated decimal string on the stack to avoid a
// heap allocation on every `/proc/self/fd/<n>` reopen.
fn format_raw_fd_cstr(raw_fd: i32, buffer: &mut [u8; 16]) -> io::Result<*const libc::c_char> {
    let mut remaining = u32::try_from(raw_fd).map_err(|_| io::ErrorKind::InvalidInput)?;
    if remaining == 0 {
        buffer[0] = b'0';
        buffer[1] = 0;
        return Ok(buffer.as_ptr().cast());
    }
    let mut digits = [0u8; 10];
    let mut count = 0usize;
    while remaining > 0 {
        digits[count] = b'0' + (remaining % 10) as u8;
        remaining /= 10;
        count += 1;
    }
    for index in 0..count {
        buffer[index] = digits[count - 1 - index];
    }
    buffer[count] = 0;
    Ok(buffer.as_ptr().cast())
}

impl LinuxFilesystem {
    /// Resolve in the same guest namespace as openat(AT_FDCWD). The mount
    /// resolver accepts only canonical components and walks retained parents
    /// without following links. Check the leaf too, then return only guest bytes.
    pub fn mapped_realpath(&self, path: &CStr) -> Result<Vec<u8>, i64> {
        let mounts = self.mapped.as_ref().ok_or(i64::from(libc::EACCES))?;
        let entry = mounts.entry(self, LINUX_AT_FDCWD, path).map_err(errno)?;
        entry.pinned(0).map_err(errno)?;
        Ok(entry.guest_path)
    }
}

pub(super) fn errno(error: io::Error) -> i64 {
    // `std::io::ErrorKind` is `#[non_exhaustive]`.
    #[allow(clippy::wildcard_enum_match_arm)]
    i64::from(error.raw_os_error().unwrap_or(match error.kind() {
        io::ErrorKind::PermissionDenied => libc::EACCES,
        io::ErrorKind::NotFound => libc::ENOENT,
        io::ErrorKind::AlreadyExists => libc::EEXIST,
        io::ErrorKind::NotADirectory => libc::ENOTDIR,
        io::ErrorKind::IsADirectory => libc::EISDIR,
        io::ErrorKind::InvalidInput => libc::EINVAL,
        io::ErrorKind::Unsupported => libc::EOPNOTSUPP,
        _ => libc::EIO,
    }))
}

impl Filesystem {
    pub(super) fn new(roots: DirectoryMappings) -> io::Result<Self> {
        Ok(Self {
            fd_directory: rustix_linux_procfs::proc_self_fd()?,
            roots,
            descriptors: Vec::new(),
        })
    }

    fn get_descriptor(&self, descriptor: i32) -> Option<&IssuedDescriptor> {
        usize::try_from(descriptor)
            .ok()
            .and_then(|index| self.descriptors.get(index))
            .and_then(Option::as_ref)
    }

    fn set_descriptor(&mut self, descriptor: i32, issued: IssuedDescriptor) {
        if let Ok(index) = usize::try_from(descriptor) {
            if index >= self.descriptors.len() {
                self.descriptors.resize_with(index + 1, || None);
            }
            self.descriptors[index] = Some(issued);
        }
    }

    pub(super) fn forget(&mut self, descriptor: i32) {
        if let Ok(index) = usize::try_from(descriptor)
            && let Some(slot) = self.descriptors.get_mut(index)
        {
            *slot = None;
        }
    }

    fn entry(&self, fs: &LinuxFilesystem, dir: i32, path: &CStr) -> io::Result<Entry> {
        // Absolute guest names ignore the directory argument as in openat(2).
        let bytes = path.to_bytes();
        if bytes.starts_with(b"/") {
            return self.absolute_entry(bytes);
        }
        if dir != LINUX_AT_FDCWD {
            return self.entry_beneath(fs, dir, bytes);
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
    fn entry_beneath(&self, fs: &LinuxFilesystem, dir: i32, name: &[u8]) -> io::Result<Entry> {
        use std::os::unix::fs::MetadataExt;
        let issued = self
            .get_descriptor(dir)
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
        let native = fs.descriptor(dir)?;
        let mut stat = std::mem::MaybeUninit::<libc::stat>::uninit();
        status(unsafe { libc::fstat(native, stat.as_mut_ptr()) })?;
        let stat = unsafe { stat.assume_init() };
        let parent = entry.parent.metadata()?;
        if parent.dev() != stat.st_dev || parent.ino() != stat.st_ino {
            return Err(io::Error::from_raw_os_error(libc::ESTALE));
        }
        Ok(entry)
    }

    /// Open and read up to `max_bytes` from a regular file resolved beneath
    /// these directory grants without allocating a guest file descriptor.
    pub(super) fn read_readonly_file(&self, path: &[u8], max_bytes: usize) -> Option<Vec<u8>> {
        use std::io::Read;

        let entry = self.absolute_entry(path).ok()?;
        let file = entry
            .open(self.fd_directory, libc::O_RDONLY | libc::O_CLOEXEC, 0)
            .ok()?;
        let mut bytes = Vec::new();
        file.take(max_bytes as u64).read_to_end(&mut bytes).ok()?;
        Some(bytes)
    }

    pub(super) fn call(
        &mut self,
        fs: &mut LinuxFilesystem,
        number: i64,
        operands: &mut [Arg<'_>],
    ) -> io::Result<i64> {
        // Errors in the filesystem domain are ordinary negative Linux errno.
        self.perform(fs, number, operands)
            .or_else(|error| Ok(-errno(error)))
    }

    pub(super) fn write_allowed(&self, fd: i32) -> io::Result<()> {
        match self.get_descriptor(fd).map(|issued| issued.access) {
            Some(DirectoryAccess::ReadWrite) => Ok(()),
            Some(DirectoryAccess::ReadOnly) => Err(io::ErrorKind::PermissionDenied.into()),
            None => Err(io::Error::from_raw_os_error(libc::EBADF)),
        }
    }

    fn perform(
        &mut self,
        fs: &mut LinuxFilesystem,
        number: i64,
        operands: &mut [Arg<'_>],
    ) -> io::Result<i64> {
        let operation = target::TargetProfile::host_if_supported()
            .and_then(|target| Op::from_syscall(target, number))
            .ok_or(io::ErrorKind::Unsupported)?;
        use Arg::{Descriptor, Directory, Path, Value};
        match (operation, &mut *operands) {
            (Op::Openat, [Directory(dir), Path(path), Value(flags), Value(mode)]) => {
                let entry = self.entry(fs, *dir, path)?;
                let flags = i32::try_from(*flags).map_err(|_| io::ErrorKind::InvalidInput)?;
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
                    | libc::O_DSYNC
                    | libc::O_LARGEFILE;
                if flags & !supported != 0 {
                    return Err(io::ErrorKind::Unsupported.into());
                }
                if flags & libc::O_ACCMODE == libc::O_ACCMODE {
                    return Err(io::ErrorKind::InvalidInput.into());
                }
                if flags & (libc::O_ACCMODE | libc::O_CREAT | libc::O_TRUNC | libc::O_APPEND) != 0 {
                    entry.writable()?;
                }
                if !fs.has_free_slot() {
                    return Err(io::Error::from_raw_os_error(libc::EMFILE));
                }
                let file = entry.open(self.fd_directory, flags, *mode as libc::mode_t)?;
                let guest = fs.issue(OwnedFd::from(file))?;
                self.set_descriptor(
                    guest as i32,
                    IssuedDescriptor {
                        access: entry.mapping.access(),
                        guest_path: entry.guest_path,
                    },
                );
                Ok(guest)
            }
            (Op::Mkdirat, [Directory(dir), Path(path), Value(mode)]) => {
                let entry = self.entry(fs, *dir, path)?;
                entry.writable()?;
                if entry.root {
                    return Err(io::Error::from_raw_os_error(libc::EEXIST));
                }
                status(unsafe {
                    libc::mkdirat(entry.fd(), entry.leaf.as_ptr(), *mode as libc::mode_t)
                })
            }
            (Op::Unlinkat, [Directory(dir), Path(path), Value(flags)]) => {
                if *flags & !i64::from(libc::AT_REMOVEDIR) != 0 {
                    return Err(io::ErrorKind::InvalidInput.into());
                }
                let entry = self.entry(fs, *dir, path)?;
                entry.mutable_name()?;
                status(unsafe { libc::unlinkat(entry.fd(), entry.leaf.as_ptr(), *flags as i32) })
            }
            (Op::Renameat, [Directory(d1), Path(p1), Directory(d2), Path(p2)])
            | (Op::Linkat, [Directory(d1), Path(p1), Directory(d2), Path(p2), Value(0)]) => {
                let from = self.entry(fs, *d1, p1)?;
                let to = self.entry(fs, *d2, p2)?;
                from.mutable_name()?;
                to.mutable_name()?;
                if from.mapping != to.mapping {
                    return Err(io::Error::from_raw_os_error(libc::EXDEV));
                }
                status(unsafe {
                    if matches!(operation, Op::Renameat) {
                        libc::renameat(from.fd(), from.leaf.as_ptr(), to.fd(), to.leaf.as_ptr())
                    } else {
                        libc::linkat(from.fd(), from.leaf.as_ptr(), to.fd(), to.leaf.as_ptr(), 0)
                    }
                })
            }
            (Op::Fchmodat, [Directory(dir), Path(path), Value(mode)]) => {
                let entry = self.entry(fs, *dir, path)?;
                entry.writable()?;
                // Pin the exact object without following a leaf link, then
                // change it through Linux's private fd link.
                let pinned = entry.pinned(0)?;
                let link = CString::new(pinned.as_raw_fd().to_string())?;
                status(unsafe {
                    libc::fchmodat(
                        self.fd_directory.as_raw_fd(),
                        link.as_ptr(),
                        *mode as libc::mode_t,
                        0,
                    )
                })
            }
            (Op::Readlinkat, [Directory(dir), Path(path), Arg::OutputView(out)]) => {
                let entry = self.entry(fs, *dir, path)?;
                let count = unsafe {
                    libc::readlinkat(
                        entry.fd(),
                        entry.leaf.as_ptr(),
                        out.as_mut_ptr().cast(),
                        out.len(),
                    )
                };
                if count < 0 {
                    return Err(io::Error::last_os_error());
                }
                Ok(count as i64)
            }
            (Op::Newfstatat, [Directory(dir), Path(path), Arg::Output(out), Value(flags)]) => {
                let entry = self.entry(fs, *dir, path)?;
                if out.len() < size_of::<libc::stat>()
                    || *flags & !i64::from(libc::AT_SYMLINK_NOFOLLOW) != 0
                {
                    return Err(io::ErrorKind::InvalidInput.into());
                }
                let mut metadata = std::mem::MaybeUninit::<libc::stat>::zeroed();
                status(unsafe {
                    libc::fstatat(
                        entry.fd(),
                        entry.leaf.as_ptr(),
                        metadata.as_mut_ptr(),
                        libc::AT_SYMLINK_NOFOLLOW,
                    )
                })?;
                // Following a leaf symlink would let it leave the granted tree.
                if *flags == 0
                    && unsafe { (*metadata.as_ptr()).st_mode } & libc::S_IFMT == libc::S_IFLNK
                {
                    return Err(io::ErrorKind::PermissionDenied.into());
                }
                unsafe {
                    std::ptr::copy_nonoverlapping(
                        metadata.as_ptr().cast::<u8>(),
                        out.as_mut_ptr(),
                        size_of::<libc::stat>(),
                    );
                }
                Ok(0)
            }
            (Op::Dup, [Descriptor(original)]) => {
                let grant = self
                    .get_descriptor(*original)
                    .cloned()
                    .ok_or_else(|| io::Error::from_raw_os_error(libc::EBADF))?;
                if !fs.has_free_slot() {
                    return Err(io::Error::from_raw_os_error(libc::EMFILE));
                }
                let guest = fs.raw_call(number, operands, KernelResult::Descriptor)?;
                if guest >= 0 {
                    self.set_descriptor(guest as i32, grant);
                }
                Ok(guest)
            }
            (Op::Fchmod | Op::Ftruncate, [Descriptor(fd), Value(_)])
            | (Op::Fchown, [Descriptor(fd), Value(_), Value(_)])
            | (Op::Pwrite64, [Descriptor(fd), Arg::InputView(_), Value(_)]) => {
                self.write_allowed(*fd)?;
                fs.raw_call(number, operands, KernelResult::Status)
            }
            (Op::Utimensat, [Descriptor(fd), Value(0), Arg::Input(times), Value(0)])
                if times.len() == 2 * size_of::<libc::timespec>() =>
            {
                self.write_allowed(*fd)?;
                fs.raw_call(number, operands, KernelResult::Status)
            }
            (Op::Fstat, [Descriptor(_), Arg::Output(out)])
                if out.len() >= size_of::<libc::stat>() =>
            {
                fs.raw_call(number, operands, KernelResult::Status)
            }
            (Op::Getdents64, [Descriptor(_), Arg::OutputView(_)])
            | (Op::Lseek, [Descriptor(_), Value(_), Value(_)])
            | (Op::Pread64, [Descriptor(_), Arg::OutputView(_), Value(_)])
            | (Op::Fsync | Op::Fdatasync, [Descriptor(_)])
            | (Op::Flock, [Descriptor(_), Value(_)]) => {
                fs.raw_call(number, operands, KernelResult::Status)
            }
            _ => Err(io::ErrorKind::Unsupported.into()),
        }
    }
}

fn status(value: i32) -> io::Result<i64> {
    if value < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(i64::from(value))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use platform_custody::temporary_directory::TemporaryDirectory;

    #[test]
    fn mapped_realpath_checks_the_leaf_and_returns_only_the_guest_name() {
        let temp = TemporaryDirectory::create("mapped-realpath", false).unwrap();
        let directory = temp.path().join("backing");
        std::fs::create_dir(&directory).unwrap();
        std::fs::write(directory.join("file"), b"data").unwrap();
        std::os::unix::fs::symlink("file", directory.join("link")).unwrap();
        std::os::unix::fs::symlink(temp.path(), directory.join("escape")).unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(&directory, "/view", DirectoryAccess::ReadOnly)
            .unwrap();
        let fs = LinuxFilesystem::mapped(grants).unwrap();
        assert_eq!(fs.mapped_realpath(c"/view").unwrap(), b"/view");
        assert_eq!(fs.mapped_realpath(c"view/file").unwrap(), b"/view/file");
        assert_eq!(fs.mapped_realpath(c"/view/file").unwrap(), b"/view/file");
        assert_eq!(
            fs.mapped_realpath(c"/view/missing"),
            Err(i64::from(libc::ENOENT))
        );
        for path in [
            c"/view/link",
            c"/view/escape/backing/file",
            c"/view/../backing/file",
            c"/backing/file",
            c"/",
            c"",
        ] {
            assert!(fs.mapped_realpath(path).is_err(), "{path:?}");
        }
        assert!(LinuxFilesystem::default().mapped_realpath(c"/").is_err());
    }

    #[test]
    fn a_readonly_fd_does_not_authorize_metadata_writes_or_symlink_escape() {
        let temp = TemporaryDirectory::create("guest-fd-access", false).unwrap();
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
        let mut fs = LinuxFilesystem::mapped(grants).unwrap();
        let open = |fs: &mut LinuxFilesystem, path: &CStr, flags: i32| {
            fs.call(
                libc::SYS_openat,
                &mut [
                    Arg::Directory(LINUX_AT_FDCWD),
                    Arg::Path(path),
                    Arg::Value(i64::from(flags)),
                    Arg::Value(0o600),
                ],
                KernelResult::Descriptor,
            )
            .unwrap()
        };
        let fd = open(&mut fs, c"/view/inside", libc::O_RDONLY) as i32;
        assert!(fd >= 0);
        let mut bytes = [0; 6];
        assert_eq!(fs.read(fd, &mut bytes).unwrap(), 6);
        assert_eq!(&bytes, b"mapped");
        assert_eq!(
            fs.call(
                libc::SYS_fchmod,
                &mut [Arg::Descriptor(fd), Arg::Value(0)],
                KernelResult::Status
            )
            .unwrap(),
            -i64::from(libc::EACCES)
        );
        let duplicate = fs
            .call(
                libc::SYS_dup,
                &mut [Arg::Descriptor(fd)],
                KernelResult::Descriptor,
            )
            .unwrap() as i32;
        assert!(duplicate >= 0);
        assert_eq!(
            fs.call(
                libc::SYS_ftruncate,
                &mut [Arg::Descriptor(duplicate), Arg::Value(1)],
                KernelResult::Status
            )
            .unwrap(),
            -i64::from(libc::EACCES)
        );
        assert_eq!(
            open(&mut fs, c"/view/escape", libc::O_RDONLY),
            -i64::from(libc::EACCES)
        );
        let ambient = CString::new(other.as_os_str().as_encoded_bytes()).unwrap();
        assert_eq!(
            open(&mut fs, &ambient, libc::O_RDONLY),
            -i64::from(libc::EACCES)
        );
        assert_eq!(
            open(&mut fs, c"/view/inside", libc::O_WRONLY | libc::O_TRUNC),
            -i64::from(libc::EACCES)
        );
        assert_eq!(std::fs::read(directory.join("inside")).unwrap(), b"mapped");
        let chmod = |fs: &mut LinuxFilesystem, path: &CStr| {
            fs.call(
                libc::SYS_fchmodat,
                &mut [
                    Arg::Directory(LINUX_AT_FDCWD),
                    Arg::Path(path),
                    Arg::Value(0o777),
                ],
                KernelResult::Status,
            )
            .unwrap()
        };
        assert_eq!(chmod(&mut fs, c"/view/inside"), -i64::from(libc::EACCES));
    }

    #[test]
    fn a_mapped_chmod_changes_only_the_granted_object() {
        use std::os::unix::fs::PermissionsExt;
        let temp = TemporaryDirectory::create("guest-chmod", false).unwrap();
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
        let mut fs = LinuxFilesystem::mapped(grants).unwrap();
        let mut chmod = |path: &CStr, mode: i64| {
            fs.call(
                libc::SYS_fchmodat,
                &mut [
                    Arg::Directory(LINUX_AT_FDCWD),
                    Arg::Path(path),
                    Arg::Value(mode),
                ],
                KernelResult::Status,
            )
            .unwrap()
        };
        assert_eq!(chmod(c"/inside", 0o640), 0);
        let mode = |path: &std::path::Path| {
            std::fs::symlink_metadata(path)
                .unwrap()
                .permissions()
                .mode()
                & 0o777
        };
        assert_eq!(mode(&directory.join("inside")), 0o640);
        assert!(chmod(c"/escape", 0o777) < 0);
        assert_eq!(mode(&other), 0o600);
    }
    #[test]
    fn a_directory_descriptor_names_only_its_own_children() {
        let temp = TemporaryDirectory::create("guest-directory-relative", false).unwrap();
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
        let mut fs = LinuxFilesystem::mapped(grants).unwrap();
        let tree = fs
            .call(
                libc::SYS_openat,
                &mut [
                    Arg::Directory(LINUX_AT_FDCWD),
                    Arg::Path(c"/tree"),
                    Arg::Value(i64::from(libc::O_DIRECTORY)),
                    Arg::Value(0),
                ],
                KernelResult::Descriptor,
            )
            .unwrap() as i32;
        assert!(tree >= 0);
        let mut unlink = |name: &CStr, flags: i32| {
            fs.call(
                libc::SYS_unlinkat,
                &mut [
                    Arg::Directory(tree),
                    Arg::Path(name),
                    Arg::Value(i64::from(flags)),
                ],
                KernelResult::Status,
            )
            .unwrap()
        };
        assert_eq!(
            unlink(c"..", libc::AT_REMOVEDIR),
            -i64::from(libc::EOPNOTSUPP)
        );
        assert_eq!(unlink(c"../../outside", 0), -i64::from(libc::EOPNOTSUPP));
        assert!(unlink(c"shadow", 0) < 0);
        assert_eq!(
            std::fs::read(directory.join("tree/shadow")).unwrap(),
            b"hidden"
        );
        assert_eq!(unlink(c"leaf", 0x1000), -i64::from(libc::EINVAL));
        assert_eq!(unlink(c"leaf", 0), 0);
        let moved = temp.path().join("moved");
        std::fs::rename(directory.join("tree"), &moved).unwrap();
        std::fs::create_dir(directory.join("tree")).unwrap();
        std::fs::write(directory.join("tree/other"), b"keep").unwrap();
        assert_eq!(unlink(c"other", 0), -i64::from(libc::ESTALE));
        assert!(directory.join("tree/other").exists());
        assert!(!directory.join("tree/leaf").exists());
        assert_eq!(std::fs::read(temp.path().join("outside")).unwrap(), b"keep");
        // A descriptor this namespace never issued names nothing.
        let forged = fs
            .call(
                libc::SYS_unlinkat,
                &mut [
                    Arg::Directory(tree + 100),
                    Arg::Path(c"leaf"),
                    Arg::Value(0),
                ],
                KernelResult::Status,
            )
            .unwrap();
        assert_eq!(forged, -i64::from(libc::EBADF));
    }

    #[test]
    fn opening_the_mount_root_lists_the_retained_directory() {
        let temp = TemporaryDirectory::create("guest-directory-list", false).unwrap();
        std::fs::write(temp.path().join("ledger-entry"), b"content").unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(temp.path(), "/ledger", DirectoryAccess::ReadOnly)
            .unwrap();
        let mut fs = LinuxFilesystem::mapped(grants).unwrap();
        let directory = fs
            .call(
                libc::SYS_openat,
                &mut [
                    Arg::Directory(LINUX_AT_FDCWD),
                    Arg::Path(c"/ledger"),
                    Arg::Value(i64::from(libc::O_DIRECTORY)),
                    Arg::Value(0),
                ],
                KernelResult::Descriptor,
            )
            .unwrap();
        assert!(directory >= 0);
        let mut entries = [0; 512];
        let count = fs
            .call(
                libc::SYS_getdents64,
                &mut [
                    Arg::Descriptor(directory as i32),
                    Arg::OutputView(&mut entries),
                ],
                KernelResult::Status,
            )
            .unwrap();
        assert!(count > 0);
        assert!(
            entries[..count as usize]
                .windows(b"ledger-entry\0".len())
                .any(|name| name == b"ledger-entry\0")
        );
    }

    #[test]
    fn mapped_openat_reports_eexist_and_enotdir_from_pinned_checks() {
        let temp = TemporaryDirectory::create("guest-open-errno", false).unwrap();
        std::fs::write(temp.path().join("existing"), b"data").unwrap();
        let mut grants = DirectoryMappings::default();
        grants
            .grant(temp.path(), "/", DirectoryAccess::ReadWrite)
            .unwrap();
        let mut fs = LinuxFilesystem::mapped(grants).unwrap();
        let open = |fs: &mut LinuxFilesystem, flags: i32| {
            fs.call(
                libc::SYS_openat,
                &mut [
                    Arg::Directory(LINUX_AT_FDCWD),
                    Arg::Path(c"/existing"),
                    Arg::Value(i64::from(flags)),
                    Arg::Value(0o600),
                ],
                KernelResult::Descriptor,
            )
            .unwrap()
        };
        assert_eq!(
            open(&mut fs, libc::O_CREAT | libc::O_EXCL | libc::O_RDWR),
            -i64::from(libc::EEXIST)
        );
        assert_eq!(
            open(&mut fs, libc::O_RDONLY | libc::O_DIRECTORY),
            -i64::from(libc::ENOTDIR)
        );
    }
}
