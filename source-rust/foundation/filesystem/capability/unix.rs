// POSIX `*at`-syscall backend for `capability::fs`, walking components via
// `openat(..., O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC)` and running leaf `*at` calls.

use super::fs::{DirBuilder, FollowSymlinks, OpenOptions, ValidatedPath, validate_relative_path};
use std::ffi::{CStr, CString, OsStr, OsString};
use std::io;
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::PermissionsExt as StdPermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

fn os_str_to_cstring(s: &OsStr) -> io::Result<CString> {
    CString::new(s.as_bytes()).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "path component contains an interior NUL byte",
        )
    })
}

fn openat_dir(parent: RawFd, name: &CStr, follow: FollowSymlinks) -> io::Result<OwnedFd> {
    let mut flags = libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC;
    if follow == FollowSymlinks::No {
        flags |= libc::O_NOFOLLOW;
    }
    // SAFETY: `name` is a valid NUL-terminated string and `parent` is a live directory fd.
    let fd = unsafe { libc::openat(parent, name.as_ptr(), flags) };
    if fd < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `fd` was just returned by `openat` and is exclusively owned here.
    Ok(unsafe { OwnedFd::from_raw_fd(fd) })
}

fn dup_fd(fd: RawFd) -> io::Result<OwnedFd> {
    // SAFETY: `fd` is a live open descriptor; `F_DUPFD_CLOEXEC` sets CLOEXEC atomically.
    let dup = unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 0) };
    if dup < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `dup` is a freshly duplicated descriptor owned by this call.
    Ok(unsafe { OwnedFd::from_raw_fd(dup) })
}

fn fstat_fd(fd: RawFd) -> io::Result<MetadataInner> {
    let mut stat = std::mem::MaybeUninit::<libc::stat>::zeroed();
    // SAFETY: `fd` is live and `stat` is writable storage for `libc::stat`.
    if unsafe { libc::fstat(fd, stat.as_mut_ptr()) } != 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `fstat` succeeded and populated `stat`.
    Ok(MetadataInner::from_stat(unsafe { stat.assume_init() }))
}

fn fstatat_name(parent: RawFd, name: &CStr, flags: libc::c_int) -> io::Result<MetadataInner> {
    let mut stat = std::mem::MaybeUninit::<libc::stat>::zeroed();
    // SAFETY: `parent` is a live directory fd and `name` is NUL-terminated.
    if unsafe { libc::fstatat(parent, name.as_ptr(), stat.as_mut_ptr(), flags) } != 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `fstatat` succeeded and populated `stat`.
    Ok(MetadataInner::from_stat(unsafe { stat.assume_init() }))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct FileTypeInner {
    mode_type: libc::mode_t,
}

impl FileTypeInner {
    fn from_mode(mode: libc::mode_t) -> Self {
        Self {
            mode_type: mode & libc::S_IFMT,
        }
    }

    pub(super) fn is_dir(&self) -> bool {
        self.mode_type == libc::S_IFDIR
    }

    pub(super) fn is_file(&self) -> bool {
        self.mode_type == libc::S_IFREG
    }

    pub(super) fn is_symlink(&self) -> bool {
        self.mode_type == libc::S_IFLNK
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct PermissionsInner {
    mode: u32,
}

impl PermissionsInner {
    pub(super) fn from_mode(mode: u32) -> Self {
        Self { mode }
    }

    pub(super) fn mode(&self) -> u32 {
        self.mode
    }

    pub(super) fn set_mode(&mut self, mode: u32) {
        self.mode = mode;
    }

    pub(super) fn readonly(&self) -> bool {
        self.mode & 0o222 == 0
    }

    pub(super) fn set_readonly(&mut self, readonly: bool) {
        if readonly {
            self.mode &= !0o222;
        } else {
            self.mode |= 0o222;
        }
    }
}

#[derive(Clone, Debug)]
pub(super) struct MetadataInner {
    dev: u64,
    ino: u64,
    mode: u32,
    nlink: u64,
    uid: u32,
    gid: u32,
    size: u64,
    mtime: i64,
    mtime_nsec: i64,
    ctime: i64,
    ctime_nsec: i64,
}

impl MetadataInner {
    #[allow(clippy::unnecessary_cast)]
    fn from_stat(st: libc::stat) -> Self {
        Self {
            dev: st.st_dev as u64,
            ino: st.st_ino as u64,
            mode: st.st_mode as u32,
            nlink: st.st_nlink as u64,
            uid: st.st_uid,
            gid: st.st_gid,
            size: st.st_size.max(0) as u64,
            mtime: st.st_mtime as i64,
            mtime_nsec: st.st_mtime_nsec as i64,
            ctime: st.st_ctime as i64,
            ctime_nsec: st.st_ctime_nsec as i64,
        }
    }

    pub(super) fn from_file(file: &std::fs::File) -> io::Result<Self> {
        fstat_fd(file.as_raw_fd())
    }

    pub(super) fn file_type(&self) -> FileTypeInner {
        FileTypeInner::from_mode(self.mode as libc::mode_t)
    }

    pub(super) fn len(&self) -> u64 {
        self.size
    }

    pub(super) fn permissions(&self) -> PermissionsInner {
        PermissionsInner::from_mode(self.mode & 0o7777)
    }

    pub(super) fn modified(&self) -> io::Result<SystemTime> {
        let secs = self.mtime;
        let nsecs = self.mtime_nsec.clamp(0, 999_999_999) as u32;
        if secs >= 0 {
            UNIX_EPOCH
                .checked_add(Duration::new(secs as u64, nsecs))
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "mtime overflow"))
        } else {
            let abs_secs = secs.unsigned_abs();
            let sub = if nsecs == 0 {
                Duration::new(abs_secs, 0)
            } else {
                Duration::new(abs_secs.saturating_sub(1), 1_000_000_000 - nsecs)
            };
            UNIX_EPOCH
                .checked_sub(sub)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "mtime underflow"))
        }
    }

    pub(super) fn dev(&self) -> u64 {
        self.dev
    }

    pub(super) fn ino(&self) -> u64 {
        self.ino
    }

    pub(super) fn nlink(&self) -> u64 {
        self.nlink
    }

    pub(super) fn uid(&self) -> u32 {
        self.uid
    }

    pub(super) fn gid(&self) -> u32 {
        self.gid
    }

    pub(super) fn mode(&self) -> u32 {
        self.mode
    }

    pub(super) fn ctime(&self) -> i64 {
        self.ctime
    }

    pub(super) fn ctime_nsec(&self) -> i64 {
        self.ctime_nsec
    }
}

pub(super) fn set_file_permissions(file: &std::fs::File, perm: PermissionsInner) -> io::Result<()> {
    file.set_permissions(std::fs::Permissions::from_mode(perm.mode()))
}

pub(super) struct DirEntryInner {
    parent: Arc<OwnedFd>, // Shared handle to the enumerated directory so entry operations stay capability-relative.
    name: OsString,
    d_type: u8, // `DT_UNKNOWN` on filesystems that omit dirent types; `file_type()` falls back to `fstatat`.
}

impl DirEntryInner {
    pub(super) fn file_name(&self) -> OsString {
        self.name.clone()
    }

    pub(super) fn file_type(&self) -> io::Result<FileTypeInner> {
        let mode_type = match self.d_type {
            libc::DT_REG => Some(libc::S_IFREG),
            libc::DT_DIR => Some(libc::S_IFDIR),
            libc::DT_LNK => Some(libc::S_IFLNK),
            libc::DT_FIFO => Some(libc::S_IFIFO),
            libc::DT_SOCK => Some(libc::S_IFSOCK),
            libc::DT_BLK => Some(libc::S_IFBLK),
            libc::DT_CHR => Some(libc::S_IFCHR),
            _ => None,
        };
        if let Some(mode_type) = mode_type {
            return Ok(FileTypeInner { mode_type });
        }
        Ok(self.metadata()?.file_type())
    }

    pub(super) fn metadata(&self) -> io::Result<MetadataInner> {
        let cname = os_str_to_cstring(&self.name)?;
        fstatat_name(self.parent.as_raw_fd(), &cname, libc::AT_SYMLINK_NOFOLLOW)
    }

    pub(super) fn open(&self) -> io::Result<std::fs::File> {
        let cname = os_str_to_cstring(&self.name)?;
        // SAFETY: `self.parent` is a live directory fd and `cname` is NUL-terminated.
        let fd = unsafe {
            libc::openat(
                self.parent.as_raw_fd(),
                cname.as_ptr(),
                libc::O_RDONLY | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: `fd` is freshly opened and owned here.
        Ok(unsafe { std::fs::File::from_raw_fd(fd) })
    }

    pub(super) fn open_dir(&self) -> io::Result<DirInner> {
        let cname = os_str_to_cstring(&self.name)?;
        let fd = openat_dir(self.parent.as_raw_fd(), &cname, FollowSymlinks::Yes)?;
        Ok(DirInner { fd })
    }
}

pub(super) struct ReadDirInner {
    parent: Arc<OwnedFd>,
    directory_stream: *mut libc::DIR,
}

// SAFETY: `ReadDirInner` owns `directory_stream` exclusively and never shares it across threads.
unsafe impl Send for ReadDirInner {}

impl Drop for ReadDirInner {
    fn drop(&mut self) {
        if !self.directory_stream.is_null() {
            // SAFETY: `directory_stream` was returned by `fdopendir` and closed once on drop.
            unsafe {
                let _ = libc::closedir(self.directory_stream);
            }
        }
    }
}

impl Iterator for ReadDirInner {
    type Item = io::Result<DirEntryInner>;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            // Clear errno before `readdir` to distinguish EOF from error.
            set_errno(0);
            // SAFETY: `self.directory_stream` is live and exclusively accessed by `&mut self`.
            let raw_entry = unsafe { libc::readdir(self.directory_stream) };
            if raw_entry.is_null() {
                let read_error = io::Error::last_os_error();
                return if read_error.raw_os_error() == Some(0) {
                    None
                } else {
                    Some(Err(read_error))
                };
            }
            // SAFETY: `raw_entry` is valid until the next `readdir` call; skip `.`/`..`
            // before allocating a heap copy of the entry name.
            let (name_bytes, d_type) = unsafe {
                let entry_name = CStr::from_ptr((*raw_entry).d_name.as_ptr()).to_bytes();
                if entry_name == b"." || entry_name == b".." {
                    continue;
                }
                (entry_name.to_vec(), (*raw_entry).d_type)
            };
            return Some(Ok(DirEntryInner {
                parent: Arc::clone(&self.parent),
                name: OsString::from_vec(name_bytes),
                d_type,
            }));
        }
    }
}

fn set_errno(value: libc::c_int) {
    #[cfg(target_os = "linux")]
    unsafe {
        *libc::__errno_location() = value;
    }
    #[cfg(target_os = "macos")]
    unsafe {
        *libc::__error() = value;
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        // @Incomplete: non-Linux/macOS Unix targets do not clear errno before `readdir`,
        // so a stale non-zero errno could be misread as a directory read error at EOF.
        let _ = value;
    }
}

enum DirectoryDescriptor<'a> {
    Borrowed(BorrowedFd<'a>),
    Owned(OwnedFd),
}

impl DirectoryDescriptor<'_> {
    #[inline]
    fn as_raw_fd(&self) -> RawFd {
        match self {
            Self::Borrowed(fd) => fd.as_raw_fd(),
            Self::Owned(fd) => fd.as_raw_fd(),
        }
    }
}

#[derive(Debug)]
pub(super) struct DirInner {
    fd: OwnedFd,
}

impl DirInner {
    pub(super) fn open_ambient_dir(path: &Path) -> io::Result<Self> {
        let cpath = os_str_to_cstring(path.as_os_str())?;
        // SAFETY: `cpath` is a valid NUL-terminated path.
        let fd = unsafe {
            libc::open(
                cpath.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: `fd` is freshly opened and owned here.
        Ok(Self {
            fd: unsafe { OwnedFd::from_raw_fd(fd) },
        })
    }

    pub(super) fn try_clone(&self) -> io::Result<Self> {
        Ok(Self {
            fd: dup_fd(self.fd.as_raw_fd())?,
        })
    }

    pub(super) fn sync_all(&self) -> io::Result<()> {
        // SAFETY: `self.fd` is a live open directory descriptor owned by `self`
        // for the duration of this call; `ManuallyDrop` ensures we do not close it.
        let borrowed =
            std::mem::ManuallyDrop::new(unsafe { std::fs::File::from_raw_fd(self.fd.as_raw_fd()) });
        borrowed.sync_all()
    }

    fn walk_parents(&self, parents: &[&OsStr]) -> io::Result<DirectoryDescriptor<'_>> {
        let mut current = DirectoryDescriptor::Borrowed(self.fd.as_fd());
        for part in parents {
            let cname = os_str_to_cstring(part)?;
            current = DirectoryDescriptor::Owned(openat_dir(
                current.as_raw_fd(),
                &cname,
                FollowSymlinks::No,
            )?);
        }
        Ok(current)
    }

    pub(super) fn open_dir(&self, path: &Path, follow: FollowSymlinks) -> io::Result<Self> {
        match validate_relative_path(path)? {
            ValidatedPath::Dot => self.try_clone(),
            ValidatedPath::Relative { parents, leaf } => {
                let parent = self.walk_parents(&parents)?;
                let cname = os_str_to_cstring(leaf)?;
                let fd = openat_dir(parent.as_raw_fd(), &cname, follow)?;
                Ok(Self { fd })
            }
        }
    }

    pub(super) fn open_with(
        &self,
        path: &Path,
        options: &OpenOptions,
    ) -> io::Result<std::fs::File> {
        let (parent, leaf) = match validate_relative_path(path)? {
            ValidatedPath::Dot => {
                if options.read
                    && !options.write
                    && !options.append
                    && !options.create
                    && !options.create_new
                    && !options.truncate
                {
                    return Ok(std::fs::File::from(dup_fd(self.fd.as_raw_fd())?));
                }
                return Err(io::Error::new(
                    io::ErrorKind::IsADirectory,
                    "cannot open directory for writing",
                ));
            }
            ValidatedPath::Relative { parents, leaf } => (self.walk_parents(&parents)?, leaf),
        };
        let cname = os_str_to_cstring(leaf)?;

        let access = match (options.read, options.write || options.append) {
            (true, true) => libc::O_RDWR,
            (false, true) => libc::O_WRONLY,
            (true, false) => libc::O_RDONLY,
            (false, false) => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "open options must specify read or write",
                ));
            }
        };
        let mut flags = access | libc::O_CLOEXEC | options.custom_flags;
        if options.append {
            flags |= libc::O_APPEND;
        }
        if options.truncate {
            flags |= libc::O_TRUNC;
        }
        if options.create_new {
            flags |= libc::O_CREAT | libc::O_EXCL;
        } else if options.create {
            flags |= libc::O_CREAT;
        }
        if options.follow == FollowSymlinks::No {
            flags |= libc::O_NOFOLLOW;
        }
        if options.nonblock {
            flags |= libc::O_NONBLOCK;
        }
        if options.sync {
            flags |= libc::O_SYNC;
        }

        let mode = options.mode as libc::c_uint;
        // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
        let fd = unsafe { libc::openat(parent.as_raw_fd(), cname.as_ptr(), flags, mode) };
        if fd < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: `fd` is freshly opened and exclusively owned.
        Ok(unsafe { std::fs::File::from_raw_fd(fd) })
    }

    pub(super) fn create_dir(&self, path: &Path, builder: &DirBuilder) -> io::Result<()> {
        let mode = builder.mode as libc::mode_t;
        match validate_relative_path(path)? {
            ValidatedPath::Dot => {
                if builder.recursive {
                    Ok(())
                } else {
                    Err(io::Error::from(io::ErrorKind::AlreadyExists))
                }
            }
            ValidatedPath::Relative { parents, leaf } => {
                if !builder.recursive {
                    let parent = self.walk_parents(&parents)?;
                    let cname = os_str_to_cstring(leaf)?;
                    // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
                    if unsafe { libc::mkdirat(parent.as_raw_fd(), cname.as_ptr(), mode) } != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    return Ok(());
                }
                let mut current = DirectoryDescriptor::Borrowed(self.fd.as_fd());
                for part in parents.into_iter().chain(std::iter::once(leaf)) {
                    let cname = os_str_to_cstring(part)?;
                    // SAFETY: `current` is a live directory fd and `cname` is NUL-terminated.
                    if unsafe { libc::mkdirat(current.as_raw_fd(), cname.as_ptr(), mode) } != 0 {
                        let err = io::Error::last_os_error();
                        if err.kind() != io::ErrorKind::AlreadyExists {
                            return Err(err);
                        }
                    }
                    current = DirectoryDescriptor::Owned(openat_dir(
                        current.as_raw_fd(),
                        &cname,
                        FollowSymlinks::No,
                    )?);
                }
                Ok(())
            }
        }
    }

    pub(super) fn entries(&self) -> io::Result<ReadDirInner> {
        // Open a fresh descriptor for `fdopendir` so the directory stream has
        // its own seek offset independent of `self.fd` and concurrent scans.
        let scan_descriptor = openat_dir(self.fd.as_raw_fd(), c".", FollowSymlinks::No)?;
        let parent = Arc::new(dup_fd(self.fd.as_raw_fd())?);
        let raw_scan_descriptor = std::os::fd::IntoRawFd::into_raw_fd(scan_descriptor);
        // SAFETY: `raw_scan_descriptor` is a freshly opened directory descriptor consumed by `fdopendir`.
        let directory_stream = unsafe { libc::fdopendir(raw_scan_descriptor) };
        if directory_stream.is_null() {
            let open_error = io::Error::last_os_error();
            // SAFETY: `fdopendir` failed, so we still own `raw_scan_descriptor`.
            unsafe {
                let _ = libc::close(raw_scan_descriptor);
            }
            return Err(open_error);
        }
        Ok(ReadDirInner {
            parent,
            directory_stream,
        })
    }

    pub(super) fn dir_metadata(&self) -> io::Result<MetadataInner> {
        fstat_fd(self.fd.as_raw_fd())
    }

    pub(super) fn symlink_metadata(&self, path: &Path) -> io::Result<MetadataInner> {
        match validate_relative_path(path)? {
            ValidatedPath::Dot => self.dir_metadata(),
            ValidatedPath::Relative { parents, leaf } => {
                let parent = self.walk_parents(&parents)?;
                let cname = os_str_to_cstring(leaf)?;
                fstatat_name(parent.as_raw_fd(), &cname, libc::AT_SYMLINK_NOFOLLOW)
            }
        }
    }

    pub(super) fn metadata(&self, path: &Path) -> io::Result<MetadataInner> {
        match validate_relative_path(path)? {
            ValidatedPath::Dot => self.dir_metadata(),
            ValidatedPath::Relative { parents, leaf } => {
                let parent = self.walk_parents(&parents)?;
                let cname = os_str_to_cstring(leaf)?;
                fstatat_name(parent.as_raw_fd(), &cname, 0)
            }
        }
    }

    pub(super) fn set_permissions(&self, path: &Path, perm: PermissionsInner) -> io::Result<()> {
        let mode = perm.mode() as libc::mode_t;
        match validate_relative_path(path)? {
            ValidatedPath::Dot => {
                // SAFETY: `self.fd` is a live directory descriptor.
                if unsafe { libc::fchmod(self.fd.as_raw_fd(), mode) } != 0 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            }
            ValidatedPath::Relative { parents, leaf } => {
                let parent = self.walk_parents(&parents)?;
                let cname = os_str_to_cstring(leaf)?;
                // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
                if unsafe { libc::fchmodat(parent.as_raw_fd(), cname.as_ptr(), mode, 0) } != 0 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            }
        }
    }

    pub(super) fn remove_file(&self, path: &Path) -> io::Result<()> {
        let (parent, leaf) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative { parents, leaf } => (self.walk_parents(&parents)?, leaf),
        };
        let cname = os_str_to_cstring(leaf)?;
        // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
        if unsafe { libc::unlinkat(parent.as_raw_fd(), cname.as_ptr(), 0) } != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    pub(super) fn remove_dir(&self, path: &Path) -> io::Result<()> {
        let (parent, leaf) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative { parents, leaf } => (self.walk_parents(&parents)?, leaf),
        };
        let cname = os_str_to_cstring(leaf)?;
        // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
        if unsafe { libc::unlinkat(parent.as_raw_fd(), cname.as_ptr(), libc::AT_REMOVEDIR) } != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    pub(super) fn remove_dir_all(&self, path: &Path) -> io::Result<()> {
        let (parent, leaf) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative { parents, leaf } => (self.walk_parents(&parents)?, leaf),
        };
        let cname = os_str_to_cstring(leaf)?;
        let meta = fstatat_name(parent.as_raw_fd(), &cname, libc::AT_SYMLINK_NOFOLLOW)?;
        if meta.file_type().is_dir() {
            let child = DirInner {
                fd: openat_dir(parent.as_raw_fd(), &cname, FollowSymlinks::No)?,
            };
            child.remove_children()?;
            // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
            if unsafe { libc::unlinkat(parent.as_raw_fd(), cname.as_ptr(), libc::AT_REMOVEDIR) }
                != 0
            {
                return Err(io::Error::last_os_error());
            }
        } else {
            // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
            if unsafe { libc::unlinkat(parent.as_raw_fd(), cname.as_ptr(), 0) } != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        Ok(())
    }

    fn remove_children(&self) -> io::Result<()> {
        // Best-effort `0o700` so read-only subdirectories can be emptied when owned by us.
        // SAFETY: `self.fd` is a live directory descriptor; ignore chmod failures on read-only mounts.
        let _ = unsafe { libc::fchmod(self.fd.as_raw_fd(), 0o700) };
        for entry in self.entries()? {
            let entry = entry?;
            let name = entry.file_name();
            let ftype = entry.file_type()?;
            if ftype.is_dir() {
                let cname = os_str_to_cstring(&name)?;
                let sub = DirInner {
                    fd: openat_dir(self.fd.as_raw_fd(), &cname, FollowSymlinks::No)?,
                };
                sub.remove_children()?;
                // SAFETY: `self.fd` is a live directory fd and `cname` is NUL-terminated.
                if unsafe {
                    libc::unlinkat(self.fd.as_raw_fd(), cname.as_ptr(), libc::AT_REMOVEDIR)
                } != 0
                {
                    return Err(io::Error::last_os_error());
                }
            } else {
                let cname = os_str_to_cstring(&name)?;
                // SAFETY: `self.fd` is a live directory fd and `cname` is NUL-terminated.
                if unsafe { libc::unlinkat(self.fd.as_raw_fd(), cname.as_ptr(), 0) } != 0 {
                    return Err(io::Error::last_os_error());
                }
            }
        }
        Ok(())
    }

    // POSIX has no `unlink_fd` for an open directory, so after emptying it we
    // open `..` and match `(dev, ino)` to unlink our own entry from the parent.
    pub(super) fn remove_open_dir_all(self) -> io::Result<()> {
        self.remove_children()?;
        let self_meta = self.dir_metadata()?;
        let parent = DirInner {
            fd: openat_dir(self.fd.as_raw_fd(), c"..", FollowSymlinks::No)?,
        };
        for entry in parent.entries()? {
            let entry = entry?;
            let name = entry.file_name();
            let meta = match entry.metadata() {
                Ok(meta) => meta,
                Err(err) if err.kind() == io::ErrorKind::NotFound => continue,
                Err(err) => return Err(err),
            };
            if meta.dev() == self_meta.dev() && meta.ino() == self_meta.ino() {
                let cname = os_str_to_cstring(&name)?;
                // SAFETY: `parent.fd` is a live directory fd and `cname` is NUL-terminated.
                if unsafe {
                    libc::unlinkat(parent.fd.as_raw_fd(), cname.as_ptr(), libc::AT_REMOVEDIR)
                } != 0
                {
                    return Err(io::Error::last_os_error());
                }
                return Ok(());
            }
        }
        Err(io::Error::new(
            io::ErrorKind::NotFound,
            "open directory no longer present in its parent",
        ))
    }

    pub(super) fn rename(&self, from: &Path, to_dir: &Self, to: &Path) -> io::Result<()> {
        let (from_parent, from_leaf) = match validate_relative_path(from)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative { parents, leaf } => (self.walk_parents(&parents)?, leaf),
        };
        let (to_parent, to_leaf) = match validate_relative_path(to)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative { parents, leaf } => (to_dir.walk_parents(&parents)?, leaf),
        };
        let cfrom = os_str_to_cstring(from_leaf)?;
        let cto = os_str_to_cstring(to_leaf)?;
        // SAFETY: Both parent descriptors are live and both names are NUL-terminated.
        if unsafe {
            libc::renameat(
                from_parent.as_raw_fd(),
                cfrom.as_ptr(),
                to_parent.as_raw_fd(),
                cto.as_ptr(),
            )
        } != 0
        {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    pub(super) fn hard_link(
        &self,
        src_path: &Path,
        dst_dir: &Self,
        dst_path: &Path,
    ) -> io::Result<()> {
        let (src_parent, src_leaf) = match validate_relative_path(src_path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative { parents, leaf } => (self.walk_parents(&parents)?, leaf),
        };
        let (dst_parent, dst_leaf) = match validate_relative_path(dst_path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative { parents, leaf } => (dst_dir.walk_parents(&parents)?, leaf),
        };
        let csrc = os_str_to_cstring(src_leaf)?;
        let cdst = os_str_to_cstring(dst_leaf)?;
        // SAFETY: Both parent descriptors are live and both names are NUL-terminated.
        // Flags = 0 does not follow symlinks on the source path.
        if unsafe {
            libc::linkat(
                src_parent.as_raw_fd(),
                csrc.as_ptr(),
                dst_parent.as_raw_fd(),
                cdst.as_ptr(),
                0,
            )
        } != 0
        {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    pub(super) fn read_link_contents(&self, path: &Path) -> io::Result<PathBuf> {
        let (parent, leaf) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative { parents, leaf } => (self.walk_parents(&parents)?, leaf),
        };
        let cname = os_str_to_cstring(leaf)?;
        let mut link_target_buffer = vec![0u8; 256];
        loop {
            // SAFETY: `parent` is live, `cname` is NUL-terminated, `link_target_buffer` is writable.
            let readlink_result = unsafe {
                libc::readlinkat(
                    parent.as_raw_fd(),
                    cname.as_ptr(),
                    link_target_buffer.as_mut_ptr().cast::<libc::c_char>(),
                    link_target_buffer.len(),
                )
            };
            if readlink_result < 0 {
                return Err(io::Error::last_os_error());
            }
            let target_byte_count = readlink_result as usize;
            // `readlinkat` silently truncates to the buffer length, so only a
            // strictly shorter return proves the entire target fit.
            if target_byte_count < link_target_buffer.len() {
                link_target_buffer.truncate(target_byte_count);
                return Ok(PathBuf::from(OsString::from_vec(link_target_buffer)));
            }
            link_target_buffer.resize(link_target_buffer.len().saturating_mul(2), 0);
        }
    }

    pub(super) fn symlink_file(&self, original: &Path, link: &Path) -> io::Result<()> {
        let (parent, leaf) = match validate_relative_path(link)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative { parents, leaf } => (self.walk_parents(&parents)?, leaf),
        };
        let corig = os_str_to_cstring(original.as_os_str())?;
        let clink = os_str_to_cstring(leaf)?;
        // SAFETY: `parent` is a live directory fd and both strings are NUL-terminated.
        if unsafe { libc::symlinkat(corig.as_ptr(), parent.as_raw_fd(), clink.as_ptr()) } != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    pub(super) fn into_std_file(self) -> std::fs::File {
        std::fs::File::from(self.fd)
    }

    pub(super) fn into_owned_fd(self) -> OwnedFd {
        self.fd
    }

    pub(super) fn as_raw_fd(&self) -> RawFd {
        self.fd.as_raw_fd()
    }

    pub(super) fn as_fd(&self) -> BorrowedFd<'_> {
        self.fd.as_fd()
    }
}
