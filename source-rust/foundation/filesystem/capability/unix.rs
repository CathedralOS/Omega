// POSIX `*at`-syscall backend for `capability::fs`, walking components via
// `openat(..., O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC)` and running leaf `*at` calls.

use super::fs::{
    DirBuilder, FollowSymlinks, MAX_SYMLINK_HOPS, OpenOptions, ScannedEntryKind, ValidatedPath,
    push_confined_symlink_target, validate_relative_path,
};
use std::collections::VecDeque;
use std::ffi::{CStr, CString, OsStr, OsString};
use std::io;
use std::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::PermissionsExt as StdPermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

// Upper cap on a single symlink target read via `readlinkat` (16x Linux `PATH_MAX`).
const MAX_SYMLINK_TARGET_BYTES: usize = 64 * 1024;

fn with_component_cstr<T>(
    value: &OsStr,
    operation: impl FnOnce(&CStr) -> io::Result<T>,
) -> io::Result<T> {
    let bytes = value.as_bytes();
    if bytes.contains(&0) {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "path component contains an interior NUL byte",
        ));
    }
    if bytes.len() < 256 {
        let mut stack_buffer = [0u8; 256];
        stack_buffer[..bytes.len()].copy_from_slice(bytes);
        // SAFETY: `bytes` was checked to contain no interior NUL and
        // `stack_buffer[bytes.len()]` is 0.
        let cstr = unsafe { CStr::from_bytes_with_nul_unchecked(&stack_buffer[..=bytes.len()]) };
        return operation(cstr);
    }
    let owned = CString::new(bytes).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "path component contains an interior NUL byte",
        )
    })?;
    operation(&owned)
}

pub(super) fn recommended_retained_directory_handles() -> usize {
    let mut limit = libc::rlimit {
        rlim_cur: 0,
        rlim_max: 0,
    };
    // SAFETY: `limit` is valid writable storage for `RLIMIT_NOFILE`.
    if unsafe { libc::getrlimit(libc::RLIMIT_NOFILE, &mut limit) } != 0 {
        return 48;
    }
    if limit.rlim_cur == libc::RLIM_INFINITY {
        return 8192;
    }
    // Keep headroom for stdio, active worker file reads, and temporary fds so
    // macOS (default 256 -> 48) stays safe while Linux (2048+ -> 1856..8192)
    // avoids closing and reopening workspace directories.
    let soft = usize::try_from(limit.rlim_cur).unwrap_or(8192);
    let reserve = if soft <= 512 { 208 } else { 192 };
    soft.saturating_sub(reserve).clamp(48, 8192)
}

fn os_str_to_cstring(value: &OsStr) -> io::Result<CString> {
    CString::new(value.as_bytes()).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "path component contains an interior NUL byte",
        )
    })
}

fn open_directory_at_without_following_links(parent: RawFd, name: &CStr) -> io::Result<OwnedFd> {
    let flags = libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC | libc::O_NOFOLLOW;
    // SAFETY: `name` is a valid NUL-terminated string and `parent` is a live directory fd.
    let file_descriptor = unsafe { libc::openat(parent, name.as_ptr(), flags) };
    if file_descriptor < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `fd` was just returned by `openat` and is exclusively owned here.
    Ok(unsafe { OwnedFd::from_raw_fd(file_descriptor) })
}

fn readlinkat_name(parent: RawFd, name_c_string: &CStr) -> io::Result<PathBuf> {
    let mut link_target_buffer = vec![0u8; 256];
    loop {
        // SAFETY: `parent` is live, `cname` is NUL-terminated, `link_target_buffer` is writable.
        let readlink_result = unsafe {
            libc::readlinkat(
                parent,
                name_c_string.as_ptr(),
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
        if link_target_buffer.len() >= MAX_SYMLINK_TARGET_BYTES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "symbolic link target exceeds maximum length",
            ));
        }
        let next_length = link_target_buffer
            .len()
            .saturating_mul(2)
            .min(MAX_SYMLINK_TARGET_BYTES);
        link_target_buffer.resize(next_length, 0);
    }
}

enum LeafOutcome<T> {
    Done(T),
    Symlink(PathBuf),
}

/// Resolve `path` strictly beneath `root_fd`, following symbolic links only
/// while they stay inside the capability root. `on_leaf` MUST execute without
/// following symlinks (e.g. `O_NOFOLLOW` / `AT_SYMLINK_NOFOLLOW`) and return
/// `LeafOutcome::Symlink` when the leaf itself is a symbolic link.
fn resolve_confined_from<T>(
    root_descriptor: RawFd,
    path: &Path,
    mut on_dot: impl FnMut(RawFd) -> io::Result<T>,
    mut on_leaf: impl FnMut(RawFd, &CStr) -> io::Result<LeafOutcome<T>>,
) -> io::Result<T> {
    let mut queue = match validate_relative_path(path)? {
        ValidatedPath::Dot => return on_dot(root_descriptor),
        ValidatedPath::Relative {
            parents,
            leaf,
            trailing_directory,
        } => {
            let mut queue =
                VecDeque::with_capacity(parents.len() + 1 + usize::from(trailing_directory));
            for part in parents {
                queue.push_back(part.to_os_string());
            }
            queue.push_back(leaf.to_os_string());
            if trailing_directory {
                queue.push_back(OsString::from("."));
            }
            queue
        }
    };

    let mut directory_stack: Vec<OwnedFd> = Vec::new();
    let mut symlinks_followed = 0usize;
    loop {
        let current_descriptor = directory_stack
            .last()
            .map_or(root_descriptor, |file_descriptor| {
                file_descriptor.as_raw_fd()
            });
        let Some(part) = queue.pop_front() else {
            return on_dot(current_descriptor);
        };
        if part == "." {
            continue;
        }
        if part == ".." {
            if directory_stack.pop().is_none() {
                return Err(io::Error::new(
                    io::ErrorKind::PermissionDenied,
                    "symbolic link escapes capability directory",
                ));
            }
            continue;
        }
        let name_c_string = os_str_to_cstring(&part)?;
        if !queue.is_empty() {
            match open_directory_at_without_following_links(current_descriptor, &name_c_string) {
                Ok(child) => {
                    directory_stack.push(child);
                }
                Err(error)
                    if error.raw_os_error() == Some(libc::ELOOP)
                        || error.kind() == io::ErrorKind::NotADirectory =>
                {
                    let Ok(target) = readlinkat_name(current_descriptor, &name_c_string) else {
                        return Err(error);
                    };
                    symlinks_followed += 1;
                    if symlinks_followed > MAX_SYMLINK_HOPS {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidInput,
                            "too many levels of symbolic links",
                        ));
                    }
                    push_confined_symlink_target(&target, &mut queue)?;
                }
                Err(error) => return Err(error),
            }
        } else {
            match on_leaf(current_descriptor, &name_c_string)? {
                LeafOutcome::Done(value) => return Ok(value),
                LeafOutcome::Symlink(target) => {
                    symlinks_followed += 1;
                    if symlinks_followed > MAX_SYMLINK_HOPS {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidInput,
                            "too many levels of symbolic links",
                        ));
                    }
                    push_confined_symlink_target(&target, &mut queue)?;
                }
            }
        }
    }
}

fn open_confined_directory(root_descriptor: RawFd, path: &Path) -> io::Result<OwnedFd> {
    resolve_confined_from(
        root_descriptor,
        path,
        duplicate_file_descriptor,
        |parent, name_c_string| match open_directory_at_without_following_links(
            parent,
            name_c_string,
        ) {
            Ok(file_descriptor) => Ok(LeafOutcome::Done(file_descriptor)),
            Err(error)
                if error.raw_os_error() == Some(libc::ELOOP)
                    || error.kind() == io::ErrorKind::NotADirectory =>
            {
                match readlinkat_name(parent, name_c_string) {
                    Ok(target) => Ok(LeafOutcome::Symlink(target)),
                    Err(_) => Err(error),
                }
            }
            Err(error) => Err(error),
        },
    )
}

fn build_open_flags(options: &OpenOptions) -> io::Result<libc::c_int> {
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
    if options.nonblock {
        flags |= libc::O_NONBLOCK;
    }
    if options.sync {
        flags |= libc::O_SYNC;
    }
    Ok(flags)
}

fn open_dot_as_file(
    directory_descriptor: RawFd,
    options: &OpenOptions,
) -> io::Result<std::fs::File> {
    if options.read
        && !options.write
        && !options.append
        && !options.create
        && !options.create_new
        && !options.truncate
    {
        return Ok(std::fs::File::from(duplicate_file_descriptor(
            directory_descriptor,
        )?));
    }
    Err(io::Error::new(
        io::ErrorKind::IsADirectory,
        "cannot open directory for writing",
    ))
}

fn open_with_confined(
    root_descriptor: RawFd,
    path: &Path,
    options: &OpenOptions,
) -> io::Result<std::fs::File> {
    let flags = build_open_flags(options)? | libc::O_NOFOLLOW;
    let mode = options.mode as libc::c_uint;
    resolve_confined_from(
        root_descriptor,
        path,
        |directory_descriptor| open_dot_as_file(directory_descriptor, options),
        |parent, name_c_string| {
            // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
            let file_descriptor =
                unsafe { libc::openat(parent, name_c_string.as_ptr(), flags, mode) };
            if file_descriptor >= 0 {
                // SAFETY: `fd` is freshly opened and exclusively owned.
                return Ok(LeafOutcome::Done(unsafe {
                    std::fs::File::from_raw_fd(file_descriptor)
                }));
            }
            let error = io::Error::last_os_error();
            if !options.create_new
                && error.raw_os_error() == Some(libc::ELOOP)
                && let Ok(target) = readlinkat_name(parent, name_c_string)
            {
                return Ok(LeafOutcome::Symlink(target));
            }
            Err(error)
        },
    )
}

fn set_descriptor_permissions(file_descriptor: RawFd, mode: libc::mode_t) -> io::Result<()> {
    // SAFETY: `fd` is a live open descriptor.
    if unsafe { libc::fchmod(file_descriptor, mode) } != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(())
}

fn chmod_leaf_nofollow(
    parent: RawFd,
    name_c_string: &CStr,
    mode: libc::mode_t,
) -> io::Result<LeafOutcome<()>> {
    #[cfg(target_os = "macos")]
    {
        let metadata = fstatat_name(parent, name_c_string, libc::AT_SYMLINK_NOFOLLOW)?;
        if metadata.file_type().is_symlink() {
            return Ok(LeafOutcome::Symlink(readlinkat_name(
                parent,
                name_c_string,
            )?));
        }
        // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated;
        // `AT_SYMLINK_NOFOLLOW` ensures a racing symlink can never escape `parent`.
        if unsafe {
            libc::fchmodat(
                parent,
                name_c_string.as_ptr(),
                mode,
                libc::AT_SYMLINK_NOFOLLOW,
            )
        } != 0
        {
            return Err(io::Error::last_os_error());
        }
        Ok(LeafOutcome::Done(()))
    }
    #[cfg(target_os = "linux")]
    {
        // Pin the exact entry without following symlinks or opening FIFOs/devices.
        // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
        let pinned_raw = unsafe {
            libc::openat(
                parent,
                name_c_string.as_ptr(),
                libc::O_PATH | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if pinned_raw < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: `pinned_raw` was just returned by `openat` and is owned here.
        let pinned = unsafe { OwnedFd::from_raw_fd(pinned_raw) };
        let metadata = descriptor_metadata(pinned.as_raw_fd())?;
        if metadata.file_type().is_symlink() {
            return Ok(LeafOutcome::Symlink(readlinkat_name(
                parent,
                name_c_string,
            )?));
        }
        let proc_path = CString::new(format!("/proc/self/fd/{}", pinned.as_raw_fd()))
            .map_err(|_| io::Error::from(io::ErrorKind::InvalidInput))?;
        // SAFETY: `proc_path` refers to the pinned non-symlink inode owned by `pinned`.
        if unsafe { libc::fchmodat(libc::AT_FDCWD, proc_path.as_ptr(), mode, 0) } == 0 {
            return Ok(LeafOutcome::Done(()));
        }
        let proc_error = io::Error::last_os_error();
        if proc_error.kind() != io::ErrorKind::NotFound
            && proc_error.kind() != io::ErrorKind::NotADirectory
        {
            return Err(proc_error);
        }
        // Fallback when `/proc` is unavailable: open without following symlinks and `fchmod`.
        // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
        let opened_raw = unsafe {
            libc::openat(
                parent,
                name_c_string.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK,
            )
        };
        if opened_raw < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: `opened_raw` was just returned by `openat` and is owned here.
        let opened = unsafe { OwnedFd::from_raw_fd(opened_raw) };
        set_descriptor_permissions(opened.as_raw_fd(), mode)?;
        Ok(LeafOutcome::Done(()))
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        let metadata = fstatat_name(parent, name_c_string, libc::AT_SYMLINK_NOFOLLOW)?;
        if metadata.file_type().is_symlink() {
            return Ok(LeafOutcome::Symlink(readlinkat_name(
                parent,
                name_c_string,
            )?));
        }
        // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
        let opened_raw = unsafe {
            libc::openat(
                parent,
                name_c_string.as_ptr(),
                libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC | libc::O_NONBLOCK,
            )
        };
        if opened_raw < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: `opened_raw` was just returned by `openat` and is owned here.
        let opened = unsafe { OwnedFd::from_raw_fd(opened_raw) };
        set_descriptor_permissions(opened.as_raw_fd(), mode)?;
        Ok(LeafOutcome::Done(()))
    }
}

fn duplicate_file_descriptor(file_descriptor: RawFd) -> io::Result<OwnedFd> {
    // SAFETY: `fd` is a live open descriptor; `F_DUPFD_CLOEXEC` sets CLOEXEC atomically.
    let duplicate_descriptor = unsafe { libc::fcntl(file_descriptor, libc::F_DUPFD_CLOEXEC, 0) };
    if duplicate_descriptor < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `dup` is a freshly duplicated descriptor owned by this call.
    Ok(unsafe { OwnedFd::from_raw_fd(duplicate_descriptor) })
}

fn descriptor_metadata(file_descriptor: RawFd) -> io::Result<MetadataInner> {
    let mut stat = std::mem::MaybeUninit::<libc::stat>::zeroed();
    // SAFETY: `fd` is live and `stat` is writable storage for `libc::stat`.
    if unsafe { libc::fstat(file_descriptor, stat.as_mut_ptr()) } != 0 {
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
    fn from_stat(status: libc::stat) -> Self {
        Self {
            dev: status.st_dev as u64,
            ino: status.st_ino as u64,
            mode: status.st_mode as u32,
            nlink: status.st_nlink as u64,
            uid: status.st_uid,
            gid: status.st_gid,
            size: status.st_size.max(0) as u64,
            mtime: status.st_mtime as i64,
            mtime_nsec: status.st_mtime_nsec as i64,
            ctime: status.st_ctime as i64,
            ctime_nsec: status.st_ctime_nsec as i64,
        }
    }

    pub(super) fn from_file(file: &std::fs::File) -> io::Result<Self> {
        descriptor_metadata(file.as_raw_fd())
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
            let absolute_seconds = secs.unsigned_abs();
            let sub = if nsecs == 0 {
                Duration::new(absolute_seconds, 0)
            } else {
                Duration::new(absolute_seconds.saturating_sub(1), 1_000_000_000 - nsecs)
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

    pub(super) fn volume_serial_number(&self) -> Option<u32> {
        None
    }
}

pub(super) fn set_file_permissions(
    file: &std::fs::File,
    permissions: PermissionsInner,
) -> io::Result<()> {
    file.set_permissions(std::fs::Permissions::from_mode(permissions.mode()))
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

    pub(super) fn listing_metadata(&self) -> Option<&MetadataInner> {
        None
    }

    pub(super) fn metadata(&self) -> io::Result<MetadataInner> {
        let name_c_string = os_str_to_cstring(&self.name)?;
        fstatat_name(
            self.parent.as_raw_fd(),
            &name_c_string,
            libc::AT_SYMLINK_NOFOLLOW,
        )
    }

    pub(super) fn open(&self) -> io::Result<std::fs::File> {
        let mut options = OpenOptions::new();
        options.read(true);
        open_with_confined(self.parent.as_raw_fd(), Path::new(&self.name), &options)
    }

    pub(super) fn open_dir(&self) -> io::Result<DirInner> {
        let file_descriptor =
            open_confined_directory(self.parent.as_raw_fd(), Path::new(&self.name))?;
        Ok(DirInner {
            fd: file_descriptor,
        })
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
            Self::Borrowed(file_descriptor) => file_descriptor.as_raw_fd(),
            Self::Owned(file_descriptor) => file_descriptor.as_raw_fd(),
        }
    }
}

#[derive(Debug)]
pub(super) struct DirInner {
    fd: OwnedFd,
}

impl DirInner {
    pub(super) fn open_ambient_dir(path: &Path) -> io::Result<Self> {
        let path_c_string = os_str_to_cstring(path.as_os_str())?;
        // SAFETY: `cpath` is a valid NUL-terminated path.
        let file_descriptor = unsafe {
            libc::open(
                path_c_string.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
            )
        };
        if file_descriptor < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: `fd` is freshly opened and owned here.
        Ok(Self {
            fd: unsafe { OwnedFd::from_raw_fd(file_descriptor) },
        })
    }

    pub(super) fn try_clone(&self) -> io::Result<Self> {
        Ok(Self {
            fd: duplicate_file_descriptor(self.fd.as_raw_fd())?,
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
            let name_c_string = os_str_to_cstring(part)?;
            current = DirectoryDescriptor::Owned(open_directory_at_without_following_links(
                current.as_raw_fd(),
                &name_c_string,
            )?);
        }
        Ok(current)
    }

    pub(super) fn open_dir(&self, path: &Path, follow: FollowSymlinks) -> io::Result<Self> {
        if follow == FollowSymlinks::Yes {
            let file_descriptor = open_confined_directory(self.fd.as_raw_fd(), path)?;
            return Ok(Self {
                fd: file_descriptor,
            });
        }
        match validate_relative_path(path)? {
            ValidatedPath::Dot => self.try_clone(),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory: _,
            } => {
                let parent = self.walk_parents(&parents)?;
                let file_descriptor = with_component_cstr(leaf, |name_c_string| {
                    open_directory_at_without_following_links(parent.as_raw_fd(), name_c_string)
                })?;
                Ok(Self {
                    fd: file_descriptor,
                })
            }
        }
    }

    pub(super) fn open_with(
        &self,
        path: &Path,
        options: &OpenOptions,
    ) -> io::Result<std::fs::File> {
        if options.follow == FollowSymlinks::Yes && (options.custom_flags & libc::O_NOFOLLOW) == 0 {
            return open_with_confined(self.fd.as_raw_fd(), path, options);
        }
        let flags = build_open_flags(options)? | libc::O_NOFOLLOW;
        let (parent, leaf, trailing_directory) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return open_dot_as_file(self.fd.as_raw_fd(), options),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        let mode = options.mode as libc::c_uint;
        with_component_cstr(leaf, |name_c_string| {
            if trailing_directory {
                let directory_descriptor =
                    open_directory_at_without_following_links(parent.as_raw_fd(), name_c_string)?;
                return open_dot_as_file(directory_descriptor.as_raw_fd(), options);
            }
            // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
            let file_descriptor =
                unsafe { libc::openat(parent.as_raw_fd(), name_c_string.as_ptr(), flags, mode) };
            if file_descriptor < 0 {
                return Err(io::Error::last_os_error());
            }
            // SAFETY: `fd` is freshly opened and exclusively owned.
            Ok(unsafe { std::fs::File::from_raw_fd(file_descriptor) })
        })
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
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory: _,
            } => {
                if !builder.recursive {
                    let parent = self.walk_parents(&parents)?;
                    let name_c_string = os_str_to_cstring(leaf)?;
                    // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
                    if unsafe { libc::mkdirat(parent.as_raw_fd(), name_c_string.as_ptr(), mode) }
                        != 0
                    {
                        return Err(io::Error::last_os_error());
                    }
                    return Ok(());
                }
                let mut current = DirectoryDescriptor::Borrowed(self.fd.as_fd());
                for part in parents.into_iter().chain(std::iter::once(leaf)) {
                    let name_c_string = os_str_to_cstring(part)?;
                    // SAFETY: `current` is a live directory fd and `cname` is NUL-terminated.
                    if unsafe { libc::mkdirat(current.as_raw_fd(), name_c_string.as_ptr(), mode) }
                        != 0
                    {
                        let error = io::Error::last_os_error();
                        if error.kind() != io::ErrorKind::AlreadyExists {
                            return Err(error);
                        }
                    }
                    current =
                        DirectoryDescriptor::Owned(open_directory_at_without_following_links(
                            current.as_raw_fd(),
                            &name_c_string,
                        )?);
                }
                Ok(())
            }
        }
    }

    pub(super) fn entries_with_volume(
        &self,
        _volume_serial_number: Option<u32>,
    ) -> io::Result<ReadDirInner> {
        self.entries()
    }
    pub(super) fn scan_entries_with_volume<Error>(
        &mut self,
        _volume_serial_number: Option<u32>,
        rewind: bool,
        scratch_words: &mut Vec<u64>,
        mut visit: impl FnMut(&OsStr, ScannedEntryKind, Option<MetadataInner>) -> Result<(), Error>,
    ) -> Result<Result<(), Error>, io::Error> {
        #[cfg(target_os = "linux")]
        {
            let dir_fd = self.fd.as_raw_fd();
            if rewind {
                // SAFETY: `dir_fd` is exclusively borrowed by `&mut self`; rewinding
                // resets the directory stream cursor to entry 0 without reopening.
                if unsafe { libc::lseek(dir_fd, 0, libc::SEEK_SET) } < 0 {
                    return Err(io::Error::last_os_error());
                }
            }
            const SCAN_BUFFER_WORDS: usize = (64 * 1024) / 8;
            if scratch_words.len() < SCAN_BUFFER_WORDS {
                scratch_words.resize(SCAN_BUFFER_WORDS, 0);
            }
            let buffer_ptr = scratch_words.as_mut_ptr().cast::<u8>();
            let buffer_bytes = scratch_words.len() * 8;
            loop {
                // SAFETY: `dir_fd` is an open directory descriptor exclusively
                // borrowed via `&mut self`, and `buffer_ptr` has `buffer_bytes`
                // aligned writable bytes for `getdents64`.
                let bytes_read = unsafe {
                    libc::syscall(libc::SYS_getdents64, dir_fd, buffer_ptr, buffer_bytes)
                };
                if bytes_read < 0 {
                    let error = io::Error::last_os_error();
                    if error.kind() == io::ErrorKind::Interrupted {
                        continue;
                    }
                    return Err(error);
                }
                if bytes_read == 0 {
                    return Ok(Ok(()));
                }
                let valid_bytes = bytes_read as usize;
                let mut entry_offset = 0usize;
                // Kernel `linux_dirent64` ABI:
                //   0..8   u64 d_ino
                //   8..16  i64 d_off
                //  16..18  u16 d_reclen
                //  18      u8  d_type
                //  19..    NUL-terminated d_name
                const RECLEN_OFFSET: usize = 16;
                const TYPE_OFFSET: usize = 18;
                const NAME_OFFSET: usize = 19;
                while entry_offset < valid_bytes {
                    if entry_offset + NAME_OFFSET > valid_bytes {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "truncated getdents64 header",
                        ));
                    }
                    // SAFETY: `entry_offset + NAME_OFFSET <= valid_bytes` guarantees
                    // `d_reclen` and `d_type` lie inside the kernel-filled buffer.
                    let record_len = unsafe {
                        let lo = *buffer_ptr.add(entry_offset + RECLEN_OFFSET);
                        let hi = *buffer_ptr.add(entry_offset + RECLEN_OFFSET + 1);
                        usize::from(u16::from_ne_bytes([lo, hi]))
                    };
                    if record_len < NAME_OFFSET || entry_offset + record_len > valid_bytes {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            "invalid getdents64 record length",
                        ));
                    }
                    let d_type = unsafe { *buffer_ptr.add(entry_offset + TYPE_OFFSET) };
                    let name_max_len = record_len - NAME_OFFSET;
                    // SAFETY: `d_name` lies inside `buffer_ptr[entry_offset..entry_offset+record_len]`
                    // and Linux guarantees a NUL terminator within `record_len`.
                    let name_region = unsafe {
                        std::slice::from_raw_parts(
                            buffer_ptr.add(entry_offset + NAME_OFFSET),
                            name_max_len,
                        )
                    };
                    let nul_position =
                        name_region
                            .iter()
                            .position(|&byte| byte == 0)
                            .ok_or_else(|| {
                                io::Error::new(
                                    io::ErrorKind::InvalidData,
                                    "unterminated getdents64 entry name",
                                )
                            })?;
                    let name_bytes = &name_region[..nul_position];
                    entry_offset += record_len;
                    if name_bytes == b"." || name_bytes == b".." {
                        continue;
                    }
                    let (kind, fallback_meta) = match d_type {
                        libc::DT_DIR => (ScannedEntryKind::Directory, None),
                        libc::DT_REG => (ScannedEntryKind::File, None),
                        libc::DT_UNKNOWN => {
                            // SAFETY: `name_region[nul_position] == 0` and no earlier NUL exists.
                            let cname = unsafe {
                                CStr::from_bytes_with_nul_unchecked(&name_region[..=nul_position])
                            };
                            let meta = fstatat_name(dir_fd, cname, libc::AT_SYMLINK_NOFOLLOW)?;
                            let file_type = meta.file_type();
                            let kind = if file_type.is_symlink() {
                                ScannedEntryKind::Other
                            } else if file_type.is_dir() {
                                ScannedEntryKind::Directory
                            } else if file_type.is_file() {
                                ScannedEntryKind::File
                            } else {
                                ScannedEntryKind::Other
                            };
                            (kind, Some(meta))
                        }
                        _ => (ScannedEntryKind::Other, None),
                    };
                    if let Err(callback_error) =
                        visit(OsStr::from_bytes(name_bytes), kind, fallback_meta)
                    {
                        return Ok(Err(callback_error));
                    }
                }
            }
        }
        #[cfg(not(target_os = "linux"))]
        {
            let _ = (rewind, scratch_words);
            let dir_fd = self.fd.as_raw_fd();
            let scan_descriptor = open_directory_at_without_following_links(dir_fd, c".")?;
            let raw_scan_descriptor = std::os::fd::IntoRawFd::into_raw_fd(scan_descriptor);
            // SAFETY: `raw_scan_descriptor` is freshly opened and transferred to `fdopendir`.
            let directory_stream = unsafe { libc::fdopendir(raw_scan_descriptor) };
            if directory_stream.is_null() {
                let open_error = io::Error::last_os_error();
                // SAFETY: `fdopendir` failed so we still own `raw_scan_descriptor`.
                unsafe {
                    let _ = libc::close(raw_scan_descriptor);
                }
                return Err(open_error);
            }
            struct DirGuard(*mut libc::DIR);
            impl Drop for DirGuard {
                fn drop(&mut self) {
                    // SAFETY: `self.0` was opened by `fdopendir` and closed once on drop.
                    unsafe {
                        let _ = libc::closedir(self.0);
                    }
                }
            }
            let _guard = DirGuard(directory_stream);
            loop {
                set_errno(0);
                // SAFETY: `directory_stream` is live and exclusively held here.
                let raw_entry = unsafe { libc::readdir(directory_stream) };
                if raw_entry.is_null() {
                    let read_error = io::Error::last_os_error();
                    return if read_error.raw_os_error() == Some(0) {
                        Ok(Ok(()))
                    } else {
                        Err(read_error)
                    };
                }
                // SAFETY: `raw_entry` is valid until the next `readdir` call.
                let (cname, d_type) = unsafe {
                    (
                        CStr::from_ptr((*raw_entry).d_name.as_ptr()),
                        (*raw_entry).d_type,
                    )
                };
                let name_bytes = cname.to_bytes();
                if name_bytes == b"." || name_bytes == b".." {
                    continue;
                }
                let (kind, fallback_meta) = match d_type {
                    libc::DT_DIR => (ScannedEntryKind::Directory, None),
                    libc::DT_REG => (ScannedEntryKind::File, None),
                    libc::DT_UNKNOWN => {
                        let meta = fstatat_name(dir_fd, cname, libc::AT_SYMLINK_NOFOLLOW)?;
                        let file_type = meta.file_type();
                        let kind = if file_type.is_symlink() {
                            ScannedEntryKind::Other
                        } else if file_type.is_dir() {
                            ScannedEntryKind::Directory
                        } else if file_type.is_file() {
                            ScannedEntryKind::File
                        } else {
                            ScannedEntryKind::Other
                        };
                        (kind, Some(meta))
                    }
                    _ => (ScannedEntryKind::Other, None),
                };
                if let Err(callback_error) =
                    visit(OsStr::from_bytes(name_bytes), kind, fallback_meta)
                {
                    return Ok(Err(callback_error));
                }
            }
        }
    }

    pub(super) fn entries(&self) -> io::Result<ReadDirInner> {
        // Open a fresh descriptor for `fdopendir` so the directory stream has
        // its own seek offset independent of `self.fd` and concurrent scans.
        let scan_descriptor = open_directory_at_without_following_links(self.fd.as_raw_fd(), c".")?;
        let parent = Arc::new(duplicate_file_descriptor(self.fd.as_raw_fd())?);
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
        descriptor_metadata(self.fd.as_raw_fd())
    }

    pub(super) fn symlink_metadata(&self, path: &Path) -> io::Result<MetadataInner> {
        match validate_relative_path(path)? {
            ValidatedPath::Dot => self.dir_metadata(),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => {
                let parent = self.walk_parents(&parents)?;
                with_component_cstr(leaf, |name_c_string| {
                    if trailing_directory {
                        let directory_descriptor = open_directory_at_without_following_links(
                            parent.as_raw_fd(),
                            name_c_string,
                        )?;
                        return descriptor_metadata(directory_descriptor.as_raw_fd());
                    }
                    fstatat_name(parent.as_raw_fd(), name_c_string, libc::AT_SYMLINK_NOFOLLOW)
                })
            }
        }
    }

    pub(super) fn metadata(&self, path: &Path) -> io::Result<MetadataInner> {
        resolve_confined_from(
            self.fd.as_raw_fd(),
            path,
            descriptor_metadata,
            |parent, name_c_string| {
                let metadata = fstatat_name(parent, name_c_string, libc::AT_SYMLINK_NOFOLLOW)?;
                if metadata.file_type().is_symlink() {
                    return Ok(LeafOutcome::Symlink(readlinkat_name(
                        parent,
                        name_c_string,
                    )?));
                }
                Ok(LeafOutcome::Done(metadata))
            },
        )
    }

    pub(super) fn set_permissions(
        &self,
        path: &Path,
        permissions: PermissionsInner,
    ) -> io::Result<()> {
        let mode = permissions.mode() as libc::mode_t;
        resolve_confined_from(
            self.fd.as_raw_fd(),
            path,
            |file_descriptor| set_descriptor_permissions(file_descriptor, mode),
            |parent, name_c_string| chmod_leaf_nofollow(parent, name_c_string, mode),
        )
    }

    pub(super) fn remove_file(&self, path: &Path) -> io::Result<()> {
        let (parent, leaf, trailing_directory) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        let name_c_string = os_str_to_cstring(leaf)?;
        if trailing_directory {
            let metadata = fstatat_name(
                parent.as_raw_fd(),
                &name_c_string,
                libc::AT_SYMLINK_NOFOLLOW,
            )?;
            return Err(if metadata.file_type().is_dir() {
                io::Error::new(
                    io::ErrorKind::IsADirectory,
                    "cannot remove directory with remove_file",
                )
            } else {
                io::Error::new(
                    io::ErrorKind::NotADirectory,
                    "path component is not a directory",
                )
            });
        }
        // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
        if unsafe { libc::unlinkat(parent.as_raw_fd(), name_c_string.as_ptr(), 0) } != 0 {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    pub(super) fn remove_dir(&self, path: &Path) -> io::Result<()> {
        let (parent, leaf) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory: _,
            } => (self.walk_parents(&parents)?, leaf),
        };
        let name_c_string = os_str_to_cstring(leaf)?;
        // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
        if unsafe {
            libc::unlinkat(
                parent.as_raw_fd(),
                name_c_string.as_ptr(),
                libc::AT_REMOVEDIR,
            )
        } != 0
        {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    pub(super) fn remove_dir_all(&self, path: &Path) -> io::Result<()> {
        let (parent, leaf, trailing_directory) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        let name_c_string = os_str_to_cstring(leaf)?;
        let metadata = fstatat_name(
            parent.as_raw_fd(),
            &name_c_string,
            libc::AT_SYMLINK_NOFOLLOW,
        )?;
        if metadata.file_type().is_dir() {
            let child = DirInner {
                fd: open_directory_at_without_following_links(parent.as_raw_fd(), &name_c_string)?,
            };
            child.remove_children()?;
            // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
            if unsafe {
                libc::unlinkat(
                    parent.as_raw_fd(),
                    name_c_string.as_ptr(),
                    libc::AT_REMOVEDIR,
                )
            } != 0
            {
                return Err(io::Error::last_os_error());
            }
        } else if trailing_directory {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "path component is not a directory",
            ));
        } else {
            // SAFETY: `parent` is a live directory fd and `cname` is NUL-terminated.
            if unsafe { libc::unlinkat(parent.as_raw_fd(), name_c_string.as_ptr(), 0) } != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        Ok(())
    }

    fn drain_non_dirs_and_collect_subdirs(&self) -> io::Result<Vec<CString>> {
        // Best-effort `0o700` so read-only subdirectories can be emptied when owned by us.
        // SAFETY: `self.fd` is a live directory descriptor; ignore chmod failures on read-only mounts.
        let _ = unsafe { libc::fchmod(self.fd.as_raw_fd(), 0o700) };
        let mut files = Vec::new();
        let mut subdirs = Vec::new();
        // Collect all entry names and close the `DIR*` stream before calling
        // `unlinkat` or descending: POSIX/APFS does not guarantee `readdir`
        // sees every remaining entry if entries are unlinked mid-iteration, and
        // closing the stream keeps active FDs at one per depth level.
        {
            for entry in self.entries()? {
                let entry = entry?;
                let name_c_string = os_str_to_cstring(&entry.file_name())?;
                if entry.file_type()?.is_dir() {
                    subdirs.push(name_c_string);
                } else {
                    files.push(name_c_string);
                }
            }
        }
        for name_c_string in files {
            // SAFETY: `self.fd` is a live directory fd and `cname` is NUL-terminated.
            if unsafe { libc::unlinkat(self.fd.as_raw_fd(), name_c_string.as_ptr(), 0) } != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        Ok(subdirs)
    }

    fn remove_children(&self) -> io::Result<()> {
        struct PendingDir {
            dir: DirInner,
            name: CString,
            subdirs: Vec<CString>,
        }

        let mut root_subdirs = self.drain_non_dirs_and_collect_subdirs()?;
        let mut stack: Vec<PendingDir> = Vec::new();
        while let Some(child_name) = root_subdirs.pop() {
            let child_directory = DirInner {
                fd: open_directory_at_without_following_links(self.fd.as_raw_fd(), &child_name)?,
            };
            let child_subdirs = child_directory.drain_non_dirs_and_collect_subdirs()?;
            stack.push(PendingDir {
                dir: child_directory,
                name: child_name,
                subdirs: child_subdirs,
            });
            while let Some(top) = stack.last_mut() {
                if let Some(next_subdirectory_name) = top.subdirs.pop() {
                    let subdirectory = DirInner {
                        fd: open_directory_at_without_following_links(
                            top.dir.fd.as_raw_fd(),
                            &next_subdirectory_name,
                        )?,
                    };
                    let child_subdirectories = subdirectory.drain_non_dirs_and_collect_subdirs()?;
                    stack.push(PendingDir {
                        dir: subdirectory,
                        name: next_subdirectory_name,
                        subdirs: child_subdirectories,
                    });
                } else {
                    let finished = stack.pop().expect("non-empty removal stack");
                    // Close the child descriptor before unlinking its directory entry.
                    drop(finished.dir);
                    let parent_descriptor = stack
                        .last()
                        .map_or(self.fd.as_raw_fd(), |parent| parent.dir.fd.as_raw_fd());
                    // SAFETY: `parent_fd` is a live directory fd and `finished.name` is NUL-terminated.
                    if unsafe {
                        libc::unlinkat(
                            parent_descriptor,
                            finished.name.as_ptr(),
                            libc::AT_REMOVEDIR,
                        )
                    } != 0
                    {
                        return Err(io::Error::last_os_error());
                    }
                }
            }
        }
        Ok(())
    }

    // POSIX has no `unlink_fd` for an open directory, so after emptying it we
    // open `..` and match `(dev, ino)` to unlink our own entry from the parent.
    pub(super) fn remove_open_dir_all(self) -> io::Result<()> {
        self.remove_children()?;
        let directory_metadata = self.dir_metadata()?;
        let parent = DirInner {
            fd: open_directory_at_without_following_links(self.fd.as_raw_fd(), c"..")?,
        };
        for entry in parent.entries()? {
            let entry = entry?;
            let name = entry.file_name();
            let metadata = match entry.metadata() {
                Ok(metadata) => metadata,
                Err(error) if error.kind() == io::ErrorKind::NotFound => continue,
                Err(error) => return Err(error),
            };
            if metadata.dev() == directory_metadata.dev()
                && metadata.ino() == directory_metadata.ino()
            {
                let name_c_string = os_str_to_cstring(&name)?;
                // SAFETY: `parent.fd` is a live directory fd and `cname` is NUL-terminated.
                if unsafe {
                    libc::unlinkat(
                        parent.fd.as_raw_fd(),
                        name_c_string.as_ptr(),
                        libc::AT_REMOVEDIR,
                    )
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

    pub(super) fn rename(&self, from: &Path, to_directory: &Self, to: &Path) -> io::Result<()> {
        let (from_parent, from_leaf, from_trailing_directory) = match validate_relative_path(from)?
        {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        let (to_parent, to_leaf, to_trailing_directory) = match validate_relative_path(to)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (
                to_directory.walk_parents(&parents)?,
                leaf,
                trailing_directory,
            ),
        };
        let cfrom = os_str_to_cstring(from_leaf)?;
        let cto = os_str_to_cstring(to_leaf)?;
        if from_trailing_directory || to_trailing_directory {
            let from_metadata =
                fstatat_name(from_parent.as_raw_fd(), &cfrom, libc::AT_SYMLINK_NOFOLLOW)?;
            if !from_metadata.file_type().is_dir() {
                return Err(io::Error::new(
                    io::ErrorKind::NotADirectory,
                    "path component is not a directory",
                ));
            }
        }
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
        source_path: &Path,
        destination_directory: &Self,
        destination_path: &Path,
    ) -> io::Result<()> {
        let (source_parent, source_leaf, source_trailing_directory) =
            match validate_relative_path(source_path)? {
                ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
                ValidatedPath::Relative {
                    parents,
                    leaf,
                    trailing_directory,
                } => (self.walk_parents(&parents)?, leaf, trailing_directory),
            };
        let (destination_parent, destination_leaf, destination_trailing_directory) =
            match validate_relative_path(destination_path)? {
                ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
                ValidatedPath::Relative {
                    parents,
                    leaf,
                    trailing_directory,
                } => (
                    destination_directory.walk_parents(&parents)?,
                    leaf,
                    trailing_directory,
                ),
            };
        if source_trailing_directory || destination_trailing_directory {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "cannot hard-link path with trailing directory separator",
            ));
        }
        let csrc = os_str_to_cstring(source_leaf)?;
        let cdst = os_str_to_cstring(destination_leaf)?;
        // SAFETY: Both parent descriptors are live and both names are NUL-terminated.
        // Flags = 0 does not follow symlinks on the source path.
        if unsafe {
            libc::linkat(
                source_parent.as_raw_fd(),
                csrc.as_ptr(),
                destination_parent.as_raw_fd(),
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
        let (parent, leaf, trailing_directory) = match validate_relative_path(path)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        if trailing_directory {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "cannot read symbolic link with trailing directory separator",
            ));
        }
        let name_c_string = os_str_to_cstring(leaf)?;
        readlinkat_name(parent.as_raw_fd(), &name_c_string)
    }

    pub(super) fn symlink_file(&self, original: &Path, link: &Path) -> io::Result<()> {
        let (parent, leaf, trailing_directory) = match validate_relative_path(link)? {
            ValidatedPath::Dot => return Err(io::Error::from(io::ErrorKind::InvalidInput)),
            ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory,
            } => (self.walk_parents(&parents)?, leaf, trailing_directory),
        };
        if trailing_directory {
            return Err(io::Error::new(
                io::ErrorKind::NotADirectory,
                "cannot create symbolic link with trailing directory separator",
            ));
        }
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
