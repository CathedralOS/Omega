// Handle-anchored, symlink-safe capability filesystem operations replacing
// `cap-std`, `cap-fs-ext`, and `cap-primitives` across `source-rust/`.
//
// Every relative path passes through `validate_relative_path`, which strips `.`
// components and rejects `..`, root, and Windows prefix components before any
// OS call. Backends therefore only ever receive single-component names:
// - On Unix (`unix.rs`), we walk intermediate parent directories one component
//   at a time via `openat` with `O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC` and run
//   leaf operations via `*at` syscalls (`openat`, `mkdirat`, `unlinkat`,
//   `renameat`, `linkat`, `readlinkat`, `fstatat`, `fchmodat`, `fdopendir`).
//   Operations with `FollowSymlinks::Yes` resolve symbolic links strictly
//   inside the capability root using an open directory stack and a 40-hop cap,
//   never letting the kernel follow an escaping link.
// - On Windows (`windows.rs`), we walk intermediate parents via native NT
//   handle-relative `NtCreateFile(RootDirectory = parent, FILE_OPEN_REPARSE_POINT)`
//   and run leaf operations via `SetFileInformationByHandle`,
//   `GetFileInformationByHandle`, `NtQueryDirectoryFile`, and
//   `DeviceIoControl(FSCTL_GET_REPARSE_POINT)`, likewise confining
//   `FollowSymlinks::Yes` resolution strictly to relative links inside the root.
// - `Dir::canonicalize` expands relative symbolic links strictly inside the
//   capability root with a 40-hop loop cap, refusing any `..` or link target
//   that would climb above the root.

// Scope boundary: opening a capability root requires an explicit
// `AmbientAuthority` token via `Dir::open_ambient_dir`. Once open, operations
// never resolve host pathnames, with one Windows-only exception:
// `windows.rs::symlink_file` queries `GetFinalPathNameByHandleW` on the
// already-walked parent handle because Win32 has no handle-relative symlink
// creation API.

#[cfg(unix)]
mod unix;
#[cfg(windows)]
mod windows;

#[cfg(unix)]
use unix as imp;
#[cfg(windows)]
use windows as imp;

/// Capability token mirroring `cap_std::AmbientAuthority` for explicit root opens.
#[derive(Clone, Copy, Debug)]
pub struct AmbientAuthority(());

/// Obtain the ambient authority token required by `Dir::open_ambient_dir`.
#[must_use]
pub const fn ambient_authority() -> AmbientAuthority {
    AmbientAuthority(())
}

pub mod time {
    use std::time::{Duration, SystemTimeError};

    /// System timestamp wrapper matching `cap_std::time::SystemTime`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
    pub struct SystemTime(std::time::SystemTime);

    impl SystemTime {
        #[must_use]
        pub const fn from_std(time: std::time::SystemTime) -> Self {
            Self(time)
        }

        #[must_use]
        pub const fn into_std(self) -> std::time::SystemTime {
            self.0
        }

        pub fn duration_since(self, earlier: Self) -> Result<Duration, SystemTimeError> {
            self.0.duration_since(earlier.0)
        }

        pub fn elapsed(self) -> Result<Duration, SystemTimeError> {
            self.0.elapsed()
        }
    }
}

pub mod fs {
    use super::AmbientAuthority;
    use super::imp;
    use super::time::SystemTime;
    use std::ffi::OsString;
    use std::io::{self, Read, Seek, SeekFrom, Write};
    use std::path::{Component, Path, PathBuf};

    /// Controls whether the final path component may traverse a symbolic link.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum FollowSymlinks {
        Yes,
        No,
    }

    /// Maximum number of symbolic link hops allowed per confined path resolution
    /// (matching POSIX `SYMLOOP_MAX`).
    pub(super) const MAX_SYMLINK_HOPS: usize = 40;

    /// Returns `true` when `path` syntactically demands a directory target via
    /// a trailing path separator (`a/`) or a trailing `/.` component (`a/.`).
    pub(super) fn path_requires_directory(path: &Path) -> bool {
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStrExt;
            let bytes = path.as_os_str().as_bytes();
            bytes.last() == Some(&b'/') || bytes.ends_with(b"/.")
        }
        #[cfg(windows)]
        {
            use std::os::windows::ffi::OsStrExt;
            let units: Vec<u16> = path.as_os_str().encode_wide().collect();
            let is_separator = |unit: u16| unit == b'/' as u16 || unit == b'\\' as u16;
            match units.as_slice() {
                [.., last] if is_separator(*last) => true,
                [.., previous, last] if is_separator(*previous) && *last == b'.' as u16 => true,
                _ => false,
            }
        }
        #[cfg(not(any(unix, windows)))]
        {
            let text = path.to_string_lossy();
            text.ends_with('/') || text.ends_with("/.")
        }
    }

    /// Validate a symbolic link target and prepend its relative components to
    /// `queue`, refusing empty targets, absolute paths, and Windows prefixes.
    /// Preserves a trailing directory separator or `/.` as a trailing `"."`
    /// marker so symlink targets pointing to non-directories with a trailing
    /// slash fail with `NotADirectory`.
    pub(super) fn push_confined_symlink_target(
        target: &Path,
        queue: &mut std::collections::VecDeque<OsString>,
    ) -> io::Result<()> {
        if target.as_os_str().is_empty() {
            return Err(io::Error::new(
                io::ErrorKind::NotFound,
                "empty symbolic link target",
            ));
        }
        let mut target_parts = Vec::new();
        for component in target.components() {
            match component {
                Component::CurDir => {}
                Component::ParentDir => target_parts.push(OsString::from("..")),
                Component::Normal(part) => target_parts.push(part.to_os_string()),
                Component::RootDir | Component::Prefix(_) => {
                    return Err(io::Error::new(
                        io::ErrorKind::PermissionDenied,
                        "symbolic link escapes capability directory",
                    ));
                }
            }
        }
        if path_requires_directory(target) {
            target_parts.push(OsString::from("."));
        }
        for segment in target_parts.into_iter().rev() {
            queue.push_front(segment);
        }
        Ok(())
    }

    /// Validated relative path components inside a capability directory.
    pub(super) enum ValidatedPath<'a> {
        /// `.` (the capability directory itself).
        Dot,
        /// Zero or more intermediate directory components plus one final leaf.
        Relative {
            parents: Vec<&'a std::ffi::OsStr>,
            leaf: &'a std::ffi::OsStr,
            trailing_directory: bool,
        },
    }

    pub(super) fn validate_relative_path(path: &Path) -> io::Result<ValidatedPath<'_>> {
        let mut parents = Vec::new();
        let mut leaf: Option<&std::ffi::OsStr> = None;
        for component in path.components() {
            match component {
                Component::CurDir => {}
                Component::Normal(part) => {
                    if part.is_empty() {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidInput,
                            "empty path component",
                        ));
                    }
                    if let Some(previous_leaf) = leaf.replace(part) {
                        parents.push(previous_leaf);
                    }
                }
                Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                    return Err(io::Error::new(
                        io::ErrorKind::PermissionDenied,
                        "path escapes capability directory",
                    ));
                }
            }
        }
        match leaf {
            None => {
                if path.as_os_str().is_empty() {
                    Err(io::Error::new(io::ErrorKind::NotFound, "empty path"))
                } else {
                    Ok(ValidatedPath::Dot)
                }
            }
            Some(leaf) => Ok(ValidatedPath::Relative {
                parents,
                leaf,
                trailing_directory: path_requires_directory(path),
            }),
        }
    }

    /// Options controlling capability-relative file opens.
    #[derive(Clone, Debug)]
    pub struct OpenOptions {
        pub(super) read: bool,
        pub(super) write: bool,
        pub(super) append: bool,
        pub(super) truncate: bool,
        pub(super) create: bool,
        pub(super) create_new: bool,
        pub(super) follow: FollowSymlinks, // Applies to the final leaf only; intermediate parents never follow symlinks.
        pub(super) nonblock: bool,
        pub(super) sync: bool,
        #[cfg(unix)]
        pub(super) mode: u32, // Defaults to `0o666` (subject to process umask).
        #[cfg(unix)]
        pub(super) custom_flags: i32,
    }

    impl Default for OpenOptions {
        fn default() -> Self {
            Self::new()
        }
    }

    impl OpenOptions {
        #[must_use]
        pub fn new() -> Self {
            Self {
                read: false,
                write: false,
                append: false,
                truncate: false,
                create: false,
                create_new: false,
                follow: FollowSymlinks::Yes,
                nonblock: false,
                sync: false,
                #[cfg(unix)]
                mode: 0o666,
                #[cfg(unix)]
                custom_flags: 0,
            }
        }

        pub fn read(&mut self, read: bool) -> &mut Self {
            self.read = read;
            self
        }

        pub fn write(&mut self, write: bool) -> &mut Self {
            self.write = write;
            self
        }

        pub fn append(&mut self, append: bool) -> &mut Self {
            self.append = append;
            self
        }

        pub fn truncate(&mut self, truncate: bool) -> &mut Self {
            self.truncate = truncate;
            self
        }

        pub fn create(&mut self, create: bool) -> &mut Self {
            self.create = create;
            self
        }

        pub fn create_new(&mut self, create_new: bool) -> &mut Self {
            self.create_new = create_new;
            self
        }

        pub fn follow(&mut self, follow: FollowSymlinks) -> &mut Self {
            self.follow = follow;
            self
        }

        pub fn nonblock(&mut self, nonblock: bool) -> &mut Self {
            self.nonblock = nonblock;
            self
        }

        pub fn sync(&mut self, sync: bool) -> &mut Self {
            self.sync = sync;
            self
        }

        #[cfg(unix)]
        pub fn mode(&mut self, mode: u32) -> &mut Self {
            self.mode = mode;
            self
        }

        #[cfg(unix)]
        pub fn custom_flags(&mut self, flags: i32) -> &mut Self {
            self.custom_flags = flags;
            self
        }
    }

    /// Directory builder options for `Dir::create_dir_with`.
    #[derive(Clone, Debug)]
    pub struct DirBuilder {
        pub(super) recursive: bool,
        #[cfg(unix)]
        pub(super) mode: u32,
    }

    impl Default for DirBuilder {
        fn default() -> Self {
            Self::new()
        }
    }

    impl DirBuilder {
        #[must_use]
        pub fn new() -> Self {
            Self {
                recursive: false,
                #[cfg(unix)]
                mode: 0o777,
            }
        }

        pub fn recursive(&mut self, recursive: bool) -> &mut Self {
            self.recursive = recursive;
            self
        }

        #[cfg(unix)]
        pub fn mode(&mut self, mode: u32) -> &mut Self {
            self.mode = mode;
            self
        }
    }

    /// File type classification (`is_file`, `is_dir`, `is_symlink`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct FileType(pub(super) imp::FileTypeInner);

    impl FileType {
        #[must_use]
        pub fn is_dir(&self) -> bool {
            self.0.is_dir()
        }

        #[must_use]
        pub fn is_file(&self) -> bool {
            self.0.is_file()
        }

        #[must_use]
        pub fn is_symlink(&self) -> bool {
            self.0.is_symlink()
        }
    }

    /// File permissions (`readonly` on all platforms, POSIX `mode` on Unix).
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Permissions(pub(super) imp::PermissionsInner);

    impl Permissions {
        #[must_use]
        pub fn readonly(&self) -> bool {
            self.0.readonly()
        }

        pub fn set_readonly(&mut self, readonly: bool) {
            self.0.set_readonly(readonly);
        }

        #[cfg(unix)]
        #[must_use]
        pub fn mode(&self) -> u32 {
            self.0.mode()
        }

        #[cfg(unix)]
        pub fn set_mode(&mut self, mode: u32) {
            self.0.set_mode(mode);
        }

        #[cfg(unix)]
        #[must_use]
        pub fn from_mode(mode: u32) -> Self {
            Self(imp::PermissionsInner::from_mode(mode))
        }
    }

    /// Handle-verified metadata including OS identity fields.
    #[derive(Clone, Debug)]
    pub struct Metadata(pub(super) imp::MetadataInner);

    impl Metadata {
        pub fn from_file(file: &std::fs::File) -> io::Result<Self> {
            imp::MetadataInner::from_file(file).map(Self)
        }

        #[cfg(windows)]
        #[must_use]
        pub fn from_just_metadata(metadata: std::fs::Metadata) -> Self {
            Self(imp::MetadataInner::from_just_metadata(metadata))
        }

        #[must_use]
        pub fn file_type(&self) -> FileType {
            FileType(self.0.file_type())
        }

        #[must_use]
        pub fn is_dir(&self) -> bool {
            self.file_type().is_dir()
        }

        #[must_use]
        pub fn is_file(&self) -> bool {
            self.file_type().is_file()
        }

        #[must_use]
        pub fn is_symlink(&self) -> bool {
            self.file_type().is_symlink()
        }

        #[must_use]
        pub fn len(&self) -> u64 {
            self.0.len()
        }

        #[must_use]
        pub fn is_empty(&self) -> bool {
            self.len() == 0
        }

        #[must_use]
        pub fn permissions(&self) -> Permissions {
            Permissions(self.0.permissions())
        }

        pub fn modified(&self) -> io::Result<SystemTime> {
            self.0.modified().map(SystemTime::from_std)
        }

        #[cfg(unix)]
        #[must_use]
        pub fn dev(&self) -> u64 {
            self.0.dev()
        }

        #[cfg(unix)]
        #[must_use]
        pub fn ino(&self) -> u64 {
            self.0.ino()
        }

        #[cfg(unix)]
        #[must_use]
        pub fn nlink(&self) -> u64 {
            self.0.nlink()
        }

        #[cfg(unix)]
        #[must_use]
        pub fn uid(&self) -> u32 {
            self.0.uid()
        }

        #[cfg(unix)]
        #[must_use]
        pub fn gid(&self) -> u32 {
            self.0.gid()
        }

        #[cfg(unix)]
        #[must_use]
        pub fn mode(&self) -> u32 {
            self.0.mode()
        }

        #[cfg(unix)]
        #[must_use]
        pub fn ctime(&self) -> i64 {
            self.0.ctime()
        }

        #[cfg(unix)]
        #[must_use]
        pub fn ctime_nsec(&self) -> i64 {
            self.0.ctime_nsec()
        }

        #[cfg(windows)]
        #[must_use]
        pub fn file_attributes(&self) -> u32 {
            self.0.file_attributes()
        }

        /// Windows volume serial number for object-identity checks; `None` on Unix.
        #[must_use]
        pub fn volume_serial_number(&self) -> Option<u32> {
            self.0.volume_serial_number()
        }

        #[cfg(windows)]
        #[must_use]
        pub fn file_index(&self) -> Option<u64> {
            self.0.file_index()
        }

        #[cfg(windows)]
        #[must_use]
        pub fn number_of_links(&self) -> Option<u32> {
            self.0.number_of_links()
        }

        #[cfg(windows)]
        #[must_use]
        pub fn nlink(&self) -> u64 {
            u64::from(self.0.number_of_links().unwrap_or(0))
        }

        /// Fail-closed OS object-identity comparison (`(dev, ino)` on Unix,
        /// `(volume_serial_number, file_index)` on Windows).
        #[must_use]
        pub fn same_identity(&self, other: &Self) -> bool {
            #[cfg(unix)]
            {
                self.dev() == other.dev() && self.ino() == other.ino()
            }
            #[cfg(windows)]
            {
                // Fail closed when either metadata came from `from_just_metadata`
                // and therefore lacks handle-derived volume serial / file index.
                matches!(
                    (
                        self.volume_serial_number(),
                        self.file_index(),
                        other.volume_serial_number(),
                        other.file_index(),
                    ),
                    (Some(left_volume), Some(left_index), Some(right_volume), Some(right_index)) if left_volume == right_volume && left_index == right_index
                )
            }
        }
    }

    /// Open file handle acquired through a capability directory.
    #[derive(Debug)]
    pub struct File(std::fs::File);

    impl File {
        #[must_use]
        pub fn from_std(file: std::fs::File) -> Self {
            Self(file)
        }

        #[must_use]
        pub fn into_std(self) -> std::fs::File {
            self.0
        }

        pub fn metadata(&self) -> io::Result<Metadata> {
            Metadata::from_file(&self.0)
        }

        pub fn set_len(&self, size: u64) -> io::Result<()> {
            self.0.set_len(size)
        }

        pub fn set_permissions(&self, permissions: Permissions) -> io::Result<()> {
            imp::set_file_permissions(&self.0, permissions.0)
        }

        pub fn set_times(&self, times: std::fs::FileTimes) -> io::Result<()> {
            self.0.set_times(times)
        }

        pub fn sync_all(&self) -> io::Result<()> {
            self.0.sync_all()
        }

        pub fn sync_data(&self) -> io::Result<()> {
            self.0.sync_data()
        }

        pub fn try_clone(&self) -> io::Result<Self> {
            self.0.try_clone().map(Self)
        }
    }

    impl Read for File {
        fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
            self.0.read(buffer)
        }
    }

    impl Read for &File {
        fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
            (&self.0).read(buffer)
        }
    }

    impl Write for File {
        fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
            self.0.write(buffer)
        }

        fn flush(&mut self) -> io::Result<()> {
            self.0.flush()
        }
    }

    impl Write for &File {
        fn write(&mut self, buffer: &[u8]) -> io::Result<usize> {
            (&self.0).write(buffer)
        }

        fn flush(&mut self) -> io::Result<()> {
            (&self.0).flush()
        }
    }

    impl Seek for File {
        fn seek(&mut self, position: SeekFrom) -> io::Result<u64> {
            self.0.seek(position)
        }
    }

    #[cfg(unix)]
    impl std::os::fd::AsRawFd for File {
        fn as_raw_fd(&self) -> std::os::fd::RawFd {
            self.0.as_raw_fd()
        }
    }

    #[cfg(unix)]
    impl std::os::fd::AsFd for File {
        fn as_fd(&self) -> std::os::fd::BorrowedFd<'_> {
            self.0.as_fd()
        }
    }

    #[cfg(windows)]
    impl std::os::windows::io::AsRawHandle for File {
        fn as_raw_handle(&self) -> std::os::windows::io::RawHandle {
            self.0.as_raw_handle()
        }
    }

    #[cfg(windows)]
    impl std::os::windows::io::AsHandle for File {
        fn as_handle(&self) -> std::os::windows::io::BorrowedHandle<'_> {
            self.0.as_handle()
        }
    }

    /// Reusable scratch buffer for zero-allocation directory scans (`Dir::scan_entries_with_volume`).
    #[derive(Default)]
    pub struct DirScanBuffer {
        pub(super) words: Vec<u64>,
    }

    impl DirScanBuffer {
        pub fn with_capacity_bytes(byte_capacity: usize) -> Self {
            Self {
                words: Vec::with_capacity(byte_capacity.div_ceil(8)),
            }
        }
    }

    /// Direct entry classification reported by `Dir::scan_entries_with_volume`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum ScannedEntryKind {
        Directory,
        File,
        Other,
    }

    /// Host-aware retained directory-handle ceiling for invocation-scoped workspace captures.
    #[must_use]
    pub fn recommended_retained_directory_handles() -> usize {
        imp::recommended_retained_directory_handles()
    }

    /// Directory entry yielded by `Dir::entries`.
    pub struct DirEntry(pub(super) imp::DirEntryInner);

    impl DirEntry {
        #[must_use]
        pub fn file_name(&self) -> OsString {
            self.0.file_name()
        }

        pub fn file_type(&self) -> io::Result<FileType> {
            self.0.file_type().map(FileType)
        }

        pub fn listing_metadata(&self) -> Option<Metadata> {
            self.0.listing_metadata().cloned().map(Metadata)
        }

        pub fn metadata(&self) -> io::Result<Metadata> {
            self.0.metadata().map(Metadata)
        }

        pub fn open(&self) -> io::Result<File> {
            self.0.open().map(File)
        }

        pub fn open_dir(&self) -> io::Result<Dir> {
            self.0.open_dir().map(Dir)
        }
    }

    /// Iterator over direct entries of a capability directory.
    pub struct ReadDir(pub(super) imp::ReadDirInner);

    impl Iterator for ReadDir {
        type Item = io::Result<DirEntry>;

        fn next(&mut self) -> Option<Self::Item> {
            self.0.next().map(|entry_result| entry_result.map(DirEntry))
        }
    }

    /// Handle-anchored capability directory.
    #[derive(Debug)]
    pub struct Dir(pub(super) imp::DirInner);

    impl Dir {
        pub fn open_ambient_dir(
            path: impl AsRef<Path>,
            _ambient_authority: AmbientAuthority,
        ) -> io::Result<Self> {
            imp::DirInner::open_ambient_dir(path.as_ref()).map(Self)
        }

        pub fn try_clone(&self) -> io::Result<Self> {
            self.0.try_clone().map(Self)
        }

        pub fn sync_all(&self) -> io::Result<()> {
            self.0.sync_all()
        }

        pub fn open_dir(&self, path: impl AsRef<Path>) -> io::Result<Self> {
            self.0
                .open_dir(path.as_ref(), FollowSymlinks::Yes)
                .map(Self)
        }

        pub fn open_dir_nofollow(&self, path: impl AsRef<Path>) -> io::Result<Self> {
            self.0.open_dir(path.as_ref(), FollowSymlinks::No).map(Self)
        }

        pub fn open(&self, path: impl AsRef<Path>) -> io::Result<File> {
            let mut open_options = OpenOptions::new();
            open_options.read(true);
            self.open_with(path, &open_options)
        }

        pub fn open_with(&self, path: impl AsRef<Path>, options: &OpenOptions) -> io::Result<File> {
            self.0.open_with(path.as_ref(), options).map(File)
        }

        pub fn create_dir(&self, path: impl AsRef<Path>) -> io::Result<()> {
            self.0.create_dir(path.as_ref(), &DirBuilder::new())
        }

        pub fn create_dir_all(&self, path: impl AsRef<Path>) -> io::Result<()> {
            let mut builder = DirBuilder::new();
            builder.recursive(true);
            self.0.create_dir(path.as_ref(), &builder)
        }

        pub fn create_dir_with(
            &self,
            path: impl AsRef<Path>,
            builder: &DirBuilder,
        ) -> io::Result<()> {
            self.0.create_dir(path.as_ref(), builder)
        }

        pub fn entries(&self) -> io::Result<ReadDir> {
            self.0.entries().map(ReadDir)
        }

        pub fn entries_with_volume(
            &self,
            volume_serial_number: Option<u32>,
        ) -> io::Result<ReadDir> {
            self.0
                .entries_with_volume(volume_serial_number)
                .map(ReadDir)
        }
        /// Scan direct directory entries into a reusable buffer without spawning
        /// a `DIR*` stream or duplicating the directory descriptor on Linux.
        ///
        /// Passing `rewind = false` assumes a freshly opened directory descriptor
        /// positioned at offset 0; pass `rewind = true` when rescanning a retained
        /// handle.
        pub fn scan_entries_with_volume<Error>(
            &mut self,
            volume_serial_number: Option<u32>,
            rewind: bool,
            scratch: &mut DirScanBuffer,
            mut visit: impl FnMut(
                &std::ffi::OsStr,
                ScannedEntryKind,
                Option<Metadata>,
            ) -> Result<(), Error>,
        ) -> Result<Result<(), Error>, io::Error> {
            self.0.scan_entries_with_volume(
                volume_serial_number,
                rewind,
                &mut scratch.words,
                |name, kind, metadata| visit(name, kind, metadata.map(Metadata)),
            )
        }

        pub fn dir_metadata(&self) -> io::Result<Metadata> {
            self.0.dir_metadata().map(Metadata)
        }

        pub fn symlink_metadata(&self, path: impl AsRef<Path>) -> io::Result<Metadata> {
            self.0.symlink_metadata(path.as_ref()).map(Metadata)
        }

        pub fn metadata(&self, path: impl AsRef<Path>) -> io::Result<Metadata> {
            self.0.metadata(path.as_ref()).map(Metadata)
        }

        pub fn exists(&self, path: impl AsRef<Path>) -> bool {
            self.metadata(path).is_ok()
        }

        pub fn set_permissions(
            &self,
            path: impl AsRef<Path>,
            permissions: Permissions,
        ) -> io::Result<()> {
            self.0.set_permissions(path.as_ref(), permissions.0)
        }

        pub fn remove_file(&self, path: impl AsRef<Path>) -> io::Result<()> {
            self.0.remove_file(path.as_ref())
        }

        pub fn remove_dir(&self, path: impl AsRef<Path>) -> io::Result<()> {
            self.0.remove_dir(path.as_ref())
        }

        pub fn remove_dir_all(&self, path: impl AsRef<Path>) -> io::Result<()> {
            self.0.remove_dir_all(path.as_ref())
        }

        pub fn remove_open_dir_all(self) -> io::Result<()> {
            self.0.remove_open_dir_all()
        }

        pub fn rename(
            &self,
            from: impl AsRef<Path>,
            to_directory: &Self,
            to: impl AsRef<Path>,
        ) -> io::Result<()> {
            self.0.rename(from.as_ref(), &to_directory.0, to.as_ref())
        }

        pub fn hard_link(
            &self,
            source_path: impl AsRef<Path>,
            destination_directory: &Self,
            destination_path: impl AsRef<Path>,
        ) -> io::Result<()> {
            self.0.hard_link(
                source_path.as_ref(),
                &destination_directory.0,
                destination_path.as_ref(),
            )
        }

        pub fn read_link_contents(&self, path: impl AsRef<Path>) -> io::Result<PathBuf> {
            self.0.read_link_contents(path.as_ref())
        }

        pub fn symlink_file(
            &self,
            original: impl AsRef<Path>,
            link: impl AsRef<Path>,
        ) -> io::Result<()> {
            self.0.symlink_file(original.as_ref(), link.as_ref())
        }

        #[cfg(unix)]
        pub fn symlink_contents(
            &self,
            original: impl AsRef<Path>,
            link: impl AsRef<Path>,
        ) -> io::Result<()> {
            self.0.symlink_file(original.as_ref(), link.as_ref())
        }

        /// Resolve `path` strictly within this capability directory, expanding
        /// relative symbolic links while refusing any traversal or link target
        /// that escapes the capability root.
        pub fn canonicalize(&self, path: impl AsRef<Path>) -> io::Result<PathBuf> {
            use std::collections::VecDeque;

            let path = path.as_ref();
            if path.as_os_str().is_empty() {
                return Err(io::Error::new(io::ErrorKind::NotFound, "empty path"));
            }

            let mut queue: VecDeque<OsString> = VecDeque::new();
            for component in path.components() {
                match component {
                    Component::CurDir => {}
                    Component::ParentDir => queue.push_back(OsString::from("..")),
                    Component::Normal(part) => queue.push_back(part.to_os_string()),
                    Component::RootDir | Component::Prefix(_) => {
                        return Err(io::Error::new(
                            io::ErrorKind::PermissionDenied,
                            "path escapes capability directory",
                        ));
                    }
                }
            }
            if path_requires_directory(path) {
                queue.push_back(OsString::from("."));
            }

            let mut candidate = PathBuf::new();
            let mut resolved_depth = 0usize;
            let mut symlinks_followed = 0usize;
            while let Some(part) = queue.pop_front() {
                if part == "." {
                    continue;
                }
                if part == ".." {
                    if resolved_depth == 0 {
                        return Err(io::Error::new(
                            io::ErrorKind::PermissionDenied,
                            "path escapes capability directory",
                        ));
                    }
                    candidate.pop();
                    resolved_depth -= 1;
                    continue;
                }
                candidate.push(&part);

                let metadata = self.symlink_metadata(&candidate)?;
                if metadata.is_symlink() {
                    symlinks_followed += 1;
                    if symlinks_followed > MAX_SYMLINK_HOPS {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidInput,
                            "too many levels of symbolic links",
                        ));
                    }
                    let target = self.read_link_contents(&candidate)?;
                    candidate.pop();
                    push_confined_symlink_target(&target, &mut queue)?;
                } else {
                    if !queue.is_empty() && !metadata.is_dir() {
                        return Err(io::Error::new(
                            io::ErrorKind::NotADirectory,
                            "path component is not a directory",
                        ));
                    }
                    resolved_depth += 1;
                }
            }

            if resolved_depth == 0 {
                Ok(PathBuf::from("."))
            } else {
                Ok(candidate)
            }
        }

        #[cfg(unix)]
        #[must_use]
        pub fn into_std_file(self) -> std::fs::File {
            self.0.into_std_file()
        }

        #[cfg(windows)]
        #[must_use]
        pub fn into_std_file(self) -> std::fs::File {
            self.0.into_std_file()
        }
    }

    #[cfg(unix)]
    impl std::os::fd::AsRawFd for Dir {
        fn as_raw_fd(&self) -> std::os::fd::RawFd {
            self.0.as_raw_fd()
        }
    }

    #[cfg(unix)]
    impl std::os::fd::AsFd for Dir {
        fn as_fd(&self) -> std::os::fd::BorrowedFd<'_> {
            self.0.as_fd()
        }
    }

    #[cfg(windows)]
    impl std::os::windows::io::AsRawHandle for Dir {
        fn as_raw_handle(&self) -> std::os::windows::io::RawHandle {
            self.0.as_raw_handle()
        }
    }

    #[cfg(windows)]
    impl std::os::windows::io::AsHandle for Dir {
        fn as_handle(&self) -> std::os::windows::io::BorrowedHandle<'_> {
            self.0.as_handle()
        }
    }

    #[cfg(windows)]
    impl From<Dir> for std::os::windows::io::OwnedHandle {
        fn from(directory: Dir) -> Self {
            directory.0.into_owned_handle()
        }
    }

    #[cfg(unix)]
    impl From<Dir> for std::os::fd::OwnedFd {
        fn from(directory: Dir) -> Self {
            directory.0.into_owned_fd()
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::temporary_directory::TemporaryDirectory;
        use std::io::{Read, Write};

        #[test]
        fn capability_dir_rejects_parent_and_absolute_escapes() {
            let test_directory = TemporaryDirectory::create("capability-escape", false).unwrap();
            let directory =
                Dir::open_ambient_dir(test_directory.path(), super::super::ambient_authority())
                    .unwrap();
            for invalid_path in ["../outside", "a/../../outside", "/etc/passwd"] {
                assert!(
                    directory.open_dir_nofollow(invalid_path).is_err(),
                    "must reject {invalid_path}"
                );
                assert!(
                    directory.symlink_metadata(invalid_path).is_err(),
                    "must reject {invalid_path}"
                );
                assert!(
                    directory.canonicalize(invalid_path).is_err(),
                    "must reject {invalid_path}"
                );
                let mut open_options = OpenOptions::new();
                open_options.read(true).follow(FollowSymlinks::No);
                assert!(
                    directory.open_with(invalid_path, &open_options).is_err(),
                    "must reject {invalid_path}"
                );
            }
        }

        #[test]
        fn capability_dir_round_trips_files_links_renames_and_recursive_removal() {
            let test_directory = TemporaryDirectory::create("capability-ops", false).unwrap();
            let directory =
                Dir::open_ambient_dir(test_directory.path(), super::super::ambient_authority())
                    .unwrap();
            directory.create_dir_all("nested/child").unwrap();
            let subdirectory = directory.open_dir_nofollow("nested/child").unwrap();
            let mut create = OpenOptions::new();
            create
                .read(true)
                .write(true)
                .create_new(true)
                .follow(FollowSymlinks::No);
            let mut file = subdirectory.open_with("alpha.bin", &create).unwrap();
            file.write_all(b"hello capability").unwrap();
            file.sync_all().unwrap();
            let file_metadata = file.metadata().unwrap();
            drop(file);

            subdirectory
                .hard_link("alpha.bin", &subdirectory, "beta.bin")
                .unwrap();
            let hard_link_metadata = subdirectory.symlink_metadata("beta.bin").unwrap();
            assert!(file_metadata.same_identity(&hard_link_metadata));

            subdirectory
                .rename("beta.bin", &subdirectory, "gamma.bin")
                .unwrap();
            assert!(subdirectory.symlink_metadata("beta.bin").is_err());
            let mut read_back = String::new();
            subdirectory
                .open("gamma.bin")
                .unwrap()
                .read_to_string(&mut read_back)
                .unwrap();
            assert_eq!(read_back, "hello capability");

            let names: Vec<OsString> = subdirectory
                .entries()
                .unwrap()
                .map(|entry| entry.unwrap().file_name())
                .collect();
            assert_eq!(names.len(), 2);

            let nested = directory.open_dir_nofollow("nested").unwrap();
            nested.remove_open_dir_all().unwrap();
            assert!(directory.symlink_metadata("nested").is_err());
        }

        #[cfg(unix)]
        #[test]
        fn canonicalize_resolves_nested_symlinks_and_rejects_escapes_and_loops() {
            let test_directory =
                TemporaryDirectory::create("capability-canonicalize", false).unwrap();
            let directory =
                Dir::open_ambient_dir(test_directory.path(), super::super::ambient_authority())
                    .unwrap();
            directory.create_dir_all("alpha/beta").unwrap();
            let mut create = OpenOptions::new();
            create.write(true).create_new(true);
            drop(
                directory
                    .open_with("alpha/beta/target.txt", &create)
                    .unwrap(),
            );
            directory
                .symlink_file("beta/target.txt", "alpha/link.txt")
                .unwrap();
            directory
                .symlink_file("../link.txt", "alpha/beta/back_link.txt")
                .unwrap();
            directory
                .symlink_file("../../outside.txt", "alpha/escape.txt")
                .unwrap();
            directory.symlink_file("loop_b", "loop_a").unwrap();
            directory.symlink_file("loop_a", "loop_b").unwrap();

            assert_eq!(directory.canonicalize(".").unwrap(), PathBuf::from("."));
            assert_eq!(
                directory.canonicalize("alpha/beta/..").unwrap(),
                PathBuf::from("alpha")
            );
            assert_eq!(
                directory.canonicalize("alpha/beta/back_link.txt").unwrap(),
                PathBuf::from("alpha/beta/target.txt")
            );
            assert!(directory.canonicalize("alpha/escape.txt").is_err());
            assert!(directory.canonicalize("loop_a").is_err());
            assert_eq!(
                directory.canonicalize("").unwrap_err().kind(),
                io::ErrorKind::NotFound
            );
            assert_eq!(
                directory
                    .canonicalize("alpha/beta/target.txt/..")
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::NotADirectory
            );
        }

        #[cfg(unix)]
        #[test]
        fn follow_operations_stay_confined_to_capability_root() {
            use std::os::unix::fs::PermissionsExt as _;

            let test_directory =
                TemporaryDirectory::create("capability-symlink-confinement", false).unwrap();
            let root_path = test_directory.path().join("root");
            let outside_directory = test_directory.path().join("outside");
            let outside_file = outside_directory.join("secret.txt");
            let outside_new = outside_directory.join("created.txt");
            std::fs::create_dir_all(&root_path).unwrap();
            std::fs::create_dir_all(&outside_directory).unwrap();
            std::fs::write(&outside_file, b"outside secret").unwrap();
            std::fs::set_permissions(&outside_file, std::fs::Permissions::from_mode(0o600))
                .unwrap();

            let directory =
                Dir::open_ambient_dir(&root_path, super::super::ambient_authority()).unwrap();
            directory.create_dir_all("sub/inner").unwrap();
            {
                let mut create = OpenOptions::new();
                create.write(true).create_new(true);
                let mut data_file = directory.open_with("sub/inner/data.txt", &create).unwrap();
                data_file.write_all(b"inside data").unwrap();
            }

            // Internal relative links (leaf, intermediate directory, and parent climb within root).
            directory
                .symlink_file("sub/inner/data.txt", "internal_file_link")
                .unwrap();
            directory
                .symlink_file("sub/inner", "internal_dir_link")
                .unwrap();
            directory
                .symlink_file("../inner/data.txt", "sub/inner/loopback.txt")
                .unwrap();
            directory
                .symlink_file("sub/new_inside.txt", "dangling_inside")
                .unwrap();

            // Escaping links (relative parent climb, absolute target, directory escape, dangling escape, and loop).
            directory
                .symlink_file("../outside/secret.txt", "rel_escape_file")
                .unwrap();
            directory
                .symlink_file(&outside_file, "abs_escape_file")
                .unwrap();
            directory
                .symlink_file("../outside", "rel_escape_dir")
                .unwrap();
            directory
                .symlink_file(&outside_directory, "abs_escape_dir")
                .unwrap();
            directory
                .symlink_file("../outside/created.txt", "dangling_escape")
                .unwrap();
            directory.symlink_file("cycle_b", "cycle_a").unwrap();
            directory.symlink_file("cycle_a", "cycle_b").unwrap();

            // Internal links resolve cleanly across open, open_dir, metadata, set_permissions, and DirEntry.
            let mut content = String::new();
            directory
                .open("internal_file_link")
                .unwrap()
                .read_to_string(&mut content)
                .unwrap();
            assert_eq!(content, "inside data");

            content.clear();
            directory
                .open("internal_dir_link/data.txt")
                .unwrap()
                .read_to_string(&mut content)
                .unwrap();
            assert_eq!(content, "inside data");

            content.clear();
            directory
                .open("sub/inner/loopback.txt")
                .unwrap()
                .read_to_string(&mut content)
                .unwrap();
            assert_eq!(content, "inside data");

            let inner_directory = directory.open_dir("internal_dir_link").unwrap();
            assert!(inner_directory.metadata("data.txt").unwrap().is_file());
            assert!(directory.metadata("internal_file_link").unwrap().is_file());
            directory
                .set_permissions("internal_file_link", Permissions::from_mode(0o640))
                .unwrap();
            assert_eq!(
                directory
                    .symlink_metadata("sub/inner/data.txt")
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o640
            );

            // Creating through an internal dangling symlink creates the file inside the root.
            let mut create_options = OpenOptions::new();
            create_options.write(true).create(true);
            directory
                .open_with("dangling_inside", &create_options)
                .unwrap()
                .write_all(b"created inside")
                .unwrap();
            assert_eq!(
                std::fs::read(root_path.join("sub/new_inside.txt")).unwrap(),
                b"created inside"
            );

            // FollowSymlinks::No still rejects even internal symlinks.
            let mut nofollow_options = OpenOptions::new();
            nofollow_options.read(true).follow(FollowSymlinks::No);
            assert!(
                directory
                    .open_with("internal_file_link", &nofollow_options)
                    .is_err()
            );
            assert!(directory.open_dir_nofollow("internal_dir_link").is_err());

            // Escaping file links are refused by open, open_with (read/write/truncate), metadata, and set_permissions.
            for escape in [
                "rel_escape_file",
                "abs_escape_file",
                "rel_escape_dir/secret.txt",
                "abs_escape_dir/secret.txt",
            ] {
                assert_eq!(
                    directory.open(escape).unwrap_err().kind(),
                    io::ErrorKind::PermissionDenied,
                    "open must reject {escape}"
                );
                let mut write_truncated = OpenOptions::new();
                write_truncated.write(true).truncate(true);
                assert_eq!(
                    directory
                        .open_with(escape, &write_truncated)
                        .unwrap_err()
                        .kind(),
                    io::ErrorKind::PermissionDenied,
                    "open_with(write+trunc) must reject {escape}"
                );
                assert_eq!(
                    directory.metadata(escape).unwrap_err().kind(),
                    io::ErrorKind::PermissionDenied,
                    "metadata must reject {escape}"
                );
                assert_eq!(
                    directory
                        .set_permissions(escape, Permissions::from_mode(0o666))
                        .unwrap_err()
                        .kind(),
                    io::ErrorKind::PermissionDenied,
                    "set_permissions must reject {escape}"
                );
            }

            // Escaping directory links are refused by open_dir.
            for escape_directory in ["rel_escape_dir", "abs_escape_dir"] {
                assert_eq!(
                    directory.open_dir(escape_directory).unwrap_err().kind(),
                    io::ErrorKind::PermissionDenied,
                    "open_dir must reject {escape_directory}"
                );
            }

            // Dangling escaping link must not create files outside the capability root.
            assert_eq!(
                directory
                    .open_with("dangling_escape", &create_options)
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::PermissionDenied
            );
            assert!(!outside_new.exists());

            // Symlink loops fail closed without hanging.
            assert!(directory.open("cycle_a").is_err());
            assert!(directory.open_dir("cycle_a").is_err());
            assert!(directory.metadata("cycle_a").is_err());
            assert!(
                directory
                    .set_permissions("cycle_a", Permissions::from_mode(0o644))
                    .is_err()
            );

            // DirEntry::open and DirEntry::open_dir also confine symlink traversal.
            for entry in directory.entries().unwrap() {
                let entry = entry.unwrap();
                let name = entry.file_name();
                if name == "rel_escape_file" || name == "abs_escape_file" {
                    assert_eq!(
                        entry.open().unwrap_err().kind(),
                        io::ErrorKind::PermissionDenied
                    );
                } else if name == "rel_escape_dir" || name == "abs_escape_dir" {
                    assert_eq!(
                        entry.open_dir().unwrap_err().kind(),
                        io::ErrorKind::PermissionDenied
                    );
                } else if name == "internal_file_link" {
                    let mut entry_content = String::new();
                    entry
                        .open()
                        .unwrap()
                        .read_to_string(&mut entry_content)
                        .unwrap();
                    assert_eq!(entry_content, "inside data");
                } else if name == "internal_dir_link" {
                    let opened_subdirectory = entry.open_dir().unwrap();
                    assert!(opened_subdirectory.metadata("data.txt").unwrap().is_file());
                }
            }

            // External file contents and permissions remain completely untouched.
            assert_eq!(std::fs::read(&outside_file).unwrap(), b"outside secret");
            assert_eq!(
                std::fs::symlink_metadata(&outside_file)
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o600
            );
        }

        #[cfg(unix)]
        #[test]
        fn remove_dir_all_handles_deep_wide_readonly_trees_without_following_symlinks() {
            let test_directory =
                TemporaryDirectory::create("capability-remove-deep-wide", false).unwrap();
            let outside_directory = test_directory.path().join("outside");
            let outside_keep = outside_directory.join("keep.txt");
            let root_path = test_directory.path().join("root");
            std::fs::create_dir_all(&outside_directory).unwrap();
            std::fs::write(&outside_keep, b"preserved").unwrap();
            std::fs::create_dir_all(&root_path).unwrap();

            let directory =
                Dir::open_ambient_dir(&root_path, super::super::ambient_authority()).unwrap();
            directory.create_dir("target").unwrap();
            let target = directory.open_dir_nofollow("target").unwrap();

            // 1. Wide directory with 150 files (stresses unlinking after closing readdir).
            target.create_dir("wide").unwrap();
            let wide = target.open_dir_nofollow("wide").unwrap();
            let mut create = OpenOptions::new();
            create.write(true).create_new(true);
            for file_index in 0..150usize {
                drop(
                    wide.open_with(format!("entry_{file_index:03}.txt"), &create)
                        .unwrap(),
                );
            }

            // 2. Read-only (0o500) subdirectory containing a child file and external symlink.
            target.create_dir("readonly_sub").unwrap();
            let readonly_subdirectory = target.open_dir_nofollow("readonly_sub").unwrap();
            drop(
                readonly_subdirectory
                    .open_with("inner.txt", &create)
                    .unwrap(),
            );
            readonly_subdirectory
                .symlink_file(&outside_directory, "escape_link")
                .unwrap();
            target
                .set_permissions("readonly_sub", Permissions::from_mode(0o500))
                .unwrap();

            // 3. Deeply nested directory tree (120 levels, exceeding naive 3-FD-per-level
            //    recursion under macOS default RLIMIT_NOFILE = 256).
            let mut current = target.try_clone().unwrap();
            for depth in 0..120usize {
                let child_name = format!("d{depth}");
                current.create_dir(&child_name).unwrap();
                current = current.open_dir_nofollow(&child_name).unwrap();
            }
            drop(current.open_with("leaf.txt", &create).unwrap());
            drop(current);
            drop(readonly_subdirectory);
            drop(wide);
            drop(target);

            directory.remove_dir_all("target").unwrap();
            assert!(directory.symlink_metadata("target").is_err());
            assert_eq!(std::fs::read(&outside_keep).unwrap(), b"preserved");
        }

        #[cfg(unix)]
        #[test]
        fn trailing_directory_separators_reject_non_directories_and_allow_directories() {
            let test_directory =
                TemporaryDirectory::create("capability-trailing-directory", false).unwrap();
            let directory =
                Dir::open_ambient_dir(test_directory.path(), super::super::ambient_authority())
                    .unwrap();
            directory.create_dir_all("subdir/nested/").unwrap();
            {
                let mut create = OpenOptions::new();
                create.write(true).create_new(true);
                let mut file = directory.open_with("subdir/regular.txt", &create).unwrap();
                file.write_all(b"payload").unwrap();
            }
            directory
                .symlink_file("subdir/regular.txt", "file_link")
                .unwrap();
            directory
                .symlink_file("subdir/regular.txt/", "file_slash_link")
                .unwrap();
            directory
                .symlink_file("subdir/regular.txt/.", "file_dot_link")
                .unwrap();
            directory.symlink_file("subdir", "dir_link").unwrap();
            directory.symlink_file("subdir/", "dir_slash_link").unwrap();

            // Positive twins: genuine directories and symlinks to directories accept trailing `/` and `/.`.
            for directory_path in ["subdir/", "subdir/.", "subdir/nested/"] {
                assert!(directory.open_dir(directory_path).is_ok());
                assert!(directory.open_dir_nofollow(directory_path).is_ok());
                assert!(directory.metadata(directory_path).unwrap().is_dir());
                assert!(directory.symlink_metadata(directory_path).unwrap().is_dir());
            }
            assert_eq!(
                directory.canonicalize("subdir/").unwrap(),
                PathBuf::from("subdir")
            );
            assert_eq!(
                directory.canonicalize("subdir/.").unwrap(),
                PathBuf::from("subdir")
            );
            assert_eq!(
                directory.canonicalize("dir_link/").unwrap(),
                PathBuf::from("subdir")
            );
            assert_eq!(
                directory.canonicalize("dir_slash_link").unwrap(),
                PathBuf::from("subdir")
            );
            assert!(directory.open_dir("dir_link/").is_ok());
            assert!(directory.open_dir("dir_slash_link").is_ok());
            assert!(directory.metadata("dir_link/").unwrap().is_dir());
            assert!(directory.metadata("dir_slash_link").unwrap().is_dir());

            // Negative twins: trailing `/` or `/.` on regular files and file symlinks must fail with NotADirectory.
            for non_directory_path in [
                "subdir/regular.txt/",
                "subdir/regular.txt/.",
                "file_link/",
                "file_link/.",
                "file_slash_link",
                "file_dot_link",
            ] {
                assert_eq!(
                    directory.open(non_directory_path).unwrap_err().kind(),
                    io::ErrorKind::NotADirectory,
                    "open must reject {non_directory_path}"
                );
                assert_eq!(
                    directory.metadata(non_directory_path).unwrap_err().kind(),
                    io::ErrorKind::NotADirectory,
                    "metadata must reject {non_directory_path}"
                );
                assert_eq!(
                    directory
                        .canonicalize(non_directory_path)
                        .unwrap_err()
                        .kind(),
                    io::ErrorKind::NotADirectory,
                    "canonicalize must reject {non_directory_path}"
                );
                assert_eq!(
                    directory.open_dir(non_directory_path).unwrap_err().kind(),
                    io::ErrorKind::NotADirectory,
                    "open_dir must reject {non_directory_path}"
                );
                assert_eq!(
                    directory
                        .set_permissions(non_directory_path, Permissions::from_mode(0o600))
                        .unwrap_err()
                        .kind(),
                    io::ErrorKind::NotADirectory,
                    "set_permissions must reject {non_directory_path}"
                );
            }

            // No-follow operations must reject trailing `/` and `/.` on regular files and never mutate or create files.
            let mut nofollow_read = OpenOptions::new();
            nofollow_read.read(true).follow(FollowSymlinks::No);
            let mut create_write = OpenOptions::new();
            create_write.write(true).create(true);
            let mut nofollow_create = OpenOptions::new();
            nofollow_create
                .write(true)
                .create(true)
                .follow(FollowSymlinks::No);

            for regular_trailing in ["subdir/regular.txt/", "subdir/regular.txt/."] {
                assert_eq!(
                    directory
                        .open_with(regular_trailing, &nofollow_read)
                        .unwrap_err()
                        .kind(),
                    io::ErrorKind::NotADirectory
                );
                assert_eq!(
                    directory
                        .symlink_metadata(regular_trailing)
                        .unwrap_err()
                        .kind(),
                    io::ErrorKind::NotADirectory
                );
                assert_eq!(
                    directory.remove_file(regular_trailing).unwrap_err().kind(),
                    io::ErrorKind::NotADirectory
                );
                assert_eq!(
                    directory
                        .remove_dir_all(regular_trailing)
                        .unwrap_err()
                        .kind(),
                    io::ErrorKind::NotADirectory
                );
                assert_eq!(
                    directory
                        .rename(regular_trailing, &directory, "subdir/renamed.txt")
                        .unwrap_err()
                        .kind(),
                    io::ErrorKind::NotADirectory
                );
                assert_eq!(
                    directory
                        .hard_link(regular_trailing, &directory, "subdir/linked.txt")
                        .unwrap_err()
                        .kind(),
                    io::ErrorKind::NotADirectory
                );
            }
            assert_eq!(
                directory
                    .rename("subdir/regular.txt", &directory, "subdir/renamed.txt/")
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::NotADirectory
            );
            assert_eq!(
                directory
                    .hard_link("subdir/regular.txt", &directory, "subdir/linked.txt/")
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::NotADirectory
            );
            assert_eq!(
                directory
                    .read_link_contents("file_link/")
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::NotADirectory
            );
            assert_eq!(
                directory
                    .symlink_file("subdir/regular.txt", "new_link/")
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::NotADirectory
            );
            assert_eq!(
                directory
                    .open_with("subdir/must_not_create/", &create_write)
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::NotFound
            );
            assert_eq!(
                directory
                    .open_with("subdir/must_not_create_nofollow/", &nofollow_create)
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::NotFound
            );
            assert_eq!(
                directory.remove_file("subdir/").unwrap_err().kind(),
                io::ErrorKind::IsADirectory
            );

            // Original regular file remains untouched and uncreated targets stay absent.
            let mut content = String::new();
            directory
                .open("subdir/regular.txt")
                .unwrap()
                .read_to_string(&mut content)
                .unwrap();
            assert_eq!(content, "payload");
            assert!(
                directory
                    .symlink_metadata("subdir/must_not_create")
                    .is_err()
            );
            assert!(
                directory
                    .symlink_metadata("subdir/must_not_create_nofollow")
                    .is_err()
            );
            assert!(directory.symlink_metadata("new_link").is_err());

            // Directory rename and removal with trailing `/` still succeed.
            directory
                .rename("subdir/nested/", &directory, "subdir/nested_moved/")
                .unwrap();
            assert!(
                directory
                    .symlink_metadata("subdir/nested_moved")
                    .unwrap()
                    .is_dir()
            );
            directory.remove_dir_all("subdir/nested_moved/").unwrap();
            assert!(directory.symlink_metadata("subdir/nested_moved").is_err());
        }

        #[test]
        fn remove_open_dir_all_removes_deep_nested_tree() {
            let test_directory =
                TemporaryDirectory::create("capability-deep-remove", false).unwrap();
            let root =
                Dir::open_ambient_dir(test_directory.path(), super::super::ambient_authority())
                    .unwrap();
            root.create_dir("deep").unwrap();
            let mut current = root.open_dir_nofollow("deep").unwrap();
            let mut create = OpenOptions::new();
            create.write(true).create_new(true);
            for depth in 0..48 {
                let mut file = current.open_with("leaf.txt", &create).unwrap();
                file.write_all(b"payload").unwrap();
                let next_name = format!("d{depth}");
                current.create_dir(&next_name).unwrap();
                current = current.open_dir_nofollow(&next_name).unwrap();
            }
            drop(current);

            root.open_dir_nofollow("deep")
                .unwrap()
                .remove_open_dir_all()
                .unwrap();
            assert!(root.symlink_metadata("deep").is_err());
        }

        #[test]
        fn scan_entries_with_volume_lists_and_rewinds_without_duplicating_handles() {
            let test_directory =
                TemporaryDirectory::create("capability-scan-entries", false).unwrap();
            let root = test_directory.path();
            std::fs::create_dir(root.join("alpha_dir")).unwrap();
            std::fs::write(root.join("beta.omg"), b"source").unwrap();
            for index in 0..320 {
                std::fs::write(
                    root.join(format!("unit_{index:03}.omg")),
                    b"// ok
",
                )
                .unwrap();
            }
            #[cfg(unix)]
            std::os::unix::fs::symlink(root.join("beta.omg"), root.join("link.omg")).unwrap();

            let mut dir = Dir::open_ambient_dir(root, super::super::ambient_authority()).unwrap();
            let mut scratch = DirScanBuffer::default();
            let mut first_pass = Vec::new();
            dir.scan_entries_with_volume(None, false, &mut scratch, |name, kind, _meta| {
                first_pass.push((name.to_os_string(), kind));
                Ok::<(), ()>(())
            })
            .unwrap()
            .unwrap();
            first_pass.sort_unstable_by(|left, right| left.0.cmp(&right.0));

            let mut second_pass = Vec::new();
            dir.scan_entries_with_volume(None, true, &mut scratch, |name, kind, _meta| {
                second_pass.push((name.to_os_string(), kind));
                Ok::<(), ()>(())
            })
            .unwrap()
            .unwrap();
            second_pass.sort_unstable_by(|left, right| left.0.cmp(&right.0));

            assert_eq!(first_pass, second_pass);
            assert!(
                first_pass.contains(&(OsString::from("alpha_dir"), ScannedEntryKind::Directory))
            );
            assert!(first_pass.contains(&(OsString::from("beta.omg"), ScannedEntryKind::File)));
            #[cfg(unix)]
            assert!(first_pass.contains(&(OsString::from("link.omg"), ScannedEntryKind::Other)));
            let expected_count = if cfg!(unix) { 323 } else { 322 };
            assert_eq!(first_pass.len(), expected_count);
            assert!(recommended_retained_directory_handles() >= 48);
        }

        #[test]
        fn open_ambient_dir_rejects_interior_nul() {
            let test_directory =
                TemporaryDirectory::create("capability-ambient-nul", false).unwrap();
            let mut path_with_nul = test_directory.path().as_os_str().to_os_string();
            path_with_nul.push("\0ignored");
            assert_eq!(
                Dir::open_ambient_dir(&path_with_nul, super::super::ambient_authority())
                    .unwrap_err()
                    .kind(),
                io::ErrorKind::InvalidInput
            );
        }

        #[cfg(windows)]
        #[test]
        fn windows_listing_metadata_omits_directories_and_preserves_files() {
            let test_directory =
                TemporaryDirectory::create("capability-win-listing-meta", false).unwrap();
            let root = test_directory.path();
            std::fs::create_dir(root.join("subdir")).unwrap();
            std::fs::write(root.join("subdir").join("child.txt"), b"payload").unwrap();
            std::fs::write(root.join("regular.omg"), b"source").unwrap();

            let mut dir = Dir::open_ambient_dir(root, super::super::ambient_authority()).unwrap();
            let volume = dir.dir_metadata().unwrap().volume_serial_number();
            assert!(volume.is_some());

            let mut entries_dir_meta = None;
            let mut entries_file_meta = None;
            for entry in dir.entries_with_volume(volume).unwrap() {
                let entry = entry.unwrap();
                if entry.file_name() == std::ffi::OsStr::new("subdir") {
                    entries_dir_meta = Some(entry.listing_metadata().is_some());
                } else if entry.file_name() == std::ffi::OsStr::new("regular.omg") {
                    entries_file_meta = Some(entry.listing_metadata().is_some());
                }
            }
            assert_eq!(entries_dir_meta, Some(false));
            assert_eq!(entries_file_meta, Some(true));

            let mut scratch = DirScanBuffer::default();
            let mut scan_dir_meta = None;
            let mut scan_file_meta = None;
            dir.scan_entries_with_volume(volume, false, &mut scratch, |name, kind, meta| {
                if name == std::ffi::OsStr::new("subdir") {
                    assert_eq!(kind, ScannedEntryKind::Directory);
                    scan_dir_meta = Some(meta.is_some());
                } else if name == std::ffi::OsStr::new("regular.omg") {
                    assert_eq!(kind, ScannedEntryKind::File);
                    scan_file_meta = Some(meta.is_some());
                }
                Ok::<(), ()>(())
            })
            .unwrap()
            .unwrap();
            assert_eq!(scan_dir_meta, Some(false));
            assert_eq!(scan_file_meta, Some(true));
        }

        #[cfg(windows)]
        #[test]
        fn windows_rejects_alternate_data_stream_components() {
            let test_directory =
                TemporaryDirectory::create("capability-windows-ads", false).unwrap();
            let directory =
                Dir::open_ambient_dir(test_directory.path(), super::super::ambient_authority())
                    .unwrap();
            let mut create = OpenOptions::new();
            create.write(true).create(true);
            for invalid_path in ["file.txt:stream", "file.txt::$DATA", ":stream"] {
                assert_eq!(
                    directory
                        .open_with(invalid_path, &create)
                        .unwrap_err()
                        .kind(),
                    io::ErrorKind::InvalidInput
                );
                assert_eq!(
                    directory.create_dir(invalid_path).unwrap_err().kind(),
                    io::ErrorKind::InvalidInput
                );
            }
        }
    }
}
