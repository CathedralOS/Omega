// Bounded, symlink-safe record persistence under retained directory custody
// (`RecordFileRoot`, `RootRecordRead`, `RecordFileLimits`, `RecordFileError`).
//
// We restrict record operations to single-component relative filenames beneath
// an open `CapabilityDirectory`, refusing symlinks and non-regular files on
// every read, creation, replacement, and removal. Every read or staged write
// verifies that the open file handle and the directory pathname still denote
// the same regular-file identity (`dev`/`ino` on Unix,
// `volume_serial_number`/`file_index` on Windows) and replays the exact
// expected bytes before and after publication.
//
// Publication modes:
// - `write_new` / `write_new_in`: stages and fsyncs a temporary record, links
//   it into place with `hard_link` so an occupied destination fails with
//   `DestinationExists`, unlinks the stage, syncs the parent directories, and
//   re-verifies identity.
// - `replace_existing` and `RootRecordRead::replace` / `replace_in`: stages and
//   fsyncs replacement bytes, verifies the observed record is still current,
//   atomically renames the stage over the destination, syncs directories, and
//   replays the open stage handle. Post-publication verification failures
//   return `PublishedButUnconfirmed` so callers know the mutation already happened.
//
// Submodules:
// - `lock`: exclusive non-blocking OS lock guard (`RecordFileLock`).
// - `output`: digest-checked replacement (`publish_output`) for large outputs.
// - `stage`: exclusive stage creation (`PendingCapabilityRecord`) and atomic rename.

// Scope boundary: operates only on single-component filenames directly inside
// one `RecordFileRoot` (no subdirectory traversal or multi-file transactions).
// Identity comparison fails closed (`false`) on platforms other than Unix and
// Windows.

use crate::capability::ambient_authority;
use crate::capability::fs::{
    Dir as CapabilityDirectory, File as CapabilityFile, FollowSymlinks, Metadata,
    OpenOptions as CapabilityOpenOptions, Permissions,
};
use std::ffi::{OsStr, OsString};
use std::io::{Read, Seek, SeekFrom};
use std::path::{Path, PathBuf};

mod lock;
mod output;
mod stage;

pub use lock::RecordFileLock;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RecordFileLimits {
    pub maximum_bytes: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RecordFileError {
    Io { path: PathBuf, message: String },
    InvalidDestination { path: PathBuf },
    NotRegularFile { path: PathBuf },
    DestinationExists { path: PathBuf },
    PublishedButUnconfirmed { path: PathBuf, message: String },
    ContentsChanged { path: PathBuf },
    ByteLimitExceeded { actual: u64, maximum: usize },
    LengthOverflow,
    AllocationFailed,
    StageNameSpaceExhausted { directory: PathBuf },
}

impl std::fmt::Display for RecordFileError {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Io { path, message } => write!(output, "{}: {message}", path.display()),
            Self::InvalidDestination { path } => {
                write!(output, "invalid destination {}", path.display())
            }
            Self::NotRegularFile { path } => {
                write!(output, "{} is not a regular file", path.display())
            }
            Self::DestinationExists { path } => write!(output, "{} already exists", path.display()),
            Self::PublishedButUnconfirmed { path, message } => write!(
                output,
                "{} was published but could not be confirmed: {message}",
                path.display()
            ),
            Self::ContentsChanged { path } => {
                write!(output, "{} changed during the operation", path.display())
            }
            Self::ByteLimitExceeded { actual, maximum } => write!(
                output,
                "{actual} bytes exceeds the limit of {maximum} bytes"
            ),
            Self::LengthOverflow => output.write_str("file length is too large"),
            Self::AllocationFailed => output.write_str("cannot allocate file buffer"),
            Self::StageNameSpaceExhausted { directory } => write!(
                output,
                "no staging name available in {}",
                directory.display()
            ),
        }
    }
}

#[derive(Debug)]
pub struct RecordFileRoot {
    display_path: PathBuf, // Host path used only for diagnostics; never reopened by operations.
    directory: CapabilityDirectory, // Retained directory handle anchoring all single-component operations.
}

impl RecordFileRoot {
    /// Open the directory selected by the caller for this file operation.
    pub fn open_directory(path: &Path) -> Result<Self, RecordFileError> {
        let directory = io_at(
            CapabilityDirectory::open_ambient_dir(path, ambient_authority()),
            path,
        )?;
        Self::from_directory(directory, path.to_owned())
    }

    pub fn from_directory(
        directory: CapabilityDirectory,
        display_path: PathBuf,
    ) -> Result<Self, RecordFileError> {
        let metadata = io_at(directory.dir_metadata(), &display_path)?;
        if !metadata.is_dir() {
            return Err(RecordFileError::NotRegularFile { path: display_path });
        }
        Ok(Self {
            display_path,
            directory,
        })
    }

    fn verify_regular_with_metadata(
        &self,
        file_name: &OsStr,
        file: &CapabilityFile,
        display_path: &Path,
    ) -> Result<Metadata, RecordFileError> {
        let metadata = io_at(file.metadata(), display_path)?;
        verify_regular_identity(&self.directory, file_name, &metadata, display_path)?;
        Ok(metadata)
    }

    fn verify_regular(
        &self,
        file_name: &OsStr,
        file: &CapabilityFile,
        display_path: &Path,
    ) -> Result<(), RecordFileError> {
        self.verify_regular_with_metadata(file_name, file, display_path)?;
        Ok(())
    }

    fn open_regular_optional(
        &self,
        file_name: &OsStr,
        display_path: &Path,
    ) -> Result<Option<(CapabilityFile, Metadata)>, RecordFileError> {
        let path_metadata = match self.directory.symlink_metadata(file_name) {
            Ok(metadata) => metadata,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(io_error(display_path, error)),
        };
        if path_metadata.file_type().is_symlink() || !path_metadata.is_file() {
            return Err(RecordFileError::NotRegularFile {
                path: display_path.to_owned(),
            });
        }
        // `nonblock(true)` prevents hanging indefinitely if a FIFO is raced into
        // place between `symlink_metadata` and `open_with`, before regular-file verification.
        let mut options = CapabilityOpenOptions::new();
        options.read(true).follow(FollowSymlinks::No).nonblock(true);
        let file = io_at(self.directory.open_with(file_name, &options), display_path)?;
        let metadata = self.verify_regular_with_metadata(file_name, &file, display_path)?;
        Ok(Some((file, metadata)))
    }

    pub fn read(
        &self,
        relative_path: &Path,
        limits: RecordFileLimits,
    ) -> Result<RootRecordRead<'_>, RecordFileError> {
        self.read_optional(relative_path, limits)?.ok_or_else(|| {
            io_error(
                &self.display_path.join(relative_path),
                std::io::ErrorKind::NotFound.into(),
            )
        })
    }

    pub fn read_optional(
        &self,
        relative_path: &Path,
        limits: RecordFileLimits,
    ) -> Result<Option<RootRecordRead<'_>>, RecordFileError> {
        let file_name = single_file_name(relative_path)?;
        let display_path = self.display_path.join(file_name);
        let Some((file, metadata)) = self.open_regular_optional(file_name, &display_path)? else {
            return Ok(None);
        };
        if metadata.len() > u64::try_from(limits.maximum_bytes).unwrap_or(u64::MAX) {
            return Err(RecordFileError::ByteLimitExceeded {
                actual: metadata.len(),
                maximum: limits.maximum_bytes,
            });
        }
        let initial_byte_capacity = usize::try_from(metadata.len())
            .unwrap_or(limits.maximum_bytes)
            .min(limits.maximum_bytes);
        let bytes = read_bytes_bounded(&file, &display_path, limits, initial_byte_capacity)?;
        let mut record_read = RootRecordRead {
            bytes,
            permissions: metadata.permissions(),
            file,
            root: self,
            file_name: file_name.to_os_string(),
            display_path,
        };
        record_read.verify_current(limits)?;
        Ok(Some(record_read))
    }

    pub fn write_new(
        &self,
        relative_path: &Path,
        bytes: &[u8],
        limits: RecordFileLimits,
    ) -> Result<(), RecordFileError> {
        self.write_new_in(relative_path, bytes, limits, self)
    }

    pub fn write_new_in(
        &self,
        relative_path: &Path,
        bytes: &[u8],
        limits: RecordFileLimits,
        staging: &RecordFileRoot,
    ) -> Result<(), RecordFileError> {
        enforce_byte_limit(bytes.len(), limits)?;
        let file_name = single_file_name(relative_path)?;
        let display_path = self.display_path.join(file_name);
        let mut stage = stage::prepare(staging, bytes, limits, None)?;

        match stage
            .directory
            .hard_link(&stage.file_name, &self.directory, file_name)
        {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
                return Err(RecordFileError::DestinationExists { path: display_path });
            }
            Err(error) => return Err(io_error(&display_path, error)),
        }

        let same_staging_directory = std::ptr::eq(self, staging);
        let confirmation = (|| {
            self.verify_regular(file_name, &stage.file, &display_path)?;
            stage.remove()?;
            synchronize_directory(&self.directory, &self.display_path)?;
            if !same_staging_directory {
                synchronize_directory(&staging.directory, &staging.display_path)?;
            }
            self.verify_regular(file_name, &stage.file, &display_path)
        })();

        confirmation.map_err(unconfirmed_at(&display_path))
    }

    pub fn replace_existing(
        &self,
        relative_path: &Path,
        bytes: &[u8],
        limits: RecordFileLimits,
    ) -> Result<(), RecordFileError> {
        enforce_byte_limit(bytes.len(), limits)?;
        let file_name = single_file_name(relative_path)?;
        let display_path = self.display_path.join(file_name);
        let (previous_file, previous_metadata) = self
            .open_regular_optional(file_name, &display_path)?
            .ok_or_else(|| io_error(&display_path, std::io::ErrorKind::NotFound.into()))?;

        let stage = stage::prepare(self, bytes, limits, Some(previous_metadata.permissions()))?;
        self.verify_regular(file_name, &previous_file, &display_path)?;
        stage::replace(self, stage, file_name, &display_path, bytes, limits, true)
    }
}

fn synchronize_directory(
    directory: &CapabilityDirectory,
    display_path: &Path,
) -> Result<(), RecordFileError> {
    io_at(directory.sync_all(), display_path)
}

pub struct RootRecordRead<'root> {
    bytes: Vec<u8>,
    permissions: Permissions, // Captured at read time so `replace` / `replace_in` preserves file mode.
    file: CapabilityFile, // Kept open so `verify_current` can replay bytes and re-check OS identity.
    root: &'root RecordFileRoot,
    file_name: OsString,
    display_path: PathBuf,
}

impl RootRecordRead<'_> {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    pub fn replace(self, proposed: &[u8], limits: RecordFileLimits) -> Result<(), RecordFileError> {
        let root = self.root;
        self.replace_in(proposed, limits, root)
    }

    pub fn replace_in(
        mut self,
        proposed: &[u8],
        limits: RecordFileLimits,
        staging: &RecordFileRoot,
    ) -> Result<(), RecordFileError> {
        let stage = stage::prepare(staging, proposed, limits, Some(self.permissions.clone()))?;
        self.verify_current(limits)?;
        let same_staging_directory = std::ptr::eq(self.root, staging);
        stage::replace(
            self.root,
            stage,
            &self.file_name,
            &self.display_path,
            proposed,
            limits,
            same_staging_directory,
        )
    }

    pub fn remove(mut self, limits: RecordFileLimits) -> Result<(), RecordFileError> {
        self.verify_current(limits)?;
        self.root
            .directory
            .remove_file(&self.file_name)
            .map_err(|error| io_error(&self.display_path, error))?;
        synchronize_directory(&self.root.directory, &self.root.display_path)
            .map_err(unconfirmed_at(&self.display_path))
    }

    pub fn verify_current(&mut self, limits: RecordFileLimits) -> Result<(), RecordFileError> {
        verify_exact_file_bytes(&mut self.file, &self.display_path, &self.bytes, limits)?;
        self.root
            .verify_regular(&self.file_name, &self.file, &self.display_path)
    }
}

fn single_file_name(path: &Path) -> Result<&OsStr, RecordFileError> {
    let mut components = path.components();
    let Some(std::path::Component::Normal(file_name)) = components.next() else {
        return Err(RecordFileError::InvalidDestination {
            path: path.to_path_buf(),
        });
    };
    if components.next().is_some() {
        return Err(RecordFileError::InvalidDestination {
            path: path.to_path_buf(),
        });
    }
    Ok(file_name)
}

fn verify_regular_identity(
    directory: &CapabilityDirectory,
    relative_path: &OsStr,
    handle_metadata: &Metadata,
    display_path: &Path,
) -> Result<(), RecordFileError> {
    let path_metadata = io_at(directory.symlink_metadata(relative_path), display_path)?;
    if path_metadata.file_type().is_symlink()
        || !path_metadata.is_file()
        || !handle_metadata.is_file()
        || !same_capability_file_identity(&path_metadata, handle_metadata)
    {
        return Err(RecordFileError::NotRegularFile {
            path: display_path.to_path_buf(),
        });
    }
    Ok(())
}

// @Cleanup: duplicates `capability::fs::Metadata::same_identity`.
#[cfg(unix)]
fn same_capability_file_identity(left: &Metadata, right: &Metadata) -> bool {
    left.dev() == right.dev() && left.ino() == right.ino()
}

#[cfg(windows)]
fn same_capability_file_identity(left: &Metadata, right: &Metadata) -> bool {
    matches!(
        (
            left.volume_serial_number(),
            left.file_index(),
            right.volume_serial_number(),
            right.file_index(),
        ),
        (Some(left_volume), Some(left_index), Some(right_volume), Some(right_index))
            if left_volume == right_volume && left_index == right_index
    )
}

#[cfg(not(any(unix, windows)))]
fn same_capability_file_identity(_left: &Metadata, _right: &Metadata) -> bool {
    false
}

fn record_error_message(error: RecordFileError) -> String {
    match error {
        RecordFileError::Io { message, .. }
        | RecordFileError::PublishedButUnconfirmed { message, .. } => message,
        other @ (RecordFileError::InvalidDestination { .. }
        | RecordFileError::NotRegularFile { .. }
        | RecordFileError::DestinationExists { .. }
        | RecordFileError::ContentsChanged { .. }
        | RecordFileError::ByteLimitExceeded { .. }
        | RecordFileError::LengthOverflow
        | RecordFileError::AllocationFailed
        | RecordFileError::StageNameSpaceExhausted { .. }) => other.to_string(),
    }
}

fn read_bytes_bounded(
    mut reader: impl Read,
    path: &Path,
    limits: RecordFileLimits,
    initial_byte_capacity: usize,
) -> Result<Vec<u8>, RecordFileError> {
    let mut bytes = Vec::new();
    if initial_byte_capacity > 0 {
        bytes
            .try_reserve_exact(initial_byte_capacity.min(limits.maximum_bytes))
            .map_err(|_| RecordFileError::AllocationFailed)?;
    }
    let mut read_buffer = [0_u8; 8192];
    loop {
        let bytes_read = match reader.read(&mut read_buffer) {
            Ok(bytes_read) => bytes_read,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(io_error(path, error)),
        };
        if bytes_read == 0 {
            break;
        }
        let total_byte_count = bytes
            .len()
            .checked_add(bytes_read)
            .ok_or(RecordFileError::LengthOverflow)?;
        enforce_byte_limit(total_byte_count, limits)?;
        bytes
            .try_reserve(bytes_read)
            .map_err(|_| RecordFileError::AllocationFailed)?;
        bytes.extend_from_slice(&read_buffer[..bytes_read]);
    }
    Ok(bytes)
}

fn enforce_byte_limit(actual: usize, limits: RecordFileLimits) -> Result<(), RecordFileError> {
    if actual > limits.maximum_bytes {
        return Err(RecordFileError::ByteLimitExceeded {
            actual: u64::try_from(actual).unwrap_or(u64::MAX),
            maximum: limits.maximum_bytes,
        });
    }
    Ok(())
}

fn unconfirmed_at(path: &Path) -> impl FnOnce(RecordFileError) -> RecordFileError + '_ {
    move |error| RecordFileError::PublishedButUnconfirmed {
        path: path.to_path_buf(),
        message: record_error_message(error),
    }
}

fn verify_exact_file_bytes(
    file: &mut CapabilityFile,
    path: &Path,
    expected_bytes: &[u8],
    limits: RecordFileLimits,
) -> Result<(), RecordFileError> {
    enforce_byte_limit(expected_bytes.len(), limits)?;
    io_at(file.seek(SeekFrom::Start(0)), path)?;
    let contents_changed = || RecordFileError::ContentsChanged {
        path: path.to_owned(),
    };
    let file_byte_count = io_at(file.metadata(), path)?.len();
    if file_byte_count > limits.maximum_bytes as u64 {
        return Err(RecordFileError::ByteLimitExceeded {
            actual: file_byte_count,
            maximum: limits.maximum_bytes,
        });
    }
    if file_byte_count != expected_bytes.len() as u64 {
        return Err(contents_changed());
    }
    let mut read_buffer = [0; 8192];
    for expected_chunk in expected_bytes.chunks(read_buffer.len()) {
        let read_chunk = &mut read_buffer[..expected_chunk.len()];
        match file.read_exact(read_chunk) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::UnexpectedEof => {
                return Err(contents_changed());
            }
            Err(error) => return Err(io_error(path, error)),
        }
        if read_chunk != expected_chunk {
            return Err(contents_changed());
        }
    }
    loop {
        match file.read(&mut read_buffer[..1]) {
            Ok(0) => break,
            Ok(_) => return Err(contents_changed()),
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(io_error(path, error)),
        }
    }
    Ok(())
}

fn io_at<T>(result: std::io::Result<T>, path: &Path) -> Result<T, RecordFileError> {
    result.map_err(|error| io_error(path, error))
}

fn io_error(path: &Path, error: std::io::Error) -> RecordFileError {
    RecordFileError::Io {
        path: path.to_path_buf(),
        message: error.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::temporary_directory::TemporaryDirectory;

    #[test]
    fn write_read_replace_and_remove_preserve_exact_bytes_and_detect_change() {
        let directory = TemporaryDirectory::create("record-file-roundtrip", false).unwrap();
        let root = RecordFileRoot::open_directory(directory.path()).unwrap();
        let limits = RecordFileLimits { maximum_bytes: 64 };
        let name = Path::new("state.rec");

        assert!(root.read_optional(name, limits).unwrap().is_none());
        root.write_new(name, b"v1-bytes", limits).unwrap();
        assert!(matches!(
            root.write_new(name, b"dup", limits),
            Err(RecordFileError::DestinationExists { .. })
        ));

        let observed = root.read(name, limits).unwrap();
        assert_eq!(observed.bytes(), b"v1-bytes");
        observed.replace(b"v2-bytes", limits).unwrap();
        assert_eq!(root.read(name, limits).unwrap().bytes(), b"v2-bytes");

        let mut stale = root.read(name, limits).unwrap();
        root.replace_existing(name, b"v3-concurrent", limits)
            .unwrap();
        assert!(matches!(
            stale.verify_current(limits),
            Err(RecordFileError::NotRegularFile { .. } | RecordFileError::ContentsChanged { .. })
        ));

        let current = root.read(name, limits).unwrap();
        assert_eq!(current.bytes(), b"v3-concurrent");
        current.remove(limits).unwrap();
        assert!(root.read_optional(name, limits).unwrap().is_none());
    }

    #[test]
    fn read_bytes_bounded_retries_interrupted_reads_and_enforces_limit() {
        struct InterruptingReader {
            chunks: Vec<Result<&'static [u8], std::io::ErrorKind>>,
            position: usize,
        }
        impl Read for InterruptingReader {
            fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
                let Some(next) = self.chunks.get(self.position) else {
                    return Ok(0);
                };
                self.position += 1;
                match next {
                    Ok(chunk) => {
                        let count = chunk.len().min(buffer.len());
                        buffer[..count].copy_from_slice(&chunk[..count]);
                        Ok(count)
                    }
                    Err(kind) => Err(std::io::Error::from(*kind)),
                }
            }
        }

        let reader = InterruptingReader {
            chunks: vec![
                Err(std::io::ErrorKind::Interrupted),
                Ok(b"hello "),
                Err(std::io::ErrorKind::Interrupted),
                Ok(b"world"),
            ],
            position: 0,
        };
        let bytes = read_bytes_bounded(
            reader,
            Path::new("interrupted.rec"),
            RecordFileLimits { maximum_bytes: 16 },
            0,
        )
        .unwrap();
        assert_eq!(bytes, b"hello world");

        let oversized = InterruptingReader {
            chunks: vec![
                Err(std::io::ErrorKind::Interrupted),
                Ok(b"0123456789"),
                Ok(b"extra"),
            ],
            position: 0,
        };
        assert!(matches!(
            read_bytes_bounded(
                oversized,
                Path::new("oversized.rec"),
                RecordFileLimits { maximum_bytes: 10 },
                0,
            ),
            Err(RecordFileError::ByteLimitExceeded {
                actual: 15,
                maximum: 10
            })
        ));
    }

    #[test]
    fn replace_existing_refuses_missing_and_symlink_destinations() {
        let directory = TemporaryDirectory::create("record-file-replace-guard", false).unwrap();
        let root = RecordFileRoot::open_directory(directory.path()).unwrap();
        let limits = RecordFileLimits { maximum_bytes: 64 };

        assert!(matches!(
            root.replace_existing(Path::new("absent.rec"), b"data", limits),
            Err(RecordFileError::Io { .. })
        ));

        #[cfg(unix)]
        {
            root.write_new(Path::new("target.rec"), b"orig", limits)
                .unwrap();
            std::os::unix::fs::symlink(
                directory.path().join("target.rec"),
                directory.path().join("link.rec"),
            )
            .unwrap();
            assert!(matches!(
                root.replace_existing(Path::new("link.rec"), b"new", limits),
                Err(RecordFileError::NotRegularFile { .. })
            ));
            assert_eq!(
                root.read(Path::new("target.rec"), limits).unwrap().bytes(),
                b"orig"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn replace_existing_preserves_permissions_and_rejects_fifos_without_blocking() {
        use std::ffi::CString;
        use std::os::unix::ffi::OsStrExt;
        use std::os::unix::fs::PermissionsExt;

        let directory = TemporaryDirectory::create("record-file-perms-fifo", false).unwrap();
        let root = RecordFileRoot::open_directory(directory.path()).unwrap();
        let limits = RecordFileLimits { maximum_bytes: 64 };
        let target_name = Path::new("config.rec");
        let target_path = directory.path().join(target_name);

        root.write_new(target_name, b"first", limits).unwrap();
        std::fs::set_permissions(&target_path, std::fs::Permissions::from_mode(0o640)).unwrap();
        root.replace_existing(target_name, b"second", limits)
            .unwrap();
        assert_eq!(root.read(target_name, limits).unwrap().bytes(), b"second");
        assert_eq!(
            std::fs::symlink_metadata(&target_path)
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o640
        );

        let fifo_path = directory.path().join("pipe.rec");
        let fifo_c_string = CString::new(fifo_path.as_os_str().as_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(fifo_c_string.as_ptr(), 0o600) }, 0);
        let fifo_name = Path::new("pipe.rec");
        assert!(matches!(
            root.read_optional(fifo_name, limits),
            Err(RecordFileError::NotRegularFile { .. })
        ));
        assert!(matches!(
            root.replace_existing(fifo_name, b"data", limits),
            Err(RecordFileError::NotRegularFile { .. })
        ));
        assert!(matches!(
            root.publish_output(fifo_name, b"data"),
            Err(RecordFileError::NotRegularFile { .. })
        ));
    }
}
