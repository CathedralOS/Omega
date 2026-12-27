// Capability-relative directory opening, bounded file reads, and concurrent-drift metadata checks shared by source adapters.

use std::ffi::OsStr;
#[cfg(test)]
use std::ffi::OsString;
use std::io::Read;
use std::path::{Path, PathBuf};

use platform_custody::capability::fs::FollowSymlinks;
use platform_custody::capability::{
    ambient_authority,
    fs::{Dir as CapabilityDirectory, OpenOptions as CapabilityOpenOptions},
};

use crate::source_acquisition::SourceResolveError;
use crate::source_acquisition::capture::read_accounting::record_source_file_read;
use crate::source_acquisition::error::local_source_changed;

pub(crate) fn open_canonical_source_root_with_metadata(
    canonical_root: &Path,
) -> Result<
    (
        CapabilityDirectory,
        platform_custody::capability::fs::Metadata,
    ),
    SourceResolveError,
> {
    let (directory, metadata) = open_absolute_directory_nofollow_with_metadata(canonical_root)
        .map_err(|error| {
            if error.kind() == std::io::ErrorKind::NotADirectory {
                SourceResolveError::NotDirectory {
                    path: canonical_root.to_path_buf(),
                }
            } else {
                io_error(canonical_root, error)
            }
        })?;
    Ok((directory, metadata))
}

pub(crate) fn open_absolute_directory_nofollow(
    canonical_root: &Path,
) -> Result<CapabilityDirectory, std::io::Error> {
    open_absolute_directory_nofollow_with_metadata(canonical_root).map(|(directory, _)| directory)
}

pub(crate) fn open_absolute_directory_nofollow_with_metadata(
    canonical_root: &Path,
) -> Result<
    (
        CapabilityDirectory,
        platform_custody::capability::fs::Metadata,
    ),
    std::io::Error,
> {
    use std::path::Component;

    let mut prefix_anchor: Option<PathBuf> = None;
    let mut has_root_dir = false;
    let mut relative_components: Vec<&OsStr> = Vec::new();
    for component in canonical_root.components() {
        match component {
            Component::Prefix(prefix) => {
                prefix_anchor
                    .get_or_insert_with(PathBuf::new)
                    .push(prefix.as_os_str());
            }
            Component::RootDir => {
                has_root_dir = true;
                if let Some(anchor) = &mut prefix_anchor {
                    anchor.push(component.as_os_str());
                }
            }
            Component::CurDir => {}
            Component::Normal(name) => relative_components.push(name),
            Component::ParentDir => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    "canonical directory contains a parent component",
                ));
            }
        }
    }
    let anchor: &Path = if let Some(anchor) = prefix_anchor.as_deref() {
        anchor
    } else if has_root_dir {
        Path::new(std::path::MAIN_SEPARATOR_STR)
    } else {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "canonical directory is not absolute",
        ));
    };

    let mut directory = CapabilityDirectory::open_ambient_dir(anchor, ambient_authority())?;
    for component in relative_components {
        directory = directory.open_dir_nofollow(component)?;
    }
    let metadata = directory.dir_metadata()?;
    if !metadata.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotADirectory,
            "opened path is not a directory",
        ));
    }
    Ok((directory, metadata))
}

pub(crate) fn open_captured_directory(
    directory: &CapabilityDirectory,
    name: &OsStr,
    display_path: &Path,
) -> Result<CapabilityDirectory, std::io::Error> {
    open_captured_directory_with_metadata(directory, name, display_path).map(|(child, _)| child)
}

pub(crate) fn open_captured_directory_with_metadata(
    directory: &CapabilityDirectory,
    name: &OsStr,
    display_path: &Path,
) -> Result<
    (
        CapabilityDirectory,
        platform_custody::capability::fs::Metadata,
    ),
    std::io::Error,
> {
    let child = directory.open_dir_nofollow(name)?;
    let metadata = child.dir_metadata()?;
    if !metadata.is_dir() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::NotADirectory,
            format!(
                "captured source {} is not a directory",
                display_path.display()
            ),
        ));
    }
    Ok((child, metadata))
}

pub(crate) const FILE_READ_BUFFER_BYTES: usize = 64 * 1024;

/// How many directory handles one capture structure keeps open for reuse. Several
/// structures are live at once, and macOS allows a process only 256 descriptors
/// by default. Windows has no comparable limit and pays more to reopen a directory.
#[cfg(target_os = "linux")]
pub(crate) const RETAINED_DIRECTORY_HANDLES: usize = 512;
#[cfg(all(not(windows), not(target_os = "linux")))]
pub(crate) const RETAINED_DIRECTORY_HANDLES: usize = 48;
#[cfg(windows)]
pub(crate) const RETAINED_DIRECTORY_HANDLES: usize = 4096;

#[cfg(all(test, unix))]
pub(crate) fn read_capability_file_bounded(
    directory: &CapabilityDirectory,
    name: &OsStr,
    display_path: &Path,
    remaining: u64,
    limit: u64,
) -> Result<(Vec<u8>, bool), SourceResolveError> {
    let mut chunk = Vec::new();
    let (_, bytes, executable) = read_capability_file_observed(
        directory,
        name,
        display_path,
        None,
        None,
        |_len| Ok(remaining),
        limit,
        &mut chunk,
        true,
    )?;
    Ok((bytes.to_vec(), executable))
}

/// Open a regular file without following symlinks, reserve its byte budget from
/// the opened handle's metadata, copy its bytes into memory, and verify both
/// the handle and parent-relative entry stayed unchanged across the read.
pub(crate) fn read_capability_file_observed(
    directory: &CapabilityDirectory,
    name: &OsStr,
    display_path: &Path,
    expected_opening: Option<&platform_custody::capability::fs::Metadata>,
    reads: Option<&crate::source_acquisition::capture::reads::SourceReads>,
    reserve_budget: impl FnOnce(u64) -> Result<u64, SourceResolveError>,
    limit: u64,
    chunk: &mut Vec<u8>,
    verify_closing: bool,
) -> Result<
    (
        platform_custody::capability::fs::Metadata,
        super::capture::FileBytes,
        bool,
    ),
    SourceResolveError,
> {
    // When scoped capture already fetched no-follow opening metadata for this
    // explicit leaf (`expected_opening`), reuse an unchanged `SourceReads`
    // observation directly; the closing `verify_captured_tree` sweep still
    // re-verifies `symlink_metadata` against this opening observation.
    if let Some(opening) = expected_opening
        && !opening.is_symlink()
        && opening.is_file()
        && let Some(active_reads) = reads
        && let Some(retained_bytes) = active_reads.lookup_file(display_path, opening)
    {
        let remaining = reserve_budget(opening.len())?;
        if opening.len() > remaining {
            return Err(SourceResolveError::TooManyBytes { limit });
        }
        let executable = capability_metadata_is_executable(opening);
        return Ok((opening.clone(), retained_bytes, executable));
    }

    // `symlink_metadata(name)` yields full host file identity (Unix `dev`/`ino`
    // or Windows `volume_serial_number`/`file_index`), permissions, size, and
    // timestamps without opening the file for reading. Probe it only when
    // `SourceReads` already holds an observation for this path so misses pay
    // zero extra syscalls while hits avoid `open_with` + double metadata checks.
    if let Some(active_reads) = reads
        && active_reads.has_entry(display_path)
    {
        let entry_metadata = match directory.symlink_metadata(name) {
            Ok(metadata) => metadata,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                return Err(local_source_changed(display_path));
            }
            Err(error) => return Err(io_error(display_path, error)),
        };
        if let Some(opening) = expected_opening {
            require_unchanged_source_file(opening, &entry_metadata, display_path)?;
        }
        if !entry_metadata.is_symlink()
            && entry_metadata.is_file()
            && let Some(retained_bytes) = active_reads.lookup_file(display_path, &entry_metadata)
        {
            let remaining = reserve_budget(entry_metadata.len())?;
            if entry_metadata.len() > remaining {
                return Err(SourceResolveError::TooManyBytes { limit });
            }
            let executable = capability_metadata_is_executable(&entry_metadata);
            return Ok((entry_metadata, retained_bytes, executable));
        }
    }

    let mut options = CapabilityOpenOptions::new();
    options.read(true).follow(FollowSymlinks::No).nonblock(true);
    let mut file = match directory.open_with(name, &options) {
        Ok(file) => file,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            return Err(local_source_changed(display_path));
        }
        Err(error) => return Err(io_error(display_path, error)),
    };
    let metadata = file.metadata().at(display_path)?;
    if let Some(opening) = expected_opening {
        require_unchanged_source_file(opening, &metadata, display_path)?;
    }
    if !metadata.is_file() {
        return Err(SourceResolveError::UnsupportedFileType {
            path: display_path.to_path_buf(),
        });
    }
    let remaining = reserve_budget(metadata.len())?;
    let is_omega_source = display_path.extension().is_some_and(|ext| ext == "omg");
    let retained = reads.and_then(|reads| reads.lookup_file(display_path, &metadata));
    let missing = retained.is_none();
    let bytes = if let Some(retained_bytes) = retained {
        if metadata.len() > remaining {
            return Err(SourceResolveError::TooManyBytes { limit });
        }
        let completed = file.metadata().at(display_path)?;
        require_unchanged_source_file(&metadata, &completed, display_path)?;
        retained_bytes
    } else {
        if chunk.is_empty() {
            chunk.resize(FILE_READ_BUFFER_BYTES, 0);
        }
        read_opened_file_bytes(
            &mut file,
            &metadata,
            display_path,
            remaining,
            limit,
            chunk,
            ReadFileOptions {
                share_payload: reads.is_some(),
                is_omega_source,
                verify_after_read: true,
            },
        )?
    };
    // When called from `capture_members`, `verify_captured_tree` immediately
    // re-verifies every captured member against the closing parent listing so
    // callers pass `verify_closing = false` to avoid a duplicate stat per file.
    if verify_closing {
        // Resolve the closing metadata through the retained parent handle rather than
        // `display_path` so a concurrent parent rename cannot redirect this check.
        let final_entry = match directory.symlink_metadata(name) {
            Ok(entry) => entry,
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
                return Err(local_source_changed(display_path));
            }
            Err(error) => return Err(io_error(display_path, error)),
        };
        require_unchanged_source_file(&metadata, &final_entry, display_path)?;
    }

    let bytes = match reads {
        Some(reads) if missing => reads.retain_file(display_path, &metadata, bytes),
        Some(_) | None => bytes,
    };
    let executable = capability_metadata_is_executable(&metadata);
    Ok((metadata, bytes, executable))
}

#[derive(Clone, Copy)]
pub(crate) struct ReadFileOptions {
    pub(crate) share_payload: bool,
    pub(crate) is_omega_source: bool,
    pub(crate) verify_after_read: bool,
}

#[cfg(test)]
fn read_opened_file_bounded(
    file: &mut platform_custody::capability::fs::File,
    metadata: &platform_custody::capability::fs::Metadata,
    display_path: &Path,
    remaining: u64,
    limit: u64,
    chunk: &mut [u8],
) -> Result<Vec<u8>, SourceResolveError> {
    let bytes = read_opened_file_bytes(
        file,
        metadata,
        display_path,
        remaining,
        limit,
        chunk,
        ReadFileOptions {
            share_payload: false,
            is_omega_source: false,
            verify_after_read: true,
        },
    )?;
    Ok(bytes.to_vec())
}

pub(crate) fn read_opened_file_bytes(
    file: &mut platform_custody::capability::fs::File,
    metadata: &platform_custody::capability::fs::Metadata,
    display_path: &Path,
    remaining: u64,
    limit: u64,
    chunk: &mut [u8],
    options: ReadFileOptions,
) -> Result<super::capture::FileBytes, SourceResolveError> {
    use super::capture::FileBytes;
    if !metadata.is_file() {
        return Err(SourceResolveError::UnsupportedFileType {
            path: display_path.to_path_buf(),
        });
    }
    let expected_len = metadata.len();
    if expected_len > remaining {
        return Err(SourceResolveError::TooManyBytes { limit });
    }
    let initial_capacity =
        usize::try_from(expected_len).map_err(|_| SourceResolveError::TooManyBytes { limit })?;

    if initial_capacity < chunk.len() {
        let first_count = loop {
            match file.read(chunk) {
                Ok(count) => break count,
                Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(error) => return Err(io_error(display_path, error)),
            }
        };
        if (first_count as u64) > remaining {
            return Err(SourceResolveError::TooManyBytes { limit });
        }
        if first_count > initial_capacity && first_count < chunk.len() {
            return Err(local_source_changed(display_path));
        }
        if first_count == initial_capacity {
            if options.verify_after_read {
                let completed = file.metadata().at(display_path)?;
                require_unchanged_source_file(metadata, &completed, display_path)?;
            }
            let slice = &chunk[..first_count];
            record_source_file_read("tree_capture", display_path, first_count as u64);
            return Ok(if options.share_payload {
                let digest = std::sync::Arc::new(std::sync::OnceLock::new());
                if options.is_omega_source
                    && let Ok(text) = std::str::from_utf8(slice)
                {
                    FileBytes::Text {
                        text: text.into(),
                        digest,
                    }
                } else {
                    FileBytes::Shared {
                        bytes: slice.into(),
                        digest,
                    }
                }
            } else {
                FileBytes::Owned(slice.to_vec())
            });
        }
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(initial_capacity)
            .map_err(|_| SourceResolveError::TooManyBytes { limit })?;
        bytes.extend_from_slice(&chunk[..first_count]);
        let bytes =
            finish_bounded_read(file, metadata, display_path, remaining, limit, chunk, bytes)?;
        return Ok(package_read_bytes(
            display_path,
            bytes,
            options.share_payload,
            options.is_omega_source,
        ));
    }

    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(initial_capacity)
        .map_err(|_| SourceResolveError::TooManyBytes { limit })?;
    let bytes = finish_bounded_read(file, metadata, display_path, remaining, limit, chunk, bytes)?;
    Ok(package_read_bytes(
        display_path,
        bytes,
        options.share_payload,
        options.is_omega_source,
    ))
}

fn package_read_bytes(
    display_path: &Path,
    bytes: Vec<u8>,
    share_payload: bool,
    is_omega_source: bool,
) -> super::capture::FileBytes {
    use super::capture::FileBytes;
    record_source_file_read("tree_capture", display_path, bytes.len() as u64);
    if share_payload {
        let digest = std::sync::Arc::new(std::sync::OnceLock::new());
        if is_omega_source && let Ok(text) = std::str::from_utf8(&bytes) {
            FileBytes::Text {
                text: text.into(),
                digest,
            }
        } else {
            FileBytes::Shared {
                bytes: bytes.into(),
                digest,
            }
        }
    } else {
        FileBytes::Owned(bytes)
    }
}

fn finish_bounded_read(
    file: &mut platform_custody::capability::fs::File,
    metadata: &platform_custody::capability::fs::Metadata,
    display_path: &Path,
    remaining: u64,
    limit: u64,
    chunk: &mut [u8],
    mut bytes: Vec<u8>,
) -> Result<Vec<u8>, SourceResolveError> {
    loop {
        let count = match file.read(chunk) {
            Ok(count) => count,
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) => return Err(io_error(display_path, error)),
        };
        if count == 0 {
            break;
        }
        let next_len = (bytes.len() as u64)
            .checked_add(count as u64)
            .ok_or(SourceResolveError::TooManyBytes { limit })?;
        if next_len > remaining {
            return Err(SourceResolveError::TooManyBytes { limit });
        }
        bytes.extend_from_slice(&chunk[..count]);
    }

    if bytes.len() as u64 != metadata.len() {
        return Err(local_source_changed(display_path));
    }
    let completed = file.metadata().at(display_path)?;
    require_unchanged_source_file(metadata, &completed, display_path)?;
    Ok(bytes)
}

#[cfg(test)]
pub(crate) struct CapturedEntryObservation {
    pub(crate) name: OsString,
    pub(crate) metadata: platform_custody::capability::fs::Metadata,
}

pub(crate) fn require_unchanged_source_file(
    initial: &platform_custody::capability::fs::Metadata,
    observed: &platform_custody::capability::fs::Metadata,
    display_path: &Path,
) -> Result<(), SourceResolveError> {
    require_unchanged_entry(initial, observed, display_path)
}

// Compare host-level file identity, type, permissions, length, mtime, and Unix `ctime`.
// These observations only guard capture against concurrent drift; they never enter canonical identity.
pub(crate) fn require_unchanged_entry(
    initial: &platform_custody::capability::fs::Metadata,
    observed: &platform_custody::capability::fs::Metadata,
    display_path: &Path,
) -> Result<(), SourceResolveError> {
    require_same_entry(initial, observed, display_path)?;
    #[cfg(unix)]
    let same_change_time =
        { initial.ctime() == observed.ctime() && initial.ctime_nsec() == observed.ctime_nsec() };
    #[cfg(not(unix))]
    let same_change_time = true;

    if initial.len() != observed.len() || !same_change_time {
        return Err(local_source_changed(display_path));
    }
    let same_modified =
        initial.modified().at(display_path)? == observed.modified().at(display_path)?;
    if !same_modified {
        return Err(local_source_changed(display_path));
    }
    Ok(())
}

pub(crate) fn require_same_entry(
    initial: &platform_custody::capability::fs::Metadata,
    observed: &platform_custody::capability::fs::Metadata,
    display_path: &Path,
) -> Result<(), SourceResolveError> {
    #[cfg(not(windows))]
    let same_identity = initial.dev() == observed.dev() && initial.ino() == observed.ino();
    // On Windows, `volume_serial_number` and `file_index` come from `_WindowsByHandle`;
    // metadata from directory enumeration leaves them `None`, so matching `Some` fails closed.
    #[cfg(windows)]
    let same_identity = {
        matches!(
            (initial.volume_serial_number(), initial.file_index(), observed.volume_serial_number(), observed.file_index()),
            (Some(initial_volume), Some(initial_index), Some(observed_volume), Some(observed_index))
                if initial_volume == observed_volume && initial_index == observed_index
        )
    };
    if initial.file_type() != observed.file_type()
        || !same_identity
        || initial.permissions() != observed.permissions()
    {
        return Err(local_source_changed(display_path));
    }
    Ok(())
}

#[cfg(unix)]
pub(crate) fn capability_metadata_is_executable(
    metadata: &platform_custody::capability::fs::Metadata,
) -> bool {
    metadata.mode() & 0o111 != 0
}

#[cfg(not(unix))]
pub(crate) fn capability_metadata_is_executable(
    _metadata: &platform_custody::capability::fs::Metadata,
) -> bool {
    false
}

#[cfg(all(test, unix))]
pub(crate) fn is_executable(metadata: &std::fs::Metadata) -> bool {
    use std::os::unix::fs::PermissionsExt;

    metadata.permissions().mode() & 0o111 != 0
}

#[cfg(all(test, not(unix)))]
pub(crate) fn is_executable(_metadata: &std::fs::Metadata) -> bool {
    false
}

pub(crate) fn raw_os_bytes(value: &OsStr) -> Vec<u8> {
    value.as_encoded_bytes().to_vec()
}

pub(crate) fn io_error(path: &Path, error: std::io::Error) -> SourceResolveError {
    SourceResolveError::Io {
        path: path.to_path_buf(),
        message: error.to_string(),
    }
}

pub(crate) trait IoResultAt<T> {
    fn at(self, path: &Path) -> Result<T, SourceResolveError>;
}

impl<T> IoResultAt<T> for Result<T, std::io::Error> {
    fn at(self, path: &Path) -> Result<T, SourceResolveError> {
        self.map_err(|error| io_error(path, error))
    }
}

#[cfg(test)]
mod read_tests;
