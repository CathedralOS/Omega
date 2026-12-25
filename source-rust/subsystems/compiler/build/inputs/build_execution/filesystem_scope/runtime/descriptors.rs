// Low-level descriptor lifecycle (`open`, `read`, `close`), output sealing on close, and platform open-flag decoding for `filesystem_scope::runtime`.

use super::*;
use std::io::{Read, Write};

impl BuildFilesystemRuntime {
    pub fn open(
        &mut self,
        root: FilesystemGrantRootIdentity,
        path: &[u8],
        flags: i32,
    ) -> Result<i32, String> {
        self.resolve(root, path)?;
        let ordinal = self.begin_attempt(
            FilesystemHostOperation::Open,
            root,
            path,
            FilesystemGrantAccess::Read,
            None,
        )?;
        if flags != 0 {
            let wants_write = open_flags::wants_write(flags) || flags & 3 != 0;
            return Ok(if wants_write {
                self.refuse_write(ordinal)
            } else {
                self.complete_attempt(ordinal, -1, 45)
            } as i32);
        }
        let live_source = if root == BUILD_OUTPUT_ROOT_IDENTITY {
            if !self.sealed.iter().any(|(name, _)| name == path) {
                return Ok(self.complete_attempt(ordinal, -1, 13) as i32);
            }
            Some(self.staging.clone())
        } else if root == BUILD_SOURCE_ROOT_IDENTITY {
            self.effects.scope.live_source.clone()
        } else {
            None
        };
        let reader = match live_source {
            Some(source) => match source.open_read(path) {
                Ok(file) => FileReader::Live(file),
                Err(error) => {
                    return Ok(
                        self.complete_attempt(ordinal, -1, error.raw_os_error().unwrap_or(5))
                            as i32,
                    );
                }
            },
            None => match self.snapshot(root)?.open_file(path) {
                Ok(bytes) => FileReader::Captured(std::io::Cursor::new(bytes.clone())),
                Err(reason) => {
                    use build_consent::build_output::SourceSnapshotError::*;
                    let errno = match reason {
                        NotFound => 2,
                        NotDirectory => 20,
                        NotFile => 21,
                        SymlinkTraversal => 40,
                        InvalidPath => 22,
                        InvalidRange | NotSymlink => {
                            return Err(format!("failed to open source snapshot: {reason:?}"));
                        }
                    };
                    return Ok(self.complete_attempt(ordinal, -1, errno) as i32);
                }
            },
        };
        self.retain_reader(ordinal, grant_root(root)?, path, reader)
    }

    pub(super) fn retain_reader(
        &mut self,
        ordinal: usize,
        root: BuildFilesystemRoot,
        path: &[u8],
        reader: FileReader,
    ) -> Result<i32, String> {
        let handle = message(self.account.reserve_site(1, 1, path.len() as u64))?;
        // :DescriptorOffset
        let descriptor = i32::try_from(self.descriptors.len())
            .ok()
            .and_then(|value| value.checked_add(3))
            .ok_or("Build descriptor space exhausted")?;
        self.descriptors
            .try_reserve(1)
            .map_err(|_| "cannot retain Build descriptor")?;
        let retained_path = copy_bytes(path)?;
        self.descriptors.push(Some(OpenFile {
            root,
            provider: self.effects.attempts[ordinal].provider,
            path: retained_path,
            storage: FileStorage::Reader(reader),
            _handle: handle,
        }));
        self.complete_logical_handle(ordinal, descriptor)
    }

    /// Open, read and close the admitted captured file using ordinary observation
    /// and handle accounting. Missing bytes never trigger a live-host lookup.
    pub fn read_file(
        &mut self,
        path: &[u8],
        buffer: &mut [u8],
        count: u64,
    ) -> Result<Result<u64, std::io::ErrorKind>, String> {
        use std::io::ErrorKind;
        if count > buffer.len() as u64 {
            return Ok(Err(ErrorKind::InvalidInput));
        }
        if self.effects.scope.delegated_filesystem().is_none() && path.starts_with(b"/") {
            return self
                .mapped_operation(
                    path,
                    FilesystemGrantAccess::Read,
                    FilesystemHostOperation::Read,
                    |directory, file, _| {
                        Ok(directory
                            .open_read(file)
                            .and_then(|mut file| file.read(&mut buffer[..count as usize])))
                    },
                )
                .map(|result| result.map(|bytes| bytes as u64));
        }
        let descriptor = match self.open_file(path)? {
            Ok(descriptor) => descriptor,
            Err(kind) => return Ok(Err(kind)),
        };
        let read = self.read_handle(descriptor, buffer, count);
        if self.close_handle(descriptor)?.is_err() {
            return Err("could not close snapshot file".into());
        }
        match read? {
            Ok(length) => Ok(Ok(length)),
            Err(BuildFileError::Io(kind)) => Ok(Err(kind)),
            Err(BuildFileError::BadDescriptor) => Err("new snapshot descriptor disappeared".into()),
        }
    }

    pub fn read(
        &mut self,
        root: FilesystemGrantRootIdentity,
        descriptor: i32,
        buffer: &mut [u8],
        count: u64,
    ) -> Result<i64, String> {
        let slot = self.descriptor_slot(root, descriptor)?;
        self.read_slot(slot, descriptor, buffer, count)
    }

    pub(super) fn read_slot(
        &mut self,
        slot: usize,
        descriptor: i32,
        buffer: &mut [u8],
        count: u64,
    ) -> Result<i64, String> {
        let file = self.descriptors[slot]
            .as_ref()
            .ok_or("closed Build descriptor")?;
        let (root, provider) = (file.root, file.provider);
        if count > buffer.len() as u64 {
            return Err("Build read exceeds the supplied buffer".into());
        }
        let (path, _path_storage) = self.descriptor_path(slot)?;
        let ordinal = self.begin_path_attempt(
            FilesystemHostOperation::Read,
            root,
            provider,
            &path,
            FilesystemGrantAccess::Read,
            Some(descriptor),
        )?;
        let Some(OpenFile {
            storage: FileStorage::Reader(reader),
            ..
        }) = self.descriptors[slot].as_mut()
        else {
            return Err("Build read requires an input descriptor".into());
        };
        Ok(match reader.read(&mut buffer[..count as usize]) {
            Ok(length) => self.complete_attempt(ordinal, length as i64, 0),
            Err(error) => self.complete_attempt(ordinal, -1, error.raw_os_error().unwrap_or(5)),
        })
    }

    pub fn close(
        &mut self,
        root: FilesystemGrantRootIdentity,
        descriptor: i32,
    ) -> Result<i32, String> {
        let slot = self.descriptor_slot(root, descriptor)?;
        self.close_slot(slot, descriptor)
    }

    pub(super) fn close_slot(&mut self, slot: usize, descriptor: i32) -> Result<i32, String> {
        let file = self.descriptors[slot]
            .as_ref()
            .ok_or("closed Build descriptor")?;
        let (root, provider) = (file.root, file.provider);
        let (path, _path_storage) = self.descriptor_path(slot)?;
        let ordinal = self.begin_path_attempt(
            FilesystemHostOperation::Close,
            root,
            provider,
            &path,
            FilesystemGrantAccess::Read,
            Some(descriptor),
        )?;
        if let Some(OpenFile {
            storage: FileStorage::Output { file, writer, .. },
            ..
        }) = self.descriptors[slot].as_mut()
        {
            let storage = message(self.account.reserve_site(0, 1, path.len() as u64))?;
            self.sealed
                .try_reserve(1)
                .map_err(|_| "cannot retain sealed output")?;
            self.effects
                .storage
                .try_reserve(1)
                .map_err(|_| "cannot retain sealed output reservation")?;
            file.flush().map_err(|error| error.to_string())?;
            self.effects
                .scope
                .sponsor
                .as_ref()
                .ok_or("missing output owner")?
                .prepare_close(writer)
                .and_then(|prepared| prepared.commit())
                .map_err(|error| error.to_string())?;
            self.sealed.push((path, ordinal + 1));
            self.effects.storage.push(storage);
        }
        self.descriptors[slot] = None;
        self.effects.attempts[ordinal]
            .retired_logical_handles
            .push(logical_handle(descriptor)?);
        Ok(self.complete_attempt(ordinal, 0, 0) as i32)
    }

    pub(super) fn descriptor_slot(
        &self,
        root: FilesystemGrantRootIdentity,
        descriptor: i32,
    ) -> Result<usize, String> {
        // :DescriptorOffset
        let slot = descriptor
            .checked_sub(3)
            .and_then(|value| usize::try_from(value).ok())
            .ok_or("invalid Build descriptor")?;
        match self.descriptors.get(slot).and_then(Option::as_ref) {
            Some(file) if file.root == grant_root(root)? => Ok(slot),
            _ => Err("Build descriptor is closed or belongs to another root".into()),
        }
    }

    pub(super) fn descriptor_path(
        &self,
        slot: usize,
    ) -> Result<(Vec<u8>, EvaluationStorageLease), String> {
        let file = self
            .descriptors
            .get(slot)
            .and_then(Option::as_ref)
            .ok_or("closed Build descriptor")?;
        let storage = message(self.account.reserve_site(0, 1, file.path.len() as u64))?;
        Ok((copy_bytes(&file.path)?, storage))
    }
}

// @Volatile: bit positions must stay in sync with host libc `O_CREAT`,
// `O_TRUNC`, and `O_APPEND` constants for each target OS.
mod open_flags {
    #[cfg(target_os = "windows")]
    pub const O_CREAT_BIT: i32 = 8;
    #[cfg(target_os = "windows")]
    pub const O_TRUNC_BIT: i32 = 9;
    #[cfg(target_os = "windows")]
    pub const O_APPEND_BIT: i32 = 3;

    #[cfg(target_os = "macos")]
    pub const O_CREAT_BIT: i32 = 9;
    #[cfg(target_os = "macos")]
    pub const O_TRUNC_BIT: i32 = 10;
    #[cfg(target_os = "macos")]
    pub const O_APPEND_BIT: i32 = 3;

    #[cfg(all(not(target_os = "windows"), not(target_os = "macos")))]
    pub const O_CREAT_BIT: i32 = 6;
    #[cfg(all(not(target_os = "windows"), not(target_os = "macos")))]
    pub const O_TRUNC_BIT: i32 = 9;
    #[cfg(all(not(target_os = "windows"), not(target_os = "macos")))]
    pub const O_APPEND_BIT: i32 = 10;

    pub const fn o_creat(flags: i32) -> bool {
        (flags >> O_CREAT_BIT) & 1 != 0
    }
    pub const fn o_trunc(flags: i32) -> bool {
        (flags >> O_TRUNC_BIT) & 1 != 0
    }
    pub const fn o_append(flags: i32) -> bool {
        (flags >> O_APPEND_BIT) & 1 != 0
    }

    pub const fn wants_write(flags: i32) -> bool {
        let access = flags & 0x3;
        access == 1 || access == 2 || o_creat(flags) || o_trunc(flags) || o_append(flags)
    }
}
