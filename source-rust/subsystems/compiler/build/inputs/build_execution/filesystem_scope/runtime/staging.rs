// Sponsored private and staged output file/directory creation and writes for `filesystem_scope::runtime`.

use super::*;
use std::io::Write;

fn staging_create_error(
    reason: build_consent::filesystem_authority::FilesystemSponsorError,
) -> Result<(i32, std::io::ErrorKind), String> {
    use build_consent::filesystem_authority::FilesystemSponsorError;
    use std::io::ErrorKind;
    match reason {
        FilesystemSponsorError::EntryAlreadyExists(_) => Ok((17, ErrorKind::AlreadyExists)),
        FilesystemSponsorError::ParentEntryMissing(_) => Ok((2, ErrorKind::NotFound)),
        FilesystemSponsorError::ParentIsNotDirectory(_) => Ok((20, ErrorKind::InvalidInput)),
        other @ FilesystemSponsorError::PathMustBeAbsolute(_)
        | other @ FilesystemSponsorError::PathEscapesFilesystemRoot(_)
        | other @ FilesystemSponsorError::PathOutsideSessionRoot(_)
        | other @ FilesystemSponsorError::SessionRootIsNotAnEntry
        | other @ FilesystemSponsorError::CrossAccountOperation
        | other @ FilesystemSponsorError::EntryIsNotRegularObject(_)
        | other @ FilesystemSponsorError::UnsupportedStagingOperation(_)
        | other @ FilesystemSponsorError::BackingStore(_)
        | other @ FilesystemSponsorError::OpenDescriptorNotFound
        | other @ FilesystemSponsorError::TransactionAlreadyPrepared
        | other @ FilesystemSponsorError::TransactionNoLongerCurrent
        | other @ FilesystemSponsorError::EntryLimitExceeded { .. }
        | other @ FilesystemSponsorError::TotalLogicalBytesLimitExceeded { .. }
        | other @ FilesystemSponsorError::ObjectExtentLimitExceeded { .. }
        | other @ FilesystemSponsorError::PartialWriteExceedsPrepared { .. }
        | other @ FilesystemSponsorError::ArithmeticOverflow
        | other @ FilesystemSponsorError::AccountIdentityExhausted
        | other @ FilesystemSponsorError::AccountPoisoned => Err(other.to_string()),
    }
}

impl BuildFilesystemRuntime {
    /// The installed writer sees fresh private files beside the read-only package.
    /// Output grants from launched programs use the same sealed-file operation.
    pub fn write_private_file(
        &mut self,
        path: &[u8],
        bytes: &[u8],
    ) -> Result<Result<(), std::io::ErrorKind>, String> {
        if let Some(delegated) = self.effects.scope.delegated_filesystem().cloned() {
            let ordinal = self.begin_observation(
                FilesystemHostOperation::Write,
                delegated.provider(),
                None,
                Some(FilesystemLogicalHandleInputResolution::Unknown),
            )?;
            let result = delegated.write_file(&self.account, path, bytes)?;
            match result {
                Ok(()) => {
                    self.complete_attempt(ordinal, bytes.len() as i64, 0);
                }
                Err(_) => {
                    self.complete_attempt(ordinal, -1, 13);
                }
            }
            return Ok(result);
        }
        if path.starts_with(b"/") {
            return self
                .mapped_operation(
                    path,
                    FilesystemGrantAccess::Write,
                    FilesystemHostOperation::Write,
                    |directory, file, account| directory.write(account, file, bytes),
                )
                .map(|result| result.map(|_| ()));
        }
        if let Err(kind) = self.private_destination(path, FilesystemHostOperation::Create)? {
            return Ok(Err(kind));
        }
        self.write_staged_file(path, bytes)
    }

    // Refuse private writes or directories that collide with any captured
    // source entry or symlink so the package source namespace stays read-only.
    fn private_destination(
        &mut self,
        path: &[u8],
        operation: FilesystemHostOperation,
    ) -> Result<Result<(), std::io::ErrorKind>, String> {
        use build_consent::build_output::SourceSnapshotError;
        use std::io::ErrorKind;

        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Ok(Err(ErrorKind::InvalidInput));
        }
        match self.snapshot(BUILD_SOURCE_ROOT_IDENTITY)?.lookup(path) {
            Err(SourceSnapshotError::NotFound) => {}
            Ok(_) | Err(SourceSnapshotError::SymlinkTraversal) => {
                let attempted = self.begin_attempt(
                    operation,
                    BUILD_SOURCE_ROOT_IDENTITY,
                    path,
                    FilesystemGrantAccess::Write,
                    None,
                )?;
                self.refuse_write(attempted);
                return Ok(Err(ErrorKind::PermissionDenied));
            }
            Err(_) => return Ok(Err(ErrorKind::InvalidInput)),
        }
        Ok(Ok(()))
    }

    pub fn create_directory(
        &mut self,
        path: &[u8],
    ) -> Result<Result<(), std::io::ErrorKind>, String> {
        let operation = FilesystemHostOperation::CreateDir;
        if let Some(delegated) = self.effects.scope.delegated_filesystem().cloned() {
            let ordinal = self.begin_observation(
                operation,
                delegated.provider(),
                None,
                Some(FilesystemLogicalHandleInputResolution::Unknown),
            )?;
            let result = delegated.create_dir(&self.account, path)?;
            match result {
                Ok(()) => {
                    self.complete_attempt(ordinal, 0, 0);
                }
                Err(_) => {
                    self.complete_attempt(ordinal, -1, 13);
                }
            }
            return Ok(result);
        }
        if path.starts_with(b"/") {
            return self
                .mapped_operation(
                    path,
                    FilesystemGrantAccess::Write,
                    operation,
                    |mapping, path, account| mapping.create_dir(account, path),
                )
                .map(|result| result.map(|_| ()));
        }
        if let Err(kind) = self.private_destination(path, operation)? {
            return Ok(Err(kind));
        }
        self.create_staged_directory(path)
    }

    pub(in super::super) fn create_staged_directory(
        &mut self,
        path: &[u8],
    ) -> Result<Result<(), std::io::ErrorKind>, String> {
        let operation = FilesystemHostOperation::CreateDir;
        let ordinal = self.begin_attempt(
            operation,
            BUILD_OUTPUT_ROOT_IDENTITY,
            path,
            FilesystemGrantAccess::Write,
            None,
        )?;
        let (sponsor, bound) = self.staging_entry(path)?;
        let prepared = match sponsor.prepare_create_directory(&bound) {
            Ok(prepared) => prepared,
            Err(
                build_consent::filesystem_authority::FilesystemSponsorError::EntryAlreadyExists(_),
            ) if self
                .staging
                .is_directory(path)
                .map_err(|error| error.to_string())? =>
            {
                self.complete_attempt(ordinal, 0, 0);
                return Ok(Ok(()));
            }
            Err(reason) => {
                let (errno, kind) = staging_create_error(reason)?;
                self.complete_attempt(ordinal, -1, errno);
                return Ok(Err(kind));
            }
        };
        if let Err(error) = self.staging.create_dir(path) {
            prepared.abort();
            self.complete_attempt(ordinal, -1, error.raw_os_error().unwrap_or(5));
            return Ok(Err(error.kind()));
        }
        message(prepared.commit())?;
        self.complete_attempt(ordinal, 0, 0);
        Ok(Ok(()))
    }

    pub fn write_staged_file(
        &mut self,
        path: &[u8],
        mut bytes: &[u8],
    ) -> Result<Result<(), std::io::ErrorKind>, String> {
        use std::io::ErrorKind;
        if !filesystem_root_relative_path_is_canonical(path, false) {
            return Ok(Err(ErrorKind::InvalidInput));
        }
        let descriptor = self.create(path, 0o600)?;
        if descriptor < 0 {
            let attempt = self
                .effects
                .attempts
                .last()
                .ok_or("missing staging create observation")?;
            let kind = match attempt.post_error {
                2 => ErrorKind::NotFound,
                17 => ErrorKind::AlreadyExists,
                20 | 22 => ErrorKind::InvalidInput,
                13 | 40 => ErrorKind::PermissionDenied,
                errno => {
                    return Err(format!(
                        "private staging could not create its file ({errno})"
                    ));
                }
            };
            return Ok(Err(kind));
        }
        while !bytes.is_empty() {
            let written = usize::try_from(self.write(descriptor, bytes)?)
                .ok()
                .filter(|written_count| *written_count > 0 && *written_count <= bytes.len())
                .ok_or("private staging failed to write the complete file")?;
            bytes = &bytes[written..];
        }
        if self.close(BUILD_OUTPUT_ROOT_IDENTITY, descriptor)? != 0 {
            return Err("private staging failed to seal its file".into());
        }
        Ok(Ok(()))
    }

    fn staging_entry(
        &self,
        path: &[u8],
    ) -> Result<
        (
            &build_consent::filesystem_authority::FilesystemSponsor,
            build_consent::filesystem_authority::FilesystemSponsorPath,
        ),
        String,
    > {
        let physical = self
            .effects
            .scope
            .build_dir
            .join(std::str::from_utf8(path).map_err(|_| "Build path is not UTF-8")?);
        let sponsor = self
            .effects
            .scope
            .sponsor
            .as_ref()
            .ok_or("missing output owner")?;
        let bound = message(sponsor.bind_path(&physical))?;
        Ok((sponsor, bound))
    }

    pub fn create(&mut self, path: &[u8], _mode: i32) -> Result<i32, String> {
        self.resolve(BUILD_OUTPUT_ROOT_IDENTITY, path)?;
        let ordinal = self.begin_attempt(
            FilesystemHostOperation::Create,
            BUILD_OUTPUT_ROOT_IDENTITY,
            path,
            FilesystemGrantAccess::Write,
            None,
        )?;
        // :DescriptorOffset
        let descriptor = i32::try_from(self.descriptors.len())
            .ok()
            .and_then(|value| value.checked_add(3))
            .ok_or("Build descriptor space exhausted")?;
        let handle = message(self.account.reserve_site(1, 1, path.len() as u64))?;
        self.descriptors
            .try_reserve(1)
            .map_err(|_| "cannot retain Build descriptor")?;
        let retained_path = copy_bytes(path)?;
        let (sponsor, bound) = self.staging_entry(path)?;
        let prepared = match sponsor.prepare_create_object_open(&bound, 0) {
            Ok(prepared) => prepared,
            Err(reason) => {
                let (errno, _) = staging_create_error(reason)?;
                return Ok(self.complete_attempt(ordinal, -1, errno) as i32);
            }
        };
        let file = match self.staging.create_new(path) {
            Ok(file) => file,
            Err(error) => {
                prepared.abort();
                return Ok(
                    self.complete_attempt(ordinal, -1, error.raw_os_error().unwrap_or(5)) as i32,
                );
            }
        };
        let writer = prepared.commit().map_err(|error| error.to_string())?;
        self.descriptors.push(Some(OpenFile {
            root: BuildFilesystemRoot::Output,
            provider: FilesystemObservationProvider::RealScoped,
            path: retained_path,
            storage: FileStorage::Output {
                file,
                writer,
                extent: 0,
            },
            _handle: handle,
        }));
        self.complete_logical_handle(ordinal, descriptor)
    }

    pub fn write(&mut self, descriptor: i32, bytes: &[u8]) -> Result<i64, String> {
        let slot = self.descriptor_slot(BUILD_OUTPUT_ROOT_IDENTITY, descriptor)?;
        let (path, _path_storage) = self.descriptor_path(slot)?;
        let ordinal = self.begin_attempt(
            FilesystemHostOperation::Write,
            BUILD_OUTPUT_ROOT_IDENTITY,
            &path,
            FilesystemGrantAccess::Write,
            Some(descriptor),
        )?;
        let Some(OpenFile {
            storage:
                FileStorage::Output {
                    file,
                    writer,
                    extent,
                },
            ..
        }) = self.descriptors[slot].as_mut()
        else {
            return Err("BuildOutput write requires an output descriptor".into());
        };
        let sponsor = self
            .effects
            .scope
            .sponsor
            .as_ref()
            .ok_or("missing output owner")?;
        let prepared = message(sponsor.prepare_write(writer, *extent, bytes.len() as u64))?;
        let written = match file.write(bytes) {
            Ok(written) => written,
            Err(error) => {
                prepared.abort();
                return Ok(self.complete_attempt(ordinal, -1, error.raw_os_error().unwrap_or(5)));
            }
        };
        message(prepared.commit_written(written as u64))?;
        *extent = extent
            .checked_add(written as u64)
            .ok_or("Build output extent overflowed")?;
        Ok(self.complete_attempt(ordinal, written as i64, 0))
    }
}
