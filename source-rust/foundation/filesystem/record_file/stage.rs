// Exclusive capability-relative staging (`PendingCapabilityRecord`) and atomic
// replacement publication for `RecordFileRoot`.
//
// `create_exclusive_capability_stage` clones the directory handle before
// creating `.omega-record-stage-<pid>-<seq>` so a failed clone cannot leak an
// unguarded stage file. `prepare` writes all bytes, applies any captured
// permissions after writing (since writing can clear mode bits), calls
// `sync_all`, replays the written bytes from offset 0, and verifies regular-file
// identity before returning the stage.

use super::{
    CapabilityDirectory, CapabilityFile, CapabilityOpenOptions, FollowSymlinks, OsStr, OsString,
    Path, PathBuf, RecordFileError, RecordFileLimits, RecordFileRoot, enforce_byte_limit, io_at,
    io_error, synchronize_directory, unconfirmed_at, verify_exact_file_bytes,
};
use crate::capability::fs::Permissions;
use std::io::Write;
use std::process;
use std::sync::atomic::{AtomicU64, Ordering};

const MAXIMUM_STAGE_ATTEMPTS: u64 = 256;
static NEXT_STAGE_ID: AtomicU64 = AtomicU64::new(0);

pub(super) struct PendingCapabilityRecord {
    pub(super) directory: CapabilityDirectory,
    pub(super) file_name: OsString,
    pub(super) display_path: PathBuf,
    pub(super) file: CapabilityFile,
    removed: bool,
}

impl PendingCapabilityRecord {
    pub(super) fn remove(&mut self) -> Result<(), RecordFileError> {
        self.directory
            .remove_file(&self.file_name)
            .map_err(|error| io_error(&self.display_path, error))?;
        self.removed = true;
        Ok(())
    }
}

impl Drop for PendingCapabilityRecord {
    fn drop(&mut self) {
        if !self.removed {
            let _ = self.directory.remove_file(&self.file_name);
        }
    }
}

pub(super) fn prepare(
    root: &RecordFileRoot,
    bytes: &[u8],
    limits: RecordFileLimits,
    permissions: Option<Permissions>,
) -> Result<PendingCapabilityRecord, RecordFileError> {
    enforce_byte_limit(bytes.len(), limits)?;
    let mut staged_record = create_exclusive_capability_stage(&root.directory, &root.display_path)?;
    io_at(
        staged_record.file.write_all(bytes),
        &staged_record.display_path,
    )?;
    if let Some(permissions) = permissions {
        io_at(
            staged_record.file.set_permissions(permissions),
            &staged_record.display_path,
        )?;
    }
    io_at(staged_record.file.sync_all(), &staged_record.display_path)?;
    verify_exact_file_bytes(
        &mut staged_record.file,
        &staged_record.display_path,
        bytes,
        limits,
    )?;
    root.verify_regular(&staged_record.file_name, &staged_record.file)?;
    Ok(staged_record)
}

pub(super) fn replace(
    root: &RecordFileRoot,
    mut staged_record: PendingCapabilityRecord,
    destination_file_name: &OsStr,
    display_path: &Path,
    bytes: &[u8],
    limits: RecordFileLimits,
    same_staging_directory: bool,
) -> Result<(), RecordFileError> {
    staged_record
        .directory
        .rename(
            &staged_record.file_name,
            &root.directory,
            destination_file_name,
        )
        .map_err(|error| io_error(display_path, error))?;
    staged_record.removed = true;

    let replacement_verification = (|| {
        root.verify_regular(destination_file_name, &staged_record.file)?;
        synchronize_directory(&root.directory, &root.display_path)?;
        if !same_staging_directory {
            synchronize_directory(
                &staged_record.directory,
                staged_record
                    .display_path
                    .parent()
                    .expect("stage has a parent directory"),
            )?;
        }
        verify_exact_file_bytes(&mut staged_record.file, display_path, bytes, limits)?;
        root.verify_regular(destination_file_name, &staged_record.file)
    })();

    replacement_verification.map_err(unconfirmed_at(display_path))
}

fn create_exclusive_capability_stage(
    directory: &CapabilityDirectory,
    display_directory: &Path,
) -> Result<PendingCapabilityRecord, RecordFileError> {
    use std::fmt::Write as _;

    let directory = io_at(directory.try_clone(), display_directory)?;
    let mut options = CapabilityOpenOptions::new();
    options
        .read(true)
        .write(true)
        .create_new(true)
        .follow(FollowSymlinks::No);
    #[cfg(unix)]
    options.mode(0o600);
    let mut stage_name_buffer = String::with_capacity(48);
    let _ = write!(
        &mut stage_name_buffer,
        ".omega-record-stage-{}-",
        process::id()
    );
    let prefix_length = stage_name_buffer.len();
    for _ in 0..MAXIMUM_STAGE_ATTEMPTS {
        let stage_id = NEXT_STAGE_ID.fetch_add(1, Ordering::Relaxed);
        stage_name_buffer.truncate(prefix_length);
        let _ = write!(&mut stage_name_buffer, "{stage_id}");
        match directory.open_with(stage_name_buffer.as_str(), &options) {
            Ok(file) => {
                let file_name = OsString::from(stage_name_buffer);
                let display_path = display_directory.join(&file_name);
                return Ok(PendingCapabilityRecord {
                    directory,
                    file_name,
                    display_path,
                    file,
                    removed: false,
                });
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => {
                let display_path = display_directory.join(&stage_name_buffer);
                return Err(io_error(&display_path, error));
            }
        }
    }
    Err(RecordFileError::StageNameSpaceExhausted {
        directory: display_directory.to_path_buf(),
    })
}
