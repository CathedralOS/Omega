// Windows backend for `build_program_launch`: validates native PE images,
// stages read-only inputs into a private scratch directory, and runs the
// program inside a bounded Job Object.

use super::{PRIVATE_BYTES, RunOutput, RunStatus};
use bounded_process::{
    BoundedProcessChild, BoundedProcessLimits, BoundedProcessPrepared, PrivateFilesystemFiles,
};
use platform_custody::temporary_directory::TemporaryDirectory;
use std::{
    fs, io,
    path::{Component, Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

const IMAGE_FILE_EXECUTABLE_IMAGE: u16 = 0x0002;
const IMAGE_FILE_DLL: u16 = 0x2000;

// Validate the DOS header (`MZ` + `e_lfanew` at 0x3c), `PE\0\0` signature,
// host machine word, and COFF characteristics so DLLs, non-PE files, and
// foreign-architecture binaries are rejected at grant creation.
pub(super) fn require_pe_image(image: &[u8]) -> io::Result<()> {
    let bad = || io::Error::other("program grant requires a native Windows PE executable image");
    if image.len() < 0x40 || !image.starts_with(b"MZ") {
        return Err(bad());
    }
    let pe_offset = usize::try_from(u32::from_le_bytes(
        image.get(0x3c..0x40).ok_or_else(bad)?.try_into().unwrap(),
    ))
    .map_err(|_| bad())?;
    let header_end = pe_offset.checked_add(24).ok_or_else(bad)?;
    let header = image.get(pe_offset..header_end).ok_or_else(bad)?;
    if &header[0..4] != b"PE\0\0" {
        return Err(bad());
    }
    let machine = u16::from_le_bytes(header[4..6].try_into().unwrap());
    let expected_machine = match std::env::consts::ARCH {
        "x86_64" => 0x8664,
        "aarch64" => 0xAA64,
        _ => return Err(bad()),
    };
    if machine != expected_machine {
        return Err(bad());
    }
    let characteristics = u16::from_le_bytes(header[22..24].try_into().unwrap());
    if characteristics & IMAGE_FILE_EXECUTABLE_IMAGE == 0 || characteristics & IMAGE_FILE_DLL != 0 {
        return Err(bad());
    }
    Ok(())
}

pub(super) fn require_host() -> io::Result<()> {
    let _probe = TemporaryDirectory::create("build-program-probe", false)?;
    Ok(())
}

fn limits(timeout: Duration) -> BoundedProcessLimits {
    let cpu_seconds = timeout.as_secs().clamp(1, 300).saturating_add(5);
    BoundedProcessLimits::new(
        cpu_seconds,
        1 << 30,
        PRIVATE_BYTES as u64,
        64,
        128,
        1 << 30,
        1 << 30,
    )
}

fn safe_relative_path(work_dir: &Path, raw: &[u8]) -> io::Result<PathBuf> {
    let text = std::str::from_utf8(raw)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "program path must be UTF-8"))?;
    if text.is_empty() || text.starts_with('/') || text.contains('\\') || text.contains('\0') {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "program resource path must be canonical and relative",
        ));
    }
    let mut joined = work_dir.to_path_buf();
    for segment in text.split('/') {
        if segment.is_empty()
            || segment == "."
            || segment == ".."
            || segment.contains(':')
            || !matches!(
                Path::new(segment).components().next(),
                Some(Component::Normal(_))
            )
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "program resource path contains an invalid segment",
            ));
        }
        joined.push(segment);
    }
    Ok(joined)
}

// Windows refuses to unlink files with `FILE_ATTRIBUTE_READONLY` set. We track
// every read-only input we stage and clear the attribute on drop before
// `TemporaryDirectory` removes the scratch tree.
struct ReadonlyCleanup(Vec<PathBuf>);

impl Drop for ReadonlyCleanup {
    fn drop(&mut self) {
        for path in &self.0 {
            if let Ok(metadata) = fs::symlink_metadata(path) {
                let mut permissions = metadata.permissions();
                if permissions.readonly() {
                    // Windows-only module: clears FILE_ATTRIBUTE_READONLY so private scratch cleanup can delete the file.
                    #[allow(clippy::permissions_set_readonly_false)]
                    permissions.set_readonly(false);
                    let _ = fs::set_permissions(path, permissions);
                }
            }
        }
    }
}

// Win32 spawn errors that mean the binary or its arguments could not start
// rather than an internal host I/O failure; map these to `RunStatus::StartFailed`.
fn is_start_failure(error: &io::Error) -> bool {
    matches!(
        error.raw_os_error(),
        Some(
            2   // ERROR_FILE_NOT_FOUND
            | 3 // ERROR_PATH_NOT_FOUND
            | 5 // ERROR_ACCESS_DENIED
            | 8 // ERROR_NOT_ENOUGH_MEMORY
            | 87 // ERROR_INVALID_PARAMETER
            | 193 // ERROR_BAD_EXE_FORMAT
            | 206 // ERROR_FILENAME_EXCED_RANGE
            | 216 // ERROR_EXE_MACHINE_TYPE_MISMATCH
        )
    )
}

pub(super) fn run(
    image: &[u8],
    arguments: &[&str],
    files: PrivateFilesystemFiles,
    timeout: Duration,
) -> io::Result<RunOutput> {
    if timeout.is_zero() {
        return Err(io::Error::other("program timeout must be positive"));
    }
    let scratch = TemporaryDirectory::create("build-program", false)?;
    let bin_dir = scratch.path().join("bin");
    let work_dir = scratch.path().join("work");
    fs::create_dir(&bin_dir)?;
    fs::create_dir(&work_dir)?;

    let exe_path = bin_dir.join("program.exe");
    fs::write(&exe_path, image)?;

    let mut readonly_paths = Vec::new();
    let mut bytes_left = PRIVATE_BYTES;
    for (relative, contents) in &files.initial {
        bytes_left = bytes_left
            .checked_sub(contents.len())
            .ok_or_else(|| io::Error::other("program inputs exceed their capture budget"))?;
        let target = safe_relative_path(&work_dir, relative)?;
        if let Some(parent) = target.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&target, contents)?;
        let mut permissions = fs::metadata(&target)?.permissions();
        permissions.set_readonly(true);
        fs::set_permissions(&target, permissions)?;
        readonly_paths.push(target);
    }
    let _cleanup = ReadonlyCleanup(readonly_paths);

    for relative in &files.outputs {
        let target = safe_relative_path(&work_dir, relative)?;
        if let Some(parent) = target.parent() {
            fs::create_dir_all(parent)?;
        }
    }

    let mut command = Command::new(&exe_path);
    command.args(arguments).current_dir(&work_dir).env_clear();
    let Ok(mut prepared) =
        BoundedProcessPrepared::new(command, limits(timeout), "bound Build program")
    else {
        return Ok(super::no_start());
    };
    prepared
        .stdin_null()
        .stdout_null()
        .stderr_null()
        .observe_abnormal_exit();

    let mut running = match BoundedProcessChild::spawn(prepared) {
        Ok(child) => child,
        Err(error) if is_start_failure(&error) => return Ok(super::no_start()),
        Err(error) => return Err(error),
    };

    let deadline = Instant::now() + timeout;
    let mut timed_out = false;
    loop {
        if running.try_wait_primary()?.is_some() {
            break;
        }
        if Instant::now() >= deadline {
            timed_out = true;
            break;
        }
        std::thread::sleep(Duration::from_millis(2));
    }

    // Terminate the entire Windows Job Object so no detached descendant survives.
    running.terminate()?;
    let reap_deadline = Instant::now() + Duration::from_secs(2);
    while running.try_wait()?.is_none() {
        if Instant::now() >= reap_deadline {
            break;
        }
        std::thread::sleep(Duration::from_millis(2));
    }

    if timed_out {
        return Ok(RunOutput {
            status: RunStatus::TimedOut,
            outputs: Vec::new(),
        });
    }

    let completed = running.finish()?;
    let status =
        if !completed.limits_reached().is_empty() || completed.status().abnormal_termination() {
            RunStatus::AbnormalExit
        } else if let Some(code) = completed.status().code_u32() {
            RunStatus::Exited(code)
        } else {
            RunStatus::AbnormalExit
        };

    let mut outputs = Vec::with_capacity(files.outputs.len());
    let mut output_budget = PRIVATE_BYTES;
    for relative in &files.outputs {
        let target = safe_relative_path(&work_dir, relative)?;
        match fs::symlink_metadata(&target) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => outputs.push(None),
            Err(error) => return Err(error),
            Ok(metadata) if metadata.file_type().is_symlink() || !metadata.is_file() => {
                return Err(io::Error::other(
                    "program output path must be a regular file inside scratch",
                ));
            }
            Ok(metadata) => {
                let len = usize::try_from(metadata.len())
                    .map_err(|_| io::Error::other("program output exceeds its capture budget"))?;
                output_budget = output_budget.checked_sub(len).ok_or_else(|| {
                    io::Error::other("program outputs exceed their capture budget")
                })?;
                outputs.push(Some(fs::read(&target)?));
            }
        }
    }

    Ok(RunOutput { status, outputs })
}
