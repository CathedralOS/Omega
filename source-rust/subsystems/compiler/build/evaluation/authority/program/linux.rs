// Linux `unshare` namespace supervisor and static-ELF image gate for confined Build program execution.
use super::ipc_codec::{decode_request, decode_status, encode_request_parts, encode_status};
use super::{PRIVATE_BYTES, RunOutput, RunStatus, WORKER};
use bounded_process::{
    BoundedCaptureBudget, BoundedCaptureLimits, BoundedProcessChild, BoundedProcessInput,
    BoundedProcessLimits, BoundedProcessPrepared, BoundedProcessRunError, PrivateFilesystemFiles,
    PrivateFilesystemOutputs, run_bounded_process,
};
use platform_custody::temporary_directory::TemporaryDirectory;
use std::{
    fs, io,
    os::fd::{AsRawFd, BorrowedFd},
    os::unix::{fs::PermissionsExt, process::CommandExt},
    path::Path,
    process::Command,
    sync::Arc,
    time::Duration,
};

/// The first Linux backend can seal a self-contained native image. Refuse an
/// image demanding an external loader until its runtime files can be bound too.
pub(super) fn require_static_image(image: &[u8]) -> io::Result<()> {
    let bad = || {
        io::Error::other(
            "program grant requires a static native ELF image with its runtime included",
        )
    };
    let architecture = match std::env::consts::ARCH {
        "x86_64" => 62u16,
        "aarch64" => 183u16,
        _ => return Err(bad()),
    };
    if image.len() < 64 || !image.starts_with(b"\x7fELF\x02\x01\x01") {
        return Err(bad());
    }
    // ELF64 little-endian header offsets: e_type (16) must be ET_EXEC (2) or
    // ET_DYN (3), e_machine (18) must match host arch, e_phentsize (54) is 56,
    // e_phoff is at 32..40, and e_phnum is at 56. We reject PT_INTERP (3) so
    // no external dynamic loader is required, and require at least one
    // executable PT_LOAD (1) with PF_X (1).
    let word = |at: usize| u16::from_le_bytes([image[at], image[at + 1]]);
    if !matches!(word(16), 2 | 3) || word(18) != architecture || word(54) != 56 {
        return Err(bad());
    }
    let offset = usize::try_from(u64::from_le_bytes(image[32..40].try_into().unwrap()))
        .map_err(|_| bad())?;
    let count = usize::from(word(56));
    let table_bytes = count.checked_mul(56).ok_or_else(bad)?;
    let end = offset.checked_add(table_bytes).ok_or_else(bad)?;
    let headers = image.get(offset..end).ok_or_else(bad)?;
    let mut executable = false;
    for header in headers.as_chunks::<56>().0 {
        let kind = u32::from_le_bytes(header[0..4].try_into().unwrap());
        let flags = u32::from_le_bytes(header[4..8].try_into().unwrap());
        if kind == 3 {
            return Err(bad());
        }
        executable |= kind == 1 && flags & 1 != 0;
    }
    if !executable {
        return Err(bad());
    }
    Ok(())
}

fn limits() -> BoundedProcessLimits {
    BoundedProcessLimits::new(
        300,
        1 << 30,
        PRIVATE_BYTES as u64,
        64,
        128,
        1 << 30,
        1 << 30,
    )
}

fn io_error(error: impl std::fmt::Display) -> io::Error {
    io::Error::other(error.to_string())
}

pub(super) fn run(
    image: &[u8],
    worker: &Path,
    arguments: &[&str],
    files: PrivateFilesystemFiles,
    timeout: Duration,
    admission_probe: bool,
) -> io::Result<RunOutput> {
    if timeout.is_zero() {
        return Err(io::Error::other("program timeout must be positive"));
    }
    let scratch = TemporaryDirectory::create("build-program", false)?;
    let dir = scratch.path();
    fs::write(dir.join("image"), image)?;
    fs::set_permissions(dir.join("image"), fs::Permissions::from_mode(0o500))?;
    let (observation, sender) = PrivateFilesystemOutputs::channel(files.outputs.clone())?;
    let encoded_request = encode_request_parts(
        arguments.iter().map(|text| text.as_bytes()),
        files.initial.iter().map(|(path, _)| path.as_slice()),
        files.outputs.iter().map(Vec::as_slice),
        sender.as_raw_fd(),
        admission_probe,
    );
    let mut bytes_left = PRIVATE_BYTES;
    for (index, (_, bytes)) in files.initial.iter().enumerate() {
        bytes_left = bytes_left
            .checked_sub(bytes.len())
            .ok_or_else(|| io::Error::other("program inputs exceed their capture budget"))?;
        fs::write(dir.join(format!("in-{index}")), bytes)?;
    }
    fs::write(dir.join("request"), encoded_request)?;
    // The host trust base supplies util-linux. After this succeeds the
    // trusted worker is init of the private PID namespace and owns its tree.
    let mut command = Command::new("/usr/bin/unshare");
    command
        .env_clear()
        .args([
            "--user",
            "--map-root-user",
            "--pid",
            "--fork",
            "--kill-child=KILL",
            "--net",
            "--ipc",
            "--uts",
            "--mount",
            "--",
        ])
        .arg(worker)
        .arg(WORKER)
        .arg(dir);
    let sponsor = std::process::id();
    // SAFETY: these process-local syscalls use no allocation between fork
    // and exec. Check for a parent that exited before PDEATHSIG was armed.
    unsafe {
        command.pre_exec(move || {
            if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL, 0, 0, 0) < 0 {
                return Err(io::Error::last_os_error());
            }
            if libc::getppid() as u32 != sponsor {
                return Err(io::ErrorKind::Interrupted.into());
            }
            Ok(())
        });
    }
    let mut prepared = BoundedProcessPrepared::new(command, limits(), "Build program supervisor")?;
    prepared.retain_descriptor(sender)?;
    let captured = run_bounded_process(
        prepared,
        BoundedProcessInput::Null,
        BoundedCaptureLimits::new(
            0,
            4096,
            timeout,
            Duration::from_millis(100),
            Duration::from_millis(2),
        ),
        BoundedCaptureBudget::new(4096),
    );
    let result = match captured {
        Err(BoundedProcessRunError::TimedOut { .. }) => {
            return Ok(RunOutput {
                status: RunStatus::TimedOut,
                outputs: Vec::new(),
            });
        }
        other => other.map_err(io_error)?,
    };
    if !result.status.success() {
        return Err(io::Error::other(format!(
            "host cannot confine the Build program: {}",
            String::from_utf8_lossy(&result.stderr)
        )));
    }
    let status = decode_status(&fs::read(dir.join("status"))?)?;
    // Linux destroys every process in the namespace when its init exits.
    // The only remaining reference to the private mount is the observation.
    let outputs = if status == RunStatus::StartFailed {
        Vec::new()
    } else {
        observation.collect(PRIVATE_BYTES)?
    };
    Ok(RunOutput { status, outputs })
}

pub(super) fn supervise(dir: &Path) -> io::Result<()> {
    // Only private init can reap the namespace's orphaned descendants.
    // Refuse direct invocation before touching the caller's files.
    if std::process::id() != 1 {
        return Err(io::Error::other(
            "program worker requires its own PID namespace",
        ));
    }
    // A guest must never gain access to the trusted supervisor's handles.
    if unsafe { libc::prctl(libc::PR_SET_DUMPABLE, 0, 0, 0, 0) } < 0 {
        return Err(io::Error::last_os_error());
    }
    let request = decode_request(&fs::read(dir.join("request"))?)?;
    let mut initial = Vec::with_capacity(request.inputs.len());
    for (input_index, name) in request.inputs.into_iter().enumerate() {
        initial.push((
            name,
            Arc::from(fs::read(dir.join(format!("in-{input_index}")))?),
        ));
    }
    let files = PrivateFilesystemFiles {
        initial,
        outputs: request.outputs,
    };
    let mut command = Command::new(dir.join("image"));
    command
        .args(request.arguments.iter().map(|arg| &**arg))
        .env_clear();
    let mut child = BoundedProcessPrepared::new(command, limits(), "bound Build program")?;
    let purpose = if request.admission_probe {
        bounded_process::PrivateFilesystemPurpose::ProgramAdmissionProbe
    } else {
        bounded_process::PrivateFilesystemPurpose::ReviewedProgram
    };
    let observations = child.use_private_filesystem(dir, files, purpose)?;
    child
        .stdin_null()
        .stdout_null()
        .stderr_null()
        .observe_resources();
    let outcome = match BoundedProcessChild::spawn(child) {
        Ok(mut running) => {
            while running.try_wait()?.is_none() {
                std::thread::sleep(Duration::from_millis(2));
            }
            running.terminate()?;
            let completed = running.finish()?;
            completed
                .status()
                .code()
                .map_or(RunStatus::AbnormalExit, |code| {
                    RunStatus::Exited(code as u32)
                })
        }
        Err(error) if matches!(error.raw_os_error(), Some(libc::ENOEXEC | libc::ENOENT)) => {
            RunStatus::StartFailed
        }
        Err(error) => return Err(error),
    };
    if outcome != RunStatus::StartFailed {
        // This descriptor entered through the sponsor's retained descriptors.
        // No guest can obtain it. Do not let a manual private-worker invocation
        // synthesize a BorrowedFd from a closed descriptor.
        if request.observation_socket < 3
            || unsafe { libc::fcntl(request.observation_socket, libc::F_GETFD) } < 0
        {
            return Err(io::Error::other("missing program observation socket"));
        }
        let socket = unsafe { BorrowedFd::borrow_raw(request.observation_socket) };
        observations.forward_root(&socket)?;
    }
    fs::write(dir.join("status"), encode_status(&outcome))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::require_static_image;

    fn sample_static_elf(machine: u16, phdrs: &[(u32, u32)]) -> Vec<u8> {
        let mut image = vec![0u8; 64 + phdrs.len() * 56];
        image[0..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        image[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
        image[18..20].copy_from_slice(&machine.to_le_bytes());
        image[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        image[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        image[56..58].copy_from_slice(&(phdrs.len() as u16).to_le_bytes());
        for (index, &(kind, flags)) in phdrs.iter().enumerate() {
            let base = 64 + index * 56;
            image[base..base + 4].copy_from_slice(&kind.to_le_bytes());
            image[base + 4..base + 8].copy_from_slice(&flags.to_le_bytes());
        }
        image
    }

    #[test]
    fn require_static_image_validates_elf_headers_and_segments() {
        let host_machine = match std::env::consts::ARCH {
            "x86_64" => 62u16,
            "aarch64" => 183u16,
            _ => return,
        };
        let valid = sample_static_elf(host_machine, &[(1, 5)]); // PT_LOAD | PF_R | PF_X
        assert!(require_static_image(&valid).is_ok());

        // Dynamic ELF with PT_INTERP is rejected.
        let dynamic = sample_static_elf(host_machine, &[(3, 4), (1, 5)]);
        assert!(require_static_image(&dynamic).is_err());

        // Non-executable PT_LOAD only is rejected.
        let non_exec = sample_static_elf(host_machine, &[(1, 4)]);
        assert!(require_static_image(&non_exec).is_err());

        // Wrong architecture is rejected.
        let wrong_arch = sample_static_elf(host_machine ^ 1, &[(1, 5)]);
        assert!(require_static_image(&wrong_arch).is_err());

        // Truncated program header table is rejected.
        assert!(require_static_image(&valid[..valid.len() - 1]).is_err());
    }
}
