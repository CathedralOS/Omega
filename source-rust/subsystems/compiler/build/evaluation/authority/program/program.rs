// Confined execution of reviewed external programs during a Build.
//
// Before a Build runs, we read the approved executable image into memory
// (`ReviewedProgram::capture`) and hold it in an `Arc<[u8]>`. Binding the bytes
// upfront closes the TOCTOU window: replacing or unlinking the original path
// after review cannot change the binary a later activation executes. Each
// `run` call stages only the declared read-only input files into a private
// scratch directory, executes the pinned image under a wall-clock timeout and
// resource ceiling, and reads back only the requested output paths.
//
// On Linux, `run` spawns a helper invocation of the host binary with the
// `--omega-private-program-worker` flag so `linux::supervise` can set up a
// private PID/mount namespace and seccomp filter before exec; the CLI must
// call `run_worker_if_requested` before spawning compiler worker threads. On
// Windows, `windows::run` stages the image into a temporary directory and runs
// it inside a Job Object via `bounded_process`.
//
// Scope boundary: only Linux (static ELF executables) and Windows (native PE
// executables) are supported. Other hosts fail closed at both `capture` and
// `require_host` rather than running unconfined processes.
//
// Provenance: end-to-end confinement tests (image rebinding, signal/abort
// handling, timeout, and descendant reaping) live in `tests/confined.rs`.

#![cfg_attr(not(target_os = "linux"), forbid(unsafe_code))]
#![deny(unsafe_op_in_unsafe_fn)]
#![deny(clippy::wildcard_enum_match_arm)]

use bounded_process::PrivateFilesystemFiles;
use std::{
    fs::File,
    io::{self, Read},
    path::Path,
    sync::Arc,
    time::Duration,
};

mod ipc_codec;
#[cfg(target_os = "linux")]
mod linux;
#[cfg(windows)]
mod windows;

const PRIVATE_BYTES: usize = 64 << 20; // 64 MiB cap shared across image capture, staged inputs, and collected outputs.
const WORKER: &str = "--omega-private-program-worker";

#[derive(Clone, Debug)]
pub struct ReviewedProgram(Arc<[u8]>); // Immutable executable image captured at review time.

#[derive(Debug, PartialEq, Eq)]
pub enum RunStatus {
    Exited(u32),
    StartFailed,
    AbnormalExit,
    TimedOut,
}

pub struct RunOutput {
    pub status: RunStatus,
    pub outputs: Vec<Option<Vec<u8>>>, // Positional match with `files.outputs`; `None` when the file was not created.
}

impl ReviewedProgram {
    /// Read and own the executable bytes now. Replacing the original pathname
    /// after review cannot change the image used by this activation.
    pub fn capture(path: &Path) -> io::Result<Self> {
        let mut open = File::options();
        open.read(true);
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::fs::OpenOptionsExt;
            open.custom_flags(libc::O_NONBLOCK | libc::O_NOCTTY);
        }
        let file = open.open(path)?;
        let metadata = file.metadata()?;
        if !metadata.is_file() {
            return Err(io::Error::other(
                "program grant requires a regular executable",
            ));
        }
        let initial_cap = usize::try_from(metadata.len().min(PRIVATE_BYTES as u64)).unwrap_or(0);
        let mut bytes = Vec::with_capacity(initial_cap);
        file.take(PRIVATE_BYTES as u64 + 1)
            .read_to_end(&mut bytes)?;
        if bytes.len() > PRIVATE_BYTES {
            return Err(io::Error::other(
                "program image exceeds its private launch budget",
            ));
        }
        #[cfg(target_os = "linux")]
        {
            use std::os::unix::fs::PermissionsExt;
            // Only a file already installed as an executable may be reviewed.
            if metadata.permissions().mode() & 0o111 == 0 {
                return Err(io::Error::other(
                    "program grant requires an executable file",
                ));
            }
            linux::require_static_image(&bytes)?;
            Ok(Self(bytes.into()))
        }
        #[cfg(windows)]
        {
            windows::require_pe_image(&bytes)?;
            Ok(Self(bytes.into()))
        }
        #[cfg(not(any(target_os = "linux", windows)))]
        {
            Err(io::Error::other("this host cannot confine a Build program"))
        }
    }

    // @Cleanup: name says `image_sha256` for historical callers, but the digest is BLAKE3.
    pub fn image_sha256(&self) -> [u8; 32] {
        wire::crypto::blake3::hash(&self.0).into()
    }

    pub fn run(
        &self,
        worker: &Path,
        arguments: &[Vec<u8>],
        files: PrivateFilesystemFiles,
        timeout: Duration,
    ) -> io::Result<RunOutput> {
        let mut strings = Vec::with_capacity(arguments.len());
        for argument in arguments {
            let Ok(text) = std::str::from_utf8(argument) else {
                return Ok(no_start());
            };
            if text.contains('\0') {
                return Ok(no_start());
            }
            strings.push(text);
        }
        #[cfg(target_os = "linux")]
        {
            linux::run(&self.0, worker, &strings, files, timeout, false)
        }
        #[cfg(windows)]
        {
            let _ = worker;
            windows::run(&self.0, &strings, files, timeout)
        }
        #[cfg(not(any(target_os = "linux", windows)))]
        {
            let _ = (worker, files, timeout, strings, &self.0);
            Err(io::Error::other("this host cannot confine a Build program"))
        }
    }
}

/// Exercise the actual filesystem, timeout supervisor, private PID namespace,
/// syscall filter and observation path before starting a restricted Build.
/// The probe exits inside trusted setup and executes no approved program.
pub fn require_host(worker: &Path) -> io::Result<()> {
    #[cfg(target_os = "linux")]
    {
        let files = PrivateFilesystemFiles {
            initial: [(b"in".to_vec(), Arc::from([]))].into(),
            outputs: vec![b"out".to_vec()],
        };
        let result = linux::run(&[], worker, &[], files, Duration::from_secs(3), true)?;
        if result.status != RunStatus::Exited(0) || result.outputs != [None] {
            return Err(io::Error::other("host program confinement probe failed"));
        }
        Ok(())
    }
    #[cfg(windows)]
    {
        let _ = worker;
        windows::require_host()
    }
    #[cfg(not(any(target_os = "linux", windows)))]
    {
        let _ = worker;
        Err(io::Error::other("this host cannot confine a Build program"))
    }
}

fn no_start() -> RunOutput {
    RunOutput {
        status: RunStatus::StartFailed,
        outputs: Vec::new(),
    }
}

/// The stock CLI calls this before creating compiler worker threads. An
/// embedding host can designate a worker executable with the same entry.
pub fn run_worker_if_requested() {
    let mut args = std::env::args_os().skip(1);
    if args.next().as_deref() != Some(std::ffi::OsStr::new(WORKER)) {
        return;
    }
    #[cfg(target_os = "linux")]
    {
        let dir = args.next();
        if let Some(dir) = dir
            && args.next().is_none()
        {
            match linux::supervise(Path::new(&dir)) {
                Ok(()) => std::process::exit(0),
                Err(reason) => eprintln!("Build program confinement: {reason}"),
            }
        }
    }
    std::process::exit(1);
}
