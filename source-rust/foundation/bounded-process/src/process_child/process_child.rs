// Native process-container lifecycle (`BoundedProcessChild`, `ToolCommandChild`)
// from spawn through container termination, reaping, and completion.
//
// We place every spawned child inside an OS process container before any child
// instruction runs: a sealed `memfd` trampoline + process group on Linux
// (`linux_spawn::LinuxTrampolineChild`), a direct Unix process group via
// `process_group(0)` on other Unix targets (`UnixGroupChild`), or a
// suspended-start Windows Job Object (`windows::WindowsJobChild`). `finish`
// refuses to return a `BoundedProcessCompletion` until both `terminate`
// (`container_closed == true`) and `try_wait` (`status.is_some()`) have
// succeeded; dropping an unfinished `BoundedProcessChild` kills and reaps the
// container as a fallback. `ToolCommandChild` reuses the same native owner for
// trusted build tools without runtime resource caps, exposing primary exit
// separately so tool wrappers can tear down lingering workers before `finish`.

// Why does `terminate` reap and retry once when `kill_group` returns POSIX
// `EPERM` (`group_signal_refused`)?
// POSIX `ESRCH` (errno 3) alone proves that no process group exists
// (`native_container_already_absent`). On macOS, however, `killpg` returns
// `EPERM` (errno 1) instead of `ESRCH` when every remaining member of the
// process group is an unreaped zombie. When the primary child exits before
// `terminate` is called, reaping it with `self.try_wait()?` and retrying
// `kill_native_container()` once either signals any surviving descendants
// (`Ok(())`), observes an empty group (`ESRCH` -> `Ok(())`), or preserves
// `EPERM` if the primary is still mid-exit so the caller's cleanup loop can
// poll and retry.

mod completion;
mod resource_usage;
pub use resource_usage::ProcessResourceUsage;
#[cfg(unix)]
pub(crate) mod descriptors;
pub(crate) mod limits;
#[cfg(target_os = "linux")]
pub(crate) mod linux_spawn;
#[cfg(windows)]
#[path = "windows/windows.rs"]
pub(crate) mod windows;

use crate::BoundedProcessPrepared;
pub use completion::{BoundedProcessCompletion, BoundedProcessExitStatus, ProcessLimit};
use std::io;
use std::process::{ChildStderr, ChildStdin, ChildStdout, Command, ExitStatus};

#[cfg(unix)]
struct UnixGroupChild(std::process::Child);

#[cfg(unix)]
pub(crate) fn validate_process_group_id(process_id: u32) -> io::Result<libc::pid_t> {
    let process_group_id = libc::pid_t::try_from(process_id).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "process group id exceeds pid_t range",
        )
    })?;
    if process_group_id <= 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "process group id must be positive",
        ));
    }
    Ok(process_group_id)
}

#[cfg(unix)]
impl UnixGroupChild {
    fn spawn_direct(command: &mut Command) -> io::Result<Self> {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
        Ok(Self(command.spawn()?))
    }

    fn id(&self) -> u32 {
        self.0.id()
    }

    fn kill_group(&self) -> io::Result<()> {
        let pgid = validate_process_group_id(self.0.id())?;
        // SAFETY: `pgid` is a validated positive process-group leader (`pgid == pid`).
        if unsafe { libc::killpg(pgid, libc::SIGKILL) } == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    fn try_wait(&mut self) -> io::Result<Option<ExitStatus>> {
        self.0.try_wait()
    }

    fn wait(&mut self) -> io::Result<ExitStatus> {
        self.0.wait()
    }
}

#[cfg(target_os = "linux")]
enum LinuxContainer {
    Trampoline(linux_spawn::LinuxTrampolineChild),
    DirectGroup(UnixGroupChild),
}

#[cfg(target_os = "linux")]
impl LinuxContainer {
    fn id(&self) -> u32 {
        match self {
            Self::Trampoline(child) => child.id(),
            Self::DirectGroup(child) => child.id(),
        }
    }

    fn kill_group(&self) -> io::Result<()> {
        match self {
            Self::Trampoline(child) => child.kill_group(),
            Self::DirectGroup(child) => child.kill_group(),
        }
    }

    fn take_stdin(&mut self) -> Option<ChildStdin> {
        match self {
            Self::Trampoline(child) => child.take_stdin(),
            Self::DirectGroup(child) => child.0.stdin.take(),
        }
    }

    fn take_stdout(&mut self) -> Option<ChildStdout> {
        match self {
            Self::Trampoline(child) => child.take_stdout(),
            Self::DirectGroup(child) => child.0.stdout.take(),
        }
    }

    fn take_stderr(&mut self) -> Option<ChildStderr> {
        match self {
            Self::Trampoline(child) => child.take_stderr(),
            Self::DirectGroup(child) => child.0.stderr.take(),
        }
    }
}

pub struct BoundedProcessChild {
    // Platform-specific native process container handle.
    #[cfg(target_os = "linux")]
    child: LinuxContainer,
    #[cfg(all(unix, not(target_os = "linux")))]
    child: UnixGroupChild,
    #[cfg(windows)]
    child: windows::WindowsJobChild,
    #[cfg(not(any(unix, windows)))]
    child: std::process::Child,

    // Lifecycle state gating `finish()` and `Drop` fallback cleanup.
    container_closed: bool, // True only after `terminate()` confirms the container was signalled or already absent.
    status: Option<ExitStatus>, // Latched on first reap so repeated `try_wait()` calls stay idempotent.
    finished: bool, // Suppresses fallback kill/wait in `Drop` once `finish()` has consumed the lifecycle.
    observe_resources: bool,
    resource_usage: Option<ProcessResourceUsage>,
}

/// Containment for trusted build tools with caller-configured streams and
/// resource policy. A compiler build writes directly to retained files and may
/// wait indefinitely for shared scheduler capacity; runtime executions still
/// use the unchanged resource-capped `BoundedProcessPrepared` API.
///
/// The inner native owner is shared, including Windows suspended-start setup
/// failure cleanup. Primary exit is observable separately so a finished tool
/// wrapper cannot leave workers behind; completion still requires container
/// termination and the ordinary whole-container wait.
pub struct ToolCommandChild(BoundedProcessChild);

impl ToolCommandChild {
    pub fn spawn(command: &mut Command) -> io::Result<Self> {
        #[cfg(target_os = "linux")]
        let child = LinuxContainer::DirectGroup(UnixGroupChild::spawn_direct(command)?);
        #[cfg(all(unix, not(target_os = "linux")))]
        let child = UnixGroupChild::spawn_direct(command)?;
        #[cfg(windows)]
        let child = windows::WindowsJobChild::spawn_for_tool(command)?;
        #[cfg(not(any(unix, windows)))]
        let child = command.spawn()?;
        Ok(Self(BoundedProcessChild {
            child,
            container_closed: false,
            status: None,
            finished: false,
            observe_resources: false,
            resource_usage: None,
        }))
    }

    pub fn id(&mut self) -> u32 {
        self.0.id()
    }

    /// Observe the tool wrapper's status, without waiting for its descendants.
    /// The capped owner's `try_wait` keeps its complete-job semantics.
    pub fn try_wait(&mut self) -> io::Result<Option<ExitStatus>> {
        #[cfg(windows)]
        {
            // Do not latch `self.0.status` here: `wait()`/`try_wait()` must
            // still poll the Windows Job completion port until
            // `JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO` arrives.
            self.0.child.try_wait_primary()
        }
        #[cfg(not(windows))]
        self.0.try_wait()
    }

    pub fn terminate(&mut self) -> io::Result<()> {
        self.0.terminate()
    }

    /// Reap after termination, including Windows' active-process-zero receipt.
    pub fn wait(&mut self) -> io::Result<ExitStatus> {
        loop {
            if let Some(status) = self.0.try_wait()? {
                return Ok(status);
            }
            std::thread::sleep(std::time::Duration::from_millis(5));
        }
    }

    pub fn finish(self) -> io::Result<BoundedProcessCompletion> {
        self.0.finish()
    }
}

impl BoundedProcessChild {
    pub fn id(&mut self) -> u32 {
        self.child.id()
    }

    pub fn spawn(prepared: BoundedProcessPrepared) -> io::Result<Self> {
        let observe_resources = prepared.should_observe_resources();
        let observe_abnormal_exit = prepared.should_observe_abnormal_exit();
        #[cfg(target_os = "linux")]
        let child = {
            let _ = observe_abnormal_exit;
            let launch_specification = prepared.into_linux_launch_spec()?;
            LinuxContainer::Trampoline(linux_spawn::LinuxTrampolineChild::spawn(
                launch_specification,
            )?)
        };
        #[cfg(all(unix, not(target_os = "linux")))]
        let child = {
            let (mut command, _limits) = prepared.into_command()?;
            let _ = observe_abnormal_exit;
            UnixGroupChild::spawn_direct(&mut command)?
        };
        #[cfg(windows)]
        let child = {
            let (command, limits) = prepared.into_command()?;
            windows::WindowsJobChild::spawn(command, limits, observe_abnormal_exit)?
        };
        #[cfg(not(any(unix, windows)))]
        let child = {
            let (mut command, _limits) = prepared.into_command()?;
            let _ = observe_abnormal_exit;
            command.spawn()?
        };
        Ok(Self {
            child,
            container_closed: false,
            status: None,
            finished: false,
            observe_resources,
            resource_usage: None,
        })
    }

    pub fn take_stdout(&mut self) -> Option<ChildStdout> {
        #[cfg(any(target_os = "linux", windows))]
        {
            self.child.take_stdout()
        }
        #[cfg(all(unix, not(target_os = "linux")))]
        {
            self.child.0.stdout.take()
        }
        #[cfg(not(any(unix, windows)))]
        {
            self.child.stdout.take()
        }
    }

    pub(crate) fn take_stdin(&mut self) -> Option<ChildStdin> {
        #[cfg(any(target_os = "linux", windows))]
        {
            self.child.take_stdin()
        }
        #[cfg(all(unix, not(target_os = "linux")))]
        {
            self.child.0.stdin.take()
        }
        #[cfg(not(any(unix, windows)))]
        {
            self.child.stdin.take()
        }
    }

    pub(crate) fn take_stderr(&mut self) -> Option<ChildStderr> {
        #[cfg(any(target_os = "linux", windows))]
        {
            self.child.take_stderr()
        }
        #[cfg(all(unix, not(target_os = "linux")))]
        {
            self.child.0.stderr.take()
        }
        #[cfg(not(any(unix, windows)))]
        {
            self.child.stderr.take()
        }
    }

    fn kill_native_container(&mut self) -> io::Result<()> {
        #[cfg(unix)]
        {
            self.child.kill_group()
        }
        #[cfg(not(unix))]
        {
            self.child.kill()
        }
    }

    pub fn terminate(&mut self) -> io::Result<()> {
        if self.container_closed {
            return Ok(());
        }
        match self.kill_native_container() {
            Ok(()) => {
                self.container_closed = true;
                Ok(())
            }
            Err(error) if native_container_already_absent(&error) => {
                self.container_closed = true;
                Ok(())
            }
            Err(error) if Self::group_signal_refused(&error) => {
                self.try_wait()?;
                match self.kill_native_container() {
                    Ok(()) => {
                        self.container_closed = true;
                        Ok(())
                    }
                    Err(retry) if native_container_already_absent(&retry) => {
                        self.container_closed = true;
                        Ok(())
                    }
                    Err(_) => Err(error),
                }
            }
            Err(error) => Err(error),
        }
    }

    pub(crate) fn group_signal_refused(error: &io::Error) -> bool {
        #[cfg(unix)]
        {
            error.raw_os_error() == Some(libc::EPERM)
        }
        #[cfg(not(unix))]
        {
            let _ = error;
            false
        }
    }

    /// Observe the primary child's exit without waiting for surviving descendants.
    /// Callers must still `terminate` and `try_wait` before `finish`.
    pub fn try_wait_primary(&mut self) -> io::Result<Option<ExitStatus>> {
        #[cfg(windows)]
        {
            // Do not latch `self.status` until `try_wait()` confirms
            // `JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO` and drains job limit events.
            let status = self.child.try_wait_primary()?;
            if status.is_some() && self.observe_resources && self.resource_usage.is_none() {
                self.resource_usage = Some(self.child.resource_usage());
            }
            Ok(status)
        }
        #[cfg(not(windows))]
        self.try_wait()
    }

    pub fn try_wait(&mut self) -> io::Result<Option<ExitStatus>> {
        if let Some(status) = self.status {
            #[cfg(windows)]
            if self.observe_resources && self.resource_usage.is_none() {
                self.resource_usage = Some(self.child.resource_usage());
            }
            return Ok(Some(status));
        }

        #[cfg(target_os = "linux")]
        {
            let status = match &mut self.child {
                LinuxContainer::Trampoline(child) => {
                    let status = child.try_wait(self.observe_resources)?;
                    if status.is_some() && self.observe_resources {
                        self.resource_usage = child.take_resource_usage();
                    }
                    status
                }
                LinuxContainer::DirectGroup(child) => child.try_wait()?,
            };
            if let Some(status) = status {
                self.status = Some(status);
            }
            Ok(status)
        }

        #[cfg(all(unix, not(target_os = "linux")))]
        {
            if self.observe_resources {
                if let Some((status, usage)) = resource_usage::try_wait_with_usage(self.id())? {
                    self.status = Some(status);
                    self.resource_usage = Some(usage);
                    return Ok(Some(status));
                }
                return Ok(None);
            }
            let status = self.child.try_wait()?;
            if let Some(status) = status {
                self.status = Some(status);
            }
            Ok(status)
        }

        #[cfg(not(unix))]
        {
            let status = self.child.try_wait()?;
            if let Some(status) = status {
                self.status = Some(status);
                if self.observe_resources {
                    #[cfg(windows)]
                    {
                        self.resource_usage = Some(self.child.resource_usage());
                    }
                    #[cfg(not(windows))]
                    {
                        self.resource_usage = Some(ProcessResourceUsage::unavailable(
                            "resource observations unsupported on this platform",
                        ));
                    }
                }
            }
            Ok(status)
        }
    }

    pub fn finish(mut self) -> io::Result<BoundedProcessCompletion> {
        if !self.container_closed {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "bounded process container was not explicitly closed",
            ));
        }
        let status = self.status.ok_or_else(|| {
            io::Error::new(
                io::ErrorKind::WouldBlock,
                "bounded process was not reaped before completion",
            )
        })?;
        self.finished = true;
        #[cfg(windows)]
        let abnormal_termination = self.child.join_debug_observer();
        #[cfg(not(windows))]
        let abnormal_termination = false;
        #[cfg(windows)]
        let limits_reached = self.child.take_limit_events();
        #[cfg(not(windows))]
        let limits_reached = Vec::new();
        Ok(BoundedProcessCompletion::new(
            BoundedProcessExitStatus::from_exit_status(status, abnormal_termination),
            self.resource_usage.take(),
            limits_reached,
        ))
    }
}

impl Drop for BoundedProcessChild {
    fn drop(&mut self) {
        if self.finished {
            return;
        }
        #[cfg(target_os = "linux")]
        match &mut self.child {
            LinuxContainer::Trampoline(child) => {
                child.terminate_and_reap_on_drop(!self.container_closed);
            }
            LinuxContainer::DirectGroup(child) => {
                if !self.container_closed {
                    let _ = child.kill_group();
                    self.container_closed = true;
                }
                if self.status.is_none() {
                    let _ = child.wait();
                }
            }
        }
        #[cfg(all(unix, not(target_os = "linux")))]
        {
            if !self.container_closed {
                let _ = self.terminate();
            }
            if self.status.is_none() {
                let _ = self.child.wait();
            }
        }
        #[cfg(windows)]
        if !self.container_closed {
            let _ = self.child.kill();
        }
        #[cfg(not(any(unix, windows)))]
        {
            if !self.container_closed {
                let _ = self.child.kill();
            }
            if self.status.is_none() {
                let _ = self.child.wait();
            }
        }
    }
}

fn native_container_already_absent(error: &io::Error) -> bool {
    #[cfg(unix)]
    {
        error.raw_os_error() == Some(libc::ESRCH)
    }
    #[cfg(not(unix))]
    {
        error.kind() == io::ErrorKind::InvalidInput
    }
}

#[cfg(all(test, unix))]
mod tests;
