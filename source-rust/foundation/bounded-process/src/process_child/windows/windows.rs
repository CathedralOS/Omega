// Windows Job Object containment and lifecycle management (`WindowsJobChild`).
//
// We wrap every spawned child process in an anonymous Windows Job Object paired
// with a single-concurrency I/O Completion Port (`job.rs`). To prevent a newly
// spawned process from forking descendants or allocating before containment is
// attached, we spawn with `CREATE_SUSPENDED`, assign the process to the job,
// and resume its initial threads (`launch.rs`). When `observe_abnormal_exit` is
// requested, we delegate spawn and resumption to a dedicated debug observer
// thread (`debug.rs`) because Win32 delivers debug events only to the thread
// that called `CreateProcess`. During polling, `try_wait` drains all queued
// completion-port notifications (`GetQueuedCompletionStatus` with timeout `0`),
// records deduplicated limit breaches, and reports `Some(ExitStatus)` only once
// both the primary child has exited (`primary_status.is_some()`) and the job
// has posted `JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO` (`active_processes_zero`).
// That dual condition guarantees no descendant process outlives the wait.
// Dropping `WindowsJobChild` terminates the job, reaps the primary child, and
// joins the debug observer thread.

// Scope boundary: `spawn_for_tool` intentionally configures only
// `JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE` (no memory, CPU, or active-process caps)
// so build tools inherit the host's resource policy while still guaranteeing
// process-tree cleanup on drop or kill. `WindowsJobChild` never blocks inside
// `try_wait`; callers drive their own polling loop and timeout budget.

// Provenance: end-to-end lifecycle and resource-limit tests live in `tests/`
// (`lifecycle.rs`, `resource_limits.rs`), and suspended-startup cleanup is
// covered by `startup_tests` at the bottom of this file.

mod debug;
mod job;
mod launch;
mod limits;
mod native;
mod termination;

#[cfg(test)]
mod tests;

use std::io;
use std::os::windows::process::CommandExt;
use std::process::{Child, ChildStderr, ChildStdin, ChildStdout, Command, ExitStatus};
use std::ptr::null_mut;

use windows_sys::Win32::Foundation::{FALSE, WAIT_TIMEOUT};
use windows_sys::Win32::System::IO::GetQueuedCompletionStatus;
use windows_sys::Win32::System::SystemServices::JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO;
use windows_sys::Win32::System::SystemServices::{
    JOB_OBJECT_MSG_ACTIVE_PROCESS_LIMIT, JOB_OBJECT_MSG_END_OF_JOB_TIME,
    JOB_OBJECT_MSG_JOB_MEMORY_LIMIT, JOB_OBJECT_MSG_PROCESS_MEMORY_LIMIT,
};
use windows_sys::Win32::System::Threading::CREATE_SUSPENDED;

use self::debug::{WindowsDebugObserver, spawn_observed};
use self::job::{
    associate_completion_port, configure_job_limits, configure_tool_job, create_completion_port,
    create_job,
};
use self::launch::assign_and_resume;
use self::limits::WindowsJobLimits;
use self::native::{KernelHandle, raw_os_error_is};
use self::termination::{terminate_and_reap_child, terminate_job};
use crate::{BoundedProcessLimits, ProcessLimit};

#[derive(Debug)]
pub(crate) struct WindowsJobChild {
    // Owned OS handles.
    child: Child,                  // Primary child process handle.
    job: KernelHandle,             // Anonymous Windows Job Object owning the process tree.
    completion_port: KernelHandle, // I/O completion port receiving job notifications.

    // Latched wait and observation state.
    primary_status: Option<ExitStatus>, // Latched exit status of the primary child once reaped.
    active_processes_zero: bool,        // True once `JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO` arrives.
    limit_events: Vec<ProcessLimit>,    // Deduplicated limit breaches seen on the completion port.
    debug_observer: Option<WindowsDebugObserver>, // Present only when `observe_abnormal_exit` is set.
}

impl WindowsJobChild {
    pub(crate) fn take_limit_events(&mut self) -> Vec<ProcessLimit> {
        std::mem::take(&mut self.limit_events)
    }

    pub(crate) fn join_debug_observer(&mut self) -> bool {
        match self.debug_observer.take() {
            Some(observer) => observer.join(),
            None => false,
        }
    }

    pub(crate) fn resource_usage(&self) -> crate::ProcessResourceUsage {
        use std::os::windows::io::AsRawHandle;
        super::resource_usage::windows_usage(self.child.as_raw_handle())
    }
    pub(crate) fn id(&self) -> u32 {
        self.child.id()
    }

    pub(crate) fn spawn(
        command: Command,
        limits: BoundedProcessLimits,
        observe_abnormal_exit: bool,
    ) -> io::Result<Self> {
        Self::spawn_with_config(
            command,
            WindowsJobLimits::from_limits(limits)?,
            observe_abnormal_exit,
        )
    }

    fn spawn_with_config(
        mut command: Command,
        limits: WindowsJobLimits,
        observe_abnormal_exit: bool,
    ) -> io::Result<Self> {
        let job = create_job()?;
        let completion_port = create_completion_port()?;

        configure_job_limits(&job, limits)?;
        if observe_abnormal_exit {
            associate_completion_port(&job, &completion_port)?;
            let (child, job, observer) = spawn_observed(command, job)?;
            Ok(Self {
                child,
                job,
                completion_port,
                primary_status: None,
                active_processes_zero: false,
                limit_events: Vec::new(),
                debug_observer: Some(observer),
            })
        } else {
            Self::spawn_in_job(&mut command, job, completion_port)
        }
    }

    pub(crate) fn spawn_for_tool(command: &mut Command) -> io::Result<Self> {
        let job = create_job()?;
        let completion_port = create_completion_port()?;
        configure_tool_job(&job)?;
        Self::spawn_in_job(command, job, completion_port)
    }

    fn spawn_in_job(
        command: &mut Command,
        job: KernelHandle,
        completion_port: KernelHandle,
    ) -> io::Result<Self> {
        Self::spawn_in_job_with(command, job, completion_port, assign_and_resume)
    }

    fn spawn_in_job_with(
        command: &mut Command,
        job: KernelHandle,
        completion_port: KernelHandle,
        assign: impl FnOnce(&mut Child, &KernelHandle) -> io::Result<()>,
    ) -> io::Result<Self> {
        associate_completion_port(&job, &completion_port)?;

        // :SuspendedAssignResume — we spawn with `CREATE_SUSPENDED` so the
        // child cannot run or fork before it belongs to the job. If assignment
        // or resumption fails, we must terminate and reap immediately so the
        // suspended process cannot leak outside the job.
        command.creation_flags(CREATE_SUSPENDED);
        let mut child = command.spawn()?;

        if let Err(setup_error) = assign(&mut child, &job) {
            terminate_and_reap_child(&mut child, &job);
            return Err(setup_error);
        }

        Ok(Self {
            child,
            job,
            completion_port,
            primary_status: None,
            active_processes_zero: false,
            limit_events: Vec::new(),
            debug_observer: None,
        })
    }

    pub(crate) fn take_stdout(&mut self) -> Option<ChildStdout> {
        self.child.stdout.take()
    }

    pub(crate) fn take_stdin(&mut self) -> Option<ChildStdin> {
        self.child.stdin.take()
    }

    pub(crate) fn take_stderr(&mut self) -> Option<ChildStderr> {
        self.child.stderr.take()
    }

    pub(crate) fn kill(&mut self) -> io::Result<()> {
        terminate_job(&self.job)
    }

    pub(crate) fn try_wait(&mut self) -> io::Result<Option<ExitStatus>> {
        self.drain_job_notifications()?;
        self.try_wait_primary()?;

        if self.active_processes_zero {
            Ok(self.primary_status)
        } else {
            Ok(None)
        }
    }

    pub(crate) fn try_wait_primary(&mut self) -> io::Result<Option<ExitStatus>> {
        if self.primary_status.is_none() {
            self.primary_status = self.child.try_wait()?;
        }
        Ok(self.primary_status)
    }

    fn drain_job_notifications(&mut self) -> io::Result<()> {
        loop {
            let mut message = 0_u32;
            let mut completion_key = 0_usize;
            let mut overlapped = null_mut();
            let result = unsafe {
                GetQueuedCompletionStatus(
                    self.completion_port.raw(),
                    &mut message,
                    &mut completion_key,
                    &mut overlapped,
                    0,
                )
            };

            if result == FALSE {
                let error = io::Error::last_os_error();
                // A 0ms poll on an empty completion port fails with
                // `WAIT_TIMEOUT` and leaves `overlapped` null; a non-null
                // `overlapped` would mean a dequeued failed I/O packet instead.
                if raw_os_error_is(&error, WAIT_TIMEOUT) && overlapped.is_null() {
                    return Ok(());
                }
                return Err(error);
            }

            // :CompletionKeyIsJobHandle — we key the completion port with
            // `job.raw()` when associating it, so any other key indicates a
            // corrupted or mismatched notification.
            if completion_key != self.job.raw() as usize {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Windows Job Object completion key did not match its owner",
                ));
            }

            if message == JOB_OBJECT_MSG_ACTIVE_PROCESS_ZERO {
                self.active_processes_zero = true;
            }
            if let Some(event) = job_limit_event(message)
                && !self.limit_events.contains(&event)
            {
                self.limit_events.push(event);
            }
        }
    }
}

fn job_limit_event(message: u32) -> Option<ProcessLimit> {
    match message {
        JOB_OBJECT_MSG_ACTIVE_PROCESS_LIMIT => Some(ProcessLimit::ActiveProcess),
        JOB_OBJECT_MSG_PROCESS_MEMORY_LIMIT => Some(ProcessLimit::ProcessMemory),
        JOB_OBJECT_MSG_JOB_MEMORY_LIMIT => Some(ProcessLimit::AggregateMemory),
        JOB_OBJECT_MSG_END_OF_JOB_TIME => Some(ProcessLimit::AggregateCpu),
        _ => None,
    }
}

impl Drop for WindowsJobChild {
    fn drop(&mut self) {
        // Terminate and reap before joining the debug observer: the observer
        // loop only exits once the child process terminates, so joining first
        // would deadlock if the child is still running.
        terminate_and_reap_child(&mut self.child, &self.job);
        let _ = self.join_debug_observer();
    }
}

#[cfg(test)]
mod startup_tests {
    use super::*;
    use std::os::windows::io::{AsHandle, AsRawHandle};
    use std::process::Stdio;
    use windows_sys::Win32::Foundation::WAIT_OBJECT_0;
    use windows_sys::Win32::System::Threading::WaitForSingleObject;

    #[test]
    fn failed_tool_assignment_stops_and_reaps_suspended_child() {
        let job = create_job().unwrap();
        configure_tool_job(&job).unwrap();
        let port = create_completion_port().unwrap();
        let mut command = Command::new("cmd.exe");
        command
            .args(["/D", "/S", "/C", "exit /b 0"])
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null());
        let mut observed = None;
        let result = WindowsJobChild::spawn_in_job_with(&mut command, job, port, |child, _| {
            observed = Some(child.as_handle().try_clone_to_owned()?);
            Err(io::Error::other("injected assignment failure"))
        });
        assert!(
            result
                .unwrap_err()
                .to_string()
                .contains("injected assignment failure")
        );
        let handle = observed.unwrap();
        // SAFETY: this owned observation handle remains valid after the spawn
        // error path closes its original child handle. A signalled process
        // object proves the suspended child was stopped before returning.
        assert_eq!(
            unsafe { WaitForSingleObject(handle.as_raw_handle(), 0) },
            WAIT_OBJECT_0
        );
    }
}
