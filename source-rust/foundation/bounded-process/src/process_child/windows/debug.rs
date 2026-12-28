// Dedicated `DEBUG_ONLY_THIS_PROCESS` observer thread that distinguishes normal
// `ExitProcess` completion from unhandled exceptions in the primary child.

use std::io;
use std::os::windows::io::{AsHandle, AsRawHandle, OwnedHandle};
use std::os::windows::process::CommandExt;
use std::process::{Child, Command};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;
use std::thread::{self, JoinHandle};

use windows_sys::Win32::Foundation::{
    CloseHandle, DBG_CONTINUE, DBG_EXCEPTION_NOT_HANDLED, ERROR_SEM_TIMEOUT, FALSE,
    INVALID_HANDLE_VALUE, STATUS_BREAKPOINT, STATUS_WX86_BREAKPOINT, TRUE, WAIT_OBJECT_0,
};
use windows_sys::Win32::System::Diagnostics::Debug::{
    CREATE_PROCESS_DEBUG_EVENT, ContinueDebugEvent, DEBUG_EVENT, DebugSetProcessKillOnExit,
    EXCEPTION_DEBUG_EVENT, EXIT_PROCESS_DEBUG_EVENT, LOAD_DLL_DEBUG_EVENT, WaitForDebugEvent,
};
use windows_sys::Win32::System::Threading::{
    CREATE_SUSPENDED, DEBUG_ONLY_THIS_PROCESS, WaitForSingleObject,
};

use super::launch::assign_and_resume;
use super::native::{KernelHandle, raw_os_error_is};
use super::termination::terminate_and_reap_child;

const DEBUG_WAIT_MILLIS: u32 = 50;

#[derive(Debug)]
pub(super) struct WindowsDebugObserver {
    abnormal_termination: Arc<AtomicBool>, // Set with `Release` on a second-chance exception in `child_pid`.
    thread: Option<JoinHandle<()>>, // Observer thread pumping `WaitForDebugEvent`; `None` once joined.
}

impl WindowsDebugObserver {
    pub(super) fn join(mut self) -> bool {
        if let Some(handle) = self.thread.take() {
            let _ = handle.join();
        }
        self.abnormal_termination.load(Ordering::Acquire)
    }
}

// Win32 delivers debug events only to the thread that called `CreateProcess`,
// so we spawn and resume the child on a dedicated thread, hand `(Child, job)`
// back over a 1-slot channel, and stay on that thread to pump debug events.
pub(super) fn spawn_observed(
    mut command: Command,
    job: KernelHandle,
) -> io::Result<(Child, KernelHandle, WindowsDebugObserver)> {
    let abnormal_termination = Arc::new(AtomicBool::new(false));
    let abnormal_flag = Arc::clone(&abnormal_termination);
    let (sender, receiver) = mpsc::sync_channel::<io::Result<(Child, KernelHandle)>>(1);

    let thread = thread::Builder::new()
        .name("omega-windows-debug-observer".to_owned())
        .spawn(move || {
            // :SuspendedAssignResume — keep `DEBUG_ONLY_THIS_PROCESS` scoped to
            // the primary child so descendants are not debugged.
            command.creation_flags(CREATE_SUSPENDED | DEBUG_ONLY_THIS_PROCESS);
            let mut child = match command.spawn() {
                Ok(child) => child,
                Err(error) => {
                    let _ = sender.send(Err(error));
                    return;
                }
            };
            // Keep kill-on-exit enabled explicitly so an aborted observer
            // thread cannot leave a suspended debuggee behind.
            let _ = unsafe { DebugSetProcessKillOnExit(TRUE) };

            // Clone the process handle before sending `Child` back to the
            // caller so `pump_debug_events` can poll process exit directly.
            let process_handle = match child.as_handle().try_clone_to_owned() {
                Ok(handle) => handle,
                Err(error) => {
                    terminate_and_reap_child(&mut child, &job);
                    let _ = sender.send(Err(error));
                    return;
                }
            };
            let child_process_id = child.id();

            if let Err(setup_error) = assign_and_resume(&mut child, &job) {
                terminate_and_reap_child(&mut child, &job);
                let _ = sender.send(Err(setup_error));
                return;
            }

            if sender.send(Ok((child, job))).is_err() {
                return;
            }

            pump_debug_events(child_process_id, &process_handle, &abnormal_flag);
        })?;

    match receiver.recv() {
        Ok(Ok((child, job))) => Ok((
            child,
            job,
            WindowsDebugObserver {
                abnormal_termination,
                thread: Some(thread),
            },
        )),
        Ok(Err(error)) => {
            let _ = thread.join();
            Err(error)
        }
        Err(_) => {
            let _ = thread.join();
            Err(io::Error::other(
                "Windows debug observer thread exited before reporting child startup",
            ))
        }
    }
}

fn pump_debug_events(
    child_process_id: u32,
    process_handle: &OwnedHandle,
    abnormal_termination: &AtomicBool,
) {
    let mut seen_initial_breakpoint = false;
    let mut seen_initial_wx86_breakpoint = false;
    let mut event = DEBUG_EVENT::default();
    let mut draining_after_exit = false;

    loop {
        let timeout = if draining_after_exit {
            0
        } else {
            DEBUG_WAIT_MILLIS
        };
        let received = unsafe { WaitForDebugEvent(&mut event, timeout) };
        if received == FALSE {
            let error = io::Error::last_os_error();
            if !raw_os_error_is(&error, ERROR_SEM_TIMEOUT) {
                break;
            }
            if draining_after_exit {
                break;
            }
            // If the child was killed before `CREATE_PROCESS_DEBUG_EVENT` was
            // reported, Windows never emits `EXIT_PROCESS_DEBUG_EVENT`. Drain
            // any already-queued event once and exit once the process handle is
            // signaled.
            let signaled = unsafe { WaitForSingleObject(process_handle.as_raw_handle(), 0) };
            if signaled == WAIT_OBJECT_0 {
                draining_after_exit = true;
            }
            continue;
        }

        let mut continue_status = DBG_CONTINUE;
        let mut exited = false;
        match event.dwDebugEventCode {
            CREATE_PROCESS_DEBUG_EVENT => {
                // Win32 opens an image file handle for the debugger on process
                // and DLL load events; closing it avoids locking the binary on disk.
                // SAFETY: `dwDebugEventCode` selects the `CreateProcessInfo` union arm.
                let file = unsafe { event.u.CreateProcessInfo.hFile };
                if !file.is_null() && file != INVALID_HANDLE_VALUE {
                    unsafe { CloseHandle(file) };
                }
            }
            LOAD_DLL_DEBUG_EVENT => {
                // SAFETY: `dwDebugEventCode` selects the `LoadDll` union arm.
                let file = unsafe { event.u.LoadDll.hFile };
                if !file.is_null() && file != INVALID_HANDLE_VALUE {
                    unsafe { CloseHandle(file) };
                }
            }
            EXCEPTION_DEBUG_EVENT => {
                // SAFETY: `dwDebugEventCode` selects the `Exception` union arm.
                let info = unsafe { event.u.Exception };
                let code = info.ExceptionRecord.ExceptionCode;
                if info.dwFirstChance != 0 {
                    // The Windows loader (and WOW64 for 32-bit targets) injects
                    // one initial breakpoint when a debugger is attached. We
                    // swallow only that first breakpoint and pass all other
                    // first-chance exceptions back unhandled so the child's own
                    // SEH/VEH and unwinding handlers run normally.
                    if !seen_initial_breakpoint && code == STATUS_BREAKPOINT {
                        seen_initial_breakpoint = true;
                        continue_status = DBG_CONTINUE;
                    } else if !seen_initial_wx86_breakpoint && code == STATUS_WX86_BREAKPOINT {
                        seen_initial_wx86_breakpoint = true;
                        continue_status = DBG_CONTINUE;
                    } else {
                        continue_status = DBG_EXCEPTION_NOT_HANDLED;
                    }
                } else {
                    // A second-chance exception means the child did not handle
                    // the fault and the OS is about to terminate it.
                    if event.dwProcessId == child_process_id {
                        abnormal_termination.store(true, Ordering::Release);
                    }
                    continue_status = DBG_EXCEPTION_NOT_HANDLED;
                }
            }
            EXIT_PROCESS_DEBUG_EVENT if event.dwProcessId == child_process_id => {
                exited = true;
            }
            _ => {}
        }

        let continued =
            unsafe { ContinueDebugEvent(event.dwProcessId, event.dwThreadId, continue_status) };
        if exited || continued == FALSE {
            break;
        }
    }
}
