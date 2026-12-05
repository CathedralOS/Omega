// Windows `DEBUG_ONLY_THIS_PROCESS` observer distinguishing normal `ExitProcess`
// completion from unhandled exceptions (hardware faults, `RaiseException`,
// `__fastfail`) without attaching to descendant processes.
//
// Win32 binds debug event delivery to the thread that calls `CreateProcess`, so
// a dedicated supervisor thread spawns the suspended child, assigns it to the
// caller's Job Object, resumes its initial threads, hands ownership of `Child`
// and `job` back to the caller, and pumps `WaitForDebugEvent` until the child
// exits. First-chance exceptions other than the OS loader's initial breakpoint
// are continued with `DBG_EXCEPTION_NOT_HANDLED` so the child's own SEH/VEH or
// unwinding handlers run normally; any second-chance exception sets
// `abnormal_termination`.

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
    abnormal_termination: Arc<AtomicBool>,
    thread: Option<JoinHandle<()>>,
}

impl WindowsDebugObserver {
    pub(super) fn join(mut self) -> bool {
        if let Some(handle) = self.thread.take() {
            let _ = handle.join();
        }
        self.abnormal_termination.load(Ordering::Acquire)
    }
}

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

            let process_handle = match child.as_handle().try_clone_to_owned() {
                Ok(handle) => handle,
                Err(error) => {
                    terminate_and_reap_child(&mut child, &job);
                    let _ = sender.send(Err(error));
                    return;
                }
            };
            let child_pid = child.id();

            if let Err(setup_error) = assign_and_resume(&mut child, &job) {
                terminate_and_reap_child(&mut child, &job);
                let _ = sender.send(Err(setup_error));
                return;
            }

            if sender.send(Ok((child, job))).is_err() {
                return;
            }

            pump_debug_events(child_pid, &process_handle, &abnormal_flag);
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
    child_pid: u32,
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
                    if event.dwProcessId == child_pid {
                        abnormal_termination.store(true, Ordering::Release);
                    }
                    continue_status = DBG_EXCEPTION_NOT_HANDLED;
                }
            }
            EXIT_PROCESS_DEBUG_EVENT if event.dwProcessId == child_pid => {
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
