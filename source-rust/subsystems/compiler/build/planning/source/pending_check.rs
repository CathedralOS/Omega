//! One Build check shared by the invocation budget and its waiting caller.

use std::sync::{Arc, Condvar, Mutex, MutexGuard};

type CheckJob<Output> = Box<dyn FnOnce() -> Output + Send>;

enum CheckState<Output> {
    /// No thread has claimed the check yet.
    Waiting(CheckJob<Output>),
    Running,
    Finished(std::thread::Result<Output>),
    /// The result was taken, or the check was dropped before it started.
    Spent,
}

/// Shared slot between a background worker and the waiting thread. Whichever
/// claims it first runs it, avoiding deadlock and skipping dropped checks.
struct CheckSlot<Output> {
    state: Mutex<CheckState<Output>>,
    finished: Condvar,
}

impl<Output> CheckSlot<Output> {
    fn state(&self) -> MutexGuard<'_, CheckState<Output>> {
        // The check runs outside the lock, so a poisoned lock holds a
        // complete state.
        self.state
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn claim(&self) -> Option<CheckJob<Output>> {
        let mut state = self.state();
        if !matches!(*state, CheckState::Waiting(_)) {
            return None;
        }
        match std::mem::replace(&mut *state, CheckState::Running) {
            CheckState::Waiting(job) => Some(job),
            CheckState::Running | CheckState::Finished(_) | CheckState::Spent => None,
        }
    }

    fn run(&self, job: CheckJob<Output>) {
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(job));
        *self.state() = CheckState::Finished(result);
        self.finished.notify_all();
    }

    fn run_if_waiting(&self) {
        if let Some(job) = self.claim() {
            self.run(job);
        }
    }
}

/// A Build check that may still be running. [`Self::join`] waits for it,
/// running it on the calling thread if no worker has started it.
pub(super) struct PendingCheck<Output>(Option<Arc<CheckSlot<Output>>>);

impl<Output: Send + 'static> PendingCheck<Output> {
    pub(super) fn start(job: impl FnOnce() -> Output + Send + 'static) -> Self {
        let slot = Arc::new(CheckSlot {
            state: Mutex::new(CheckState::Waiting(Box::new(job))),
            finished: Condvar::new(),
        });
        // Off a budget worker no long-lived pool exists to run the check, so
        // it runs when its result is needed.
        if worker_budget::on_budget_worker() {
            let shared = Arc::clone(&slot);
            worker_budget::spawn(move || shared.run_if_waiting());
        }
        Self(Some(slot))
    }

    /// The check's result. A panic inside the check resumes here.
    pub(super) fn join(mut self) -> Option<Output> {
        let slot = self.0.take()?;
        let mut state = slot.state();
        if matches!(*state, CheckState::Waiting(_)) {
            let job = match std::mem::replace(&mut *state, CheckState::Spent) {
                CheckState::Waiting(job) => job,
                CheckState::Running | CheckState::Finished(_) | CheckState::Spent => {
                    unreachable!("matched Waiting state")
                }
            };
            drop(state);
            return Some(job());
        }
        while matches!(*state, CheckState::Running) {
            state = slot
                .finished
                .wait(state)
                .unwrap_or_else(|poisoned| poisoned.into_inner());
        }
        match std::mem::replace(&mut *state, CheckState::Spent) {
            CheckState::Finished(Ok(checked)) => Some(checked),
            CheckState::Finished(Err(panic)) => {
                drop(state);
                std::panic::resume_unwind(panic)
            }
            CheckState::Waiting(_) | CheckState::Running | CheckState::Spent => None,
        }
    }
}

impl<Output> Drop for PendingCheck<Output> {
    /// A check whose caller abandoned it is not started; one already
    /// running finishes on its worker and its result is discarded.
    fn drop(&mut self) {
        let Some(slot) = self.0.take() else {
            return;
        };
        let mut state = slot.state();
        if matches!(*state, CheckState::Waiting(_)) {
            *state = CheckState::Spent;
        }
    }
}
