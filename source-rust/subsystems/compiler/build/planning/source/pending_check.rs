//! One deferred Build check run synchronously when its caller calls [`PendingCheck::join`].

type CheckJob<Output> = Box<dyn FnOnce() -> Output + Send>;

/// A deferred Build check. [`Self::join`] runs it inline on the calling thread;
/// dropping it without joining skips running it.
pub(super) struct PendingCheck<Output>(Option<CheckJob<Output>>);

impl<Output: Send + 'static> PendingCheck<Output> {
    pub(super) fn start(job: impl FnOnce() -> Output + Send + 'static) -> Self {
        Self(Some(Box::new(job)))
    }

    pub(super) fn join(mut self) -> Option<Output> {
        self.0.take().map(|job| job())
    }
}
