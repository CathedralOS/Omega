/*
    One worker budget per compiler invocation.

    Parsing and native completion used to choose their own workers: parsing
    kept a process-global Rayon pool sized to every logical core, and native
    completion spawned up to four more threads of its own. Neither knew about
    the other, so an invocation's active workers were bounded only per stage.
    `ExecutionBudget` is the single owner of those workers. The CLI creates one
    and runs the invocation inside it; every stage that wants parallelism asks
    the budget it is already running on, so nested work (a native job that
    parses) reuses the same workers through Rayon work stealing instead of
    starting another pool. Workers get an 8 MiB stack, the size of an ordinary
    main thread on Linux and macOS, instead of Rayon's 2 MiB default.

    Source and native compilation share the invocation's worker budget.
*/

#![forbid(unsafe_code)]

thread_local! {
    static ON_BUDGET_WORKER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Initial stack reserved for each compiler worker.
pub const WORKER_STACK_BYTES: usize = 8 * 1024 * 1024;

/// Default upper bound on compiler workers when `RAYON_NUM_THREADS` is unset.
/// Beyond 16 concurrent workers on high-SMT hosts, per-worker checking memory
/// and allocator thread-heap retention grow linearly (~75-100 MiB/worker) with
/// no wall-time improvement.
pub const DEFAULT_MAX_WORKERS: usize = 16;

fn default_host_workers(available: usize) -> usize {
    available.clamp(1, DEFAULT_MAX_WORKERS)
}

/// The invocation's fixed set of compiler workers.
pub struct ExecutionBudget {
    pool: rayon::ThreadPool,
}

impl ExecutionBudget {
    /// The host's default budget: `RAYON_NUM_THREADS` when explicitly set,
    /// otherwise the logical CPUs this process may run on capped at
    /// `DEFAULT_MAX_WORKERS`.
    pub fn for_host() -> Result<Self, rayon::ThreadPoolBuildError> {
        let mut builder = rayon::ThreadPoolBuilder::new();
        if std::env::var_os("RAYON_NUM_THREADS").is_none() {
            let available = std::thread::available_parallelism()
                .map(std::num::NonZeroUsize::get)
                .unwrap_or(1);
            builder = builder.num_threads(default_host_workers(available));
        }
        Self::build(builder)
    }

    /// A budget of exactly `workers` threads (at least one).
    pub fn with_workers(workers: usize) -> Result<Self, rayon::ThreadPoolBuildError> {
        Self::build(rayon::ThreadPoolBuilder::new().num_threads(workers.max(1)))
    }

    fn build(builder: rayon::ThreadPoolBuilder) -> Result<Self, rayon::ThreadPoolBuildError> {
        builder
            .thread_name(|index| format!("omega-worker-{index}"))
            .stack_size(WORKER_STACK_BYTES)
            .start_handler(|_| ON_BUDGET_WORKER.set(true))
            .build()
            .map(|pool| Self { pool })
    }

    pub fn workers(&self) -> usize {
        self.pool.current_num_threads()
    }

    /// Run `operation` on one of this budget's workers; parallel work it
    /// starts shares the same workers.
    pub fn run<Output: Send>(&self, operation: impl FnOnce() -> Output + Send) -> Output {
        self.pool.install(operation)
    }
}

/// Whether the current thread is a worker of some invocation budget.
pub fn on_budget_worker() -> bool {
    ON_BUDGET_WORKER.get()
}

/// Workers in the budget the current thread runs on; one outside a budget.
pub fn current_workers() -> usize {
    if on_budget_worker() {
        rayon::current_num_threads()
    } else {
        1
    }
}

/// Run `operation` where Rayon parallelism lands on an invocation budget.
///
/// On a budget worker this runs inline. Elsewhere it runs on a temporary
/// single-worker budget, so parallel iterators inside never reach Rayon's
/// global pool, which ignores the invocation's worker bound.
pub fn within_budget<Output: Send>(operation: impl FnOnce() -> Output + Send) -> Output {
    if on_budget_worker() {
        return operation();
    }
    match ExecutionBudget::with_workers(1) {
        Ok(budget) => budget.run(operation),
        Err(error) => panic!("execution budget worker must spawn: {error}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rayon::prelude::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn parallel_work_inside_a_budget_never_exceeds_its_workers() {
        let budget = ExecutionBudget::with_workers(3).unwrap();
        let active = AtomicUsize::new(0);
        let peak = AtomicUsize::new(0);
        let threads = budget.run(|| {
            assert!(on_budget_worker());
            assert_eq!(current_workers(), 3);
            (0..64)
                .into_par_iter()
                .map(|_| {
                    // Nested parallelism reuses the same workers.
                    within_budget(|| {
                        let running = active.fetch_add(1, Ordering::SeqCst) + 1;
                        peak.fetch_max(running, Ordering::SeqCst);
                        std::thread::yield_now();
                        active.fetch_sub(1, Ordering::SeqCst);
                        std::thread::current().name().map(str::to_owned)
                    })
                })
                .collect::<Vec<_>>()
        });
        assert!(peak.load(Ordering::SeqCst) <= 3);
        assert!(threads.iter().all(|name| {
            name.as_deref()
                .is_some_and(|name| name.starts_with("omega-worker-"))
        }));
    }

    // Recursing through 6 MiB must fit on the worker's initial stack.
    #[test]
    fn budget_workers_hold_the_checker_stack() {
        fn descend(depth: usize) -> usize {
            let frame = std::hint::black_box([depth as u8; 64 * 1024]);
            if depth == 0 {
                return usize::from(frame[0]);
            }
            descend(depth - 1) + usize::from(frame[frame.len() - 1])
        }
        let budget = ExecutionBudget::with_workers(1).unwrap();
        assert_eq!(budget.run(|| descend(96)), (0..=96).map(|d| d % 256).sum());
        assert_eq!(
            within_budget(|| descend(96)),
            (0..=96).map(|d| d % 256).sum()
        );
    }

    #[test]
    fn default_host_workers_clamps_to_safe_bounds() {
        assert_eq!(default_host_workers(0), 1);
        assert_eq!(default_host_workers(1), 1);
        assert_eq!(default_host_workers(8), 8);
        assert_eq!(default_host_workers(16), 16);
        assert_eq!(default_host_workers(32), DEFAULT_MAX_WORKERS);
        assert_eq!(default_host_workers(128), DEFAULT_MAX_WORKERS);
    }

    #[test]
    fn work_outside_a_budget_runs_on_one_budget_worker() {
        assert!(!on_budget_worker());
        assert_eq!(current_workers(), 1);
        let (on_worker, workers) = within_budget(|| (on_budget_worker(), current_workers()));
        assert!(on_worker);
        assert_eq!(workers, 1);
    }
}
