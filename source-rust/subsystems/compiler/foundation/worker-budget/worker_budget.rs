// One fixed worker budget per compiler invocation.
//
// `ExecutionBudget` spawns a fixed pool of OS worker threads (`omega-worker-N`),
// each with an 8 MiB stack (`WORKER_STACK_BYTES`), capped by default at
// `DEFAULT_MAX_WORKERS` (16) unless `RAYON_NUM_THREADS` overrides it. The CLI
// creates one budget and enters it via `ExecutionBudget::run`; stages use
// `join`, `scope`, `spawn`, or `worker_budget::prelude::*`, sharing the same
// workers through thread-local `CURRENT_POOL` and `CURRENT_LINEAGE`.
//
// Every parallel barrier (`join`, `scope`, `execute_indexed`) pushes child tasks
// tagged with a `TaskLineage` node pointing to the caller's lineage. While
// waiting for a barrier to finish, the waiting thread cooperatively helps by
// popping LIFO from the shared queue (`try_pop_descendant_of`), checking
// `push_epoch` against `last_missed_epoch` first to skip redundant mutex locks
// when no new tasks were pushed. Pool-scoped `Experiment` and `EventReport`
// guards ride on `PoolState` so diagnostic trials buffer events off the hot path.

// Why we restrict cooperative helping to strict lineage descendants instead of
// stealing arbitrary queued tasks: a worker waiting inside `join`, `scope`, or
// `execute_indexed` may hold a non-reentrant `OnceLock` or `Mutex` higher on its
// call stack (for example, parallel initialization inside `OnceLock::get_or_init`).
// Stealing an ancestor, sibling, or detached task onto that same thread could
// re-enter the lock and deadlock. Restricting stealing to `is_descendant_of`
// keeps nested parallelism deadlock-free while still preventing thread starvation
// across nested stages.

// This crate is a single-invocation fixed-pool scheduler and narrow Rayon-like
// iterator layer, not a general async runtime or cross-process scheduler. Work
// outside an `ExecutionBudget` runs inline (or on a temporary single-worker
// budget via `within_budget`).

// Indexed parallel iterator combinators live in `parallel.rs`; concurrency,
// stack-depth, lineage-reentrancy, and experiment-event tests sit at the bottom
// of this file.

#![deny(unsafe_op_in_unsafe_fn)]
#![deny(clippy::wildcard_enum_match_arm)]

pub mod parallel;
pub mod prelude {
    pub use crate::parallel::{
        FromParallelIterator, IndexedParallelIterator, IntoParallelIterator,
        IntoParallelRefIterator, IntoParallelRefMutIterator, ParallelIterator, ParallelSlice,
        ParallelSliceMut,
    };
}

use std::any::Any;
use std::cell::RefCell;
use std::collections::VecDeque;
use std::fmt;
use std::marker::PhantomData;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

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

/// Run `work` over `units` with one grow-only recycled arena `A` per thread.
/// Runs inline on the calling thread when `workers <= 1 || units.len() < 4`;
/// otherwise splits into contiguous disjoint chunks across `std::thread::scope`.
/// Returns results in exact deterministic index order with zero locks or nesting.
pub fn run_units<T: Sync, A, R: Send>(
    units: &[T],
    workers: usize,
    init: impl Fn() -> A + Sync,
    work: impl Fn(&mut A, usize, &T) -> R + Sync,
) -> Vec<R> {
    if units.is_empty() {
        return Vec::new();
    }
    // Honor OMEGA_WORKERS first, falling back to RAYON_NUM_THREADS (via configured_host_workers).
    let workers = workers.min(configured_host_workers());
    if workers <= 1 || units.len() < 4 {
        let mut arena = init();
        return units
            .iter()
            .enumerate()
            .map(|(index, unit)| work(&mut arena, index, unit))
            .collect();
    }
    let chunk_size = units.len().div_ceil(workers.min(units.len()));
    std::thread::scope(|scope| {
        let handles: Vec<_> = units
            .chunks(chunk_size)
            .enumerate()
            .map(|(chunk_index, chunk)| {
                let start = chunk_index * chunk_size;
                let init = &init;
                let work = &work;
                scope.spawn(move || {
                    let mut arena = init();
                    chunk
                        .iter()
                        .enumerate()
                        .map(|(offset, unit)| work(&mut arena, start + offset, unit))
                        .collect::<Vec<R>>()
                })
            })
            .collect();
        let mut out = Vec::with_capacity(units.len());
        for handle in handles {
            match handle.join() {
                Ok(part) => out.extend(part),
                Err(payload) => std::panic::resume_unwind(payload),
            }
        }
        out
    })
}

fn configured_host_workers() -> usize {
    for var in ["OMEGA_WORKERS", "RAYON_NUM_THREADS"] {
        if let Ok(raw) = std::env::var(var)
            && let Ok(parsed) = raw.trim().parse::<usize>()
            && parsed > 0
        {
            return parsed;
        }
    }
    let available = thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1);
    default_host_workers(available)
}

static NEXT_LINEAGE_ID: AtomicU64 = AtomicU64::new(1);

struct TaskLineage {
    id: u64,                          // Globally unique monotonic ID from `NEXT_LINEAGE_ID`.
    parent: Option<Arc<TaskLineage>>, // Enclosing barrier's lineage for `is_descendant_of` walks.
}

impl TaskLineage {
    fn is_descendant_of(&self, ancestor_id: u64) -> bool {
        let mut cursor = Some(self);
        while let Some(node) = cursor {
            if node.id == ancestor_id {
                return true;
            }
            cursor = node.parent.as_deref();
        }
        false
    }
}

thread_local! {
    static CURRENT_POOL: RefCell<Option<Arc<PoolState>>> = const { RefCell::new(None) };
    static CURRENT_LINEAGE: RefCell<Option<Arc<TaskLineage>>> = const { RefCell::new(None) };
}

fn current_lineage() -> Option<Arc<TaskLineage>> {
    CURRENT_LINEAGE.with(|cell| cell.borrow().clone())
}

fn next_child_lineage() -> Arc<TaskLineage> {
    Arc::new(TaskLineage {
        id: NEXT_LINEAGE_ID.fetch_add(1, Ordering::Relaxed),
        parent: current_lineage(),
    })
}

struct LineageGuard {
    previous: Option<Arc<TaskLineage>>,
}

impl LineageGuard {
    fn enter(lineage: Option<Arc<TaskLineage>>) -> Self {
        let previous = CURRENT_LINEAGE.with(|cell| cell.replace(lineage));
        Self { previous }
    }
}

impl Drop for LineageGuard {
    fn drop(&mut self) {
        let previous = self.previous.take();
        CURRENT_LINEAGE.with(|cell| {
            *cell.borrow_mut() = previous;
        });
    }
}

/// Error returned when the host OS refuses to spawn a worker thread.
#[derive(Debug)]
pub struct WorkerPoolBuildError(std::io::Error);

impl fmt::Display for WorkerPoolBuildError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "failed to spawn compiler worker thread: {}",
            self.0
        )
    }
}

impl std::error::Error for WorkerPoolBuildError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        Some(&self.0)
    }
}

pub(crate) struct Task {
    run: unsafe fn(*mut ()), // Trampoline consuming `data` exactly once.
    data: *mut (), // Type-erased heap or stack-barrier payload; freed/synchronized by `run`.
    lineage: Option<Arc<TaskLineage>>, // Barrier lineage for descendant-only cooperative helping (`None` for root/detached tasks).
}

// SAFETY: `Task` is only created from `Send` closures or `Sync` scoped descriptors
// whose lifetimes are synchronized by a completion barrier before return.
unsafe impl Send for Task {}

impl Task {
    #[inline]
    fn execute(self) {
        let _lineage_guard = LineageGuard::enter(self.lineage);
        // SAFETY: Creator guarantees `data` is valid for this single execution.
        unsafe { (self.run)(self.data) };
    }
}

struct QueueState {
    queue: VecDeque<Task>,
    shutdown: bool,
}

/// Counts are scoped to one invocation and sorted independently of worker order.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct EventCounts {
    rows: Vec<((u64, Arc<str>), usize)>, // Sorted by `(id, message)` for deterministic merge and binary-search lookup.
}

impl EventCounts {
    pub fn new() -> Self {
        Self { rows: Vec::new() }
    }

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn clear(&mut self) {
        self.rows.clear();
    }

    pub fn get<S: AsRef<str>>(&self, key: &(u64, S)) -> Option<&usize> {
        let target = (key.0, key.1.as_ref());
        self.rows
            .binary_search_by(|(existing, _)| (existing.0, existing.1.as_ref()).cmp(&target))
            .ok()
            .map(|index| &self.rows[index].1)
    }

    pub fn into_keys(self) -> impl Iterator<Item = (u64, Arc<str>)> {
        self.rows.into_iter().map(|(key, _)| key)
    }

    fn add(&mut self, key: (u64, Arc<str>), delta: usize) {
        if delta == 0 {
            return;
        }
        match self
            .rows
            .binary_search_by(|(existing, _)| existing.cmp(&key))
        {
            Ok(index) => self.rows[index].1 += delta,
            Err(index) => self.rows.insert(index, (key, delta)),
        }
    }

    fn merge(&mut self, other: Self) {
        for (key, count) in other.rows {
            self.add(key, count);
        }
    }
}

impl IntoIterator for EventCounts {
    type Item = ((u64, Arc<str>), usize);
    type IntoIter = std::vec::IntoIter<Self::Item>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows.into_iter()
    }
}

impl<S: AsRef<str>> std::ops::Index<&(u64, S)> for EventCounts {
    type Output = usize;

    fn index(&self, key: &(u64, S)) -> &Self::Output {
        self.get(key).expect("event key not found in EventCounts")
    }
}

/// One scoped experiment per pool. Worker tasks inherit the current pool.
/// Probe events are excluded from the published run's report.
pub struct Experiment(Arc<PoolState>);

type SharedState = Arc<dyn std::any::Any + Send + Sync>;

struct ExperimentState {
    primary: SharedState,
    companion: Option<SharedState>,
}

pub fn begin_experiment<T: std::any::Any + Send + Sync>(state: Arc<T>) -> Option<Experiment> {
    let pool = current_pool()?;
    let mut slot = pool.context.lock().ok()?;
    if slot.is_some() {
        return None;
    }
    *slot = Some(ExperimentState {
        primary: state,
        companion: None,
    });
    pool.probing.store(true, Ordering::Release);
    drop(slot);
    Some(Experiment(pool))
}
pub fn experiment<T: std::any::Any + Send + Sync>() -> Option<Arc<T>> {
    let pool = current_pool()?;
    let slot = pool.context.lock().ok()?;
    let state = slot.as_ref()?;
    if state.primary.is::<T>() {
        state.primary.clone().downcast().ok()
    } else {
        state.companion.as_ref()?.clone().downcast().ok()
    }
}
impl Experiment {
    /// Bind a second stage to this same trial. Both states expire together.
    pub fn attach<T: std::any::Any + Send + Sync>(&self, state: Arc<T>) -> Option<()> {
        let mut slot = self.0.context.lock().ok()?;
        let context = slot.as_mut()?;
        if context.primary.is::<T>() || context.companion.is_some() {
            return None;
        }
        context.companion = Some(state);
        Some(())
    }

    /// Buffer one trial's events until its result is accepted. The caller joins
    /// all work for the trial before returning from the closure.
    pub fn capture_events<T>(&self, run: impl FnOnce() -> T) -> (T, EventCounts) {
        if !self.0.reporting.load(Ordering::Acquire) {
            return (run(), EventCounts::new());
        }
        *self.0.trial_events.lock().unwrap() = Some(EventCounts::new());
        let result = run();
        let events = self.0.trial_events.lock().unwrap().take().unwrap();
        (result, events)
    }

    pub fn publish_events(&self, captured: EventCounts) {
        self.0.events.lock().unwrap().merge(captured);
    }

    pub fn publish(&self) {
        self.0.probing.store(false, Ordering::Release);
    }
}
impl Drop for Experiment {
    fn drop(&mut self) {
        let mut slot = self
            .0
            .context
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        self.0
            .trial_events
            .lock()
            .unwrap_or_else(|error| error.into_inner())
            .take();
        self.publish();
        *slot = None;
    }
}

pub struct EventReport(Arc<PoolState>);

/// Allows expensive diagnostic observations to stay off the normal compile path.
pub fn event_report_enabled() -> bool {
    CURRENT_POOL.with(|cell| {
        cell.borrow()
            .as_ref()
            .is_some_and(|pool| pool.reporting.load(Ordering::Relaxed))
    })
}

pub fn begin_event_report() -> Option<EventReport> {
    let pool = current_pool()?;
    pool.reporting
        .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
        .ok()?;
    Some(EventReport(pool))
}

impl EventReport {
    pub fn counts(&self) -> EventCounts {
        std::mem::take(
            &mut *self
                .0
                .events
                .lock()
                .unwrap_or_else(|poison| poison.into_inner()),
        )
    }
}

impl Drop for EventReport {
    fn drop(&mut self) {
        self.0
            .events
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
            .clear();
        self.0.reporting.store(false, Ordering::Release);
    }
}

pub fn record_event(id: u64, event: fmt::Arguments<'_>) {
    CURRENT_POOL.with(|cell| {
        let pool = cell.borrow();
        if let Some(pool) = pool
            .as_ref()
            .filter(|pool| pool.reporting.load(Ordering::Relaxed))
        {
            let message: Arc<str> = match event.as_str() {
                Some(literal) => Arc::from(literal),
                None => Arc::from(event.to_string()),
            };
            if pool.probing.load(Ordering::Acquire) {
                let mut trial = pool
                    .trial_events
                    .lock()
                    .unwrap_or_else(|error| error.into_inner());
                if let Some(events) = trial.as_mut() {
                    events.add((id, message), 1);
                }
                return;
            }
            let mut events = pool
                .events
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            events.add((id, message), 1);
        }
    });
}

pub(crate) struct PoolState {
    context: Mutex<Option<ExperimentState>>, // Active pool-scoped `Experiment` primary/companion state.
    probing: AtomicBool, // `true` while an `Experiment` is active and unpublished; routes events to `trial_events`.
    reporting: AtomicBool, // `true` while an `EventReport` guard is live; fast-path gate for `record_event`.
    events: Mutex<EventCounts>, // Published diagnostic event counts for the active `EventReport`.
    trial_events: Mutex<Option<EventCounts>>, // Buffered events for an active `Experiment::capture_events` trial.
    workers: usize,                           // Fixed worker thread count (`>= 1`).
    queued: AtomicUsize, // Approximate queued task count for fast empty-queue check.
    push_epoch: AtomicU64, // Monotonic counter bumped on every push so waiting helpers skip redundant locks.
    state: Mutex<QueueState>, // Shared FIFO/LIFO task queue and shutdown flag.
    cv: Condvar,           // Wakes sleeping worker threads on task push or shutdown.
}

impl PoolState {
    fn new(workers: usize) -> Self {
        Self {
            workers,
            context: Mutex::default(),
            probing: AtomicBool::new(false),
            reporting: AtomicBool::new(false),
            events: Mutex::default(),
            trial_events: Mutex::default(),
            queued: AtomicUsize::new(0),
            push_epoch: AtomicU64::new(1),
            state: Mutex::new(QueueState {
                queue: VecDeque::with_capacity(workers * 4),
                shutdown: false,
            }),
            cv: Condvar::new(),
        }
    }

    fn push_one(&self, task: Task) {
        let mut queue_guard = self
            .state
            .lock()
            .unwrap_or_else(|poisoned_queue| poisoned_queue.into_inner());
        queue_guard.queue.push_back(task);
        self.queued
            .store(queue_guard.queue.len(), Ordering::Release);
        self.push_epoch.fetch_add(1, Ordering::Release);
        drop(queue_guard);
        self.cv.notify_one();
    }

    pub(crate) fn push_many(&self, task_count: usize, mut make_task: impl FnMut() -> Task) {
        if task_count == 0 {
            return;
        }
        let mut queue_guard = self
            .state
            .lock()
            .unwrap_or_else(|poisoned_queue| poisoned_queue.into_inner());
        queue_guard.queue.reserve(task_count);
        for _ in 0..task_count {
            queue_guard.queue.push_back(make_task());
        }
        self.queued
            .store(queue_guard.queue.len(), Ordering::Release);
        self.push_epoch.fetch_add(1, Ordering::Release);
        drop(queue_guard);
        if task_count == 1 {
            self.cv.notify_one();
        } else {
            self.cv.notify_all();
        }
    }

    pub(crate) fn try_pop_descendant_of(
        &self,
        ancestor_id: u64,
        last_missed_epoch: &mut u64,
    ) -> Option<Task> {
        if self.queued.load(Ordering::Acquire) == 0 {
            return None;
        }
        if self.push_epoch.load(Ordering::Acquire) == *last_missed_epoch {
            return None;
        }
        let mut guard = self
            .state
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let current_epoch = self.push_epoch.load(Ordering::Acquire);
        // LIFO search keeps hot nested work cache-local while refusing to steal
        // ancestor, sibling, or detached tasks that could re-enter a
        // non-reentrant `OnceLock` or `Mutex` held on the waiting thread's stack.
        let Some(task_index) = guard.queue.iter().rposition(|task| {
            task.lineage
                .as_deref()
                .is_some_and(|lineage| lineage.is_descendant_of(ancestor_id))
        }) else {
            *last_missed_epoch = current_epoch;
            return None;
        };
        let task = guard.queue.remove(task_index);
        self.queued.store(guard.queue.len(), Ordering::Release);
        task
    }

    fn pop_or_wait(&self) -> Option<Task> {
        let mut guard = self
            .state
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        loop {
            if let Some(task) = guard.queue.pop_front() {
                self.queued.store(guard.queue.len(), Ordering::Release);
                return Some(task);
            }
            if guard.shutdown {
                return None;
            }
            guard = self
                .cv
                .wait(guard)
                .unwrap_or_else(|poison| poison.into_inner());
        }
    }

    pub(crate) fn worker_count(&self) -> usize {
        self.workers
    }
}

pub(crate) fn current_pool() -> Option<Arc<PoolState>> {
    CURRENT_POOL.with(|cell| cell.borrow().clone())
}

/// The invocation's fixed set of compiler workers.
pub struct ExecutionBudget {
    pool: Arc<PoolState>, // Shared queue, lineage, and diagnostic state owned by all workers.
    handles: Vec<JoinHandle<()>>, // OS worker threads joined on `Drop` after setting `shutdown = true`.
}

impl ExecutionBudget {
    /// The host's default budget: `RAYON_NUM_THREADS` when explicitly set,
    /// otherwise the logical CPUs this process may run on capped at
    /// `DEFAULT_MAX_WORKERS`.
    pub fn for_host() -> Result<Self, WorkerPoolBuildError> {
        Self::with_workers(configured_host_workers())
    }

    /// A budget of exactly `workers` threads (at least one).
    pub fn with_workers(workers: usize) -> Result<Self, WorkerPoolBuildError> {
        let workers = workers.max(1);
        let pool = Arc::new(PoolState::new(workers));
        let mut handles: Vec<JoinHandle<()>> = Vec::with_capacity(workers);
        for index in 0..workers {
            let worker_pool = Arc::clone(&pool);
            let handle = thread::Builder::new()
                .name(format!("omega-worker-{index}"))
                .stack_size(WORKER_STACK_BYTES)
                .spawn(move || {
                    CURRENT_POOL.with(|cell| {
                        *cell.borrow_mut() = Some(Arc::clone(&worker_pool));
                    });
                    while let Some(task) = worker_pool.pop_or_wait() {
                        task.execute();
                    }
                    CURRENT_POOL.with(|cell| {
                        *cell.borrow_mut() = None;
                    });
                    CURRENT_LINEAGE.with(|cell| {
                        *cell.borrow_mut() = None;
                    });
                })
                .map_err(|spawn_error| {
                    let mut guard = pool
                        .state
                        .lock()
                        .unwrap_or_else(|poison| poison.into_inner());
                    guard.shutdown = true;
                    drop(guard);
                    pool.cv.notify_all();
                    for worker_handle in handles.drain(..) {
                        let _ = worker_handle.join();
                    }
                    WorkerPoolBuildError(spawn_error)
                })?;
            handles.push(handle);
        }
        Ok(Self { pool, handles })
    }

    pub fn workers(&self) -> usize {
        self.pool.workers
    }

    /// Run `operation` on one of this budget's workers; parallel work it
    /// starts shares the same workers.
    pub fn run<F, Output>(&self, operation: F) -> Output
    where
        F: FnOnce() -> Output + Send,
        Output: Send,
    {
        let on_this_pool = CURRENT_POOL.with(|cell| {
            cell.borrow()
                .as_ref()
                .is_some_and(|active| Arc::ptr_eq(active, &self.pool))
        });
        if on_this_pool {
            return operation();
        }

        struct RunLatch<F, Output> {
            operation: Mutex<Option<F>>,
            result: Mutex<Option<thread::Result<Output>>>,
            cv: Condvar,
        }

        unsafe fn run_trampoline<F: FnOnce() -> Output + Send, Output: Send>(pointer: *mut ()) {
            // SAFETY: Caller waits on `latch.cv` until `result` is stored and lock released.
            let latch = unsafe { &*pointer.cast::<RunLatch<F, Output>>() };
            let operation = latch
                .operation
                .lock()
                .unwrap_or_else(|poison| poison.into_inner())
                .take()
                .expect("run latch executed once");
            let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(operation));
            let mut result = latch
                .result
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            *result = Some(outcome);
            latch.cv.notify_one();
        }

        let latch = RunLatch {
            operation: Mutex::new(Some(operation)),
            result: Mutex::new(None),
            cv: Condvar::new(),
        };
        let latch_pointer = (&raw const latch).cast_mut().cast::<()>();
        self.pool.push_one(Task {
            run: run_trampoline::<F, Output>,
            data: latch_pointer,
            lineage: None,
        });

        let mut result = latch
            .result
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        while result.is_none() {
            result = latch
                .cv
                .wait(result)
                .unwrap_or_else(|poison| poison.into_inner());
        }
        match result.take().expect("run latch populated") {
            Ok(value) => value,
            Err(payload) => std::panic::resume_unwind(payload),
        }
    }
}

impl Drop for ExecutionBudget {
    fn drop(&mut self) {
        {
            let mut guard = self
                .pool
                .state
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            guard.shutdown = true;
        }
        self.pool.cv.notify_all();
        for handle in self.handles.drain(..) {
            let _ = handle.join();
        }
    }
}

/// Whether the current thread is a worker of some invocation budget.
pub fn on_budget_worker() -> bool {
    CURRENT_POOL.with(|cell| cell.borrow().is_some())
}

/// Borrowable handle to the caller's active worker pool so a dedicated
/// coordinator thread can dispatch tasks onto the bounded pool instead of
/// spawning detached OS threads.
#[derive(Clone)]
pub struct PoolHandle(Option<Arc<PoolState>>);

impl PoolHandle {
    /// Capture the current thread's worker pool, if any.
    pub fn current() -> Self {
        Self(current_pool())
    }

    /// Run `operation` with this handle installed as the thread's active pool,
    /// restoring the previous binding on return or unwind.
    pub fn enter<Output>(&self, operation: impl FnOnce() -> Output) -> Output {
        struct Restore(Option<Arc<PoolState>>);
        impl Drop for Restore {
            fn drop(&mut self) {
                let previous = self.0.take();
                CURRENT_POOL.with(|cell| {
                    *cell.borrow_mut() = previous;
                });
            }
        }
        let previous =
            CURRENT_POOL.with(|cell| std::mem::replace(&mut *cell.borrow_mut(), self.0.clone()));
        let _restore = Restore(previous);
        operation()
    }
}

/// Workers in the budget the current thread runs on; one outside a budget.
pub fn current_workers() -> usize {
    CURRENT_POOL.with(|cell| cell.borrow().as_ref().map_or(1, |pool| pool.workers))
}

/// Run `operation` where parallel work lands on an invocation budget.
///
/// On a budget worker this runs inline. Elsewhere it runs on a temporary
/// single-worker budget with an 8 MiB worker stack.
pub fn within_budget<Output: Send>(operation: impl FnOnce() -> Output + Send) -> Output {
    if on_budget_worker() {
        return operation();
    }
    match ExecutionBudget::with_workers(1) {
        Ok(budget) => budget.run(operation),
        Err(error) => panic!("execution budget worker must spawn: {error}"),
    }
}

/// Spawn a detached `'static` task onto the current budget's worker pool.
/// Outside a budget, spawns a single helper thread with `WORKER_STACK_BYTES`.
pub fn spawn<F>(operation: F)
where
    F: FnOnce() + Send + 'static,
{
    if let Some(pool) = current_pool() {
        unsafe fn run_boxed<F: FnOnce() + Send + 'static>(pointer: *mut ()) {
            // SAFETY: Allocated via `Box::into_raw` below and executed once.
            let func = unsafe { Box::from_raw(pointer.cast::<F>()) };
            let _ = std::panic::catch_unwind(std::panic::AssertUnwindSafe(func));
        }
        let data = Box::into_raw(Box::new(operation)).cast::<()>();
        pool.push_one(Task {
            run: run_boxed::<F>,
            data,
            lineage: None,
        });
    } else {
        let _ = thread::Builder::new()
            .name("omega-detached-worker".to_owned())
            .stack_size(WORKER_STACK_BYTES)
            .spawn(operation);
    }
}

/// Run two closures potentially in parallel on the current budget's workers.
pub fn join<A, B, RA, RB>(oper_a: A, oper_b: B) -> (RA, RB)
where
    A: FnOnce() -> RA + Send,
    B: FnOnce() -> RB + Send,
    RA: Send,
    RB: Send,
{
    let Some(pool) = current_pool().filter(|pool| pool.workers > 1) else {
        return (oper_a(), oper_b());
    };

    // Heap-owned handle so if the caller reclaims `oper_b` before any worker
    // pops the queued task, the stale queued task sees `None` and never touches
    // caller stack memory.
    struct JoinSlot {
        job_ptr: Mutex<Option<*mut ()>>,
        done: AtomicBool,
        done_mu: Mutex<()>,
        done_cv: Condvar,
    }
    // SAFETY: The raw pointer points to a `JoinJob<B, RB>` whose fields are `Send`/`Sync`
    // and is only dereferenced while `done` has not yet been signaled.
    unsafe impl Send for JoinSlot {}
    unsafe impl Sync for JoinSlot {}

    struct JoinJob<B, RB> {
        oper_b: Option<B>,
        result_b: Option<thread::Result<RB>>,
    }

    unsafe fn run_b_task<B: FnOnce() -> RB + Send, RB: Send>(slot_ptr: *mut ()) {
        // SAFETY: Allocated via `Arc::into_raw` below; consumed once here.
        let slot = unsafe { Arc::from_raw(slot_ptr.cast::<JoinSlot>()) };
        let Some(job_ptr) = slot
            .job_ptr
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
            .take()
        else {
            return;
        };
        // SAFETY: We exclusively claimed `job_ptr`; caller will block on `slot.done`
        // and acquire `slot.done_mu` before returning or dropping `job`.
        let job = unsafe { &mut *job_ptr.cast::<JoinJob<B, RB>>() };
        let right_operation = job.oper_b.take().expect("join right closure available");
        job.result_b = Some(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
            right_operation,
        )));
        slot.done.store(true, Ordering::Release);
        let _guard = slot
            .done_mu
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        slot.done_cv.notify_one();
    }

    let mut job = JoinJob {
        oper_b: Some(oper_b),
        result_b: None,
    };
    let slot = Arc::new(JoinSlot {
        job_ptr: Mutex::new(Some((&raw mut job).cast::<()>())),
        done: AtomicBool::new(false),
        done_mu: Mutex::new(()),
        done_cv: Condvar::new(),
    });
    let lineage = next_child_lineage();
    let _lineage_guard = LineageGuard::enter(Some(Arc::clone(&lineage)));
    let worker_slot = Arc::into_raw(Arc::clone(&slot)).cast_mut().cast::<()>();
    pool.push_one(Task {
        run: run_b_task::<B, RB>,
        data: worker_slot,
        lineage: Some(Arc::clone(&lineage)),
    });

    let res_a = std::panic::catch_unwind(std::panic::AssertUnwindSafe(oper_a));

    let reclaimed = slot
        .job_ptr
        .lock()
        .unwrap_or_else(|poison| poison.into_inner())
        .take();
    let res_b = if reclaimed.is_some() {
        // Reclaimed before any worker touched `job`; run `oper_b` directly.
        let right_operation = job.oper_b.take().expect("join right closure available");
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(right_operation))
    } else {
        // Another worker claimed `job`; cooperatively help only descendants of
        // this `join` until it completes.
        let mut last_missed_epoch = 0u64;
        while !slot.done.load(Ordering::Acquire) {
            if let Some(task) = pool.try_pop_descendant_of(lineage.id, &mut last_missed_epoch) {
                task.execute();
            } else {
                let guard = slot
                    .done_mu
                    .lock()
                    .unwrap_or_else(|poison| poison.into_inner());
                if !slot.done.load(Ordering::Acquire) {
                    let _ = slot.done_cv.wait_timeout(guard, Duration::from_micros(50));
                }
            }
        }
        let _guard = slot
            .done_mu
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        job.result_b.take().expect("join right result populated")
    };

    match (res_a, res_b) {
        (Ok(left), Ok(right)) => (left, right),
        (Err(left_panic), _) => std::panic::resume_unwind(left_panic),
        (_, Err(right_panic)) => std::panic::resume_unwind(right_panic),
    }
}

/// Scoped task spawner for DAG-shaped parallel work on the current budget.
pub struct Scope<'scope> {
    state: *const ScopeState,
    _marker: PhantomData<fn(&'scope ()) -> &'scope ()>,
}

// SAFETY: `Scope` holds an immutable pointer to a `Sync` `ScopeState` whose
// lifetime covers the entire `scope()` call.
unsafe impl Sync for Scope<'_> {}
unsafe impl Send for Scope<'_> {}

struct ScopeState {
    pool: Option<Arc<PoolState>>, // `None` when running single-threaded/outside a multi-worker pool (uses `local_queue`).
    lineage: Option<Arc<TaskLineage>>, // Lineage shared by all tasks spawned into this scope.
    pending: AtomicUsize,         // Starts at 1 for the root `op` body plus 1 per spawned task.
    panic: Mutex<Option<Box<dyn Any + Send>>>, // First child panic captured for re-throw on `scope()` exit.
    done_mu: Mutex<bool>, // Synchronizes final task completion before stack-allocated `ScopeState` drops.
    done_cv: Condvar,     // Signaled by the single task that decrements `pending` from 1 to 0.
    local_queue: Mutex<VecDeque<Task>>, // Fallback queue drained inline when `pool` is `None`.
}

impl ScopeState {
    fn record_panic(&self, payload: Box<dyn Any + Send>) {
        let mut slot = self
            .panic
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        if slot.is_none() {
            *slot = Some(payload);
        }
    }

    fn finish_one(&self) {
        if self.pending.fetch_sub(1, Ordering::AcqRel) == 1 {
            let mut done = self
                .done_mu
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            *done = true;
            self.done_cv.notify_one();
        }
    }
}

impl<'scope> Scope<'scope> {
    /// Spawn a task that borrows data alive for at least `'scope`.
    pub fn spawn<F>(&self, body: F)
    where
        F: FnOnce(&Scope<'scope>) + Send + 'scope,
    {
        struct ScopeJob<F> {
            state: *const ScopeState,
            body: F,
        }

        unsafe fn run_scope_job<'scope, F: FnOnce(&Scope<'scope>) + Send + 'scope>(
            pointer: *mut (),
        ) {
            // SAFETY: Allocated with `Box::into_raw` below and executed once before `scope()` returns.
            let job = unsafe { Box::from_raw(pointer.cast::<ScopeJob<F>>()) };
            let state = unsafe { &*job.state };
            let scope = Scope {
                state: job.state,
                _marker: PhantomData,
            };
            let panic_result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                (job.body)(&scope);
            }));
            if let Err(payload) = panic_result {
                state.record_panic(payload);
            }
            state.finish_one();
        }

        // SAFETY: `self.state` lives until `scope()` waits for `pending == 0`.
        let state = unsafe { &*self.state };
        state.pending.fetch_add(1, Ordering::AcqRel);
        let data = Box::into_raw(Box::new(ScopeJob {
            state: self.state,
            body,
        }))
        .cast::<()>();
        let task = Task {
            run: run_scope_job::<'scope, F>,
            data,
            lineage: state.lineage.clone(),
        };
        if let Some(pool) = state.pool.as_ref() {
            pool.push_one(task);
        } else {
            state
                .local_queue
                .lock()
                .unwrap_or_else(|poison| poison.into_inner())
                .push_back(task);
        }
    }
}

/// Create a fork-join scope on the current budget's workers. All tasks spawned
/// inside `operation` (and recursively inside those tasks) complete before `scope` returns.
pub fn scope<'scope, OP, R>(operation: OP) -> R
where
    OP: FnOnce(&Scope<'scope>) -> R + Send,
    R: Send,
{
    let pool = current_pool().filter(|pool| pool.workers > 1);
    let lineage = pool.as_ref().map(|_| next_child_lineage());
    let _lineage_guard = LineageGuard::enter(lineage.clone());
    // Start `pending` at 1 for the root `operation` call so spawned tasks cannot drive
    // `pending` to 0 (and touch `done_mu`) before `operation` finishes spawning.
    let state = ScopeState {
        pool,
        lineage,
        pending: AtomicUsize::new(1),
        panic: Mutex::new(None),
        done_mu: Mutex::new(false),
        done_cv: Condvar::new(),
        local_queue: Mutex::new(VecDeque::new()),
    };
    let scope_handle = Scope {
        state: &raw const state,
        _marker: PhantomData,
    };

    let body_res =
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| operation(&scope_handle)));

    if let Some(pool) = state.pool.as_ref() {
        let ancestor_id = state
            .lineage
            .as_ref()
            .expect("pooled scope always carries a task lineage")
            .id;
        if state.pending.fetch_sub(1, Ordering::AcqRel) > 1 {
            let mut last_missed_epoch = 0u64;
            while state.pending.load(Ordering::Acquire) > 0 {
                if let Some(task) = pool.try_pop_descendant_of(ancestor_id, &mut last_missed_epoch)
                {
                    task.execute();
                } else {
                    let guard = state
                        .done_mu
                        .lock()
                        .unwrap_or_else(|poison| poison.into_inner());
                    if !*guard {
                        let _ = state.done_cv.wait_timeout(guard, Duration::from_micros(50));
                    }
                }
            }
            // :StackBarrierUnlock — wait until the final worker sets `*done = true` and
            // releases `done_mu` so no worker can still touch stack-allocated state after return.
            let mut done = state
                .done_mu
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            while !*done {
                done = state
                    .done_cv
                    .wait(done)
                    .unwrap_or_else(|poison| poison.into_inner());
            }
        }
    } else {
        loop {
            let next = state
                .local_queue
                .lock()
                .unwrap_or_else(|poison| poison.into_inner())
                .pop_front();
            match next {
                Some(task) => task.execute(),
                None => break,
            }
        }
    }

    if let Err(payload) = body_res {
        std::panic::resume_unwind(payload);
    }
    if let Some(payload) = state
        .panic
        .lock()
        .unwrap_or_else(|poison| poison.into_inner())
        .take()
    {
        std::panic::resume_unwind(payload);
    }
    body_res.expect("body succeeded")
}

/// Execute `item_count` indexed work items in chunks of `items_per_claim` across the current
/// budget's workers using dynamic work claiming and cooperative helping.
pub(crate) fn execute_indexed<W>(item_count: usize, items_per_claim: usize, run_worker: W)
where
    W: Fn(&AtomicUsize, usize, usize) + Sync,
{
    if item_count == 0 {
        return;
    }
    let items_per_claim = items_per_claim.max(1);
    let Some(pool) = current_pool().filter(|pool| pool.workers > 1) else {
        let next_item_index = AtomicUsize::new(0);
        run_worker(&next_item_index, item_count, items_per_claim);
        return;
    };
    let claim_count = item_count.div_ceil(items_per_claim);
    if claim_count <= 1 {
        let next_item_index = AtomicUsize::new(0);
        run_worker(&next_item_index, item_count, items_per_claim);
        return;
    }

    struct BatchShared<'a, W> {
        next_item_index: AtomicUsize,
        item_count: usize,
        items_per_claim: usize,
        remaining_helpers: AtomicUsize,
        panic: Mutex<Option<Box<dyn Any + Send>>>,
        done_mu: Mutex<bool>,
        done_cv: Condvar,
        run_worker: &'a W,
    }

    unsafe fn run_helper<W: Fn(&AtomicUsize, usize, usize) + Sync>(pointer: *mut ()) {
        // SAFETY: Caller waits until `*done == true` under `done_mu` before returning.
        let shared = unsafe { &*pointer.cast::<BatchShared<'_, W>>() };
        let helper_result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            (shared.run_worker)(
                &shared.next_item_index,
                shared.item_count,
                shared.items_per_claim,
            );
        }));
        if let Err(payload) = helper_result {
            let mut slot = shared
                .panic
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            if slot.is_none() {
                *slot = Some(payload);
            }
            shared
                .next_item_index
                .store(shared.item_count, Ordering::Relaxed);
        }
        if shared.remaining_helpers.fetch_sub(1, Ordering::AcqRel) == 1 {
            let mut done = shared
                .done_mu
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            *done = true;
            shared.done_cv.notify_one();
        }
    }

    let helpers = claim_count.min(pool.worker_count()) - 1;
    let shared = BatchShared {
        next_item_index: AtomicUsize::new(0),
        item_count,
        items_per_claim,
        remaining_helpers: AtomicUsize::new(helpers),
        panic: Mutex::new(None),
        done_mu: Mutex::new(false),
        done_cv: Condvar::new(),
        run_worker: &run_worker,
    };
    let lineage = next_child_lineage();
    let _lineage_guard = LineageGuard::enter(Some(Arc::clone(&lineage)));
    let shared_pointer = (&raw const shared).cast_mut().cast::<()>();
    pool.push_many(helpers, || Task {
        run: run_helper::<W>,
        data: shared_pointer,
        lineage: Some(Arc::clone(&lineage)),
    });

    let caller_result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        run_worker(&shared.next_item_index, item_count, items_per_claim);
    }));
    if caller_result.is_err() {
        shared.next_item_index.store(item_count, Ordering::Relaxed);
    }

    let mut last_missed_epoch = 0u64;
    while shared.remaining_helpers.load(Ordering::Acquire) > 0 {
        if let Some(task) = pool.try_pop_descendant_of(lineage.id, &mut last_missed_epoch) {
            task.execute();
        } else {
            let guard = shared
                .done_mu
                .lock()
                .unwrap_or_else(|poison| poison.into_inner());
            if !*guard {
                let _ = shared
                    .done_cv
                    .wait_timeout(guard, Duration::from_micros(50));
            }
        }
    }
    // :StackBarrierUnlock
    let mut done = shared
        .done_mu
        .lock()
        .unwrap_or_else(|poison| poison.into_inner());
    while !*done {
        done = shared
            .done_cv
            .wait(done)
            .unwrap_or_else(|poison| poison.into_inner());
    }

    if let Err(payload) = caller_result {
        std::panic::resume_unwind(payload);
    }
    if let Some(payload) = shared
        .panic
        .lock()
        .unwrap_or_else(|poison| poison.into_inner())
        .take()
    {
        std::panic::resume_unwind(payload);
    }
}

#[cfg(test)]
mod tests {
    use super::prelude::*;
    use super::*;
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

    #[test]
    fn nested_parallelism_join_and_scope_complete_without_deadlock() {
        let budget = ExecutionBudget::with_workers(4).unwrap();
        let total: usize = budget.run(|| {
            let (left, right) = join(
                || {
                    (0..32usize)
                        .into_par_iter()
                        .map(|outer_index| {
                            (0..16usize)
                                .into_par_iter()
                                .map(|inner_index| outer_index * 16 + inner_index)
                                .collect::<Vec<_>>()
                                .into_iter()
                                .sum::<usize>()
                        })
                        .sum::<usize>()
                },
                || {
                    let sum = AtomicUsize::new(0);
                    let sum_ref = &sum;
                    scope(|worker_scope| {
                        for task_index in 0..16usize {
                            worker_scope.spawn(move |inner| {
                                inner.spawn(move |_| {
                                    sum_ref.fetch_add(task_index, Ordering::Relaxed);
                                });
                            });
                        }
                    });
                    sum.load(Ordering::Relaxed)
                },
            );
            left + right
        });
        let expected_left: usize = (0..512).sum();
        let expected_right: usize = (0..16).sum();
        assert_eq!(total, expected_left + expected_right);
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

    #[test]
    fn try_collect_and_map_init_preserve_order_and_errors() {
        let budget = ExecutionBudget::with_workers(4).unwrap();
        budget.run(|| {
            let data: Vec<usize> = (0..100).collect();
            let doubled: Vec<usize> = data
                .par_iter()
                .with_max_len(1)
                .map_init(|| 2usize, |factor, &value| value * *factor)
                .collect();
            assert_eq!(doubled, (0..100).map(|value| value * 2).collect::<Vec<_>>());

            let collected_result: Result<Vec<usize>, usize> = (0..50usize)
                .into_par_iter()
                .map(|value| {
                    if value == 17 || value == 33 {
                        Err(value)
                    } else {
                        Ok(value)
                    }
                })
                .collect();
            assert_eq!(collected_result, Err(17));
        });
    }

    #[test]
    fn repeated_short_batches_and_scopes_keep_stack_barriers_alive_until_final_unlock() {
        let budget = ExecutionBudget::with_workers(6).unwrap();
        budget.run(|| {
            for round in 0..4_000usize {
                let items = [round, round + 1, round + 2, round + 3];
                let sum: usize = items.par_iter().map(|&value| value).sum();
                assert_eq!(sum, round * 4 + 6);

                let scoped_task_sum = AtomicUsize::new(0);
                scope(|task_scope| {
                    for task_value in 1..=4usize {
                        let shared_task_sum = &scoped_task_sum;
                        task_scope.spawn(move |_| {
                            shared_task_sum.fetch_add(task_value, Ordering::Relaxed);
                        });
                    }
                });
                assert_eq!(scoped_task_sum.load(Ordering::Relaxed), 10);
            }
        });
    }

    #[test]
    fn chunks_mut_filter_flat_map_and_min_len_step_propagation() {
        let budget = ExecutionBudget::with_workers(4).unwrap();
        budget.run(|| {
            let mut chunked_values: Vec<usize> = (0..17).collect();
            chunked_values.par_chunks_mut(5).for_each(|chunk| {
                for item in chunk {
                    *item *= 3;
                }
            });
            assert_eq!(
                chunked_values,
                (0..17).map(|value| value * 3).collect::<Vec<_>>()
            );

            let evens: Vec<usize> = (0..64usize)
                .into_par_iter()
                .with_min_len(16)
                .filter(|x| x % 2 == 0)
                .collect();
            assert_eq!(evens, (0..64).filter(|x| x % 2 == 0).collect::<Vec<_>>());

            let mapped: Vec<usize> = (0..32usize)
                .into_par_iter()
                .filter_map(|x| (x % 3 == 0).then_some(x + 1))
                .collect();
            assert_eq!(
                mapped,
                (0..32)
                    .filter_map(|x| (x % 3 == 0).then_some(x + 1))
                    .collect::<Vec<_>>()
            );

            let flattened: Vec<usize> = (0..8usize)
                .into_par_iter()
                .flat_map(|x| vec![x, x * 10])
                .collect();
            assert_eq!(
                flattened,
                (0..8).flat_map(|x| [x, x * 10]).collect::<Vec<_>>()
            );

            let mut target = Vec::new();
            (0..10usize)
                .into_par_iter()
                .map(|x| x * x)
                .collect_into_vec(&mut target);
            assert_eq!(target, (0..10).map(|x| x * x).collect::<Vec<_>>());
        });
    }

    #[test]
    fn try_for_each_find_map_first_and_direct_combinator_for_each() {
        let budget = ExecutionBudget::with_workers(4).unwrap();
        budget.run(|| {
            assert_eq!(
                (0..0usize).into_par_iter().try_for_each(|_| Err(1usize)),
                Ok(())
            );
            let ok_sum = AtomicUsize::new(0);
            let ok_result: Result<(), usize> = (1..33usize).into_par_iter().try_for_each(|value| {
                ok_sum.fetch_add(value, Ordering::Relaxed);
                Ok(())
            });
            assert_eq!(ok_result, Ok(()));
            assert_eq!(ok_sum.load(Ordering::Relaxed), (1..33usize).sum());

            let single_err: Result<(), usize> = (0..64usize)
                .into_par_iter()
                .try_for_each(|value| if value == 19 { Err(value) } else { Ok(()) });
            assert_eq!(single_err, Err(19));

            assert_eq!((0..0usize).into_par_iter().find_map_first(Some), None);
            assert_eq!(
                (0..128usize)
                    .into_par_iter()
                    .find_map_first(|value| (value >= 37 && value % 7 == 0).then_some(value * 10)),
                Some(420)
            );
            assert_eq!(
                (0..64usize).into_par_iter().find_first(|&value| value > 50),
                Some(51)
            );
            assert!((0..64usize).into_par_iter().any(|value| value == 63));
            assert!((0..64usize).into_par_iter().all(|value| value < 64));
            assert!(!(0..64usize).into_par_iter().all(|value| value < 30));

            let filter_sum = AtomicUsize::new(0);
            (0..64usize)
                .into_par_iter()
                .filter(|value| value % 2 == 0)
                .for_each(|value| {
                    filter_sum.fetch_add(value, Ordering::Relaxed);
                });
            assert_eq!(
                filter_sum.load(Ordering::Relaxed),
                (0..64usize).filter(|value| value % 2 == 0).sum()
            );

            let filter_map_sum = AtomicUsize::new(0);
            (0..40usize)
                .into_par_iter()
                .filter_map(|value| (value % 5 == 0).then_some(value + 3))
                .for_each(|value| {
                    filter_map_sum.fetch_add(value, Ordering::Relaxed);
                });
            assert_eq!(
                filter_map_sum.load(Ordering::Relaxed),
                (0..40usize)
                    .filter_map(|value| (value % 5 == 0).then_some(value + 3))
                    .sum()
            );

            let flat_map_sum = AtomicUsize::new(0);
            (0..12usize)
                .into_par_iter()
                .flat_map(|value| vec![value, value * 2])
                .for_each(|value| {
                    flat_map_sum.fetch_add(value, Ordering::Relaxed);
                });
            assert_eq!(
                flat_map_sum.load(Ordering::Relaxed),
                (0..12usize).flat_map(|value| [value, value * 2]).sum()
            );

            let source_values: Vec<usize> = (10..26).collect();
            let copied_indexed: Vec<(usize, usize)> =
                source_values.par_iter().copied().enumerate().collect();
            assert_eq!(
                copied_indexed,
                (10..26usize).enumerate().collect::<Vec<_>>()
            );

            let cloned_mapped: Vec<usize> = source_values
                .par_iter()
                .cloned()
                .map(|value| value + 1)
                .collect();
            assert_eq!(cloned_mapped, (11..27usize).collect::<Vec<_>>());

            let zipped = (0..16usize)
                .into_par_iter()
                .with_min_len(4)
                .zip((100..116usize).into_par_iter().with_min_len(8));
            assert_eq!(zipped.chunk_step(), 8);
            let zipped_pairs: Vec<(usize, usize)> = zipped.collect();
            assert_eq!(
                zipped_pairs,
                (0..16usize).zip(100..116usize).collect::<Vec<_>>()
            );
        });
    }

    #[test]
    fn nested_parallel_once_lock_and_mutex_initializers_never_reenter_outer_work() {
        use std::sync::OnceLock;

        for worker_count in [3usize, 4usize] {
            let budget = ExecutionBudget::with_workers(worker_count).unwrap();
            budget.run(|| {
                for round in 0..48usize {
                    let shared_table: OnceLock<Vec<usize>> = OnceLock::new();
                    let nested_sidecar: OnceLock<usize> = OnceLock::new();
                    let join_cache: OnceLock<(usize, usize)> = OnceLock::new();
                    let scope_cache: OnceLock<usize> = OnceLock::new();
                    let guarded_total = Mutex::new(0usize);

                    let (_, outer_results) = join(
                        || {
                            thread::yield_now();
                            round
                        },
                        || {
                            (0..16usize)
                                .into_par_iter()
                                .with_max_len(1)
                                .map(|outer_index| {
                                    let table = shared_table.get_or_init(|| {
                                        (0..12usize)
                                            .into_par_iter()
                                            .with_max_len(1)
                                            .map(|inner_index| {
                                                thread::yield_now();
                                                let sidecar_value =
                                                    *nested_sidecar.get_or_init(|| {
                                                        let (left, right) = join(
                                                            || {
                                                                (0..8usize)
                                                                    .into_par_iter()
                                                                    .with_max_len(1)
                                                                    .map(|slot| slot + 1)
                                                                    .sum::<usize>()
                                                            },
                                                            || {
                                                                thread::yield_now();
                                                                7usize
                                                            },
                                                        );
                                                        left + right
                                                    });
                                                inner_index + sidecar_value
                                            })
                                            .collect::<Vec<_>>()
                                    });
                                    let &(left_sum, right_sum) = join_cache.get_or_init(|| {
                                        join(
                                            || {
                                                thread::yield_now();
                                                (0..6usize)
                                                    .into_par_iter()
                                                    .with_max_len(1)
                                                    .sum::<usize>()
                                            },
                                            || {
                                                thread::yield_now();
                                                (6..12usize)
                                                    .into_par_iter()
                                                    .with_max_len(1)
                                                    .sum::<usize>()
                                            },
                                        )
                                    });
                                    let scoped_sum = *scope_cache.get_or_init(|| {
                                        let accumulator = AtomicUsize::new(0);
                                        let accumulator_ref = &accumulator;
                                        scope(|inner_scope| {
                                            for value in 1..=8usize {
                                                inner_scope.spawn(move |_| {
                                                    thread::yield_now();
                                                    accumulator_ref
                                                        .fetch_add(value, Ordering::Relaxed);
                                                });
                                            }
                                        });
                                        accumulator.load(Ordering::Relaxed)
                                    });
                                    if outer_index % 4 == 0 {
                                        let mut total_guard = guarded_total
                                            .lock()
                                            .unwrap_or_else(|poisoned| poisoned.into_inner());
                                        let partial: usize = (0..6usize)
                                            .into_par_iter()
                                            .with_max_len(1)
                                            .map(|offset| {
                                                thread::yield_now();
                                                offset + 1
                                            })
                                            .sum();
                                        *total_guard += partial;
                                    }
                                    table[outer_index % table.len()]
                                        + left_sum
                                        + right_sum
                                        + scoped_sum
                                })
                                .collect::<Vec<_>>()
                        },
                    );
                    assert_eq!(outer_results.len(), 16);
                    assert_eq!(
                        *guarded_total
                            .lock()
                            .unwrap_or_else(|poisoned| poisoned.into_inner()),
                        4 * (1..=6usize).sum::<usize>()
                    );
                }
            });
        }
    }

    #[test]
    fn ancestor_join_cooperatively_helps_descendant_parallel_work() {
        let budget = ExecutionBudget::with_workers(2).unwrap();
        let distinct_workers = budget.run(|| {
            let right_started = AtomicBool::new(false);
            let (_, worker_names) = join(
                || {
                    // Wait briefly so the second worker claims `oper_b` and pushes
                    // descendant `par_iter` tasks onto the pool.
                    for _ in 0..200 {
                        if right_started.load(Ordering::Acquire) {
                            break;
                        }
                        thread::yield_now();
                    }
                },
                || {
                    right_started.store(true, Ordering::Release);
                    (0..16usize)
                        .into_par_iter()
                        .with_max_len(1)
                        .map(|_| {
                            thread::sleep(Duration::from_millis(2));
                            thread::current().name().map(str::to_owned)
                        })
                        .collect::<Vec<_>>()
                },
            );
            let mut names = worker_names;
            names.sort_unstable();
            names.dedup();
            names.len()
        });
        assert_eq!(
            distinct_workers, 2,
            "ancestor join worker should cooperatively help descendant par_iter tasks"
        );
    }
}

#[test]
fn only_accepted_trial_events_join_existing_counts() {
    let pool = ExecutionBudget::with_workers(2).unwrap();
    pool.run(|| {
        assert!(!event_report_enabled());
        let report = begin_event_report().unwrap();
        assert!(event_report_enabled());
        record_event(1, format_args!("retained"));
        let guard = begin_experiment(Arc::new(42u32)).unwrap();
        let (_, accepted) = guard.capture_events(|| {
            join(
                || record_event(1, format_args!("retained")),
                || record_event(1, format_args!("retained")),
            )
        });
        record_event(2, format_args!("ordinary"));
        guard.publish();
        guard.publish_events(accepted);
        drop(guard);
        let events = report.counts();
        assert_eq!(events.len(), 1);
        drop(report);
        assert!(!event_report_enabled());
        assert_eq!(events[&(1, "retained")], 3);
    });
}

#[test]
fn experiment_is_pool_scoped_and_reports_only_published_events() {
    let pool = ExecutionBudget::with_workers(2).unwrap();
    pool.run(|| {
        let report = begin_event_report().unwrap();
        let guard = begin_experiment(Arc::new(42u32)).unwrap();
        assert!(begin_experiment(Arc::new(0u32)).is_none());
        assert!(guard.attach(Arc::new(1u32)).is_none());
        guard.attach(Arc::new(7u64)).unwrap();
        assert!(guard.attach(Arc::new(3u16)).is_none());
        join(
            || record_event(1, format_args!("trial")),
            || {
                assert_eq!(*experiment::<u32>().unwrap(), 42);
                assert_eq!(*experiment::<u64>().unwrap(), 7);
            },
        );
        guard.publish();
        record_event(2, format_args!("published"));
        drop(guard);
        assert!(experiment::<u32>().is_none());
        assert!(experiment::<u64>().is_none());
        assert_eq!(report.counts().len(), 1);
    });
}
