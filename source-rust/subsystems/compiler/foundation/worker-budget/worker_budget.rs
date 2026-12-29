//! Fixed invocation workers. Indexed work uses disjoint ranges and direct
//! worker mailboxes. Only dynamically spawned tasks use the queue. A scope
//! may help its own descendants while waiting, never unrelated tasks that
//! could re-enter locks held higher on the caller's stack.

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
use std::cell::{RefCell, UnsafeCell};
use std::collections::VecDeque;
use std::fmt;
use std::marker::PhantomData;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::sync::{OnceLock, atomic::AtomicPtr};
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

/// Recycle one arena per range and merge results in input order.
pub fn run_units<T: Sync, A, R: Send>(
    units: &[T],
    workers: usize,
    init: impl Fn() -> A + Sync,
    work: impl Fn(&mut A, usize, &T) -> R + Sync,
) -> Vec<R> {
    let run = |range: std::ops::Range<usize>| {
        let mut arena = init();
        range
            .map(|index| work(&mut arena, index, &units[index]))
            .collect::<Vec<_>>()
    };
    if units.is_empty() {
        return Vec::new();
    }
    if workers <= 1 || units.len() < 4 {
        return run(0..units.len());
    }
    let workers = workers.min(configured_host_workers());
    if workers == 1 {
        return run(0..units.len());
    }
    let mut output = Vec::with_capacity(units.len());
    if on_budget_worker() {
        dispatch(units.len(), 1, workers, run, |part| output.extend(part));
    } else {
        let width = units.len().div_ceil(workers);
        thread::scope(|scope| {
            let handles: Vec<_> = (width..units.len())
                .step_by(width)
                .map(|start| {
                    let run = &run;
                    scope.spawn(move || run(start..(start + width).min(units.len())))
                })
                .collect();
            output.extend(run(0..width));
            for handle in handles {
                output.extend(
                    handle
                        .join()
                        .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
                );
            }
        });
    }
    output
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

struct TaskLineage {
    helper: Mailbox,
    parent: Option<Arc<TaskLineage>>,
}
impl TaskLineage {
    fn is_descendant_of(&self, ancestor: &Self) -> bool {
        std::iter::successors(Some(self), |node| node.parent.as_deref())
            .any(|node| std::ptr::eq(node, ancestor))
    }
}

thread_local! {
    static CURRENT_POOL: RefCell<Option<Arc<PoolState>>> = const { RefCell::new(None) };
    static CURRENT_LINEAGE: RefCell<Option<Arc<TaskLineage>>> = const { RefCell::new(None) };
    static IS_POOL_WORKER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

fn current_lineage() -> Option<Arc<TaskLineage>> {
    CURRENT_LINEAGE.with(|cell| cell.borrow().clone())
}

fn next_child_lineage() -> Arc<TaskLineage> {
    Arc::new(TaskLineage {
        helper: Mailbox::new(thread::current()),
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
    // SAFETY: The caller must join the task before any borrowed data expires.
    unsafe fn borrowed<F: FnOnce() + Send>(
        lineage: Option<Arc<TaskLineage>>,
        operation: F,
    ) -> Self {
        unsafe fn run<F: FnOnce()>(data: *mut ()) {
            // SAFETY: Each queued task is removed and consumed exactly once.
            let operation = unsafe { Box::from_raw(data.cast::<F>()) };
            operation();
        }
        Self {
            run: run::<F>,
            data: Box::into_raw(Box::new(operation)).cast(),
            lineage,
        }
    }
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

#[derive(Default)]
struct Diagnostics {
    context: Option<ExperimentState>,
    events: EventCounts,
    trial: Option<EventCounts>,
    probing: bool,
}

struct ExperimentState {
    primary: SharedState,
    companion: Option<SharedState>,
}

pub fn begin_experiment<T: std::any::Any + Send + Sync>(state: Arc<T>) -> Option<Experiment> {
    let pool = current_pool()?;
    let mut slot = pool.diagnostics();
    if slot.context.is_some() {
        return None;
    }
    slot.context = Some(ExperimentState {
        primary: state,
        companion: None,
    });
    slot.probing = true;
    drop(slot);
    Some(Experiment(pool))
}
pub fn experiment<T: std::any::Any + Send + Sync>() -> Option<Arc<T>> {
    let pool = current_pool()?;
    let slot = pool.diagnostics();
    let state = slot.context.as_ref()?;
    if state.primary.is::<T>() {
        state.primary.clone().downcast().ok()
    } else {
        state.companion.as_ref()?.clone().downcast().ok()
    }
}
impl Experiment {
    /// Bind a second stage to this same trial. Both states expire together.
    pub fn attach<T: std::any::Any + Send + Sync>(&self, state: Arc<T>) -> Option<()> {
        let mut slot = self.0.diagnostics();
        let context = slot.context.as_mut()?;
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
        self.0.diagnostics().trial = Some(EventCounts::new());
        let result = run();
        let events = self.0.diagnostics().trial.take().unwrap();
        (result, events)
    }

    pub fn publish_events(&self, captured: EventCounts) {
        self.0.diagnostics().events.merge(captured);
    }

    pub fn publish(&self) {
        self.0.diagnostics().probing = false;
    }
}
impl Drop for Experiment {
    fn drop(&mut self) {
        let mut state = self.0.diagnostics();
        state.trial = None;
        state.probing = false;
        let context = state.context.take();
        drop(state);
        drop(context);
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
        std::mem::take(&mut self.0.diagnostics().events)
    }
}

impl Drop for EventReport {
    fn drop(&mut self) {
        self.0.diagnostics().events.clear();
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
            let mut state = pool.diagnostics();
            if !state.probing {
                state.events.add((id, message), 1);
            } else if let Some(trial) = &mut state.trial {
                trial.add((id, message), 1);
            }
        }
    });
}

static PHASE_PURGE_HOOK: OnceLock<fn()> = OnceLock::new();
static THREAD_LOCAL_PURGE_HOOKS: Mutex<Vec<fn()>> = Mutex::new(Vec::new());

/// Register the process-wide allocator collection hook invoked once per
/// compiler phase transition (`Build -> Psi`, `Psi -> Native`).
pub fn register_phase_purge_hook(hook: fn()) {
    let _ = PHASE_PURGE_HOOK.set(hook);
}

/// Register a per-thread scratch drain callback invoked on every worker thread
/// and the calling thread immediately before allocator collection at phase
/// transitions.
pub fn register_thread_local_purge_hook(hook: fn()) {
    if let Ok(mut hooks) = THREAD_LOCAL_PURGE_HOOKS.lock()
        && !hooks.contains(&hook)
    {
        hooks.push(hook);
    }
}

fn run_thread_local_purge_and_collect(collect: fn()) {
    if let Ok(hooks) = THREAD_LOCAL_PURGE_HOOKS.lock() {
        for &drain in hooks.iter() {
            drain();
        }
    }
    collect();
}

/// Drain thread-local scratch pools and return freed allocator pages on the
/// calling thread only, with zero cross-thread barrier.
pub fn purge_current_thread() {
    let Some(&hook) = PHASE_PURGE_HOOK.get() else {
        return;
    };
    run_thread_local_purge_and_collect(hook);
}

/// Return freed allocator pages to the OS at a major compiler phase boundary
/// (`Build -> Psi`, `Psi -> Native`) without triggering steady-state page
/// faults inside stages.
pub fn purge_phase_memory() {
    let Some(&hook) = PHASE_PURGE_HOOK.get() else {
        return;
    };
    if let Some(pool) = current_pool() {
        let on_worker = IS_POOL_WORKER.get();
        let expected_workers = if on_worker {
            pool.workers.saturating_sub(1)
        } else {
            pool.workers
        };
        if expected_workers > 0 {
            let target_completed = pool.purge_completed.load(Ordering::Acquire) + expected_workers;
            pool.purge_epoch.fetch_add(1, Ordering::SeqCst);
            pool.wake();
            run_thread_local_purge_and_collect(hook);
            let deadline = std::time::Instant::now() + Duration::from_millis(500);
            let mut wait_step = 0u32;
            while pool.purge_completed.load(Ordering::Acquire) < target_completed {
                if wait_step < 256 {
                    std::hint::spin_loop();
                } else if wait_step < 272 {
                    thread::yield_now();
                } else {
                    if std::time::Instant::now() >= deadline {
                        break;
                    }
                    thread::sleep(Duration::from_micros(200));
                }
                wait_step = wait_step.saturating_add(1);
            }
        }
    }
    // Collect on the calling thread after sibling workers drain thread-local
    // scratch pools and return their segments so shared arenas purge freed
    // pages in one pass.
    run_thread_local_purge_and_collect(hook);
}

pub(crate) struct PoolState {
    diagnostics: Mutex<Diagnostics>,
    reporting: AtomicBool,
    workers: usize,
    mailboxes: OnceLock<Box<[Mailbox]>>,
    purge_epoch: AtomicUsize,
    purge_completed: AtomicUsize,
    state: Mutex<QueueState>,
}

impl PoolState {
    fn new(workers: usize) -> Self {
        Self {
            workers,
            diagnostics: Mutex::default(),
            reporting: AtomicBool::new(false),
            mailboxes: OnceLock::new(),
            purge_epoch: AtomicUsize::new(0),
            purge_completed: AtomicUsize::new(0),
            state: Mutex::new(QueueState {
                queue: VecDeque::new(),
                shutdown: false,
            }),
        }
    }

    fn diagnostics(&self) -> std::sync::MutexGuard<'_, Diagnostics> {
        self.diagnostics
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
    }

    fn wake(&self) {
        if let Some(workers) = self.mailboxes.get() {
            for mailbox in workers {
                mailbox.worker.unpark();
            }
        }
    }

    fn push_one(&self, task: Task) {
        self.state.lock().unwrap().queue.push_back(task);
        self.wake();
    }

    fn serve(&self, index: usize) {
        let mut local_purge_epoch = self.purge_epoch.load(Ordering::Acquire);
        loop {
            if self
                .mailboxes
                .get()
                .is_some_and(|workers| workers[index].help())
            {
                continue;
            }
            let target_epoch = self.purge_epoch.load(Ordering::Acquire);
            if local_purge_epoch < target_epoch {
                local_purge_epoch = target_epoch;
                if let Some(&hook) = PHASE_PURGE_HOOK.get() {
                    run_thread_local_purge_and_collect(hook);
                }
                self.purge_completed.fetch_add(1, Ordering::Release);
                continue;
            }
            let mut state = self.state.lock().unwrap();
            if let Some(task) = state.queue.pop_front() {
                drop(state);
                task.execute();
            } else if state.shutdown {
                return;
            } else if self.purge_epoch.load(Ordering::Acquire) > local_purge_epoch {
                drop(state);
            } else {
                drop(state);
                thread::park();
            }
        }
    }

    fn help(&self, ancestor: &TaskLineage) -> bool {
        if ancestor.helper.help() {
            return true;
        }
        let mut state = self.state.lock().unwrap();
        let Some(index) = state.queue.iter().rposition(|task| {
            task.lineage
                .as_ref()
                .is_some_and(|node| node.is_descendant_of(ancestor))
        }) else {
            return false;
        };
        let task = state.queue.remove(index).unwrap();
        drop(state);
        task.execute();
        true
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
                    IS_POOL_WORKER.set(true);
                    PoolHandle(Some(worker_pool.clone())).enter(|| worker_pool.serve(index));
                })
                .map_err(|error| {
                    pool.state.lock().unwrap().shutdown = true;
                    for handle in handles.drain(..) {
                        handle.thread().unpark();
                        let _ = handle.join();
                    }
                    WorkerPoolBuildError(error)
                })?;
            handles.push(handle);
        }
        pool.mailboxes.get_or_init(|| {
            handles
                .iter()
                .map(|handle| Mailbox::new(handle.thread().clone()))
                .collect()
        });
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
        let (sender, receiver) = std::sync::mpsc::sync_channel(0);
        // SAFETY: The rendezvous happens after the closure has been consumed.
        self.pool.push_one(unsafe {
            Task::borrowed(None, move || {
                let _ = sender.send(catch_unwind(AssertUnwindSafe(operation)));
            })
        });
        receiver
            .recv()
            .unwrap()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    }
}

impl Drop for ExecutionBudget {
    fn drop(&mut self) {
        self.pool.state.lock().unwrap().shutdown = true;
        self.pool.wake();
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
        // SAFETY: Detached work owns all its inputs.
        pool.push_one(unsafe {
            Task::borrowed(None, move || {
                let _ = catch_unwind(AssertUnwindSafe(operation));
            })
        });
    } else {
        thread::Builder::new()
            .name("omega-detached-worker".to_owned())
            .stack_size(WORKER_STACK_BYTES)
            .spawn(operation)
            .expect("spawn detached worker");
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
    if current_workers() == 1 {
        return (oper_a(), oper_b());
    }
    let mut right = None;
    let left = scope(|tasks| {
        tasks.spawn(|_| right = Some(oper_b()));
        oper_a()
    });
    (left, right.expect("joined right task"))
}

/// Scoped task spawner for DAG-shaped parallel work on the current budget.
pub struct Scope<'scope> {
    state: Arc<ScopeState>,
    marker: PhantomData<fn(&'scope ()) -> &'scope ()>,
}

struct ScopeState {
    pool: Option<Arc<PoolState>>,
    lineage: Arc<TaskLineage>,
    pending: AtomicUsize,
    panic: Mutex<Option<Box<dyn Any + Send>>>,
    local_queue: Mutex<VecDeque<Task>>,
}

impl<'scope> Scope<'scope> {
    /// Spawn a task that borrows data alive for at least `'scope`.
    pub fn spawn<F>(&self, body: F)
    where
        F: FnOnce(&Scope<'scope>) + Send + 'scope,
    {
        let child = Scope {
            state: self.state.clone(),
            marker: PhantomData,
        };
        self.state.pending.fetch_add(1, Ordering::Relaxed);
        // SAFETY: scope waits for all children, including recursive spawns.
        let task = unsafe {
            Task::borrowed(Some(self.state.lineage.clone()), move || {
                let result = catch_unwind(AssertUnwindSafe(|| body(&child)));
                if let Err(panic) = result {
                    child.state.panic.lock().unwrap().get_or_insert(panic);
                }
                if child.state.pending.fetch_sub(1, Ordering::AcqRel) == 1 {
                    child.state.lineage.helper.worker.unpark();
                }
            })
        };
        if let Some(pool) = &self.state.pool {
            pool.push_one(task);
        } else {
            self.state.local_queue.lock().unwrap().push_back(task);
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
    let lineage = next_child_lineage();
    let _guard = LineageGuard::enter(Some(lineage.clone()));
    let state = Arc::new(ScopeState {
        pool: current_pool().filter(|pool| pool.workers > 1),
        lineage,
        pending: AtomicUsize::new(0),
        panic: Mutex::default(),
        local_queue: Mutex::default(),
    });
    let tasks = Scope {
        state: state.clone(),
        marker: PhantomData,
    };
    let result = catch_unwind(AssertUnwindSafe(|| operation(&tasks)));
    while state.pending.load(Ordering::Acquire) != 0 {
        if let Some(pool) = &state.pool {
            if !pool.help(&state.lineage) {
                thread::park_timeout(Duration::from_micros(50));
            }
        } else {
            let task = state.local_queue.lock().unwrap().pop_front().unwrap();
            task.execute();
        }
    }
    let output = result.unwrap_or_else(|panic| std::panic::resume_unwind(panic));
    if let Some(panic) = state.panic.lock().unwrap().take() {
        std::panic::resume_unwind(panic);
    }
    output
}

// Each offer has one consumer. A worker takes the pointer by swapping it out,
// or the publisher retracts that exact pointer and runs the range itself.
// Busy workers never have to accept work to let another batch complete.
#[repr(align(128))]
struct Mailbox {
    worker: thread::Thread,
    offer: AtomicPtr<Run>,
}

type Run = unsafe fn(*mut ());

impl Mailbox {
    fn new(worker: thread::Thread) -> Self {
        Self {
            worker,
            offer: AtomicPtr::default(),
        }
    }

    fn help(&self) -> bool {
        let job = self.offer.swap(std::ptr::null_mut(), Ordering::Acquire);
        if job.is_null() {
            return false;
        }
        // SAFETY: Only the winner owns this job. The publisher joins it before
        // dropping the backing array, including when the range panics.
        unsafe { (*job)(job.cast()) };
        true
    }
}

// The first field is the type-erased entry point. Keep independent writers
// on separate cache lines even on hosts with 128-byte cache lines.
#[repr(C, align(128))]
struct Lane<'a, Work, Output> {
    run: Run,
    work: &'a Work,
    range: std::ops::Range<usize>,
    result: UnsafeCell<Option<thread::Result<Output>>>,
    done: AtomicBool,
}

impl<Work: Fn(std::ops::Range<usize>) -> Output + Sync, Output: Send> Lane<'_, Work, Output> {
    unsafe fn execute(pointer: *mut ()) {
        // SAFETY: repr(C) puts run at offset zero. Only this consumer writes
        // result. Publishing done is its last access to the lane.
        let lane = unsafe { &*pointer.cast::<Self>() };
        let result = catch_unwind(AssertUnwindSafe(|| (lane.work)(lane.range.clone())));
        unsafe { lane.result.get().write(Some(result)) };
        lane.done.store(true, Ordering::Release);
    }
}

fn dispatch<Output: Send, Work: Fn(std::ops::Range<usize>) -> Output + Sync>(
    len: usize,
    step: usize,
    limit: usize,
    work: Work,
    mut merge: impl FnMut(Output),
) {
    if len == 0 {
        return;
    }
    let count = (len / step.max(1)).min(limit);
    if count <= 1 || current_workers() == 1 {
        merge(work(0..len));
        return;
    }
    let pool = current_pool().expect("multiple workers require a pool");
    let count = count.min(pool.workers);
    let boundary = |index: usize| index * (len / count) + index.min(len % count);
    let lanes: Vec<_> = (1..count)
        .map(|index| {
            (
                Lane {
                    run: Lane::<Work, Output>::execute,
                    work: &work,
                    range: boundary(index)..boundary(index + 1),
                    result: UnsafeCell::new(None),
                    done: AtomicBool::new(false),
                },
                std::cell::Cell::new(None),
            )
        })
        .collect();
    let owner = thread::current().id();
    let lineage = current_lineage();
    let ancestor = lineage.as_ref().map(|node| &node.helper);
    let workers = pool.mailboxes.get().expect("pool initialized");
    let mut helpers = ancestor
        .into_iter()
        .chain(workers.iter().filter(|worker| {
            ancestor.is_none_or(|parent| parent.worker.id() != worker.worker.id())
        }))
        .filter(|mailbox| mailbox.worker.id() != owner);
    for (lane, target) in &lanes {
        let pointer = std::ptr::from_ref(lane).cast_mut().cast::<Run>();
        for mailbox in helpers.by_ref() {
            if mailbox
                .offer
                .compare_exchange(
                    std::ptr::null_mut(),
                    pointer,
                    Ordering::Release,
                    Ordering::Relaxed,
                )
                .is_ok()
            {
                target.set(Some(mailbox));
                mailbox.worker.unpark();
                break;
            }
        }
    }
    let first = catch_unwind(AssertUnwindSafe(|| work(0..boundary(1))));
    // Retract outstanding offers before waiting on anyone. This matters
    // when a nested batch runs under a caller's OnceLock initializer.
    for (lane, target) in &lanes {
        let pointer = std::ptr::from_ref(lane).cast_mut().cast::<Run>();
        if target.get().is_none_or(|mailbox: &Mailbox| {
            mailbox
                .offer
                .compare_exchange(
                    pointer,
                    std::ptr::null_mut(),
                    Ordering::Relaxed,
                    Ordering::Relaxed,
                )
                .is_ok()
        }) {
            // SAFETY: The offer was never accepted and can no longer be taken.
            unsafe { (lane.run)(pointer.cast()) };
        }
    }
    for (lane, _) in &lanes {
        while !lane.done.load(Ordering::Acquire) {
            thread::yield_now();
        }
    }
    // All borrows have ended before a panic or a user-defined drop can escape.
    merge(first.unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
    for (lane, _) in lanes {
        merge(
            lane.result
                .into_inner()
                .unwrap()
                .unwrap_or_else(|panic| std::panic::resume_unwind(panic)),
        );
    }
}

fn execute_indexed(len: usize, step: usize, work: impl Fn(std::ops::Range<usize>) + Sync) {
    dispatch(len, step, usize::MAX, work, |()| {});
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
        assert_eq!(
            budget.run(|| descend(96)),
            (0..=96).map(|depth| depth % 256).sum()
        );
        assert_eq!(
            within_budget(|| descend(96)),
            (0..=96).map(|depth| depth % 256).sum()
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
                .filter(|input_value| input_value % 2 == 0)
                .collect();
            assert_eq!(
                evens,
                (0..64)
                    .filter(|input_value| input_value % 2 == 0)
                    .collect::<Vec<_>>()
            );

            let mapped: Vec<usize> = (0..32usize)
                .into_par_iter()
                .filter_map(|input_value| (input_value % 3 == 0).then_some(input_value + 1))
                .collect();
            assert_eq!(
                mapped,
                (0..32)
                    .filter_map(|input_value| (input_value % 3 == 0).then_some(input_value + 1))
                    .collect::<Vec<_>>()
            );

            let flattened: Vec<usize> = (0..8usize)
                .into_par_iter()
                .flat_map(|input_value| vec![input_value, input_value * 10])
                .collect();
            assert_eq!(
                flattened,
                (0..8)
                    .flat_map(|input_value| [input_value, input_value * 10])
                    .collect::<Vec<_>>()
            );

            let mut target = Vec::new();
            (0..10usize)
                .into_par_iter()
                .map(|input_value| input_value * input_value)
                .collect_into_vec(&mut target);
            assert_eq!(
                target,
                (0..10)
                    .map(|input_value| input_value * input_value)
                    .collect::<Vec<_>>()
            );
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
