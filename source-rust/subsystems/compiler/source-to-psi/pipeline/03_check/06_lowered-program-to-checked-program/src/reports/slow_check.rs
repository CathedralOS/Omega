// Watches in-flight Stage 06 closure phases and per-machine checks on a background thread when `--timings` or `OMEGA_SLOW_CHECK_MS` is active, printing live stall lines and a top-5 summary to stderr.

use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, Weak};
use std::time::{Duration, Instant};

use semantic_vocabulary::MachineId;
use terminal_check_tables::program::Elaboration;

/// Default threshold in milliseconds when `--timings` is enabled and
/// `OMEGA_SLOW_CHECK_MS` is unset.
pub(crate) const DEFAULT_SLOW_CHECK_MS: u64 = 5_000;

/// Number of active timed `judge_publication` invocations in this process.
static TIMINGS_ACTIVE: AtomicUsize = AtomicUsize::new(0);

#[cfg(feature = "publication-profile")]
pub(super) fn timed() -> bool {
    TIMINGS_ACTIVE.load(Ordering::Acquire) > 0
}

struct TimingsScopeGuard {
    active: bool,
}

impl Drop for TimingsScopeGuard {
    fn drop(&mut self) {
        if self.active {
            TIMINGS_ACTIVE.fetch_sub(1, Ordering::AcqRel);
        }
    }
}

/// Enables default slow-check diagnostics for the duration of `work` when
/// `enabled` is true (typically tied to `--timings`).
pub fn with_slow_check_timings<T>(enabled: bool, work: impl FnOnce() -> T) -> T {
    if enabled {
        TIMINGS_ACTIVE.fetch_add(1, Ordering::AcqRel);
    }
    let _guard = TimingsScopeGuard { active: enabled };
    #[cfg(feature = "publication-profile")]
    if enabled {
        return super::profile::measure(work);
    }
    work()
}

/// Resolves the active slow-check threshold in milliseconds, if enabled.
pub(crate) fn effective_threshold_ms() -> Option<u64> {
    if let Ok(raw) = std::env::var("OMEGA_SLOW_CHECK_MS") {
        let trimmed = raw.trim();
        if let Ok(ms) = trimmed.parse::<u64>() {
            return (ms > 0).then_some(ms);
        }
    }
    (TIMINGS_ACTIVE.load(Ordering::Acquire) > 0).then_some(DEFAULT_SLOW_CHECK_MS)
}

#[derive(Clone, Debug)]
struct MachineMeta {
    name: Arc<str>,
    blocks: usize,
    ops: usize,
    obligations: usize,
}

#[derive(Clone, Debug)]
struct InFlightMachine {
    token: u64,
    phase: &'static str,
    subphase: &'static str,
    machine: MachineId,
    started: Instant,
    obligations: usize,
    knowledge: usize,
    last_reported: Option<Instant>,
}

#[derive(Clone, Debug)]
struct CompletedMachine {
    phase: &'static str,
    machine: MachineId,
    elapsed_ms: u64,
    obligations: usize,
    knowledge: usize,
}

struct ActiveState {
    finished: bool,      // A watcher snapshot may outlive its registration.
    next_token: u64,     // Monotonic non-zero token identifying each `MachineGuard` in `in_flight`.
    phase: &'static str, // Active top-level closure phase name.
    phase_started: Instant,
    phase_last_reported: Option<Instant>, // Rate-limits repeat in-flight phase lines to once per `threshold`.
    in_flight: Vec<InFlightMachine>, // Machines currently executing under a live `MachineGuard`.
    completed: Vec<CompletedMachine>, // All finished machines for the drop-time top-5 summary.
}

struct MonitorInner {
    threshold: Duration, // Minimum duration (>= 1 ms) before reporting; also bounds `watch_loop` poll cadence.
    closure_started: Instant,
    machines: Vec<MachineMeta>, // Dense 0-based metadata table indexed by `MachineId.get() - 1`.
    state: Mutex<ActiveState>,
}

impl MonitorInner {
    fn meta(&self, id: MachineId) -> Option<&MachineMeta> {
        usize::try_from(id.get().checked_sub(1)?)
            .ok()
            .and_then(|machine_index| self.machines.get(machine_index))
    }

    fn format_machine(&self, id: MachineId) -> String {
        match self.meta(id) {
            Some(meta) if !meta.name.is_empty() => format!("#{} ({})", id.get(), meta.name),
            _ => format!("#{}", id.get()),
        }
    }

    fn format_stats(&self, id: MachineId, obligations: usize, knowledge: usize) -> String {
        let (blocks, ops, default_obligations) = self
            .meta(id)
            .map_or((0, 0, 0), |meta| (meta.blocks, meta.ops, meta.obligations));
        let obligations = if obligations > 0 {
            obligations
        } else {
            default_obligations
        };
        if knowledge > 0 {
            format!("blocks={blocks} ops={ops} obligations={obligations} knowledge={knowledge}")
        } else {
            format!("blocks={blocks} ops={ops} obligations={obligations}")
        }
    }
}

/// Cloneable handle passed to internal checking phases. Cheap (`None`) when
/// slow-check reporting is disabled.
#[derive(Clone, Default)]
pub(crate) struct SlowCheckMonitor {
    inner: Option<Arc<MonitorInner>>,
}

/// One registration per active closure. A shared watcher keeps short checks
/// from spawning and joining an OS thread for every dependency.
pub(crate) struct ClosureMonitor {
    handle: SlowCheckMonitor,
}

impl ClosureMonitor {
    pub(crate) fn start(elaboration: &Elaboration) -> Self {
        let Some(threshold_ms) = effective_threshold_ms() else {
            return Self {
                handle: SlowCheckMonitor::default(),
            };
        };
        Self::start_with_threshold_ms(elaboration, threshold_ms)
    }

    pub(crate) fn start_with_threshold_ms(elaboration: &Elaboration, threshold_ms: u64) -> Self {
        let mut machines = Vec::with_capacity(elaboration.module.machines.len());
        for machine in &elaboration.module.machines {
            let name = elaboration
                .names
                .get(machine.id)
                .map(|names| Arc::<str>::from(names.machine.as_ref()))
                .unwrap_or_else(|| Arc::from(""));
            let blocks = machine.blocks.len();
            let ops = machine
                .blocks
                .iter()
                .map(|block| block.operations.len())
                .sum();
            let obligations = elaboration
                .tables
                .machines
                .get(machine.id)
                .map_or(0, |tables| tables.obligations.len());
            machines.push(MachineMeta {
                name,
                blocks,
                ops,
                obligations,
            });
        }
        Self::start_with_machines(machines, threshold_ms)
    }

    fn start_with_machines(machines: Vec<MachineMeta>, threshold_ms: u64) -> Self {
        let now = Instant::now();
        let inner = Arc::new(MonitorInner {
            threshold: Duration::from_millis(threshold_ms.max(1)),
            closure_started: now,
            machines,
            state: Mutex::new(ActiveState {
                finished: false,
                next_token: 1,
                phase: "examine",
                phase_started: now,
                phase_last_reported: None,
                in_flight: Vec::new(),
                completed: Vec::new(),
            }),
        });
        register(&inner);
        Self {
            handle: SlowCheckMonitor { inner: Some(inner) },
        }
    }

    pub(crate) fn handle(&self) -> &SlowCheckMonitor {
        &self.handle
    }
}

fn select_top_slowest(completed: &[CompletedMachine], limit: usize) -> Vec<CompletedMachine> {
    if limit == 0 || completed.is_empty() {
        return Vec::new();
    }
    let comes_before = |first: &CompletedMachine, second: &CompletedMachine| {
        second
            .elapsed_ms
            .cmp(&first.elapsed_ms)
            .then_with(|| first.machine.cmp(&second.machine))
    };
    let mut top: Vec<CompletedMachine> = Vec::with_capacity(limit.min(completed.len()));
    for entry in completed {
        if top.len() < limit {
            let insert_at = top
                .binary_search_by(|existing| comes_before(existing, entry))
                .unwrap_or_else(|index| index);
            top.insert(insert_at, entry.clone());
        } else if let Some(worst) = top.last()
            && comes_before(entry, worst).is_lt()
        {
            let insert_at = top
                .binary_search_by(|existing| comes_before(existing, entry))
                .unwrap_or_else(|index| index);
            top.pop();
            top.insert(insert_at, entry.clone());
        }
    }
    top
}

impl Drop for ClosureMonitor {
    fn drop(&mut self) {
        if let Some(inner) = &self.handle.inner {
            let mut summary: Option<(u64, Vec<CompletedMachine>)> = None;
            if let Ok(mut state) = inner.state.lock() {
                state.finished = true;
                let total = inner.closure_started.elapsed();
                if total >= inner.threshold && !state.completed.is_empty() {
                    let top = select_top_slowest(&state.completed, 5);
                    summary = Some((elapsed_ms(total), top));
                }
            }
            if let Ok(mut registry) = WATCHERS.lock() {
                registry
                    .active
                    .retain(|entry| entry.as_ptr() != Arc::as_ptr(inner));
            }
            if let Some((total_ms, top)) = summary {
                let mut stderr = std::io::stderr().lock();
                let _ = writeln!(
                    stderr,
                    "[psi-06 slow] closure summary total={total_ms} ms machines={} top_slowest:",
                    inner.machines.len()
                );
                for entry in top {
                    let label = inner.format_machine(entry.machine);
                    let stats =
                        inner.format_stats(entry.machine, entry.obligations, entry.knowledge);
                    let _ = writeln!(
                        stderr,
                        "[psi-06 slow]   {:>7} ms phase={} machine={} {}",
                        entry.elapsed_ms, entry.phase, label, stats
                    );
                }
                let _ = stderr.flush();
            }
        }
    }
}

impl SlowCheckMonitor {
    pub(crate) fn disabled() -> Self {
        Self { inner: None }
    }

    /// Marks the active closure phase and reports if it finishes past threshold.
    pub(crate) fn phase(&self, phase: &'static str) -> PhaseGuard<'_> {
        let Some(inner) = &self.inner else {
            return PhaseGuard {
                inner: None,
                phase,
                prev_phase: phase,
                started: None,
            };
        };
        let now = Instant::now();
        let prev_phase = if let Ok(mut state) = inner.state.lock() {
            let prev = state.phase;
            state.phase = phase;
            state.phase_started = now;
            state.phase_last_reported = None;
            prev
        } else {
            phase
        };
        PhaseGuard {
            inner: Some(inner),
            phase,
            prev_phase,
            started: Some(now),
        }
    }

    /// Tracks one in-flight machine check under `phase`.
    pub(crate) fn machine(
        &self,
        phase: &'static str,
        machine: MachineId,
        obligations: usize,
        knowledge: usize,
    ) -> MachineGuard {
        let Some(inner) = &self.inner else {
            return MachineGuard {
                #[cfg(feature = "publication-profile")]
                sample: None,
                inner: None,
                token: 0,
                phase,
                machine,
                started: None,
                subphase: "",
                subphase_started: None,
                subphase_ms: Vec::new(),
                obligations,
                knowledge,
            };
        };
        let now = Instant::now();
        let token = if let Ok(mut state) = inner.state.lock() {
            let token = state.next_token;
            state.next_token = state.next_token.wrapping_add(1).max(1);
            state.in_flight.push(InFlightMachine {
                token,
                phase,
                subphase: "start",
                machine,
                started: now,
                obligations,
                knowledge,
                last_reported: None,
            });
            token
        } else {
            0
        };
        MachineGuard {
            #[cfg(feature = "publication-profile")]
            sample: None,
            inner: Some(Arc::clone(inner)),
            token,
            phase,
            machine,
            started: Some(now),
            subphase: "",
            subphase_started: Some(now),
            subphase_ms: Vec::new(),
            obligations,
            knowledge,
        }
    }
}

pub(crate) struct PhaseGuard<'a> {
    inner: Option<&'a Arc<MonitorInner>>,
    phase: &'static str,
    prev_phase: &'static str,
    started: Option<Instant>,
}

impl Drop for PhaseGuard<'_> {
    fn drop(&mut self) {
        let Some(inner) = self.inner else {
            return;
        };
        let elapsed = self
            .started
            .as_ref()
            .map_or(Duration::ZERO, Instant::elapsed);
        if let Ok(mut state) = inner.state.lock() {
            state.phase = self.prev_phase;
            state.phase_started = Instant::now();
            state.phase_last_reported = None;
        }
        if elapsed >= inner.threshold {
            let mut stderr = std::io::stderr().lock();
            let _ = writeln!(
                stderr,
                "[psi-06 slow] finished {} ms phase={}",
                elapsed_ms(elapsed),
                self.phase
            );
            let _ = stderr.flush();
        }
    }
}

pub(crate) struct MachineGuard {
    #[cfg(feature = "publication-profile")]
    sample: Option<terminal_semantics::publication_profile::Sample>,
    inner: Option<Arc<MonitorInner>>,
    token: u64,
    phase: &'static str,
    machine: MachineId,
    started: Option<Instant>,
    subphase: &'static str,
    subphase_started: Option<Instant>,
    subphase_ms: Vec<(&'static str, u64)>,
    obligations: usize,
    knowledge: usize,
}

impl MachineGuard {
    /// Updates the current subphase and live knowledge count for this machine.
    pub(crate) fn set_subphase(&mut self, subphase: &'static str, knowledge: usize) {
        #[cfg(feature = "publication-profile")]
        if self.phase == "finish_discharge" {
            self.sample = super::profile::subphase(subphase, self.obligations);
        }
        self.knowledge = knowledge;
        let Some(inner) = &self.inner else {
            return;
        };
        let now = Instant::now();
        if !self.subphase.is_empty()
            && let Some(subphase_started) = self.subphase_started
        {
            let ms = elapsed_ms(now.saturating_duration_since(subphase_started));
            if ms > 0 {
                self.subphase_ms.push((self.subphase, ms));
            }
        }
        self.subphase = subphase;
        self.subphase_started = Some(now);
        if let Ok(mut state) = inner.state.lock()
            && let Some(slot) = state
                .in_flight
                .iter_mut()
                .find(|entry| entry.token == self.token)
        {
            slot.subphase = subphase;
            slot.knowledge = knowledge;
        }
    }

    pub(crate) fn record_final_counts(&mut self, obligations: usize, knowledge: usize) {
        self.obligations = obligations;
        self.knowledge = knowledge;
    }
}

impl Drop for MachineGuard {
    fn drop(&mut self) {
        let Some(inner) = &self.inner else {
            return;
        };
        let elapsed = self
            .started
            .as_ref()
            .map_or(Duration::ZERO, Instant::elapsed);
        let ms = elapsed_ms(elapsed);
        if let Ok(mut state) = inner.state.lock() {
            state.in_flight.retain(|entry| entry.token != self.token);
            state.completed.push(CompletedMachine {
                phase: self.phase,
                machine: self.machine,
                elapsed_ms: ms,
                obligations: self.obligations,
                knowledge: self.knowledge,
            });
        }
        if elapsed >= inner.threshold {
            if !self.subphase.is_empty()
                && let Some(subphase_started) = self.subphase_started
            {
                let last_ms = elapsed_ms(subphase_started.elapsed());
                if last_ms > 0 {
                    self.subphase_ms.push((self.subphase, last_ms));
                }
            }
            let label = inner.format_machine(self.machine);
            let stats = inner.format_stats(self.machine, self.obligations, self.knowledge);
            let mut sub_buf = String::new();
            for (name, sub_ms) in &self.subphase_ms {
                use std::fmt::Write as _;
                let _ = write!(sub_buf, " {name}={sub_ms}ms");
            }
            let mut stderr = std::io::stderr().lock();
            let _ = writeln!(
                stderr,
                "[psi-06 slow] finished {ms} ms phase={} machine={label} {stats}{sub_buf}",
                self.phase
            );
            let _ = stderr.flush();
        }
    }
}

struct Registry {
    running: bool,
    active: Vec<Weak<MonitorInner>>,
}

static WATCHERS: Mutex<Registry> = Mutex::new(Registry {
    running: false,
    active: Vec::new(),
});
static WAKE: Condvar = Condvar::new();

fn register(inner: &Arc<MonitorInner>) {
    let Ok(mut registry) = WATCHERS.lock() else {
        return;
    };
    registry.active.push(Arc::downgrade(inner));
    if !registry.running {
        registry.running = std::thread::Builder::new()
            .name("omega-psi06-slow-watch".to_owned())
            .spawn(watch_loop)
            .is_ok();
    } else if registry.active.len() == 1 {
        WAKE.notify_one();
    }
}

fn watch_loop() {
    let Ok(mut registry) = WATCHERS.lock() else {
        return;
    };
    loop {
        let idle = registry.active.is_empty();
        let interval = if idle {
            Duration::from_secs(5)
        } else {
            Duration::from_millis(250)
        };
        let Ok((guard, timeout)) = WAKE.wait_timeout(registry, interval) else {
            return;
        };
        registry = guard;
        if idle && timeout.timed_out() && registry.active.is_empty() {
            registry.running = false;
            return;
        }
        // Never hold the registry while taking a closure lock or writing stderr.
        let active = registry.active.clone();
        drop(registry);
        for inner in active.iter().filter_map(Weak::upgrade) {
            report_stalls(&inner);
        }
        registry = match WATCHERS.lock() {
            Ok(guard) => guard,
            Err(_) => return,
        };
    }
}

fn report_stalls(inner: &MonitorInner) {
    let Ok(mut state) = inner.state.lock() else {
        return;
    };
    if !state.finished {
        let now = Instant::now();
        let mut lines = Vec::new();
        for entry in &mut state.in_flight {
            let elapsed = now.saturating_duration_since(entry.started);
            let due = !entry
                .last_reported
                .is_some_and(|last| now.saturating_duration_since(last) < inner.threshold);
            if elapsed >= inner.threshold && due {
                entry.last_reported = Some(now);
                let label = inner.format_machine(entry.machine);
                let stats = inner.format_stats(entry.machine, entry.obligations, entry.knowledge);
                lines.push(format!(
                    "[psi-06 slow] in-flight {} ms phase={}/{} machine={label} {stats}",
                    elapsed_ms(elapsed),
                    entry.phase,
                    entry.subphase
                ));
            }
        }
        if lines.is_empty() {
            let elapsed = now.saturating_duration_since(state.phase_started);
            let due = !state
                .phase_last_reported
                .is_some_and(|last| now.saturating_duration_since(last) < inner.threshold);
            if elapsed >= inner.threshold && due {
                state.phase_last_reported = Some(now);
                lines.push(format!(
                    "[psi-06 slow] in-flight {} ms phase={} machines={}",
                    elapsed_ms(elapsed),
                    state.phase,
                    inner.machines.len()
                ));
            }
        }
        if !lines.is_empty() {
            // Release the state lock before locking stderr so worker threads
            // entering or leaving phases never block behind terminal I/O.
            drop(state);
            {
                let mut stderr = std::io::stderr().lock();
                for line in lines {
                    let _ = writeln!(stderr, "{line}");
                }
                let _ = stderr.flush();
            }
        }
    }
}

fn elapsed_ms(duration: Duration) -> u64 {
    u64::try_from(duration.as_millis()).unwrap_or(u64::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn timings_scope_toggles_active_count_across_nesting() {
        let before = TIMINGS_ACTIVE.load(Ordering::Acquire);
        with_slow_check_timings(false, || {
            assert_eq!(TIMINGS_ACTIVE.load(Ordering::Acquire), before);
        });
        with_slow_check_timings(true, || {
            assert_eq!(TIMINGS_ACTIVE.load(Ordering::Acquire), before + 1);
            with_slow_check_timings(true, || {
                assert_eq!(TIMINGS_ACTIVE.load(Ordering::Acquire), before + 2);
            });
            assert_eq!(TIMINGS_ACTIVE.load(Ordering::Acquire), before + 1);
        });
        assert_eq!(TIMINGS_ACTIVE.load(Ordering::Acquire), before);
    }

    #[test]
    fn closure_monitor_tracks_phases_and_machines_cleanly() {
        let monitor = ClosureMonitor::start_with_machines(
            vec![MachineMeta {
                name: Arc::from("demo"),
                blocks: 4,
                ops: 12,
                obligations: 3,
            }],
            60_000,
        );
        let handle = monitor.handle();
        let _phase = handle.phase("finish_discharge");
        let id = MachineId::new(1).expect("nonzero machine id");
        let mut machine = handle.machine("finish_discharge", id, 3, 5);
        machine.set_subphase("check_joins", 7);
        machine.record_final_counts(3, 9);
        drop(machine);
        drop(_phase);
        drop(monitor);
    }

    #[test]
    fn select_top_slowest_keeps_five_slowest_with_machine_id_tie_break() {
        let entry = |id: u64, elapsed_ms: u64| CompletedMachine {
            phase: "finish_discharge",
            machine: MachineId::new(id).expect("nonzero machine id"),
            elapsed_ms,
            obligations: 1,
            knowledge: 1,
        };
        let completed = vec![
            entry(10, 200),
            entry(5, 900),
            entry(2, 900),
            entry(8, 1_500),
            entry(4, 300),
            entry(9, 700),
            entry(1, 500),
        ];
        let top = select_top_slowest(&completed, 5);
        let summary: Vec<(u64, u64)> = top
            .into_iter()
            .map(|row| (row.machine.get(), row.elapsed_ms))
            .collect();
        assert_eq!(
            summary,
            vec![(8, 1_500), (2, 900), (5, 900), (9, 700), (1, 500)]
        );
    }
}
