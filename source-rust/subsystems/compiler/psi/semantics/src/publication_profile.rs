// Developer-only timing and unit counters shared by source and structural checking under the `publication-profile` feature.
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

static ACTIVE: AtomicUsize = AtomicUsize::new(0);

#[derive(Default)]
pub struct Counter {
    calls: AtomicU64, // Number of completed `Sample` / `record` observations.
    units: AtomicU64, // Caller-defined work units accumulated across those calls.
    nanos: AtomicU64, // Sum of wall-clock nanoseconds across all worker threads (not deduplicated).
}

impl Counter {
    pub const fn new() -> Self {
        Self {
            calls: AtomicU64::new(0),
            units: AtomicU64::new(0),
            nanos: AtomicU64::new(0),
        }
    }

    pub(crate) fn record(&self, units: usize, start: Instant) {
        self.nanos
            .fetch_add(start.elapsed().as_nanos() as u64, Relaxed);
        self.units.fetch_add(units as u64, Relaxed);
        self.calls.fetch_add(1, Relaxed);
    }

    pub fn start(&'static self, units: usize) -> Option<Sample> {
        clock().map(|start| Sample {
            counter: self,
            start,
            units,
        })
    }

    pub fn read(&self) -> [u64; 3] {
        [
            self.calls.load(Relaxed),
            self.nanos.load(Relaxed),
            self.units.load(Relaxed),
        ]
    }
}

pub(crate) fn clock() -> Option<Instant> {
    (ACTIVE.load(Relaxed) > 0).then(Instant::now)
}

pub struct Sample {
    counter: &'static Counter,
    start: Instant, // Captured when `ACTIVE > 0`; elapsed time is recorded on drop.
    units: usize,
}

impl Drop for Sample {
    fn drop(&mut self) {
        self.counter.record(self.units, self.start);
    }
}

pub(crate) static DECLARATIONS: Counter = Counter::new();
pub(crate) static ROUTED: Counter = Counter::new();
pub(crate) static PERMISSION_SETUP: Counter = Counter::new();
pub(crate) static CLOSURE: Counter = Counter::new();
pub(crate) static ACCESS_FRAME: Counter = Counter::new();
pub(crate) static ACCESS_RULES: Counter = Counter::new();
pub(crate) static CALLER_SOLVE: Counter = Counter::new();
pub(crate) static CALLER_HIT: Counter = Counter::new();
pub(crate) static HISTORY_FIRST: Counter = Counter::new();
pub(crate) static HISTORY_REBUILD: Counter = Counter::new();
pub(crate) static HISTORY_HIT: Counter = Counter::new();
pub(crate) static HISTORY_BLOCKED: Counter = Counter::new();
pub(crate) static HISTORY_FULL: Counter = Counter::new();
pub(crate) static HISTORY_SAVED: Counter = Counter::new();
pub(crate) static HISTORY_NESTED: Counter = Counter::new();

const COUNTERS: [(&str, &Counter); 15] = [
    ("declarations", &DECLARATIONS),
    ("routed", &ROUTED),
    ("permission_setup", &PERMISSION_SETUP),
    ("closure", &CLOSURE),
    ("access_frame", &ACCESS_FRAME),
    ("access_rules", &ACCESS_RULES),
    ("caller_solve", &CALLER_SOLVE),
    ("caller_hit", &CALLER_HIT),
    ("history_first", &HISTORY_FIRST),
    ("history_rebuild", &HISTORY_REBUILD),
    ("history_hit", &HISTORY_HIT),
    ("history_blocked", &HISTORY_BLOCKED),
    ("history_full", &HISTORY_FULL),
    ("history_save_attempt", &HISTORY_SAVED),
    ("history_nested", &HISTORY_NESTED),
];

struct Scope;

impl Drop for Scope {
    fn drop(&mut self) {
        ACTIVE.fetch_sub(1, Relaxed);
    }
}

/// Measure one timed source judgment, including any parallel workers.
pub fn measure<T>(work: impl FnOnce() -> T) -> T {
    let before = COUNTERS.map(|(_, counter)| counter.read());
    ACTIVE.fetch_add(1, Relaxed);
    let scope = Scope;
    let result = work();
    drop(scope);
    let mut log = std::io::stderr().lock();
    for ((name, counter), start) in COUNTERS.iter().zip(before) {
        let end = counter.read();
        let [calls, worker_ns, units] =
            std::array::from_fn(|index| end[index].wrapping_sub(start[index]));
        if calls > 0 {
            let _ = writeln!(
                log,
                "[psi-06 structural] {name} calls={calls} worker_ns={worker_ns} units={units}"
            );
        }
    }
    result
}
