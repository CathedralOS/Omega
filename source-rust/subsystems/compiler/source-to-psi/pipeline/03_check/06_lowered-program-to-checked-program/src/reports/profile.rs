//! Developer-only work counters. Nested or concurrent scopes can overlap.
use std::io::Write;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::Instant;

pub(crate) struct Counter {
    calls: AtomicU64,
    nanos: AtomicU64,
    units: AtomicU64,
}

impl Counter {
    const fn new() -> Self {
        Self {
            calls: AtomicU64::new(0),
            nanos: AtomicU64::new(0),
            units: AtomicU64::new(0),
        }
    }

    fn read(&self) -> [u64; 3] {
        [
            self.calls.load(Relaxed),
            self.nanos.load(Relaxed),
            self.units.load(Relaxed),
        ]
    }

    pub(crate) fn start(&self, units: usize) -> Option<Sample<'_>> {
        super::slow_check::timed().then(|| Sample {
            counter: self,
            started: Instant::now(),
            units,
        })
    }
}

pub(crate) struct Sample<'counter> {
    counter: &'counter Counter,
    started: Instant,
    units: usize,
}

impl Drop for Sample<'_> {
    fn drop(&mut self) {
        let nanos = self.started.elapsed().as_nanos();
        self.counter.nanos.fetch_add(nanos as u64, Relaxed);
        self.counter.calls.fetch_add(1, Relaxed);
        self.counter.units.fetch_add(self.units as u64, Relaxed);
    }
}

pub(crate) static SEARCH: Counter = Counter::new();
pub(crate) static VERIFY: Counter = Counter::new();
pub(crate) static KNOWLEDGE: Counter = Counter::new();
pub(crate) static BYTE_CHANGES: Counter = Counter::new();
pub(crate) static OPTIMIZE: Counter = Counter::new();
pub(crate) static QUALIFY: Counter = Counter::new();

const COUNTERS: [(&str, &Counter); 6] = [
    ("search", &SEARCH),
    ("verify", &VERIFY),
    ("knowledge", &KNOWLEDGE),
    ("byte_changes", &BYTE_CHANGES),
    ("optimize", &OPTIMIZE),
    ("structural", &QUALIFY),
];

pub(crate) fn measure<T>(work: impl FnOnce() -> T) -> T {
    let before = COUNTERS.map(|(_, counter)| counter.read());
    let started = Instant::now();
    let result = work();
    let elapsed = started.elapsed();
    let after = COUNTERS.map(|(_, counter)| counter.read());
    let mut log = std::io::stderr().lock();
    let _ = writeln!(log, "[psi-06 profile] wall_us={}", elapsed.as_micros());
    for (((name, _), start), end) in COUNTERS.iter().zip(before).zip(after) {
        let [calls, nanos, units] =
            std::array::from_fn(|index| end[index].wrapping_sub(start[index]));
        let _ = writeln!(
            log,
            "[psi-06 profile] {name} calls={calls} worker_ns={nanos} units={units}"
        );
    }
    result
}
