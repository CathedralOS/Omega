// Per-invocation stage timing and peak scratch-byte counters for `analyze_timed`; never serialized.
use std::time::{Duration, Instant};

#[derive(Default)]
pub struct Timings {
    pub layout: Stage,
    pub cycles: Stage,
    pub padding: Stage,
    pub sparse: Stage,
    pub allocations: Stage,
    pub report: Stage,
}

#[derive(Default)]
pub struct Stage {
    pub elapsed: Duration,
    pub calls: u64,
    /// Maximum simultaneous capacity of explicitly tracked work vectors.
    /// Excludes evidence, allocator overhead and scratch internal to other crates.
    pub peak_scratch_bytes: usize,
}

impl Stage {
    // When `enabled` is false (`analyze`), we skip `Instant::now()` while still
    // running the exact same closure so timed and untimed paths cannot diverge.
    pub(super) fn measure<T>(&mut self, enabled: bool, action: impl FnOnce(&mut usize) -> T) -> T {
        let start = enabled.then(Instant::now);
        let result = action(&mut self.peak_scratch_bytes);
        if let Some(start) = start {
            self.elapsed += start.elapsed();
            self.calls += 1;
        }
        result
    }
}

pub(super) fn bytes<T>(buffer: &Vec<T>) -> usize {
    buffer.capacity() * size_of::<T>()
}
