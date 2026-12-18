// We define the sponsor process and output-capture limits for running an
// installed native entry under observation.
use bounded_process::{BoundedCaptureLimits, BoundedProcessLimits};
use std::time::Duration;

#[derive(Clone, Copy)]
pub struct NativeEntryLimits {
    pub process: BoundedProcessLimits, // OS process caps (CPU, memory, open files, child count).
    pub capture: BoundedCaptureLimits, // Per-stream stdout/stderr caps and wall/drain timeouts.
    pub combined_output_bytes: u64,    // Combined stdout + stderr byte ceiling across the run.
}

impl NativeEntryLimits {
    /// Each execution receives its own process container and output allowance.
    pub const INSTALLED: Self = Self {
        process: BoundedProcessLimits::new(
            60,
            1024 * 1024 * 1024,
            8 * 1024 * 1024,
            64,
            1,
            1024 * 1024 * 1024,
            1024 * 1024 * 1024,
        ),
        capture: BoundedCaptureLimits::new(
            4 * 1024 * 1024,
            4 * 1024 * 1024,
            Duration::from_secs(60),
            Duration::from_secs(5),
            Duration::from_millis(10),
        ),
        combined_output_bytes: 8 * 1024 * 1024,
    };
}
