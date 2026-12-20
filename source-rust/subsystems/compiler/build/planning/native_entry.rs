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

    /// The installed process allowance covers the loader, program and guest
    /// allocations. The compiler provisions a separate finite stack mapping
    /// for Linux entries whose checked demand exceeds the loader stack.
    pub(crate) fn for_native_entry(mapping_bytes: u64) -> Option<Self> {
        let mut limits = Self::INSTALLED;
        limits.process.address_space_bytes = limits
            .process
            .address_space_bytes
            .checked_add(mapping_bytes)?;
        Some(limits)
    }
}

#[cfg(test)]
mod tests {
    use super::NativeEntryLimits;

    #[test]
    fn only_the_entry_mapping_extends_the_address_space_allowance() {
        let installed = NativeEntryLimits::INSTALLED;
        for mapping in [0, 64 * 1024, installed.process.address_space_bytes + 65536] {
            let limits = NativeEntryLimits::for_native_entry(mapping).unwrap();
            assert_eq!(
                limits.process.address_space_bytes,
                installed.process.address_space_bytes + mapping
            );
            assert_eq!(
                limits.process.process_memory_bytes,
                installed.process.process_memory_bytes
            );
            assert_eq!(
                limits.process.aggregate_memory_bytes,
                installed.process.aggregate_memory_bytes
            );
            assert_eq!(limits.process.cpu_seconds, installed.process.cpu_seconds);
            assert_eq!(
                limits.combined_output_bytes,
                installed.combined_output_bytes
            );
        }
        assert!(NativeEntryLimits::for_native_entry(u64::MAX).is_none());
    }
}
