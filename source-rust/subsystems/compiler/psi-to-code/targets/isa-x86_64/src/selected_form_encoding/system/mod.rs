// Groups x86-64 system-level and privileged selected-form encoders:
// - `atomic`: lock-prefixed memory atomics (8..64-bit) and `cmpxchg16b`.
// - `installed_interrupt`: fixed-register GDT/TSS/IDT verification and publication.
// - `memory_fence`: `lfence`, `sfence`, and `mfence`.
// - `port_write`: immediate-port I/O validation.
// - `register_access`: control/system registers, MSRs, ports, privilege exits,
//   `cpuid` feature probes, and descriptor-table operations.

pub(crate) mod atomic;
pub(crate) mod installed_interrupt;
pub(crate) mod memory_fence;
pub(crate) mod port_write;
#[path = "register_access/register_access.rs"]
pub(crate) mod register_access;
