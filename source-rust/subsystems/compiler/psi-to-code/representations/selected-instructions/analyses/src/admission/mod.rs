//! Allocation legality, allocator availability, and staged legality custody.

// This module owns the admission layer between live-range analysis and register
// allocation. `allocator_availability` materializes which physical register
// views an allocator policy permits for a target environment; `allocation_legality`
// compresses those available views against per-point architectural-unit,
// fixed-register, and early-clobber constraints into constant candidate spans;
// and `legality` wraps both in staged custody receipts for optimized live ranges.

#[path = "allocation_legality/allocation_legality.rs"]
pub mod allocation_legality;
#[path = "allocator_availability/allocator_availability.rs"]
pub mod allocator_availability;
#[path = "legality/legality.rs"]
pub(crate) mod legality;
