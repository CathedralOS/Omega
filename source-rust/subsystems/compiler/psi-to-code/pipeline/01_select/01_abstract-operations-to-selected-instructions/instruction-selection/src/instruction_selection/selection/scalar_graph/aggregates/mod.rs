//! Aggregate argument/return marshaling, aggregate memory, and scalar stack slots.

// This module lowers aggregate ABI transfers and storage operations into
// selected instructions: outgoing call arguments (`aggregate_argument`),
// aggregate loads and stores across scalar/packed/128-bit widths
// (`aggregate_memory`), aggregate and descriptor returns (`aggregate_return`),
// and scalar stack slots (`scalar_stack`).

// Scope boundary: these lowerings consume already-validated placements and
// `NativeGeometry` facts from `selection::inputs`; they do not choose calling
// conventions or perform physical register allocation.

pub(crate) mod aggregate_argument;
pub(crate) mod aggregate_memory;
pub(crate) mod aggregate_return;
pub(crate) mod scalar_stack;
