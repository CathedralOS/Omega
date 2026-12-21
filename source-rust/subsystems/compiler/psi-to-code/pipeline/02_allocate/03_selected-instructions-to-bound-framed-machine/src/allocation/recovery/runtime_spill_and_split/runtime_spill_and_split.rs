// We coordinate the runtime register-pressure recovery rewrites replayed during
// home assignment:
// - `cold_call_split`: isolates live ranges around conditional calls and pressure peaks.
// - `runtime_rematerialization`: regenerates pure constants, frame addresses,
//   and proven read-only loads directly before their uses instead of spilling.
// - `runtime_spill`: inserts stack-slot spill stores and reloads while
//   preserving live physical units and coalescing compatible spill slots.
// - `runtime_split`: inserts register-to-register copies around fixed-register
//   definitions or uses to free constrained physical views.

// Handwritten x86-64 and AArch64 recovery unit tests live in `tests.rs` and
// cross-case matrices live in `matrix_tests.rs`.

#[cfg(test)]
mod matrix_tests;
#[cfg(test)]
mod tests;

pub(crate) mod cold_call_split;
pub(crate) mod runtime_rematerialization;

#[path = "runtime_spill/runtime_spill.rs"]
pub(crate) mod runtime_spill;

#[path = "runtime_split/runtime_split.rs"]
pub(crate) mod runtime_split;
