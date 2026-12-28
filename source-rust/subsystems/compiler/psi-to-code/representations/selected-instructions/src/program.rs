// Copy-on-write selected program representation: paged functions, shared basic
// blocks with lazy bitset lookups, control flow, dense IDs, provenance, and
// sealed publication contracts.
//
// Iterative selected-IR rewrites (spilling, splitting, inlining, compaction)
// clone plans and functions frequently while touching only a small subset of
// functions or blocks. To keep those clones cheap without losing structural
// sharing:
// - `functions` stores `SelectedFunction` entries in 64-entry `Arc<FunctionPage>`
//   pages (`SelectedFunctions`), detaching only the edited page and function.
// - `blocks` stores `SelectedBlock` rows in `Arc<BlockEntry>` alongside `OnceLock`
//   lazy bitset lookups and slot summaries that are invalidated on every mutable
//   detach.
// - `control_flow` separates immutable-by-default `SelectedFunctionContracts`
//   (shared via `Arc`) from the mutable block graph.
// - `program_contracts` carries sealed ABI rosters, publication facts, execution
//   roots, feature flags, and value ranges with fixed-size SHA-256 commitments.
// - `provenance`, `structural_case`, `value_ranges`, and `identity` provide
//   copy-on-write instruction provenance, sum-type case custody, flat CSR value
//   intervals, and dense u32 / SHA-256 identity types.

// Scope boundary: this module owns storage layout, copy-on-write detaching,
// lazy per-block mechanical indices, and local structural invariant checks.
// Whole-plan verification and optimization passes live outside `program/`.

// Provenance: unit tests live inline in `blocks.rs`, `functions.rs`, and
// `value_ranges.rs`, and in `program_contracts/tests.rs` and `provenance/tests.rs`.

pub(crate) mod blocks;
pub mod control_flow;
pub(crate) mod functions;
pub mod identity;
pub(crate) mod program_contracts;
pub mod provenance;
pub mod structural_case;
pub(crate) mod value_order;
pub mod value_ranges;
