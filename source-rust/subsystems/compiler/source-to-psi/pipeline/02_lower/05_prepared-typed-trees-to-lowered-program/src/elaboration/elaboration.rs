// Orchestrates full-program lowering from already-read machine bodies into a
// Terminal Psi `Elaboration` and runs the post-lowering storage convergence loop.
//
// `program` runs the whole-module lowering pass: it prepares call components and
// rankings, declares structural types and scalar/structural qualifications, lowers
// all machine bodies (in parallel when `bodies.len() >= 32` and multiple workers
// are budgeted), publishes boundaries, callables, theorem carriers, and integer
// width formation obligations, and packages the `Elaboration`.
//
// `storage` (with `sum_disposal`, mounted at crate root) then finishes storage
// semantics on that `Elaboration`: expanding unmatched sum disposals, installing
// reference-end markers and default obligations, expanding displaced stores through
// `@mutable` borrows, iterating affine cleanup-roster planning to convergence, and
// publishing claims, write frames, suspension crossings, and the unoptimized
// behavior inventory.

// Scope boundary: `elaboration` assumes bodies, signatures, and records have
// already been read from side tables, and stops once the unsealed `Elaboration`
// has complete storage plans and obligations. It never runs Stage 06 verification.

pub(crate) mod plan_ledger;
pub(crate) mod prelude_storage;
mod program;
pub(crate) mod storage;

pub(crate) use program::{
    finish_side_table_storage, finish_side_table_storage_with_frozen_tail,
    lower_side_table_program, lower_side_table_program_with_options,
    lower_side_table_program_with_tail,
};
