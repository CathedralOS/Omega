// Settles and validates top-level `const` declarations over frozen syntax and
// Stage 02–04 side-tables. `side_table.rs` executes unevaluated constant
// initializers that call pure helper machines one by one through
// `settle_side_table_demands`, installs each result into `PreparedSideTable` so
// dependent constants and fixed-array extents can read it without re-running
// the builder, completes any remaining dependent constants, and validates the
// final constant roster.

// Constants must carry unrestricted value types; reference and slice types are
// refused here rather than deferred to lowering.
pub(crate) mod side_table;
