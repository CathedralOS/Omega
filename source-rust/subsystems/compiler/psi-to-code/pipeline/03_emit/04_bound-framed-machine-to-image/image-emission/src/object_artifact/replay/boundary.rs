// Boundary-settlement custody verifiers that re-check emitted machine bytes and
// metadata against `BoundarySettlementRecord` invariants:
// - `byte_sequence_custody`: inline Linux `write_line` code+literal layouts.
// - `completion_receipts`: exact bijection between completion claim sources,
//   receipts, arguments, and provider custody records.
// - `runtime_scalar_custody`: hosted `write_byte_i32` and `process_exit`
//   single-i32 register argument sequences.

pub(crate) mod byte_sequence_custody;

pub(crate) mod completion_receipts;

pub(crate) mod runtime_scalar_custody;
