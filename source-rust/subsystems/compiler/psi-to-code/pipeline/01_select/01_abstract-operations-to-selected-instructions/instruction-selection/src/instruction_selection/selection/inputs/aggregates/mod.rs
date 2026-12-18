//! Input projections for records, arrays, zeroed aggregates, and aggregate results.

// This module translates legalized aggregate-establishment instructions
// (`EstablishRecord`, `EstablishScalarArray`, `EstablishStructuralArray`,
// `EstablishZeroedStructural`) and aggregate result homes into concrete byte
// offsets, `ValueShape`s, and zero-store lists against `NativeGeometry`.
// Every projection re-checks the instruction's declared layout, multiplicity,
// and borrow/access rules against the target geometry and returns `None` on
// any disagreement so instruction selection fails closed.

// Scope boundary: these projections only validate inputs and compute layout
// geometry. They do not allocate stack homes or emit machine instructions;
// lowering into selected instructions lives in `scalar_graph::aggregates` and
// `construction`.

pub(crate) mod aggregate_result_input;
pub(crate) mod record_input;
pub(crate) mod scalar_array_input;
pub(crate) mod structural_array_input;
pub(crate) mod zeroed_structural_input;
