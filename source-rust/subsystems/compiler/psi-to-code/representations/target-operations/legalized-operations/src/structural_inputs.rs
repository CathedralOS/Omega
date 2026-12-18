// Structural layout projections and unit-parameter ABI checks shared by target legalization and instruction selection.
//
// `structural_reference_input` projects retained `NativeGeometry` layouts into
// concrete byte offsets, pointer/descriptor slots, field access envelopes, and
// collection/byte views. `structural_unit_input` verifies that a function's
// structural parameter declarations match its evaluated `CallPlan`.

#[path = "structural_inputs/structural_reference_input/structural_reference_input.rs"]
pub mod structural_reference_input;
pub mod structural_unit_input;

pub use structural_reference_input::{parameter_shape, runtime_indices_match, shape};
