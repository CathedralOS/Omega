/*
We project retained native layouts into pointer/descriptor slots,
collection views (`structural_reference_input`), and unit parameter/result
contracts (`structural_unit_input`) shared by target legalization and
instruction selection.
*/

#[path = "structural_inputs/structural_reference_input/structural_reference_input.rs"]
pub mod structural_reference_input;
pub mod structural_unit_input;

pub use structural_reference_input::{parameter_shape, runtime_indices_match, shape};
