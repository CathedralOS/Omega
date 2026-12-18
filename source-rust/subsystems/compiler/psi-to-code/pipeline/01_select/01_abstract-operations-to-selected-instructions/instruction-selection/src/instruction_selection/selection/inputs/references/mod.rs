//! Input projections for references, address joins, and arrival parameters.

// This module validates reference-bearing inputs for instruction selection:
// borrowed block-parameter address joins (`address_join_input`), function and
// non-entry block arrival parameters (`arrival_parameter_input`), and
// reference establishment, referent projections, and borrowed call arguments
// (`reference_input`).

// Scope boundary: these projections only verify borrow authority, storage
// compatibility, and pointer-slot chains; pointer loads and address arithmetic
// are emitted downstream in `scalar_graph`.

pub(crate) mod address_join_input;
pub(crate) mod arrival_parameter_input;
pub(crate) mod reference_input;
