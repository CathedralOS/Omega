// Per-operation dispatch and scalar/array/float/accessor lowering inside the
// common target control-flow graph.
//
// `operations::lower_operation` handles every non-terminator
// `AbstractOperation` in a basic block: it first rewrites boundary calls that
// have an installed provider selection into ordinary calls, then routes each
// operation to its scalar, structural, call, reference, or builtin lowering
// owner while updating block-local `LiveDefinitions<'_>` and recording Psi
// provenance. `scalar_sources` resolves live scalar operands and runtime
// projection indices; `scalar_arrays`, `accessor_scalar_access`, and
// `ieee_float_arithmetic` lower their respective array and builtin forms.
//
// Scope boundary: block terminators, parallel edge transfers, and
// reference-arrival fixed-point iteration live outside this module in
// `blocks/` and `control_flow.rs`.

use super::*;
pub(crate) mod accessor_scalar_access;

pub(crate) mod ieee_float_arithmetic;

pub(crate) mod operations;

pub(crate) mod scalar_arrays;

pub(crate) mod scalar_sources;
