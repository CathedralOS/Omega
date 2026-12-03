/*
  Per-operation dispatch and scalar/array/float lowering inside the common
  target control-flow graph (`operations`, `scalar_sources`, `scalar_arrays`,
  `accessor_scalar_access`, `ieee_float_arithmetic`).

  Dispatches each `AbstractOperation` in a basic block to its scalar,
  structural, call, or memory lowering owner while updating block-local
  `LiveDefinitions`.
*/

use super::*;
pub(crate) mod accessor_scalar_access;

pub(crate) mod ieee_float_arithmetic;

pub(crate) mod operations;

pub(crate) mod scalar_arrays;

pub(crate) mod scalar_sources;
