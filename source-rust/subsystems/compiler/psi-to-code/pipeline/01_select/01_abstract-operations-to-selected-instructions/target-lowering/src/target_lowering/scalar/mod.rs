// This module lowers scalar expressions, integer operations, and byte/element
// view observations into `TargetScalarExpression`, `TargetIntegerExpression`,
// `TargetBooleanExpression`, and resolved view descriptors for the target
// control-flow graph. Pure constant folding and boolean algebraic identities
// are gated behind `allow_scalar_cleanup` so disabled scalar cleanup preserves
// explicit runtime expressions, while proof-bearing operations always stay
// runtime nodes to retain their obligations.
//
// Submodules split along value kind: `expressions`, `integer_binary`,
// `integer_operation`, and `shift` handle scalar types, placements, and
// integer/boolean ops; `descriptor_operands`, `byte_views`, and
// `element_views` resolve view descriptors, bounds-checked length provenance,
// and element offsets.

// This module builds target-neutral scalar expressions and view descriptors
// inside `control_flow` lowering. It does not allocate registers, emit target
// instructions, or mutate storage (writes live under `control_flow::storage`).

// Width-handling tests live in `width_tests`.

pub(crate) mod byte_views;
pub(crate) mod descriptor_operands;
#[path = "element_views/element_views.rs"]
pub(crate) mod element_views;
mod expressions;
mod integer_binary;
mod integer_operation;
mod shift;

pub(crate) use expressions::{
    KnownInteger, KnownScalar, equal_boolean, equal_integer, order_integer,
    scalar_parameter_location, scalar_shape,
};
pub(crate) use integer_binary::{IntegerBinaryKind, lower_integer_binary};
pub(crate) use integer_operation::try_lower_integer_operation;
use shift::lower_shift;

#[cfg(test)]
mod width_tests;
