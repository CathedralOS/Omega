/*
  Scalar expression, integer arithmetic/bitwise/shift, byte-view, element-view,
  and descriptor-operand lowering (`try_lower_integer_operation`, `byte_views`,
  `element_views`, `descriptor_operands`).

  Resolves scalar value homes, integer bounds obligations, and read-only or
  mutable byte/element view descriptors for the common control-flow graph.
*/
pub(crate) mod byte_views;
pub(crate) mod descriptor_operands;
#[path = "scalar/element_views/element_views.rs"]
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
