/*
  Unit-operation call, boundary-settlement, normalized-foreign, scalar
  definition, and primitive/structural store lowering (`boundary_call`,
  `argument_roots`, `roster_arguments`, `scalar_definitions`,
  `write_only_primitive_store`).

  Lowers boundary and normalized foreign calls against evaluated ABI calling
  plans, tracks known integer definitions, and resolves caller argument roots
  and primitive/field stores.
*/
pub(crate) mod argument_roots;
#[path = "unit/boundary_call/boundary_call.rs"]
pub(crate) mod boundary_call;
pub(crate) mod known_integers;
mod owned_store_home;
mod projected_result;
pub(crate) mod roster_arguments;
pub(crate) mod scalar_definitions;
mod structural_scalar;
pub(crate) use structural_scalar::lower_field_store;
pub(crate) mod write_only_primitive_store;
