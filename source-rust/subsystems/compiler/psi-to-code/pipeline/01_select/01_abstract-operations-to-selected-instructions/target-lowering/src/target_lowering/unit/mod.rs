// We coordinate unit-operation lowering for calls, boundary settlements,
// normalized foreign calls, scalar definitions, and structural/primitive stores.
// Each submodule owns one family of `TargetUnitOperation` emission:
// `boundary_call` settles built-in and normalized foreign boundaries;
// `argument_roots` and `roster_arguments` resolve caller structural places and
// fixed-array/byte-view arguments against callee ABI placements; `known_integers`
// and `scalar_definitions` track dominating scalar constants, widens, and homes;
// and `structural_scalar`, `write_only_primitive_store`, `owned_store_home`, and
// `projected_result` lower projected scalar/primitive stores and call-result
// projections.

pub(crate) mod argument_roots;
#[path = "boundary_call/boundary_call.rs"]
pub(crate) mod boundary_call;
pub(crate) mod known_integers;
mod owned_store_home;
mod projected_result;
pub(crate) mod roster_arguments;
pub(crate) mod scalar_definitions;
mod structural_scalar;
pub(crate) use structural_scalar::lower_field_store;
pub(crate) mod write_only_primitive_store;
