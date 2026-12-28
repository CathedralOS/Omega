// Boundary binding settlement modules for provider admission.
//
// Each submodule owns one transport family's transition from checked Terminal
// Psi demand and Build/provider plans into `AdmittedBoundarySettlement` and
// `AdmittedTerminalMechanism` records:
// - `compiler_builtins`: closed compiler intrinsics, placed scalar accessors,
//   and IEEE float arithmetic.
// - `native_binding_settlements`: Build-owned direct imports, function-table
//   fields, and syscalls.
// - `settlements`: provider-selected imports, syscalls, and cross-artifact
//   component calls.
// - `source_evaluated_bindings`: pre-admission preparation of source-evaluated
//   import and syscall execution evidence and same-stack reserves.

pub(crate) mod boundary_calls;
#[path = "compiler_builtins/compiler_builtins.rs"]
pub(crate) mod compiler_builtins;
pub(crate) mod native_binding_settlements;
#[path = "settlements/settlements.rs"]
pub(crate) mod settlements;
pub(crate) mod source_evaluated_bindings;
