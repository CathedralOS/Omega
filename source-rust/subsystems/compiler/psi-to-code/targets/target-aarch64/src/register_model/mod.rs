// We define the canonical AArch64 physical register model
// (`aarch64_physical_register_model`), operation and call constraint keys, and
// the validated register-constraint catalog (`aarch64_register_constraint_catalog`)
// across AAPCS64, Darwin/Windows AAPCS64, Linux system calls, scalar/aggregate/
// mixed/vector128 calls, and floating-point transport.
//
// `physical_model` builds and caches the single process-wide
// `ValidatedPhysicalRegisterModel` (register classes, aliasing storage units,
// preservation conventions, and reservation overlays). `operation_keys` and the
// `calling/` submodules own disjoint `RegisterConstraintKey` ranges so standard
// ABI keys never shift when private or SIMD families are extended.
// `constraint_catalog` combines those rows, sorts them by key, assigns dense
// `RegisterConstraintId`s, and validates any caller-supplied catalog against the
// canonical rows.

// Scope boundary: this module owns register storage, aliasing, preservation
// rules, and per-operation register constraints. It does not emit AArch64
// machine words or run register allocation; those live in `isa-aarch64` and the
// allocator stages.

// Provenance: core model and catalog invariants are tested in `tests.rs`,
// floating-point transport rows in `calling/float_transport_tests.rs`, and Linux
// system-call rows in `calling/system_calls/tests.rs`.

#[path = "calling/call_keys.rs"]
mod call_keys;
mod constraint_catalog;
#[path = "calling/float_scalar_calls/float_scalar_calls.rs"]
mod float_scalar_calls;
#[cfg(test)]
#[path = "calling/float_transport_tests.rs"]
mod float_transport_tests;
#[path = "calling/indirect_results.rs"]
mod indirect_results;
#[path = "calling/mixed_calls/mixed_calls.rs"]
mod mixed_calls;
mod operation_keys;
mod physical_model;
pub use physical_model::{Aarch64RegisterBank, aarch64_machine_register};
#[path = "calling/system_calls/system_calls.rs"]
mod system_calls;
#[path = "calling/vector_calls.rs"]
mod vector_calls;
pub use system_calls::aarch64_linux_system_call_keys;
#[cfg(test)]
mod tests;
pub use call_keys::{
    AARCH64_AAPCS64_CALL, AARCH64_AAPCS64_RETURN, AARCH64_AAPCS64_RETURN_UNIT, AARCH64_DARWIN_CALL,
    AARCH64_DARWIN_RETURN, AARCH64_DARWIN_RETURN_UNIT,
    aarch64_aapcs64_normalized_foreign_call_keys, aarch64_aapcs64_register_call_keys,
    aarch64_aapcs64_register_unit_call_keys, aarch64_darwin_normalized_foreign_call_keys,
    aarch64_darwin_register_call_keys, aarch64_darwin_register_unit_call_keys,
    aarch64_preservation_convention_for_target, aarch64_register_aggregate_call_keys,
    aarch64_register_aggregate_return_keys, aarch64_register_unit_call_keys,
};
pub use constraint_catalog::aarch64_register_constraint_catalog_for;
pub(crate) use constraint_catalog::canonical_aarch64_register_constraint_catalog;
pub use constraint_catalog::{
    Aarch64RegisterConstraintCatalogValidationError, aarch64_register_constraint_catalog,
    prepare_aarch64_register_constraint_catalog, validate_aarch64_register_constraint_catalog,
};
pub use float_scalar_calls::{aarch64_float_scalar_call_keys, aarch64_float_scalar_return_keys};
pub use indirect_results::aarch64_indirect_aggregate_call_keys;
pub use mixed_calls::{
    aarch64_aapcs64_mixed_unit_call_keys, aarch64_darwin_mixed_unit_call_keys,
    aarch64_mixed_aggregate_call_keys, aarch64_mixed_unit_call_keys,
};
pub(crate) use operation_keys::apply_aarch64_optional_instruction_keys;
pub use operation_keys::*;
pub use physical_model::{
    aarch64_fixed_register_view, aarch64_fixed_vector128_register_view,
    aarch64_physical_register_model, validated_aarch64_physical_register_model,
};
pub use physical_model::{
    aarch64_physical_register_model_ref, canonical_aarch64_physical_register_model_identity,
};
pub(crate) use physical_model::{view_d, view_x};
pub use vector_calls::{
    aarch64_vector128_aggregate_call_keys, aarch64_vector128_return_key,
    aarch64_vector128_scalar_call_keys, aarch64_vector128_unit_call_keys,
};
