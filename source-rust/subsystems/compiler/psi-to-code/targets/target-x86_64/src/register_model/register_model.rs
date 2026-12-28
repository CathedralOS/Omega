// We own the x86-64 physical register model (`physical_model`), operation and
// calling-convention constraint keys (`operation_keys`, `calling/*`), and the
// validated register-constraint catalog (`constraint_catalog`,
// `packed_constraints`, `packed_memory`) covering System V AMD64, Microsoft x64,
// Linux system calls, scalar/vector/aggregate calls, packed SIMD, and
// privileged machine instructions.
//
// The shared helpers below (`operand_lane`, `early_clobber`, `view_of`,
// `units`, `units_of`, `ymm_high_units`) query the single process-wide
// validated physical model so every catalog builder resolves identical
// `RegisterViewId` and `RegisterUnitId` tables without duplicating lookups.

// Validation and semantic-corruption tests live alongside this module in
// `tests.rs`, `calling/float_transport_tests.rs`, and
// `calling/system_calls/tests.rs`.

pub(super) fn operand_lane(count: u16, inputs: u16) -> Vec<RegisterOperandConstraint> {
    (0..count)
        .map(|operand| {
            let written = operand >= inputs;
            let row = RegisterOperandConstraint::allocatable(
                operand,
                if written {
                    RegisterOperandAccess::Def
                } else {
                    RegisterOperandAccess::Use
                },
                physical_model::GPR64,
            );
            if written { early_clobber(row) } else { row }
        })
        .collect()
}

pub(super) fn early_clobber(operand: RegisterOperandConstraint) -> RegisterOperandConstraint {
    RegisterOperandConstraint {
        early_clobber: true,
        ..operand
    }
}

pub fn view_of(name: &str) -> &'static RegisterView {
    let model = physical_model::x86_64_physical_register_model_ref();
    let id = physical_model::canonical_view_id_named(name)
        .unwrap_or_else(|| panic!("canonical x86-64 model declares {name}"));
    let view = &model.views[usize::from(id.0)];
    debug_assert_eq!(view.name.as_ref(), name);
    view
}

pub fn units(name: &str) -> Vec<RegisterUnitId> {
    view_of(name).units.clone()
}

pub fn units_of(names: &[&str]) -> Vec<RegisterUnitId> {
    sorted_units(
        names
            .iter()
            .flat_map(|name| view_of(name).units.iter().copied()),
    )
}

pub fn ymm_high_units() -> Vec<RegisterUnitId> {
    let views = &physical_model::x86_64_physical_register_model_ref().views;
    (0..16u16)
        .flat_map(|index| {
            views[usize::from(physical_model::VIEW_ZMM0_BASE + index)].units[1..]
                .iter()
                .copied()
        })
        .collect()
}

use register_model::{
    RegisterOperandAccess, RegisterOperandConstraint, RegisterUnitId, RegisterView, sorted_units,
};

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
#[path = "calling/mixed_aggregate_calls/mixed_aggregate_calls.rs"]
mod mixed_aggregate_calls;
#[path = "calling/mixed_calls.rs"]
mod mixed_calls;
mod operation_keys;
mod packed_constraints;
mod packed_memory;
mod physical_model;
pub use physical_model::{X86VectorBank, x86_64_machine_register};
#[path = "calling/system_calls/system_calls.rs"]
mod system_calls;
#[path = "calling/vector_calls.rs"]
mod vector_calls;
pub use system_calls::x86_64_linux_system_call_keys;
#[cfg(test)]
mod tests;
pub use call_keys::{
    X86_64_MICROSOFT_CALL, X86_64_MICROSOFT_RETURN, X86_64_MICROSOFT_RETURN_UNIT,
    X86_64_SYSTEM_V_CALL, X86_64_SYSTEM_V_RETURN, X86_64_SYSTEM_V_RETURN_UNIT,
    x86_64_microsoft_aggregate_call_keys, x86_64_microsoft_aggregate_return_keys,
    x86_64_microsoft_normalized_foreign_call_keys, x86_64_microsoft_register_call_keys,
    x86_64_microsoft_register_unit_call_keys, x86_64_preservation_convention_for_target,
    x86_64_system_v_aggregate_call_keys, x86_64_system_v_aggregate_return_keys,
    x86_64_system_v_normalized_foreign_call_keys, x86_64_system_v_register_call_keys,
    x86_64_system_v_register_unit_call_keys,
};
pub(crate) use constraint_catalog::canonical_x86_64_register_constraint_catalog;
pub use constraint_catalog::x86_64_register_constraint_catalog_for;
pub use constraint_catalog::{
    X86_64RegisterConstraintCatalogValidationError, prepare_x86_64_register_constraint_catalog,
    validate_x86_64_register_constraint_catalog, x86_64_register_constraint_catalog,
};
pub use float_scalar_calls::{x86_64_float_scalar_call_keys, x86_64_float_scalar_return_keys};
pub use indirect_results::x86_64_indirect_aggregate_call_keys;
pub use mixed_aggregate_calls::{
    x86_64_microsoft_mixed_aggregate_call_keys, x86_64_system_v_mixed_aggregate_call_keys,
};
pub use mixed_calls::{
    x86_64_microsoft_mixed_unit_call_keys, x86_64_system_v_mixed_unit_call_keys,
};
pub(crate) use operation_keys::apply_x86_64_optional_instruction_keys;
pub use operation_keys::*;
pub use packed_memory::{X86_64_LOAD_PACKED, X86_64_STORE_PACKED};
pub(crate) use physical_model::{
    VIEW_R12, VIEW_R13, VIEW_R14, VIEW_R15, VIEW_RBP, VIEW_RBX, VIEW_RDI, VIEW_RSI, VIEW_XMM0_BASE,
};
pub use physical_model::{
    canonical_x86_64_physical_register_model_identity, x86_64_physical_register_model_ref,
};
pub use physical_model::{
    validated_x86_64_physical_register_model, x86_64_fixed_register_view,
    x86_64_physical_register_model,
};
pub use vector_calls::{
    x86_64_system_v_vector128_aggregate_call_keys, x86_64_system_v_vector128_return_key,
};
