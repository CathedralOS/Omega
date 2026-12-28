// Builds AArch64 machine-effect declarations for internal calls, tail calls, and normalized foreign calls.

use register_model::{PreparedRegisterConstraintCatalog, RegisterConstraintKey};
use selected_instructions::{MachineEffectDeclaration, MachineEncodedEffects, MachineSemanticKind};

pub(super) fn declaration(
    semantic: MachineSemanticKind,
    constraint: RegisterConstraintKey,
    constraints: &PreparedRegisterConstraintCatalog,
) -> MachineEffectDeclaration {
    let row = constraints
        .catalog()
        .constraint(constraint)
        .expect("canonical AArch64 catalog contains its scalar-call constraint");
    MachineEffectDeclaration::call(
        semantic,
        constraint,
        16,
        4,
        (semantic == MachineSemanticKind::NormalizedForeignCall).then_some(20),
        MachineEncodedEffects::direct_call_v1(row, None, semantic == MachineSemanticKind::TailCall),
    )
}

pub fn aarch64_normalized_foreign_call_declaration(
    record: &selected_instructions::SelectedNormalizedForeignCall,
    row: &register_model::RegisterInstructionConstraint,
) -> Option<MachineEffectDeclaration> {
    let expected = normalized_foreign_constraint(record)?;
    if *row != expected {
        return None;
    }
    let supervisor = record.call.binding.system_call().is_some();
    let table_offset = if record.call.binding.table_dispatch().is_some() {
        Some(crate::form_effects::table_call::table_address(record)?.1)
    } else {
        None
    };
    let mut register_destinations = 0_u16;
    let mut field_destinations = 0_u16;
    let mut callback_byte_count = 0_u16;
    for callback in record.call.callbacks.iter() {
        if Some(callback.terminal_operation) != record.invocation_site.operation() {
            return None;
        }
        match &callback.destination {
            calling_conventions::NativePlace::Parameter(_) => {
                if !matches!(
                    callback.application.placement.locations.as_slice(),
                    [calling_conventions::ValueLocation::Register { .. }]
                ) {
                    return None;
                }
                register_destinations = register_destinations.checked_add(1)?;
                callback_byte_count = callback_byte_count.checked_add(8)?;
            }
            calling_conventions::NativePlace::Field { .. } => {
                field_destinations = field_destinations.checked_add(1)?;
                let [calling_conventions::ValueLocation::Register { register, .. }] =
                    callback.application.placement.locations.as_slice()
                else {
                    return None;
                };
                let bytes = crate::callback_geometry::callback_field_bytes(
                    *register,
                    callback.field_placements.as_ref()?.as_slice(),
                )?;
                callback_byte_count = callback_byte_count.checked_add(bytes)?;
            }
        }
    }
    if supervisor && !record.call.callbacks.is_empty() {
        return None;
    }
    // Bit 0 marks register-destination callbacks; bit 1 marks field-destination callbacks.
    let variant = u32::from(register_destinations != 0) | (u32::from(field_destinations != 0) << 1);
    // Supervisor calls (4 MOV/MOVK + SVC) and table calls (2 MOV/MOVK + ADD + LDR + BLR)
    // are fixed at 20 bytes; direct calls are a 4-byte BL plus any callback prefix.
    let byte_count = if supervisor || table_offset.is_some() {
        20
    } else {
        4_u16.checked_add(callback_byte_count)?
    };
    MachineEffectDeclaration::normalized_foreign_call(
        record,
        row.key,
        MachineEncodedEffects::direct_call_v1(row, None, false),
        byte_count,
        variant,
        table_offset,
        field_destinations != 0,
    )
}

pub fn normalized_foreign_constraint(
    record: &selected_instructions::SelectedNormalizedForeignCall,
) -> Option<register_model::RegisterInstructionConstraint> {
    let target = record.call.binding.native_target()?;
    let abi = super::aarch64_selected_abi(target).ok()?;
    let key = if record.call.binding.system_call().is_some() {
        RegisterConstraintKey::system_call(100)
    } else {
        match abi {
            super::Aarch64SelectedAbi::Aapcs64 => RegisterConstraintKey::call(3000),
            super::Aarch64SelectedAbi::Darwin => RegisterConstraintKey::call(3300),
        }
    };
    let physical = crate::validated_aarch64_physical_register_model();
    let catalog = crate::aarch64_register_constraint_catalog_for(physical);
    let base = catalog.constraint(key)?;
    selected_instructions::calls::constraints::instantiate_foreign_call_constraint(
        &record.call,
        base,
        physical,
        |register| crate::aarch64_fixed_register_view(physical, register),
    )
}

#[cfg(test)]
mod tests;
