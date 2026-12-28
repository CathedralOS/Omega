// Builds x86-64 machine-effect declarations for direct calls, tail calls, Linux syscalls, and normalized foreign calls.

use register_model::{PreparedRegisterConstraintCatalog, RegisterConstraintKey};
use selected_instructions::{
    MachineBarrier, MachineCallEffect, MachineEffectDeclaration, MachineEncodedEffects,
    MachineMemoryEffect, MachineSemanticKind, MachineTrapBehavior,
};

pub fn user_direct_call_effects(
    row: &register_model::RegisterInstructionConstraint,
    stack_pointer: register_model::RegisterViewId,
) -> MachineEncodedEffects {
    MachineEncodedEffects::direct_call_v1(row, Some((stack_pointer, 8)), false)
}

pub fn user_direct_tail_call_effects(
    row: &register_model::RegisterInstructionConstraint,
) -> MachineEncodedEffects {
    MachineEncodedEffects::direct_call_v1(row, None, true)
}

pub(super) fn declaration(
    semantic: MachineSemanticKind,
    constraint: RegisterConstraintKey,
    constraints: &PreparedRegisterConstraintCatalog,
) -> MachineEffectDeclaration {
    let row = constraints
        .catalog()
        .constraint(constraint)
        .expect("canonical x86-64 catalog contains its scalar-call constraint");
    if semantic == MachineSemanticKind::NormalizedForeignCall
        && constraint.family == register_model::RegisterConstraintFamily::SystemCall
    {
        let mut declaration = MachineEffectDeclaration::single(
            semantic,
            constraint,
            MachineMemoryEffect::NoneV1,
            MachineTrapBehavior::NeverV1,
            MachineBarrier::Call,
            selected_instructions::MachineAlternativeFamily::NormalizedForeignCall,
            crate::encoder_resolved(4, Some(12)),
            MachineEncodedEffects::supervisor_call_v1(row),
        );
        declaration.call = MachineCallEffect::SupervisorNormalReturnV1;
        return declaration;
    }
    let stack_pointer = super::cached_units().rsp_view;
    let effects = if semantic == MachineSemanticKind::TailCall {
        user_direct_tail_call_effects(row)
    } else {
        user_direct_call_effects(row, stack_pointer)
    };
    MachineEffectDeclaration::call(
        semantic,
        constraint,
        16,
        5,
        (semantic == MachineSemanticKind::NormalizedForeignCall).then_some(12),
        effects,
    )
}

pub fn x86_64_normalized_foreign_call_declaration(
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
    let stack_pointer = super::cached_units().rsp_view;
    let mut register_destinations = 0_u16;
    let mut field_destinations = 0_u16;
    let mut stack_destinations = 0_u16;
    let mut callback_byte_count = 0_u16;
    for callback in record.call.callbacks.iter() {
        if Some(callback.terminal_operation) != record.invocation_site.operation() {
            return None;
        }
        match &callback.destination {
            calling_conventions::NativePlace::Parameter(_) => {
                // Register callback: 7-byte `lea reg, [rip + disp32]`.
                // Stack callback: `lea` (7) + `mov [rsp + disp8/disp32], reg` (5 or 8).
                let bytes = match callback.application.placement.locations.as_slice() {
                    [calling_conventions::ValueLocation::Register { .. }] => {
                        register_destinations = register_destinations.checked_add(1)?;
                        7
                    }
                    [
                        calling_conventions::ValueLocation::Stack {
                            stack_byte_offset, ..
                        },
                    ] if *stack_byte_offset <= i32::MAX as u32 => {
                        stack_destinations = stack_destinations.checked_add(1)?;
                        if *stack_byte_offset <= i8::MAX as u32 {
                            12
                        } else {
                            15
                        }
                    }
                    _ => return None,
                };
                callback_byte_count = callback_byte_count.checked_add(bytes)?;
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
    // Bitmask distinguishing which callback materialization paths are present.
    let variant = u32::from(register_destinations != 0)
        | (u32::from(field_destinations != 0) << 1)
        | (u32::from(stack_destinations != 0) << 2);
    let byte_count = if let Some(binding) = record.call.binding.system_call() {
        // `xor eax, eax; syscall` (4), `mov eax, imm32; syscall` (7), `mov rax, imm64; syscall` (12).
        match binding.number {
            ..0 => return None,
            0 => 4,
            number if u32::try_from(number).is_ok() => 7,
            _ => 12,
        }
    } else if table_offset.is_some() {
        // `mov r11, [reg + disp32]` (7) + `call r11` (3).
        10
    } else {
        // 5-byte `call rel32` plus any callback materialization prologue.
        5_u16.checked_add(callback_byte_count)?
    };
    MachineEffectDeclaration::normalized_foreign_call(
        record,
        row.key,
        user_direct_call_effects(row, stack_pointer),
        byte_count,
        variant,
        table_offset,
        field_destinations != 0 || stack_destinations != 0,
    )
}

pub fn normalized_foreign_constraint(
    record: &selected_instructions::SelectedNormalizedForeignCall,
) -> Option<register_model::RegisterInstructionConstraint> {
    let target = record.call.binding.native_target()?;
    let abi = super::x86_64_selected_abi(target).ok()?;
    let cached = super::cached_units();
    let key = if record.call.binding.system_call().is_some() {
        cached.linux_syscall_key
    } else {
        match abi {
            super::X86_64SelectedAbi::SystemV => cached.sysv_foreign_key,
            super::X86_64SelectedAbi::Microsoft => cached.ms_foreign_key,
        }
    };
    let physical = crate::validated_x86_64_physical_register_model();
    let catalog = crate::x86_64_register_constraint_catalog_for(physical);
    let base = catalog.constraint(key)?;
    selected_instructions::calls::constraints::instantiate_foreign_call_constraint(
        &record.call,
        base,
        physical,
        |register| crate::x86_64_fixed_register_view(physical, register),
    )
}

#[cfg(test)]
mod tests;
