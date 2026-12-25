// Normalized foreign-call template encoder and validator for x86-64.
//
// A normalized foreign-call template consists of zero or more callback-address
// materialization groups followed by a 5-byte `call rel32` (`0xe8 00 00 00 00`).
// Each callback group starts with a 7-byte RIP-relative `lea reg, [rip + disp32]`
// whose unresolved 4-byte displacement sits at byte offset +3 (`CALLBACK_RELOC_OFFSET`),
// followed by an optional stack store (`OutgoingStack`) or bitfield fragment
// insertion (`RecordField` via `callback_field`). We record every callback group's
// byte range and relocation offset alongside the `call` patch site in
// `X86_64NormalizedForeignCallFixup`, and validate both the bytes and destinations
// against `SelectedNormalizedForeignCall`.
//
// Scope: we only emit and check the call-site template and callback materialization
// prologue. Marshaling ordinary arguments into ABI locations and patching the final
// `rel32` displacements happen outside this module.

mod callback_field;

pub(crate) use target_x86_64::form_effects::normalized_foreign_call::x86_64_machine_register_encoding;

use crate::machine_effects::x86_64_selected_abi;
use normalized_foreign_call_plan::{Fixup, Template};
use register_model::{RegisterOperandAccess, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeKey, MachineEncodedEffects, SelectedInstructionKind,
    SelectedNormalizedForeignCall,
};
use semantic_vocabulary::BoundaryMachineId;
use target::NativeTarget;

const PATCH_WIDTH: u8 = 4; // 4-byte signed `rel32` displacement width for x86-64 `call` and `lea [rip + disp32]`.
const CALLBACK_RELOC_OFFSET: u16 = 3; // Every callback group begins with `REX.W 0x8d ModRM disp32`, putting `disp32` at +3.

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum X86_64CallbackMaterializationDestination {
    Register(calling_conventions::MachineRegister), // Materialize directly via `lea reg, [rip + disp32]`.
    OutgoingStack {
        byte_offset: u32, // Non-negative `[rsp + byte_offset]` slot; must fit in `i32`.
    },
    RecordField {
        root_register: calling_conventions::MachineRegister, // Base pointer to the outgoing record; must not alias scratch `rax`/`r10`/`r11`.
        placements: calling_conventions::PrivateCallbackPlacements, // Non-empty fragment list written into the record.
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86_64NormalizedForeignCallFixupKind {
    Relative32FromNextInstructionToNormalizedForeignImportV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86_64NormalizedForeignCallFixupState {
    UnresolvedFixedActivationFieldV1,
    UnresolvedImportFieldV1,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct X86_64CallbackAddressMaterialization {
    pub destination: X86_64CallbackMaterializationDestination,
    pub materialization_byte_offset: u16, // Start of this callback group relative to the template start.
    pub materialization_byte_count: u16,  // Total encoded length of this callback group in bytes.
    pub relocation_byte_offset: u16, // `materialization_byte_offset + 3`, pointing to the `lea` `disp32` field.
}

pub type X86_64NormalizedForeignCallFixup = Fixup<
    X86_64NormalizedForeignCallFixupKind,
    X86_64NormalizedForeignCallFixupState,
    X86_64CallbackAddressMaterialization,
>;
pub type ValidatedX86_64SelectedNormalizedForeignCallTemplate =
    Template<X86_64NormalizedForeignCallFixup>;
pub type X86_64NormalizedForeignCallTemplateError = normalized_foreign_call_plan::Error;

fn append_callback_group_bytes(
    group: &mut Vec<u8>,
    destination: &X86_64CallbackMaterializationDestination,
) -> Option<()> {
    match destination {
        X86_64CallbackMaterializationDestination::Register(reg) => {
            let register_code = x86_64_machine_register_encoding(*reg)?;
            group.extend_from_slice(&[
                0x48 | (u8::from(register_code >= 8) << 2),
                0x8d,
                0x05 | ((register_code & 7) << 3),
                0,
                0,
                0,
                0,
            ]);
            Some(())
        }
        &X86_64CallbackMaterializationDestination::OutgoingStack { byte_offset } => {
            if byte_offset > i32::MAX as u32 {
                return None;
            }
            group.extend_from_slice(&[0x4c, 0x8d, 0x1d, 0, 0, 0, 0, 0x4c, 0x89]);
            if byte_offset <= i8::MAX as u32 {
                group.extend_from_slice(&[0x5c, 0x24, byte_offset as u8]);
            } else {
                group.extend_from_slice(&[0x9c, 0x24]);
                group.extend_from_slice(&byte_offset.to_le_bytes());
            }
            Some(())
        }
        X86_64CallbackMaterializationDestination::RecordField {
            root_register,
            placements,
        } => {
            if placements.as_slice().is_empty() {
                return None;
            }
            // Load the RIP-relative callback address into `r11`, then use caller-saved
            // `r10` (fragment scratch) and `rax` (container read-modify-write scratch).
            group.extend_from_slice(&[0x4c, 0x8d, 0x1d, 0, 0, 0, 0]);
            for &placement in placements.as_slice() {
                callback_field::append_fragment(
                    group,
                    calling_conventions::MachineRegister::X86R11,
                    *root_register,
                    calling_conventions::MachineRegister::X86R10,
                    calling_conventions::MachineRegister::X86Rax,
                    placement,
                )?;
            }
            Some(())
        }
    }
}

#[cfg(test)]
pub fn callback_group_bytes(
    destination: X86_64CallbackMaterializationDestination,
) -> Option<Vec<u8>> {
    let capacity = match &destination {
        X86_64CallbackMaterializationDestination::Register(_) => 7,
        X86_64CallbackMaterializationDestination::OutgoingStack { byte_offset } => {
            if *byte_offset <= i8::MAX as u32 {
                12
            } else {
                15
            }
        }
        X86_64CallbackMaterializationDestination::RecordField { placements, .. } => {
            7 + placements.as_slice().len() * 24
        }
    };
    let mut group = Vec::with_capacity(capacity);
    append_callback_group_bytes(&mut group, &destination)?;
    Some(group)
}

fn build_bytes_and_fixup(
    boundary: BoundaryMachineId,
    ordinal: u32,
    destinations: &[X86_64CallbackMaterializationDestination],
    fixed: bool,
) -> Result<(Vec<u8>, X86_64NormalizedForeignCallFixup), X86_64NormalizedForeignCallTemplateError> {
    let bad = X86_64NormalizedForeignCallTemplateError::MalformedTemplate;
    // Fixed-activation calls cannot carry private callback materializations.
    if fixed && !destinations.is_empty() {
        return Err(bad);
    }
    let mut bytes = Vec::with_capacity(destinations.len() * 12 + 5);
    let mut callbacks = Vec::with_capacity(destinations.len());
    let mut offset = 0u16;
    for destination in destinations {
        let start = bytes.len();
        append_callback_group_bytes(&mut bytes, destination).ok_or(bad)?;
        let count = u16::try_from(bytes.len() - start).map_err(|_| bad)?;
        callbacks.push(X86_64CallbackAddressMaterialization {
            destination: destination.clone(),
            materialization_byte_offset: offset,
            materialization_byte_count: count,
            relocation_byte_offset: offset.checked_add(CALLBACK_RELOC_OFFSET).ok_or(bad)?,
        });
        offset = offset.checked_add(count).ok_or(bad)?;
    }
    bytes.extend_from_slice(&[0xe8, 0, 0, 0, 0]);
    let fixup = X86_64NormalizedForeignCallFixup {
        kind: X86_64NormalizedForeignCallFixupKind::Relative32FromNextInstructionToNormalizedForeignImportV1,
        state: if fixed {
            X86_64NormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
        } else {
            X86_64NormalizedForeignCallFixupState::UnresolvedImportFieldV1
        },
        boundary,
        ordinal,
        opcode_byte_offset: offset,
        patch_byte_offset: offset.checked_add(1).ok_or(bad)?,
        reference_byte_offset: offset.checked_add(5).ok_or(bad)?,
        patch_byte_width: PATCH_WIDTH,
        callbacks,
    };
    Ok((bytes, fixup))
}

fn admit_and_check_destinations(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    effects: &MachineEncodedEffects,
    callback_destinations: &[X86_64CallbackMaterializationDestination],
    record: &SelectedNormalizedForeignCall,
) -> Result<(BoundaryMachineId, u32), X86_64NormalizedForeignCallTemplateError> {
    let (boundary, ordinal) = normalized_foreign_call_plan::admit(
        target,
        physical,
        kind,
        alternative,
        operand_views,
        operand_accesses,
        effects,
        record,
        |native| x86_64_selected_abi(native).is_ok(),
        crate::canonical_x86_64_physical_register_model_identity,
        crate::machine_effects::normalized_foreign_constraint,
        crate::x86_64_normalized_foreign_call_declaration,
    )?;
    if record.call.callbacks.len() != callback_destinations.len() {
        return Err(X86_64NormalizedForeignCallTemplateError::OperandViewMismatch);
    }
    for (cb, expected) in record.call.callbacks.iter().zip(callback_destinations) {
        let matches = match (
            &cb.destination,
            cb.application.placement.locations.as_slice(),
            expected,
        ) {
            (
                calling_conventions::NativePlace::Parameter(_),
                [calling_conventions::ValueLocation::Register { register, .. }],
                X86_64CallbackMaterializationDestination::Register(exp_reg),
            ) => register == exp_reg,
            (
                calling_conventions::NativePlace::Parameter(_),
                [
                    calling_conventions::ValueLocation::Stack {
                        stack_byte_offset, ..
                    },
                ],
                X86_64CallbackMaterializationDestination::OutgoingStack { byte_offset },
            ) => stack_byte_offset == byte_offset,
            (
                calling_conventions::NativePlace::Field { .. },
                [calling_conventions::ValueLocation::Register { register, .. }],
                X86_64CallbackMaterializationDestination::RecordField {
                    root_register,
                    placements,
                },
            ) => register == root_register && cb.field_placements.as_ref() == Some(placements),
            _ => false,
        };
        if !matches {
            return Err(X86_64NormalizedForeignCallTemplateError::OperandViewMismatch);
        }
    }
    Ok((boundary, ordinal))
}

pub fn encode_x86_64_selected_normalized_foreign_call_template(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    effects: &MachineEncodedEffects,
    callback_destinations: &[X86_64CallbackMaterializationDestination],
    record: &SelectedNormalizedForeignCall,
) -> Result<
    ValidatedX86_64SelectedNormalizedForeignCallTemplate,
    X86_64NormalizedForeignCallTemplateError,
> {
    let SelectedInstructionKind::NormalizedForeignCall { boundary, ordinal } = kind else {
        return Err(X86_64NormalizedForeignCallTemplateError::InstructionKindMismatch);
    };
    let (bytes, fixup) = build_bytes_and_fixup(
        boundary,
        ordinal,
        callback_destinations,
        record.call.binding.fixed_activation().is_some(),
    )?;
    let _ = admit_and_check_destinations(
        target,
        physical,
        kind,
        alternative,
        operand_views,
        operand_accesses,
        effects,
        callback_destinations,
        record,
    )?;
    Ok(Template::new(
        kind,
        alternative,
        operand_views,
        effects,
        &bytes,
        fixup,
    ))
}

pub fn validate_x86_64_selected_normalized_foreign_call_template(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    effects: &MachineEncodedEffects,
    bytes: &[u8],
    fixup: X86_64NormalizedForeignCallFixup,
    callback_destinations: &[X86_64CallbackMaterializationDestination],
    record: &SelectedNormalizedForeignCall,
) -> Result<
    ValidatedX86_64SelectedNormalizedForeignCallTemplate,
    X86_64NormalizedForeignCallTemplateError,
> {
    let (boundary, ordinal) = admit_and_check_destinations(
        target,
        physical,
        kind,
        alternative,
        operand_views,
        operand_accesses,
        effects,
        callback_destinations,
        record,
    )?;
    let (expected_bytes, expected_fixup) = build_bytes_and_fixup(
        boundary,
        ordinal,
        callback_destinations,
        record.call.binding.fixed_activation().is_some(),
    )?;
    if bytes != expected_bytes {
        return Err(X86_64NormalizedForeignCallTemplateError::MalformedTemplate);
    }
    if fixup != expected_fixup {
        return Err(X86_64NormalizedForeignCallTemplateError::FixupMismatch);
    }
    Ok(Template::new(
        kind,
        alternative,
        operand_views,
        effects,
        bytes,
        fixup,
    ))
}
