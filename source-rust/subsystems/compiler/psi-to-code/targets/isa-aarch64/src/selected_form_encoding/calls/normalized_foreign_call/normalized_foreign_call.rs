// We encode and validate AArch64 normalized foreign-call templates. For each
// private callback argument in the call record, we emit a PC-relative
// `adrp` + `add` pair to materialize the callback's code address: either
// directly into the target parameter register (`Register`), or into `x16`
// followed by `callback_field::append_fragment` bitfield stores into the
// record-field root register (`RecordField`, using `x15` and `x17` as scratch).
// A trailing `bl #0` completes the template, and `Aarch64NormalizedForeignCallFixup`
// records the exact byte offsets for every page/page-offset callback relocation
// and the unresolved import or fixed-activation call target.

mod callback_field;

use super::super::enc;
use crate::codec_bytes::push_encoded;
use crate::machine_effects::aarch64_selected_abi;
use normalized_foreign_call_plan::{Fixup, Template};
use register_model::{RegisterOperandAccess, RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeKey, MachineEncodedEffects, SelectedInstructionKind,
    SelectedNormalizedForeignCall,
};
use semantic_vocabulary::BoundaryMachineId;
use target::NativeTarget;

const PATCH_WIDTH: u8 = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64NormalizedForeignCallFixupKind {
    BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64NormalizedForeignCallFixupState {
    UnresolvedImportFieldV1,
    UnresolvedFixedActivationFieldV1,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Aarch64CallbackMaterializationDestination {
    Register(calling_conventions::MachineRegister),
    RecordField {
        root_register: calling_conventions::MachineRegister,
        placements: calling_conventions::PrivateCallbackPlacements,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Aarch64CallbackAddressMaterialization {
    pub destination: Aarch64CallbackMaterializationDestination,
    pub materialization_byte_offset: u16, // Start of this callback's instruction group in the template.
    pub materialization_byte_count: u16, // Total bytes for `adrp`+`add` plus any record-field stores.
    pub page_relocation_byte_offset: u16, // Offset of the `adrp` word to patch with the callback page.
    pub page_offset_relocation_byte_offset: u16, // Offset of the `add` word (`page_relocation_byte_offset + 4`).
}

pub type Aarch64NormalizedForeignCallFixup = Fixup<
    Aarch64NormalizedForeignCallFixupKind,
    Aarch64NormalizedForeignCallFixupState,
    Aarch64CallbackAddressMaterialization,
>;
pub type ValidatedAarch64SelectedNormalizedForeignCallTemplate =
    Template<Aarch64NormalizedForeignCallFixup>;
pub type Aarch64NormalizedForeignCallTemplateError = normalized_foreign_call_plan::Error;

pub fn encode_aarch64_selected_normalized_foreign_call_template(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    effects: &MachineEncodedEffects,
    callback_destinations: &[Aarch64CallbackMaterializationDestination],
    record: &SelectedNormalizedForeignCall,
) -> Result<
    ValidatedAarch64SelectedNormalizedForeignCallTemplate,
    Aarch64NormalizedForeignCallTemplateError,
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
    let fixed = record.call.binding.fixed_activation().is_some();
    let (bytes, fixup) =
        encode_call_bytes_and_fixup(boundary, ordinal, fixed, callback_destinations)
            .ok_or(Aarch64NormalizedForeignCallTemplateError::AlternativeMismatch)?;
    Ok(Template::new(
        kind,
        alternative,
        operand_views,
        effects,
        &bytes,
        fixup,
    ))
}

pub fn validate_aarch64_selected_normalized_foreign_call_template(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    effects: &MachineEncodedEffects,
    bytes: &[u8],
    fixup: Aarch64NormalizedForeignCallFixup,
    callback_destinations: &[Aarch64CallbackMaterializationDestination],
    record: &SelectedNormalizedForeignCall,
) -> Result<
    ValidatedAarch64SelectedNormalizedForeignCallTemplate,
    Aarch64NormalizedForeignCallTemplateError,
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
    let fixed = record.call.binding.fixed_activation().is_some();
    let (expected_bytes, expected_fixup) =
        encode_call_bytes_and_fixup(boundary, ordinal, fixed, callback_destinations)
            .ok_or(Aarch64NormalizedForeignCallTemplateError::MalformedTemplate)?;
    if bytes != expected_bytes.as_slice() {
        return Err(Aarch64NormalizedForeignCallTemplateError::MalformedTemplate);
    }
    if fixup != expected_fixup {
        return Err(Aarch64NormalizedForeignCallTemplateError::FixupMismatch);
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

fn admit_and_check_destinations(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    operand_accesses: &[RegisterOperandAccess],
    effects: &MachineEncodedEffects,
    callback_destinations: &[Aarch64CallbackMaterializationDestination],
    record: &SelectedNormalizedForeignCall,
) -> Result<(BoundaryMachineId, u32), Aarch64NormalizedForeignCallTemplateError> {
    let admitted = normalized_foreign_call_plan::admit(
        target,
        physical,
        kind,
        alternative,
        operand_views,
        operand_accesses,
        effects,
        record,
        |native| aarch64_selected_abi(native).is_ok(),
        crate::canonical_aarch64_physical_register_model_identity,
        crate::machine_effects::normalized_foreign_constraint,
        crate::aarch64_normalized_foreign_call_declaration,
    )?;
    if record.call.callbacks.len() != callback_destinations.len() {
        return Err(Aarch64NormalizedForeignCallTemplateError::OperandViewMismatch);
    }
    for (cb, actual) in record.call.callbacks.iter().zip(callback_destinations) {
        let [calling_conventions::ValueLocation::Register { register, .. }] =
            cb.application.placement.locations.as_slice()
        else {
            return Err(Aarch64NormalizedForeignCallTemplateError::OperandViewMismatch);
        };
        let matches = match (&cb.destination, actual) {
            (
                calling_conventions::NativePlace::Parameter(_),
                Aarch64CallbackMaterializationDestination::Register(actual_reg),
            ) => actual_reg == register,
            (
                calling_conventions::NativePlace::Field { .. },
                Aarch64CallbackMaterializationDestination::RecordField {
                    root_register,
                    placements,
                },
            ) => {
                root_register == register
                    && cb
                        .field_placements
                        .as_ref()
                        .is_some_and(|expected| expected == placements)
            }
            _ => false,
        };
        if !matches {
            return Err(Aarch64NormalizedForeignCallTemplateError::OperandViewMismatch);
        }
    }
    Ok(admitted)
}

fn append_callback_group_bytes(
    bytes: &mut Vec<u8>,
    destination: &Aarch64CallbackMaterializationDestination,
) -> Option<()> {
    let materialization_register = match destination {
        Aarch64CallbackMaterializationDestination::Register(destination_register) => {
            *destination_register
        }
        Aarch64CallbackMaterializationDestination::RecordField { .. } => {
            calling_conventions::MachineRegister::Aarch64X(16)
        }
    };
    let calling_conventions::MachineRegister::Aarch64X(materialization_register_index) =
        materialization_register
    else {
        return None;
    };
    if materialization_register_index > 30 {
        return None;
    }
    push_encoded(
        bytes,
        (0x9000_0000_u32 | u32::from(materialization_register_index)).to_le_bytes(),
    );
    push_encoded(
        bytes,
        enc::rri12(
            0x9100_0000,
            materialization_register_index,
            materialization_register_index,
            0,
        )
        .to_le_bytes(),
    );
    if let Aarch64CallbackMaterializationDestination::RecordField {
        root_register,
        placements,
    } = destination
    {
        let calling_conventions::MachineRegister::Aarch64X(root_register_index) = *root_register
        else {
            return None;
        };
        if placements.as_slice().is_empty() {
            return None;
        }
        // `x16` holds the materialized callback address, `x15` holds the
        // extracted bit fragment, and `x17` holds the read-modify-write
        // container word; all three are caller-clobbered intra-procedural
        // scratch registers outside the AAPCS64 argument bank (`x0..=x7`).
        for &placement in placements.as_slice() {
            callback_field::append_fragment(bytes, 16, root_register_index, 15, 17, placement)?;
        }
    }
    Some(())
}

#[cfg(test)]
pub(in crate::selected_form_encoding) fn callback_group_bytes(
    destination: &Aarch64CallbackMaterializationDestination,
) -> Option<Vec<u8>> {
    let mut bytes = Vec::with_capacity(16);
    append_callback_group_bytes(&mut bytes, destination)?;
    Some(bytes)
}

fn encode_call_bytes_and_fixup(
    boundary: BoundaryMachineId,
    ordinal: u32,
    fixed: bool,
    destinations: &[Aarch64CallbackMaterializationDestination],
) -> Option<(Vec<u8>, Aarch64NormalizedForeignCallFixup)> {
    // Fixed-activation calls cannot carry private callback materializations.
    if fixed && !destinations.is_empty() {
        return None;
    }
    let mut bytes = Vec::with_capacity(destinations.len() * 12 + 4);
    let mut mats = Vec::with_capacity(destinations.len());
    let mut offset = 0_u16;
    for destination in destinations {
        let before = bytes.len();
        append_callback_group_bytes(&mut bytes, destination)?;
        let count = u16::try_from(bytes.len() - before).ok()?;
        mats.push(Aarch64CallbackAddressMaterialization {
            destination: destination.clone(),
            materialization_byte_offset: offset,
            materialization_byte_count: count,
            page_relocation_byte_offset: offset,
            page_offset_relocation_byte_offset: offset.checked_add(4)?,
        });
        offset = offset.checked_add(count)?;
    }
    push_encoded(&mut bytes, enc::BL_ZERO.to_le_bytes());
    let fixup = Aarch64NormalizedForeignCallFixup {
        kind: Aarch64NormalizedForeignCallFixupKind::BranchLinkImmediate26FromInstructionToNormalizedForeignImportV1,
        state: if fixed {
            Aarch64NormalizedForeignCallFixupState::UnresolvedFixedActivationFieldV1
        } else {
            Aarch64NormalizedForeignCallFixupState::UnresolvedImportFieldV1
        },
        boundary,
        ordinal,
        opcode_byte_offset: offset,
        patch_byte_offset: offset,
        reference_byte_offset: offset,
        patch_byte_width: PATCH_WIDTH,
        callbacks: mats,
    };
    Some((bytes, fixup))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fixed_activation_call_rejects_callback_materializations() {
        let boundary = BoundaryMachineId::new(1).unwrap();
        let destinations = [Aarch64CallbackMaterializationDestination::Register(
            calling_conventions::MachineRegister::Aarch64X(0),
        )];
        assert!(encode_call_bytes_and_fixup(boundary, 0, false, &destinations).is_some());
        assert!(encode_call_bytes_and_fixup(boundary, 0, true, &destinations).is_none());
        assert!(encode_call_bytes_and_fixup(boundary, 0, true, &[]).is_some());
    }
}
