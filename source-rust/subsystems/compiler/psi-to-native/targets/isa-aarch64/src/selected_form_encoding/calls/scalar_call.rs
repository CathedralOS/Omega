use super::super::enc;
use crate::machine_effects::{Aarch64SelectedAbi, aarch64_selected_abi};
use crate::{aarch64_aapcs64_register_call_keys, aarch64_register_constraint_catalog_for};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily as Fam, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior, SelectedInstructionKind as Kind,
};
use semantic_vocabulary::MachineId;
use target::NativeTarget;

const TEMPLATE_LEN: usize = 4;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64ScalarCallFixupKind {
    SignedImmediate26WordsFromInstructionToInternalMachineV1,
    BranchImmediate26WordsFromInstructionToInternalMachineV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64ScalarCallFixupState {
    UnresolvedZeroImmediateV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Aarch64ScalarCallFixup {
    pub kind: Aarch64ScalarCallFixupKind,
    pub state: Aarch64ScalarCallFixupState,
    pub callee: MachineId,
    pub opcode_byte_offset: u16,
    pub patch_byte_offset: u16,
    pub reference_byte_offset: u16,
    pub patch_byte_width: u8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedAarch64SelectedScalarCallTemplate {
    kind: Kind,
    alternative: MachineAlternativeKey,
    operand_views: Vec<RegisterViewId>,
    effects: MachineEncodedEffects,
    bytes: [u8; TEMPLATE_LEN],
    fixup: Aarch64ScalarCallFixup,
}

impl ValidatedAarch64SelectedScalarCallTemplate {
    pub const fn kind(&self) -> Kind {
        self.kind
    }
    pub const fn alternative(&self) -> MachineAlternativeKey {
        self.alternative
    }
    pub fn operand_views(&self) -> &[RegisterViewId] {
        &self.operand_views
    }
    pub const fn effects(&self) -> &MachineEncodedEffects {
        &self.effects
    }
    pub const fn bytes(&self) -> &[u8; TEMPLATE_LEN] {
        &self.bytes
    }
    pub const fn fixup(&self) -> Aarch64ScalarCallFixup {
        self.fixup
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64ScalarCallTemplateError {
    UnsupportedTarget,
    NonCanonicalPhysicalModel,
    InstructionKindMismatch,
    AlternativeMismatch,
    OperandViewMismatch,
    EffectMismatch,
    MalformedTemplate,
    FixupMismatch,
}

impl std::fmt::Display for Aarch64ScalarCallTemplateError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "invalid AArch64 scalar-call template: {self:?}")
    }
}

impl std::error::Error for Aarch64ScalarCallTemplateError {}

pub fn encode_aarch64_selected_scalar_call_template(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    effects: &MachineEncodedEffects,
) -> Result<ValidatedAarch64SelectedScalarCallTemplate, Aarch64ScalarCallTemplateError> {
    let callee = kind
        .machine_callee()
        .ok_or(Aarch64ScalarCallTemplateError::InstructionKindMismatch)?;
    let is_tail = matches!(kind, Kind::TailCall { .. });
    let template_bytes = if is_tail {
        0x1400_0000_u32.to_le_bytes()
    } else {
        crate::ORDINARY_DIRECT_CALL_BYTES
    };
    let fixup = if is_tail {
        canonical_tail_fixup(callee)
    } else {
        canonical_fixup(callee)
    };
    validate_aarch64_selected_scalar_call_template(
        target,
        physical,
        kind,
        alternative,
        operand_views,
        effects,
        &template_bytes,
        fixup,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn validate_aarch64_selected_scalar_call_template(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    effects: &MachineEncodedEffects,
    bytes: &[u8],
    fixup: Aarch64ScalarCallFixup,
) -> Result<ValidatedAarch64SelectedScalarCallTemplate, Aarch64ScalarCallTemplateError> {
    let abi = aarch64_selected_abi(target)
        .map_err(|_| Aarch64ScalarCallTemplateError::UnsupportedTarget)?;
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Aarch64ScalarCallTemplateError::NonCanonicalPhysicalModel);
    }
    let callee = kind
        .machine_callee()
        .ok_or(Aarch64ScalarCallTemplateError::InstructionKindMismatch)?;
    if alternative != kind.call_alternative_key() {
        return Err(Aarch64ScalarCallTemplateError::AlternativeMismatch);
    }
    let (abi_views, abi_effects) = selected_instructions::calls::private_inputs::ordinary_operands(
        physical,
        operand_views,
        effects,
    )
    .ok_or(Aarch64ScalarCallTemplateError::OperandViewMismatch)?;
    let is_tail = matches!(kind, Kind::TailCall { .. });
    let (_, expected) = if is_tail {
        expected_tail_call_mechanics(abi, physical, &abi_views)?
    } else if matches!(kind, Kind::InvokeNoNormal { .. }) {
        expected_no_normal_mechanics(abi, physical, &abi_views, &abi_effects)?
    } else {
        expected_call_mechanics(abi, physical, kind, &abi_views)?
    };
    if *abi_effects != expected {
        return Err(Aarch64ScalarCallTemplateError::EffectMismatch);
    }
    let bytes: [u8; TEMPLATE_LEN] = bytes
        .try_into()
        .map_err(|_| Aarch64ScalarCallTemplateError::MalformedTemplate)?;
    let expected_word = if is_tail {
        0x1400_0000_u32
    } else {
        enc::BL_ZERO
    };
    if u32::from_le_bytes(bytes) != expected_word {
        return Err(Aarch64ScalarCallTemplateError::MalformedTemplate);
    }
    let expected_fixup = if is_tail {
        canonical_tail_fixup(callee)
    } else {
        canonical_fixup(callee)
    };
    if fixup != expected_fixup {
        return Err(Aarch64ScalarCallTemplateError::FixupMismatch);
    }
    Ok(ValidatedAarch64SelectedScalarCallTemplate {
        kind,
        alternative,
        operand_views: operand_views.to_vec(),
        effects: effects.clone(),
        bytes,
        fixup,
    })
}

pub(in crate::selected_form_encoding) fn canonical_fixup(
    callee: MachineId,
) -> Aarch64ScalarCallFixup {
    Aarch64ScalarCallFixup {
        kind: Aarch64ScalarCallFixupKind::SignedImmediate26WordsFromInstructionToInternalMachineV1,
        state: Aarch64ScalarCallFixupState::UnresolvedZeroImmediateV1,
        callee,
        opcode_byte_offset: 0,
        patch_byte_offset: 0,
        reference_byte_offset: 0,
        patch_byte_width: 4,
    }
}

pub(in crate::selected_form_encoding) fn canonical_tail_fixup(
    callee: MachineId,
) -> Aarch64ScalarCallFixup {
    Aarch64ScalarCallFixup {
        kind: Aarch64ScalarCallFixupKind::BranchImmediate26WordsFromInstructionToInternalMachineV1,
        state: Aarch64ScalarCallFixupState::UnresolvedZeroImmediateV1,
        callee,
        opcode_byte_offset: 0,
        patch_byte_offset: 0,
        reference_byte_offset: 0,
        patch_byte_width: 4,
    }
}

fn expected_tail_call_mechanics(
    abi: Aarch64SelectedAbi,
    physical: &ValidatedPhysicalRegisterModel,
    views: &[RegisterViewId],
) -> Result<(Vec<RegisterViewId>, MachineEncodedEffects), Aarch64ScalarCallTemplateError> {
    let darwin = abi == Aarch64SelectedAbi::Darwin;
    let keys: Vec<_> = if darwin {
        crate::aarch64_darwin_register_unit_call_keys()
            .into_iter()
            .chain(crate::aarch64_darwin_mixed_unit_call_keys())
            .chain(crate::aarch64_vector128_unit_call_keys(true))
            .collect()
    } else {
        crate::aarch64_aapcs64_register_unit_call_keys()
            .into_iter()
            .chain(crate::aarch64_aapcs64_mixed_unit_call_keys())
            .chain(crate::aarch64_vector128_unit_call_keys(false))
            .collect()
    };
    let catalog = aarch64_register_constraint_catalog_for(physical);
    let base = catalog
        .constraints
        .iter()
        .find(|row| keys.contains(&row.key) && row_matches_views(row, views))
        .ok_or(Aarch64ScalarCallTemplateError::OperandViewMismatch)?;
    let stripped = selected_instructions::calls::tail_call::instantiate_constraint(base, physical)
        .ok_or(Aarch64ScalarCallTemplateError::EffectMismatch)?;
    let mut expected = effects_from_row(&stripped);
    expected.control = MachineEncodedControlEffect::DirectRelativeTailCallV1;
    Ok((views.to_vec(), expected))
}

fn effects_from_row(row: &register_model::RegisterInstructionConstraint) -> MachineEncodedEffects {
    MachineEncodedEffects {
        external_operand_reads: row.operand_reads(),
        external_operand_writes: row.operand_writes(),
        implicit_unit_uses: row.implicit_uses.clone(),
        implicit_unit_defs: row.implicit_defs.clone(),
        implicit_unit_clobbers: row.clobbers.clone(),
        memory: MachineEncodedMemoryEffect::NoneV1,
        stack: MachineEncodedStackEffect::UnchangedV1,
        trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        control: MachineEncodedControlEffect::DirectRelativeCallV1,
    }
}

fn row_matches_views(
    row: &register_model::RegisterInstructionConstraint,
    views: &[RegisterViewId],
) -> bool {
    row.operands.len() == views.len()
        && row
            .operands
            .iter()
            .zip(views)
            .all(|(op, view)| op.fixed_view == Some(*view))
}

fn expected_no_normal_mechanics(
    abi: Aarch64SelectedAbi,
    physical: &ValidatedPhysicalRegisterModel,
    views: &[RegisterViewId],
    effects: &MachineEncodedEffects,
) -> Result<(Vec<RegisterViewId>, MachineEncodedEffects), Aarch64ScalarCallTemplateError> {
    let darwin = abi == Aarch64SelectedAbi::Darwin;
    let mut keys: Vec<_> = if darwin {
        crate::aarch64_darwin_register_call_keys()
            .into_iter()
            .chain(crate::aarch64_darwin_register_unit_call_keys())
            .chain(crate::aarch64_darwin_mixed_unit_call_keys())
            .collect()
    } else {
        aarch64_aapcs64_register_call_keys()
            .into_iter()
            .chain(crate::aarch64_aapcs64_register_unit_call_keys())
            .chain(crate::aarch64_aapcs64_mixed_unit_call_keys())
            .collect()
    };
    keys.extend(crate::aarch64_float_scalar_call_keys(darwin));
    keys.extend(crate::aarch64_vector128_unit_call_keys(darwin));
    keys.extend(crate::aarch64_vector128_scalar_call_keys(darwin));
    keys.extend(crate::aarch64_register_aggregate_call_keys(darwin));
    keys.extend(crate::aarch64_mixed_aggregate_call_keys(darwin));
    keys.extend(crate::aarch64_indirect_aggregate_call_keys(darwin));
    keys.extend(crate::aarch64_vector128_aggregate_call_keys(darwin));
    let catalog = aarch64_register_constraint_catalog_for(physical);
    for row in &catalog.constraints {
        if keys.contains(&row.key) && row_matches_views(row, views) {
            let expected = effects_from_row(row);
            if &expected == effects {
                return Ok((views.to_vec(), expected));
            }
        }
    }
    Err(Aarch64ScalarCallTemplateError::EffectMismatch)
}

fn expected_call_mechanics(
    abi: Aarch64SelectedAbi,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    views: &[RegisterViewId],
) -> Result<(Vec<RegisterViewId>, MachineEncodedEffects), Aarch64ScalarCallTemplateError> {
    let darwin = abi == Aarch64SelectedAbi::Darwin;
    let unit = matches!(kind, Kind::CallUnit { .. });
    let aggregate = matches!(kind, Kind::CallAggregate { .. });
    let float_scalar = !unit
        && !aggregate
        && views.iter().any(|id| {
            physical
                .model()
                .views
                .iter()
                .any(|v| v.id == *id && (v.name.starts_with('d') || v.name.starts_with('q')))
        });
    let catalog = aarch64_register_constraint_catalog_for(physical);
    if unit || aggregate || float_scalar {
        let keys: Vec<_> = if aggregate {
            crate::aarch64_register_aggregate_call_keys(darwin)
                .into_iter()
                .chain(crate::aarch64_mixed_aggregate_call_keys(darwin))
                .chain(crate::aarch64_indirect_aggregate_call_keys(darwin))
                .chain(crate::aarch64_vector128_aggregate_call_keys(darwin))
                .collect()
        } else if float_scalar {
            crate::aarch64_float_scalar_call_keys(darwin)
                .into_iter()
                .chain(crate::aarch64_vector128_scalar_call_keys(darwin))
                .collect()
        } else if darwin {
            crate::aarch64_darwin_register_unit_call_keys()
                .into_iter()
                .chain(crate::aarch64_darwin_mixed_unit_call_keys())
                .chain(crate::aarch64_vector128_unit_call_keys(true))
                .collect()
        } else {
            crate::aarch64_aapcs64_register_unit_call_keys()
                .into_iter()
                .chain(crate::aarch64_aapcs64_mixed_unit_call_keys())
                .chain(crate::aarch64_vector128_unit_call_keys(false))
                .collect()
        };
        let row = catalog
            .constraints
            .iter()
            .find(|row| keys.contains(&row.key) && row_matches_views(row, views))
            .ok_or(Aarch64ScalarCallTemplateError::OperandViewMismatch)?;
        return Ok((views.to_vec(), effects_from_row(row)));
    }
    let arity = views
        .len()
        .checked_sub(1)
        .filter(|&a| a <= 8)
        .ok_or(Aarch64ScalarCallTemplateError::OperandViewMismatch)?;
    let expected_views: Vec<_> = ["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"]
        .into_iter()
        .take(arity)
        .chain(["x0"])
        .map(|name| physical.model().view_named(name).expect("ABI reg").id)
        .collect();
    if views != expected_views {
        return Err(Aarch64ScalarCallTemplateError::OperandViewMismatch);
    }
    let key = if darwin {
        crate::aarch64_darwin_register_call_keys()[arity]
    } else {
        aarch64_aapcs64_register_call_keys()[arity]
    };
    let row = catalog
        .constraints
        .iter()
        .find(|r| r.key == key)
        .expect("canonical scalar-call constraint");
    Ok((expected_views, effects_from_row(row)))
}

pub fn encode_aarch64_selected_dynamic_call_template(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    effects: &MachineEncodedEffects,
) -> Result<(Vec<u8>, MachineEncodedEffects), Aarch64ScalarCallTemplateError> {
    let abi = aarch64_selected_abi(target)
        .map_err(|_| Aarch64ScalarCallTemplateError::UnsupportedTarget)?;
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Aarch64ScalarCallTemplateError::NonCanonicalPhysicalModel);
    }
    let Some(offset) = kind.call_target().and_then(|t| t.indirect_code_offset()) else {
        return Err(Aarch64ScalarCallTemplateError::InstructionKindMismatch);
    };
    let family = match kind {
        Kind::CallUnit { .. } => Fam::CallUnit,
        Kind::CallScalar { .. } => Fam::CallScalar,
        Kind::CallAggregate { .. } => Fam::CallAggregate,
        _ => return Err(Aarch64ScalarCallTemplateError::InstructionKindMismatch),
    };
    if alternative != (MachineAlternativeKey { family, variant: 1 }) {
        return Err(Aarch64ScalarCallTemplateError::AlternativeMismatch);
    }
    let selector = physical
        .model()
        .view_named("x16")
        .ok_or(Aarch64ScalarCallTemplateError::OperandViewMismatch)?
        .id;
    let (views, abi_effects) = selected_instructions::calls::private_inputs::ordinary_operands(
        physical,
        operand_views,
        effects,
    )
    .ok_or(Aarch64ScalarCallTemplateError::OperandViewMismatch)?;
    let mut ordinary = views.into_owned();
    let pos = ordinary
        .iter()
        .position(|v| *v == selector)
        .ok_or(Aarch64ScalarCallTemplateError::OperandViewMismatch)?;
    ordinary.remove(pos);
    let (_, baseline) = expected_call_mechanics(abi, physical, kind, &ordinary)?;
    if pos != baseline.external_operand_reads.len() {
        return Err(Aarch64ScalarCallTemplateError::OperandViewMismatch);
    }
    let expected = selected_instructions::calls::dynamic::encoded_effects(
        &baseline,
        physical.model().architecture,
    )
    .ok_or(Aarch64ScalarCallTemplateError::EffectMismatch)?;
    if *abi_effects != expected {
        return Err(Aarch64ScalarCallTemplateError::EffectMismatch);
    }
    let words = [
        enc::movz(17, offset as u16, 0),
        enc::movk(17, (offset >> 16) as u16, 1),
        enc::movk(17, (offset >> 32) as u16, 2),
        enc::movk(17, (offset >> 48) as u16, 3),
        0x8b11_0211,
        0xf940_0231,
        0xb500_0051,
        enc::BRK_0,
        0xd63f_0220,
    ];
    Ok((enc::to_bytes(&words), effects.clone()))
}
