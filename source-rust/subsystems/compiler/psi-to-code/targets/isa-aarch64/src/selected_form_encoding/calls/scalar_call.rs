// Encodes and validates AArch64 direct internal calls (`bl #0`), tail calls
// (`b #0`), and indirect dynamic-dispatch call templates against the AAPCS64
// and Darwin register-constraint catalogs.

use super::super::enc;
use crate::machine_effects::{Aarch64SelectedAbi, aarch64_selected_abi};
use crate::{aarch64_aapcs64_register_call_keys, aarch64_register_constraint_catalog_for};
use normalized_foreign_call_plan::{
    ScalarCallFixup, ScalarCallTemplate, admit_dynamic_call, row_matches_views,
    verify_dynamic_call_effects,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeKey, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    SelectedInstructionKind as Kind,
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

pub type Aarch64ScalarCallFixup =
    ScalarCallFixup<Aarch64ScalarCallFixupKind, Aarch64ScalarCallFixupState>;
pub type ValidatedAarch64SelectedScalarCallTemplate =
    ScalarCallTemplate<TEMPLATE_LEN, Aarch64ScalarCallFixup>;

pub fn encode_aarch64_selected_scalar_call_template(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    effects: &MachineEncodedEffects,
) -> Result<ValidatedAarch64SelectedScalarCallTemplate, normalized_foreign_call_plan::Error> {
    let callee = kind
        .machine_callee()
        .ok_or(normalized_foreign_call_plan::Error::InstructionKindMismatch)?;
    let is_tail = matches!(kind, Kind::TailCall { .. });
    let template_bytes = if is_tail {
        0x1400_0000_u32.to_le_bytes()
    } else {
        crate::ORDINARY_DIRECT_CALL_BYTES
    };
    validate_aarch64_selected_scalar_call_template(
        target,
        physical,
        kind,
        alternative,
        operand_views,
        effects,
        &template_bytes,
        build_fixup(callee, is_tail),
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
) -> Result<ValidatedAarch64SelectedScalarCallTemplate, normalized_foreign_call_plan::Error> {
    let abi = aarch64_selected_abi(target)
        .map_err(|_| normalized_foreign_call_plan::Error::UnsupportedTarget)?;
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(normalized_foreign_call_plan::Error::NonCanonicalPhysicalModel);
    }
    let callee = kind
        .machine_callee()
        .ok_or(normalized_foreign_call_plan::Error::InstructionKindMismatch)?;
    if alternative != kind.call_alternative_key() {
        return Err(normalized_foreign_call_plan::Error::AlternativeMismatch);
    }
    let (abi_views, abi_effects) = selected_instructions::calls::private_inputs::ordinary_operands(
        physical,
        operand_views,
        effects,
    )
    .ok_or(normalized_foreign_call_plan::Error::OperandViewMismatch)?;
    let is_tail = matches!(kind, Kind::TailCall { .. });
    let expected = if is_tail {
        expected_tail_call_mechanics(abi, physical, &abi_views)?
    } else if matches!(kind, Kind::InvokeNoNormal { .. }) {
        expected_no_normal_mechanics(abi, physical, &abi_views, &abi_effects)?
    } else {
        expected_call_mechanics(abi, physical, kind, &abi_views)?
    };
    if *abi_effects != expected {
        return Err(normalized_foreign_call_plan::Error::EffectMismatch);
    }
    let template_bytes: [u8; TEMPLATE_LEN] = bytes
        .try_into()
        .map_err(|_| normalized_foreign_call_plan::Error::MalformedTemplate)?;
    let expected_word = if is_tail {
        0x1400_0000_u32
    } else {
        enc::BL_ZERO
    };
    if u32::from_le_bytes(template_bytes) != expected_word {
        return Err(normalized_foreign_call_plan::Error::MalformedTemplate);
    }
    if fixup != build_fixup(callee, is_tail) {
        return Err(normalized_foreign_call_plan::Error::FixupMismatch);
    }
    Ok(ValidatedAarch64SelectedScalarCallTemplate::new(
        kind,
        alternative,
        operand_views,
        effects,
        template_bytes,
        fixup,
    ))
}

fn build_fixup(callee: MachineId, is_tail: bool) -> Aarch64ScalarCallFixup {
    Aarch64ScalarCallFixup {
        kind: if is_tail {
            Aarch64ScalarCallFixupKind::BranchImmediate26WordsFromInstructionToInternalMachineV1
        } else {
            Aarch64ScalarCallFixupKind::SignedImmediate26WordsFromInstructionToInternalMachineV1
        },
        state: Aarch64ScalarCallFixupState::UnresolvedZeroImmediateV1,
        callee,
        opcode_byte_offset: 0,
        patch_byte_offset: 0,
        reference_byte_offset: 0,
        patch_byte_width: 4,
    }
}

#[cfg(test)]
pub(in crate::selected_form_encoding) fn canonical_fixup(
    callee: MachineId,
) -> Aarch64ScalarCallFixup {
    build_fixup(callee, false)
}

// Sorted constraint-key subsets cached per ABI (`AAPCS64` / `Darwin`) so
// call validation can binary-search instead of rebuilding key sets per call.
struct CachedCallKeySets {
    unit: Vec<register_model::RegisterConstraintKey>,
    float_scalar: Vec<register_model::RegisterConstraintKey>,
    aggregate: Vec<register_model::RegisterConstraintKey>,
    no_normal: Vec<register_model::RegisterConstraintKey>,
}

impl CachedCallKeySets {
    fn build(darwin: bool) -> Self {
        let mut unit: Vec<_> = if darwin {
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
        let mut float_scalar: Vec<_> = crate::aarch64_float_scalar_call_keys(darwin)
            .into_iter()
            .chain(crate::aarch64_vector128_scalar_call_keys(darwin))
            .collect();
        let mut aggregate: Vec<_> = crate::aarch64_register_aggregate_call_keys(darwin)
            .into_iter()
            .chain(crate::aarch64_mixed_aggregate_call_keys(darwin))
            .chain(crate::aarch64_indirect_aggregate_call_keys(darwin))
            .chain(crate::aarch64_vector128_aggregate_call_keys(darwin))
            .collect();
        let mut no_normal =
            Vec::with_capacity(9 + unit.len() + float_scalar.len() + aggregate.len());
        if darwin {
            no_normal.extend(crate::aarch64_darwin_register_call_keys());
        } else {
            no_normal.extend(aarch64_aapcs64_register_call_keys());
        }
        no_normal.extend_from_slice(&unit);
        no_normal.extend_from_slice(&float_scalar);
        no_normal.extend_from_slice(&aggregate);
        for set in [&mut unit, &mut float_scalar, &mut aggregate, &mut no_normal] {
            set.sort_unstable();
        }
        Self {
            unit,
            float_scalar,
            aggregate,
            no_normal,
        }
    }
}

fn call_key_sets(darwin: bool) -> &'static CachedCallKeySets {
    static AAPCS64: std::sync::OnceLock<CachedCallKeySets> = std::sync::OnceLock::new();
    static DARWIN: std::sync::OnceLock<CachedCallKeySets> = std::sync::OnceLock::new();
    if darwin {
        DARWIN.get_or_init(|| CachedCallKeySets::build(true))
    } else {
        AAPCS64.get_or_init(|| CachedCallKeySets::build(false))
    }
}

fn expected_tail_call_mechanics(
    abi: Aarch64SelectedAbi,
    physical: &ValidatedPhysicalRegisterModel,
    views: &[RegisterViewId],
) -> Result<MachineEncodedEffects, normalized_foreign_call_plan::Error> {
    let keys = &call_key_sets(abi == Aarch64SelectedAbi::Darwin).unit;
    let catalog = aarch64_register_constraint_catalog_for(physical);
    let base = catalog
        .constraints
        .iter()
        .find(|row| row_matches_views(row, views) && keys.binary_search(&row.key).is_ok())
        .ok_or(normalized_foreign_call_plan::Error::OperandViewMismatch)?;
    let stripped = selected_instructions::calls::tail_call::instantiate_constraint(base, physical)
        .ok_or(normalized_foreign_call_plan::Error::EffectMismatch)?;
    let mut expected = effects_from_row(&stripped);
    expected.control = MachineEncodedControlEffect::DirectRelativeTailCallV1;
    Ok(expected)
}

fn effects_from_row(row: &register_model::RegisterInstructionConstraint) -> MachineEncodedEffects {
    MachineEncodedEffects {
        external_operand_reads: row.operand_reads(),
        external_operand_writes: row.operand_writes(),
        implicit_state: selected_instructions::ImplicitMachineState::None,
        implicit_unit_uses: row.implicit_uses.clone(),
        implicit_unit_defs: row.implicit_defs.clone(),
        implicit_unit_clobbers: row.clobbers.clone(),
        memory: MachineEncodedMemoryEffect::NoneV1,
        stack: MachineEncodedStackEffect::UnchangedV1,
        trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        control: MachineEncodedControlEffect::DirectRelativeCallV1,
    }
}

fn expected_no_normal_mechanics(
    abi: Aarch64SelectedAbi,
    physical: &ValidatedPhysicalRegisterModel,
    views: &[RegisterViewId],
    effects: &MachineEncodedEffects,
) -> Result<MachineEncodedEffects, normalized_foreign_call_plan::Error> {
    let keys = &call_key_sets(abi == Aarch64SelectedAbi::Darwin).no_normal;
    let catalog = aarch64_register_constraint_catalog_for(physical);
    for row in &catalog.constraints {
        if row_matches_views(row, views) && keys.binary_search(&row.key).is_ok() {
            let expected = effects_from_row(row);
            if &expected == effects {
                return Ok(expected);
            }
        }
    }
    Err(normalized_foreign_call_plan::Error::EffectMismatch)
}

fn expected_call_mechanics(
    abi: Aarch64SelectedAbi,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    views: &[RegisterViewId],
) -> Result<MachineEncodedEffects, normalized_foreign_call_plan::Error> {
    let darwin = abi == Aarch64SelectedAbi::Darwin;
    let is_unit = matches!(kind, Kind::CallUnit { .. });
    let is_aggregate = matches!(kind, Kind::CallAggregate { .. });
    let is_float_scalar = !is_unit
        && !is_aggregate
        && views.iter().any(|&view| {
            use target_aarch64::Aarch64RegisterBank;
            [Aarch64RegisterBank::D, Aarch64RegisterBank::Q]
                .into_iter()
                .any(|bank| bank.encoding(physical, view).is_some())
        });
    let catalog = aarch64_register_constraint_catalog_for(physical);
    if is_unit || is_aggregate || is_float_scalar {
        let key_sets = call_key_sets(darwin);
        let keys = if is_aggregate {
            &key_sets.aggregate
        } else if is_float_scalar {
            &key_sets.float_scalar
        } else {
            &key_sets.unit
        };
        let row = catalog
            .constraints
            .iter()
            .find(|row| row_matches_views(row, views) && keys.binary_search(&row.key).is_ok())
            .ok_or(normalized_foreign_call_plan::Error::OperandViewMismatch)?;
        return Ok(effects_from_row(row));
    }
    let arity = views
        .len()
        .checked_sub(1)
        .ok_or(normalized_foreign_call_plan::Error::OperandViewMismatch)?;
    let keys = if darwin {
        crate::aarch64_darwin_register_call_keys()
    } else {
        aarch64_aapcs64_register_call_keys()
    };
    let key = *keys
        .get(arity)
        .ok_or(normalized_foreign_call_plan::Error::OperandViewMismatch)?;
    let row = catalog
        .constraints
        .iter()
        .find(|row| row.key == key)
        .expect("canonical scalar-call constraint");
    if !row_matches_views(row, views) {
        return Err(normalized_foreign_call_plan::Error::OperandViewMismatch);
    }
    Ok(effects_from_row(row))
}

pub fn encode_aarch64_selected_dynamic_call_template(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    effects: &MachineEncodedEffects,
) -> Result<(Vec<u8>, MachineEncodedEffects), normalized_foreign_call_plan::Error> {
    let abi = aarch64_selected_abi(target)
        .map_err(|_| normalized_foreign_call_plan::Error::UnsupportedTarget)?;
    let (offset, ordinary_operand_views, abi_effects, selector_operand_index) = admit_dynamic_call(
        physical,
        crate::canonical_aarch64_physical_register_model_identity(),
        kind,
        alternative,
        "x16",
        operand_views,
        effects,
    )?;
    if physical
        .model()
        .view_named("x9")
        .is_some_and(|view| ordinary_operand_views.contains(&view.id))
    {
        return Err(normalized_foreign_call_plan::Error::OperandViewMismatch);
    }
    let baseline = expected_call_mechanics(abi, physical, kind, &ordinary_operand_views)?;
    verify_dynamic_call_effects(physical, &baseline, selector_operand_index, &abi_effects)?;
    // Materialize the 64-bit table offset into `x17`, add the selector base
    // (`x16`), load the target code pointer from `[x17]`, trap via `brk #0` if
    // the slot is null (`cbnz x17, +8` skips the trap), and call via `blr x17`.
    let words = [
        enc::movz(17, offset as u16, 0),
        enc::movk(17, (offset >> 16) as u16, 1),
        enc::movk(17, (offset >> 32) as u16, 2),
        enc::movk(17, (offset >> 48) as u16, 3),
        0x8b11_0211, // add x17, x16, x17
        0xf940_0231, // ldr x17, [x17]
        0xb500_0051, // cbnz x17, #8
        enc::BRK_0,
        0xd63f_0220, // blr x17
    ];
    Ok((enc::to_bytes(&words), effects.clone()))
}
