// Encodes and validates x86-64 direct internal calls, tail calls, and dynamic indirect call templates.

use crate::machine_effects::{X86_64SelectedAbi, x86_64_selected_abi};
use crate::{x86_64_register_constraint_catalog_for, x86_64_system_v_register_call_keys};
use register_model::{
    RegisterConstraintKey, RegisterInstructionConstraint, RegisterViewId,
    ValidatedPhysicalRegisterModel,
};
use selected_instructions::{
    MachineAlternativeFamily, MachineAlternativeKey, MachineEncodedEffects, SelectedInstructionKind,
};
use semantic_vocabulary::MachineId;
use std::sync::OnceLock;
use target::NativeTarget;

pub(crate) const X86_64_SCALAR_CALL_TEMPLATE_BYTE_COUNT: usize = 5;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86_64ScalarCallFixupKind {
    Relative32FromNextInstructionToInternalMachineV1,
    JumpRelative32FromNextInstructionToInternalMachineV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86_64ScalarCallFixupState {
    UnresolvedZeroFieldV1,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct X86_64ScalarCallFixup {
    pub kind: X86_64ScalarCallFixupKind,
    pub state: X86_64ScalarCallFixupState,
    pub callee: MachineId,
    pub opcode_byte_offset: u16, // Always 0 (`0xe8` for `call`, `0xe9` for tail `jmp`).
    pub patch_byte_offset: u16,  // Always 1 (start of the 4-byte `rel32` field).
    pub reference_byte_offset: u16, // Always 5 (next-instruction RIP from which `rel32` is measured).
    pub patch_byte_width: u8,       // Always 4 bytes.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedX86_64SelectedScalarCallTemplate {
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: Vec<RegisterViewId>,
    effects: MachineEncodedEffects,
    bytes: [u8; X86_64_SCALAR_CALL_TEMPLATE_BYTE_COUNT],
    fixup: X86_64ScalarCallFixup,
}

impl ValidatedX86_64SelectedScalarCallTemplate {
    pub const fn kind(&self) -> SelectedInstructionKind {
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
    pub const fn bytes(&self) -> &[u8; X86_64_SCALAR_CALL_TEMPLATE_BYTE_COUNT] {
        &self.bytes
    }
    pub const fn fixup(&self) -> X86_64ScalarCallFixup {
        self.fixup
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86_64ScalarCallTemplateError {
    UnsupportedTarget,
    NonCanonicalPhysicalModel,
    InstructionKindMismatch,
    AlternativeMismatch,
    OperandViewMismatch,
    EffectMismatch,
    MalformedTemplate,
    FixupMismatch,
}

wire::invalid_error_display!(X86_64ScalarCallTemplateError, "x86-64 scalar-call template");

// Sorted, deduplicated constraint-key tables cached once per ABI (`OnceLock`)
// so call validation can check membership with `binary_search` without rebuilding key lists.
struct CachedCallKeySets {
    tail_and_unit: Vec<RegisterConstraintKey>, // Sorted keys for `TailCall` and `CallUnit`.
    aggregate: Vec<RegisterConstraintKey>, // Sorted keys for `CallAggregate` (direct, mixed, indirect, vector128).
    float_scalar: Vec<RegisterConstraintKey>, // Sorted keys for scalar calls carrying XMM operands.
    no_normal: Vec<RegisterConstraintKey>, // Sorted union of all call keys for `InvokeNoNormal`.
}

impl CachedCallKeySets {
    fn build(ms: bool) -> Self {
        let mut tail_and_unit: Vec<_> = if ms {
            crate::x86_64_microsoft_register_unit_call_keys()
                .into_iter()
                .chain(crate::x86_64_microsoft_mixed_unit_call_keys())
                .collect()
        } else {
            crate::x86_64_system_v_register_unit_call_keys()
                .into_iter()
                .chain(crate::x86_64_system_v_mixed_unit_call_keys())
                .collect()
        };
        let mut aggregate: Vec<_> = if ms {
            crate::register_model::x86_64_microsoft_aggregate_call_keys()
                .into_iter()
                .chain(crate::x86_64_microsoft_mixed_aggregate_call_keys())
                .chain(crate::x86_64_indirect_aggregate_call_keys(true))
                .collect()
        } else {
            crate::register_model::x86_64_system_v_aggregate_call_keys()
                .into_iter()
                .chain(crate::x86_64_system_v_mixed_aggregate_call_keys())
                .chain(crate::x86_64_indirect_aggregate_call_keys(false))
                .chain(crate::x86_64_system_v_vector128_aggregate_call_keys())
                .collect()
        };
        let mut float_scalar = crate::x86_64_float_scalar_call_keys(ms);
        let mut no_normal: Vec<_> = if ms {
            crate::x86_64_microsoft_register_call_keys()
                .into_iter()
                .collect()
        } else {
            x86_64_system_v_register_call_keys().into_iter().collect()
        };
        no_normal.extend_from_slice(&tail_and_unit);
        no_normal.extend_from_slice(&aggregate);
        no_normal.extend_from_slice(&float_scalar);

        tail_and_unit.sort_unstable();
        tail_and_unit.dedup();
        aggregate.sort_unstable();
        aggregate.dedup();
        float_scalar.sort_unstable();
        float_scalar.dedup();
        no_normal.sort_unstable();
        no_normal.dedup();

        Self {
            tail_and_unit,
            aggregate,
            float_scalar,
            no_normal,
        }
    }
}

fn cached_call_key_sets(abi: X86_64SelectedAbi) -> &'static CachedCallKeySets {
    static SYSTEM_V: OnceLock<CachedCallKeySets> = OnceLock::new();
    static MICROSOFT: OnceLock<CachedCallKeySets> = OnceLock::new();
    match abi {
        X86_64SelectedAbi::SystemV => SYSTEM_V.get_or_init(|| CachedCallKeySets::build(false)),
        X86_64SelectedAbi::Microsoft => MICROSOFT.get_or_init(|| CachedCallKeySets::build(true)),
    }
}

fn row_matches_views(
    row: &RegisterInstructionConstraint,
    operand_views: &[RegisterViewId],
) -> bool {
    row.operands.len() == operand_views.len()
        && row
            .operands
            .iter()
            .zip(operand_views)
            .all(|(o, v)| o.fixed_view == Some(*v))
}

fn canonical_fixup(callee: MachineId) -> X86_64ScalarCallFixup {
    X86_64ScalarCallFixup {
        kind: X86_64ScalarCallFixupKind::Relative32FromNextInstructionToInternalMachineV1,
        state: X86_64ScalarCallFixupState::UnresolvedZeroFieldV1,
        callee,
        opcode_byte_offset: 0,
        patch_byte_offset: 1,
        reference_byte_offset: 5,
        patch_byte_width: 4,
    }
}

fn canonical_tail_fixup(callee: MachineId) -> X86_64ScalarCallFixup {
    X86_64ScalarCallFixup {
        kind: X86_64ScalarCallFixupKind::JumpRelative32FromNextInstructionToInternalMachineV1,
        state: X86_64ScalarCallFixupState::UnresolvedZeroFieldV1,
        callee,
        opcode_byte_offset: 0,
        patch_byte_offset: 1,
        reference_byte_offset: 5,
        patch_byte_width: 4,
    }
}

fn matches_ordinary_scalar_operand_views(
    abi: X86_64SelectedAbi,
    physical: &ValidatedPhysicalRegisterModel,
    arity: usize,
    operand_views: &[RegisterViewId],
) -> bool {
    let arguments: &[&str] = match abi {
        X86_64SelectedAbi::SystemV => &["rdi", "rsi", "rdx", "rcx", "r8", "r9"],
        X86_64SelectedAbi::Microsoft => &["rcx", "rdx", "r8", "r9"],
    };
    let model = physical.model();
    arguments
        .iter()
        .copied()
        .take(arity)
        .chain(["rax"])
        .zip(operand_views.iter().copied())
        .all(|(name, view_id)| {
            model
                .view_named(name)
                .is_some_and(|view| view.id == view_id)
        })
}

fn expected_effects(
    abi: X86_64SelectedAbi,
    physical: &ValidatedPhysicalRegisterModel,
    arity: usize,
) -> MachineEncodedEffects {
    let catalog = x86_64_register_constraint_catalog_for(physical);
    let key = match abi {
        X86_64SelectedAbi::SystemV => x86_64_system_v_register_call_keys()[arity],
        X86_64SelectedAbi::Microsoft => crate::x86_64_microsoft_register_call_keys()[arity],
    };
    let row = catalog.constraint(key).expect("canonical scalar-call row");
    let rsp = physical
        .model()
        .view_named("rsp")
        .expect("canonical rsp")
        .id;
    let mut effects = crate::machine_effects::user_direct_call_effects(row, rsp);
    effects.external_operand_reads = (0..arity as u16).collect();
    effects.external_operand_writes = vec![arity as u16];
    effects
}

fn expected_call_mechanics(
    abi: X86_64SelectedAbi,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    operand_views: &[RegisterViewId],
) -> Result<MachineEncodedEffects, X86_64ScalarCallTemplateError> {
    let unit = matches!(kind, SelectedInstructionKind::CallUnit { .. });
    let aggregate = matches!(kind, SelectedInstructionKind::CallAggregate { .. });
    let float_scalar = !unit
        && !aggregate
        && operand_views.iter().any(|&id| {
            target_x86_64::X86VectorBank::Xmm
                .encoding(physical, id)
                .is_some()
        });
    if unit || aggregate || float_scalar {
        let key_sets = cached_call_key_sets(abi);
        let keys: &[RegisterConstraintKey] = if aggregate {
            &key_sets.aggregate
        } else if float_scalar {
            &key_sets.float_scalar
        } else {
            &key_sets.tail_and_unit
        };
        let catalog = x86_64_register_constraint_catalog_for(physical);
        let row = catalog
            .constraints
            .iter()
            .find(|row| {
                row_matches_views(row, operand_views) && keys.binary_search(&row.key).is_ok()
            })
            .ok_or(X86_64ScalarCallTemplateError::OperandViewMismatch)?;
        // The same catalog includes private direct calls. Check the dispatch
        // scratch registers before using a matching row as an indirect call.
        selected_instructions::calls::dynamic::instantiate_constraint(row, physical)
            .ok_or(X86_64ScalarCallTemplateError::OperandViewMismatch)?;
        let rsp = physical
            .model()
            .view_named("rsp")
            .ok_or(X86_64ScalarCallTemplateError::NonCanonicalPhysicalModel)?
            .id;
        Ok(crate::machine_effects::user_direct_call_effects(row, rsp))
    } else {
        let max_arity = match abi {
            X86_64SelectedAbi::SystemV => 6,
            X86_64SelectedAbi::Microsoft => 4,
        };
        let arity = operand_views
            .len()
            .checked_sub(1)
            .filter(|&count| count <= max_arity)
            .ok_or(X86_64ScalarCallTemplateError::OperandViewMismatch)?;
        if !matches_ordinary_scalar_operand_views(abi, physical, arity, operand_views) {
            return Err(X86_64ScalarCallTemplateError::OperandViewMismatch);
        }
        Ok(expected_effects(abi, physical, arity))
    }
}

pub fn encode_x86_64_selected_scalar_call_template(
    target: NativeTarget,
    constraint: RegisterConstraintKey,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    effects: &MachineEncodedEffects,
) -> Result<ValidatedX86_64SelectedScalarCallTemplate, X86_64ScalarCallTemplateError> {
    let callee = kind
        .machine_callee()
        .ok_or(X86_64ScalarCallTemplateError::InstructionKindMismatch)?;
    let is_tail = matches!(kind, SelectedInstructionKind::TailCall { .. });
    let template_bytes = if is_tail {
        [0xe9, 0, 0, 0, 0]
    } else {
        crate::ORDINARY_DIRECT_CALL_BYTES
    };
    let fixup = if is_tail {
        canonical_tail_fixup(callee)
    } else {
        canonical_fixup(callee)
    };
    validate_x86_64_selected_scalar_call_template(
        target,
        constraint,
        physical,
        kind,
        alternative,
        operand_views,
        effects,
        &template_bytes,
        fixup,
    )
}

pub fn validate_x86_64_selected_scalar_call_template(
    target: NativeTarget,
    constraint: RegisterConstraintKey,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    effects: &MachineEncodedEffects,
    bytes: &[u8],
    fixup: X86_64ScalarCallFixup,
) -> Result<ValidatedX86_64SelectedScalarCallTemplate, X86_64ScalarCallTemplateError> {
    let abi = x86_64_selected_abi(target)
        .map_err(|_| X86_64ScalarCallTemplateError::UnsupportedTarget)?;
    if physical.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64ScalarCallTemplateError::NonCanonicalPhysicalModel);
    }
    let callee = kind
        .machine_callee()
        .ok_or(X86_64ScalarCallTemplateError::InstructionKindMismatch)?;
    if alternative != kind.call_alternative_key() {
        return Err(X86_64ScalarCallTemplateError::AlternativeMismatch);
    }
    let (abi_views, abi_effects) = selected_instructions::calls::private_inputs::ordinary_operands(
        physical,
        operand_views,
        effects,
    )
    .ok_or(X86_64ScalarCallTemplateError::OperandViewMismatch)?;
    // A zero-argument call has identical operand views in both banks. Use
    // the selected constraint to identify the ABI before checking its effects.
    let abi = if abi == X86_64SelectedAbi::Microsoft
        && cached_call_key_sets(X86_64SelectedAbi::SystemV)
            .no_normal
            .binary_search(&constraint)
            .is_ok()
    {
        X86_64SelectedAbi::SystemV
    } else {
        abi
    };
    let keys = target_x86_64::x86_64_call_bank(abi);
    let admitted = matches!(kind, SelectedInstructionKind::CallScalar { .. })
        && keys.call_scalar.contains(&constraint)
        || matches!(kind, SelectedInstructionKind::CallAggregate { .. })
            && keys.call_aggregate.contains(&constraint)
        || matches!(
            kind,
            SelectedInstructionKind::CallUnit { .. } | SelectedInstructionKind::TailCall { .. }
        ) && (keys.call_unit.contains(&constraint)
            || keys.call_unit_mixed.contains(&constraint))
        || matches!(kind, SelectedInstructionKind::InvokeNoNormal { .. })
            && keys.invoke_no_normal.contains(&constraint);
    if !admitted {
        return Err(X86_64ScalarCallTemplateError::InstructionKindMismatch);
    }
    let catalog = x86_64_register_constraint_catalog_for(physical);
    let row = catalog
        .constraint(constraint)
        .filter(|row| row_matches_views(row, &abi_views))
        .ok_or(X86_64ScalarCallTemplateError::OperandViewMismatch)?;
    let is_tail = matches!(kind, SelectedInstructionKind::TailCall { .. });
    let expected = if is_tail {
        crate::machine_effects::user_direct_tail_call_effects(row)
    } else {
        let stack_pointer = physical
            .model()
            .view_named("rsp")
            .ok_or(X86_64ScalarCallTemplateError::NonCanonicalPhysicalModel)?
            .id;
        crate::machine_effects::user_direct_call_effects(row, stack_pointer)
    };
    if *abi_effects != expected {
        return Err(X86_64ScalarCallTemplateError::EffectMismatch);
    }
    let bytes: [u8; X86_64_SCALAR_CALL_TEMPLATE_BYTE_COUNT] = bytes
        .try_into()
        .map_err(|_| X86_64ScalarCallTemplateError::MalformedTemplate)?;
    let expected_bytes = if is_tail {
        [0xe9, 0, 0, 0, 0]
    } else {
        [0xe8, 0, 0, 0, 0]
    };
    if bytes != expected_bytes {
        return Err(X86_64ScalarCallTemplateError::MalformedTemplate);
    }
    let expected_fixup = if is_tail {
        canonical_tail_fixup(callee)
    } else {
        canonical_fixup(callee)
    };
    if fixup != expected_fixup {
        return Err(X86_64ScalarCallTemplateError::FixupMismatch);
    }
    Ok(ValidatedX86_64SelectedScalarCallTemplate {
        kind,
        alternative,
        operand_views: operand_views.to_vec(),
        effects: effects.clone(),
        bytes,
        fixup,
    })
}

pub fn encode_x86_64_selected_dynamic_call_template(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: SelectedInstructionKind,
    alternative: MachineAlternativeKey,
    operand_views: &[RegisterViewId],
    effects: &MachineEncodedEffects,
) -> Result<(Vec<u8>, MachineEncodedEffects), X86_64ScalarCallTemplateError> {
    let abi = x86_64_selected_abi(target)
        .map_err(|_| X86_64ScalarCallTemplateError::UnsupportedTarget)?;
    if physical.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(X86_64ScalarCallTemplateError::NonCanonicalPhysicalModel);
    }
    let offset = kind
        .call_target()
        .and_then(|target| target.indirect_code_offset())
        .ok_or(X86_64ScalarCallTemplateError::InstructionKindMismatch)?;
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let family = match kind {
        SelectedInstructionKind::CallUnit { .. } => MachineAlternativeFamily::CallUnit,
        SelectedInstructionKind::CallScalar { .. } => MachineAlternativeFamily::CallScalar,
        SelectedInstructionKind::CallAggregate { .. } => MachineAlternativeFamily::CallAggregate,
        _ => return Err(X86_64ScalarCallTemplateError::InstructionKindMismatch),
    };
    if alternative != (MachineAlternativeKey { family, variant: 1 }) {
        return Err(X86_64ScalarCallTemplateError::AlternativeMismatch);
    }
    let selector = physical
        .model()
        .view_named("r11")
        .ok_or(X86_64ScalarCallTemplateError::OperandViewMismatch)?
        .id;
    let (views, abi_effects) = selected_instructions::calls::private_inputs::ordinary_operands(
        physical,
        operand_views,
        effects,
    )
    .ok_or(X86_64ScalarCallTemplateError::OperandViewMismatch)?;
    let mut ordinary = views.into_owned();
    let selector_position = ordinary
        .iter()
        .position(|view| *view == selector)
        .ok_or(X86_64ScalarCallTemplateError::OperandViewMismatch)?;
    ordinary.remove(selector_position);
    let baseline = expected_call_mechanics(abi, physical, kind, &ordinary)?;
    if selector_position != baseline.external_operand_reads.len() {
        return Err(X86_64ScalarCallTemplateError::OperandViewMismatch);
    }
    let expected = selected_instructions::calls::dynamic::encoded_effects(
        &baseline,
        physical.model().architecture,
    )
    .ok_or(X86_64ScalarCallTemplateError::EffectMismatch)?;
    if *abi_effects != expected {
        return Err(X86_64ScalarCallTemplateError::EffectMismatch);
    }
    let offset_bytes = offset.to_le_bytes();
    // `movabs r10, offset; mov r11, [r11 + r10]; test r11, r11; jnz +2; ud2; call r11`:
    // loads the indirect code pointer from the selector base in `r11`, traps on null, then calls.
    let bytes = [
        0x49,
        0xba,
        offset_bytes[0],
        offset_bytes[1],
        offset_bytes[2],
        offset_bytes[3],
        offset_bytes[4],
        offset_bytes[5],
        offset_bytes[6],
        offset_bytes[7],
        0x4f,
        0x8b,
        0x1c,
        0x13,
        0x4d,
        0x85,
        0xdb,
        0x75,
        0x02,
        0x0f,
        0x0b,
        0x41,
        0xff,
        0xd3,
    ];
    Ok((bytes.to_vec(), effects.clone()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use selected_instructions::SelectedCallTarget;

    #[test]
    fn ninth_input_is_read_before_the_scalar_result_redefines_rax() {
        let physical = target_x86_64::validated_x86_64_physical_register_model();
        let catalog = x86_64_register_constraint_catalog_for(physical);
        let key = x86_64_system_v_register_call_keys()[9];
        let row = catalog
            .constraints
            .iter()
            .find(|row| row.key == key)
            .unwrap();
        let views: Vec<_> = row
            .operands
            .iter()
            .map(|operand| operand.fixed_view.unwrap())
            .collect();
        let result = physical.model().view_named("rax").unwrap().id;
        assert_eq!(&views[8..], &[result, result]);
        let mut effects = expected_effects(X86_64SelectedAbi::SystemV, physical, 9);
        let kind = SelectedInstructionKind::CallScalar {
            target: SelectedCallTarget::Machine(MachineId::new(1).unwrap()),
        };
        let encode = |effects: &MachineEncodedEffects| {
            encode_x86_64_selected_scalar_call_template(
                NativeTarget::windows_x64(),
                key,
                physical,
                kind,
                kind.call_alternative_key(),
                &views,
                effects,
            )
        };
        encode(&effects).unwrap();
        assert_eq!(effects.external_operand_reads.pop(), Some(8));
        assert_eq!(
            encode(&effects).unwrap_err(),
            X86_64ScalarCallTemplateError::EffectMismatch
        );
    }

    #[test]
    fn private_registers_are_valid_only_for_direct_call_templates() {
        let physical = target_x86_64::validated_x86_64_physical_register_model();
        let catalog = x86_64_register_constraint_catalog_for(physical);
        let stack_pointer = physical.model().view_named("rsp").unwrap().id;
        let keys = target_x86_64::x86_64_call_bank(X86_64SelectedAbi::SystemV);
        let direct = SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Machine(MachineId::new(1).unwrap()),
        };
        let dynamic = SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Callable {
                contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
            },
        };
        assert_eq!(keys.call_unit.len(), 10);
        for (count, &key) in keys.call_unit.iter().enumerate().skip(6) {
            let row = catalog
                .constraints
                .iter()
                .find(|row| row.key == key)
                .unwrap();
            let mut views: Vec<_> = row
                .operands
                .iter()
                .map(|operand| operand.fixed_view.unwrap())
                .collect();
            let effects = crate::machine_effects::user_direct_call_effects(row, stack_pointer);
            for target in [
                NativeTarget::windows_x64(),
                NativeTarget::linux_x64(),
                NativeTarget::macos_x64(),
            ] {
                let encoded = encode_x86_64_selected_scalar_call_template(
                    target,
                    key,
                    physical,
                    direct,
                    direct.call_alternative_key(),
                    &views,
                    &effects,
                )
                .unwrap();
                assert_eq!(encoded.bytes(), &[0xe8, 0, 0, 0, 0]);
            }
            let indirect =
                expected_call_mechanics(X86_64SelectedAbi::SystemV, physical, dynamic, &views);
            if count == 6 {
                assert_eq!(indirect.unwrap(), effects);
            } else {
                assert_eq!(
                    indirect.unwrap_err(),
                    X86_64ScalarCallTemplateError::OperandViewMismatch
                );
                views.swap(5, 6);
                assert_eq!(
                    encode_x86_64_selected_scalar_call_template(
                        NativeTarget::windows_x64(),
                        key,
                        physical,
                        direct,
                        direct.call_alternative_key(),
                        &views,
                        &effects,
                    )
                    .unwrap_err(),
                    X86_64ScalarCallTemplateError::OperandViewMismatch
                );
            }
        }
    }
}
