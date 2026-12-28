// Tests AArch64 machine-effect catalog declarations, target ABI key selection, tail-call instantiation, and corruption rejection.

use super::{
    AARCH64_AAPCS64_RETURN, AARCH64_AAPCS64_RETURN_UNIT, AARCH64_CONDITIONAL_BRANCH,
    AARCH64_COPY_I64, AARCH64_DARWIN_RETURN, AARCH64_DARWIN_RETURN_UNIT, AARCH64_SUBTRACT_I64,
    Aarch64MachineEffectCatalogValidationError, MachineAlternativeApplicability, MachineBarrier,
    MachineCallEffect, MachineEncodedControlEffect, MachineEncodedEffects, MachineSemanticKind,
    MachineSizeKnowledge, NativeTarget, PreparedRegisterConstraintCatalog,
    aarch64_machine_effect_catalog, validate_aarch64_machine_effect_catalog,
};
use crate::{
    Aarch64RegisterConstraintCatalogValidationError, aarch64_register_constraint_catalog,
    validate_aarch64_register_constraint_catalog,
};
use selected_instructions::MachineEncodedStackEffect;

fn constraints() -> PreparedRegisterConstraintCatalog {
    let physical = crate::validated_aarch64_physical_register_model();
    validate_aarch64_register_constraint_catalog(
        aarch64_register_constraint_catalog(physical),
        physical,
    )
    .unwrap_or_else(|error: Aarch64RegisterConstraintCatalogValidationError| panic!("{error}"))
}

fn catalog_for(
    target: NativeTarget,
    constraints: &PreparedRegisterConstraintCatalog,
) -> selected_instructions::MachineEffectCatalog {
    aarch64_machine_effect_catalog(target, constraints).unwrap()
}

fn units_named(register_name: &str) -> Vec<register_model::RegisterUnitId> {
    crate::aarch64_physical_register_model_ref()
        .view_named(register_name)
        .unwrap()
        .units
        .clone()
}

fn assert_alt_corruption_rejected(
    target: NativeTarget,
    constraints: &PreparedRegisterConstraintCatalog,
    catalog: &selected_instructions::MachineEffectCatalog,
    semantic: MachineSemanticKind,
    label: &str,
    mutate: impl FnOnce(&mut selected_instructions::MachineAlternative),
) {
    let mut mutated = catalog.clone();
    mutated
        .declaration_by_semantic_mut(semantic)
        .unwrap()
        .edit_alternatives(|alternatives| mutate(&mut alternatives[0]));
    assert!(
        validate_aarch64_machine_effect_catalog(target, constraints, mutated).is_err(),
        "{label}"
    );
}

#[test]
fn effect_classification_keeps_operand_and_implicit_effects_together() {
    let flags = units_named("nzcv");
    let comparison = super::encoded_effects(MachineSemanticKind::CompareI64, true).unwrap();
    assert_eq!(comparison.external_operand_reads, [0, 1]);
    assert_eq!(comparison.implicit_unit_defs, flags);

    let subtract = super::encoded_effects(MachineSemanticKind::WrappingSubtractI64, true).unwrap();
    assert_eq!(subtract.external_operand_reads, [0, 1]);
    assert_eq!(subtract.external_operand_writes, [2]);
    assert!(subtract.implicit_unit_uses.is_empty());
    assert!(subtract.implicit_unit_defs.is_empty());
    assert!(subtract.implicit_unit_clobbers.is_empty());

    let copied = super::encoded_effects(MachineSemanticKind::CopyBytes, true).unwrap();
    assert_eq!(copied.external_operand_reads, [0, 1, 2]);
    assert_eq!(copied.implicit_unit_clobbers, flags);
    assert_eq!(
        copied.trap,
        super::MachineEncodedTrapBehavior::MayArchitecturalFaultV1
    );
    assert!(matches!(
        copied.memory,
        super::MachineEncodedMemoryEffect::CopyBytesV1 { .. }
    ));

    let loaded = super::encoded_effects(MachineSemanticKind::LoadPacked5, true).unwrap();
    assert_eq!(loaded.external_operand_writes, [1, 2]);
    assert!(matches!(
        loaded.memory,
        super::MachineEncodedMemoryEffect::ReadPointerV1 { byte_count: 5, .. }
    ));
    let returned = super::encoded_effects(MachineSemanticKind::ReturnScalar, true).unwrap();
    assert!(matches!(
        returned.control,
        MachineEncodedControlEffect::ReturnIndirectRegisterV1 { .. }
    ));
}

#[test]
fn effect_classification_requires_context_and_rejects_other_architecture() {
    for semantic in [
        MachineSemanticKind::CallScalar,
        MachineSemanticKind::NormalizedForeignCall,
        MachineSemanticKind::PortWrite,
        MachineSemanticKind::PrivilegedCrash,
        MachineSemanticKind::PackedIntegerBinary512,
        MachineSemanticKind::PackedFmaF32x16,
    ] {
        assert!(matches!(
            super::encoded_effects(semantic, true),
            Err(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch)
        ));
    }
}

#[test]
fn every_saturating_carrier_binds_its_shape_key_size_and_flags() {
    use selected_instructions::{SaturatingCarrier, SaturatingOperation};
    let constraints = constraints();
    let nzcv = units_named("nzcv");
    let semantic_for = |operation, carrier| match operation {
        SaturatingOperation::Add => MachineSemanticKind::SaturatingAdd(carrier),
        SaturatingOperation::Subtract => MachineSemanticKind::SaturatingSubtract(carrier),
        SaturatingOperation::Divide => MachineSemanticKind::SaturatingDivide(carrier),
        SaturatingOperation::Remainder => MachineSemanticKind::SaturatingRemainder(carrier),
        SaturatingOperation::Multiply => MachineSemanticKind::SaturatingMultiply(carrier),
    };
    for target in [NativeTarget::linux_arm64(), NativeTarget::macos_arm64()] {
        let catalog = catalog_for(target, &constraints);
        for carrier in SaturatingCarrier::ALL {
            let signed = carrier.is_signed();
            let narrow = carrier.is_narrow();
            let sibling = match carrier {
                SaturatingCarrier::I8 => SaturatingCarrier::U8,
                SaturatingCarrier::I16 => SaturatingCarrier::U16,
                SaturatingCarrier::I32 => SaturatingCarrier::U32,
                SaturatingCarrier::I64 => SaturatingCarrier::U64,
                SaturatingCarrier::U8 => SaturatingCarrier::I8,
                SaturatingCarrier::U16 => SaturatingCarrier::I16,
                SaturatingCarrier::U32 => SaturatingCarrier::I32,
                SaturatingCarrier::U64 => SaturatingCarrier::I64,
            };
            for operation in [
                SaturatingOperation::Add,
                SaturatingOperation::Subtract,
                SaturatingOperation::Divide,
                SaturatingOperation::Remainder,
                SaturatingOperation::Multiply,
            ] {
                let semantic = semantic_for(operation, carrier);
                let (key, size, writes): (_, u16, &[u16]) = match operation {
                    SaturatingOperation::Add if carrier == SaturatingCarrier::U64 => {
                        (crate::register_model::AARCH64_SATURATING_ADD_U64, 8, &[2])
                    }
                    SaturatingOperation::Add => (
                        crate::register_model::AARCH64_SATURATING_ADD_CLAMPED,
                        if narrow && signed { 28 } else { 16 },
                        &[2, 3],
                    ),
                    SaturatingOperation::Subtract if !signed => (
                        crate::register_model::AARCH64_SATURATING_SUBTRACT_UNSIGNED,
                        8,
                        &[2],
                    ),
                    SaturatingOperation::Subtract => (
                        crate::register_model::AARCH64_SATURATING_SUBTRACT_CLAMPED,
                        if narrow { 28 } else { 16 },
                        &[2, 3],
                    ),
                    SaturatingOperation::Divide if !signed => {
                        (crate::register_model::AARCH64_DIVIDE_U64, 4, &[2])
                    }
                    SaturatingOperation::Divide => (
                        crate::register_model::AARCH64_SATURATING_DIVIDE_SIGNED,
                        if narrow { 16 } else { 24 },
                        &[2, 3],
                    ),
                    SaturatingOperation::Remainder if !signed => {
                        (crate::register_model::AARCH64_REMAINDER_U64, 8, &[2])
                    }
                    SaturatingOperation::Remainder => {
                        (crate::register_model::AARCH64_REMAINDER_I64, 8, &[2])
                    }
                    SaturatingOperation::Multiply if carrier == SaturatingCarrier::U64 => (
                        crate::register_model::AARCH64_SATURATING_MULTIPLY_U64,
                        16,
                        &[2, 3],
                    ),
                    SaturatingOperation::Multiply => (
                        crate::register_model::AARCH64_SATURATING_MULTIPLY_CLAMPED,
                        if !narrow {
                            24
                        } else if signed {
                            28
                        } else {
                            16
                        },
                        &[2, 3],
                    ),
                };
                let declaration = catalog
                    .declaration_by_semantic(semantic)
                    .unwrap_or_else(|| panic!("{semantic:?} declared"));
                assert_eq!(declaration.constraint, key, "{semantic:?}");
                assert_eq!(declaration.alternatives.len(), 1);
                let alternative = &declaration.alternatives[0];
                assert_eq!(
                    alternative.size,
                    MachineSizeKnowledge::ExactBytes(size),
                    "{semantic:?}"
                );
                assert_eq!(alternative.encoded.external_operand_reads, [0, 1]);
                assert_eq!(alternative.encoded.external_operand_writes, writes);
                let defines_nzcv = !(operation == SaturatingOperation::Divide && !signed)
                    && operation != SaturatingOperation::Remainder;
                assert_eq!(
                    alternative.encoded.implicit_unit_defs,
                    if defines_nzcv {
                        nzcv.clone()
                    } else {
                        Vec::new()
                    },
                    "{semantic:?}"
                );
                for corruption in 0..3 {
                    assert_alt_corruption_rejected(
                        target,
                        &constraints,
                        &catalog,
                        semantic,
                        &format!("{semantic:?} corruption {corruption}"),
                        |alternative| match corruption {
                            0 => alternative.encoded.external_operand_writes.clear(),
                            1 => alternative.size = MachineSizeKnowledge::ExactBytes(size + 4),
                            _ => alternative.key.family = semantic_for(operation, sibling).into(),
                        },
                    );
                }
            }
        }
    }
}

#[test]
fn packed_dot_products_keep_target_specific_register_effects() {
    let constraints = constraints();
    for (target, variant, key) in [
        (
            NativeTarget::linux_arm64(),
            1,
            crate::AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG_NEON,
        ),
        (
            NativeTarget::windows_arm64(),
            1,
            crate::AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG_NEON,
        ),
        (
            NativeTarget::macos_arm64(),
            0,
            crate::AARCH64_PACKED_DOT_ADD_U8X16_TO_U32X4_REG,
        ),
    ] {
        let catalog = aarch64_machine_effect_catalog(target, &constraints).unwrap();
        let mut expected = MachineEncodedEffects::fallthrough_v1(vec![0, 1, 2], vec![3]);
        expected.implicit_unit_clobbers = constraints.constraint(key).unwrap().clobbers.clone();
        for semantic in [
            MachineSemanticKind::PackedUdotAddU8x16ToU32x4Reg,
            MachineSemanticKind::PackedSdotAddI8x16ToI32x4Reg,
        ] {
            let declaration = catalog.declaration_by_semantic(semantic).unwrap();
            assert_eq!(declaration.constraint, key);
            assert_eq!(declaration.alternatives.len(), 1);
            let alternative = &declaration.alternatives[0];
            assert_eq!(alternative.key.variant, variant);
            assert_eq!(alternative.encoded, expected);
        }
    }
}

#[test]
fn packed_f16x8_widening_declares_two_vector_results_and_one_scratch_register() {
    use register_model::{RegisterOperandAccess, RegisterOperandConstraint};

    let constraints = constraints();
    let key = crate::AARCH64_PACKED_CONVERT_F16X8_F32X8_REG;
    let row = constraints.constraint(key).unwrap();
    let vector = crate::aarch64_physical_register_model_ref()
        .view_named("q0")
        .unwrap()
        .class;
    let scratch = units_named("x9");
    assert_eq!(
        row.operands,
        [
            RegisterOperandConstraint::allocatable(0, RegisterOperandAccess::Use, vector),
            RegisterOperandConstraint::allocatable(1, RegisterOperandAccess::Def, vector),
            RegisterOperandConstraint::allocatable(2, RegisterOperandAccess::Def, vector),
        ]
    );
    assert_eq!(row.clobbers, scratch);
    let mut expected = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1, 2]);
    expected.implicit_unit_clobbers = scratch;
    for target in [
        NativeTarget::linux_arm64(),
        NativeTarget::macos_arm64(),
        NativeTarget::windows_arm64(),
    ] {
        let catalog = catalog_for(target, &constraints);
        let declaration = catalog
            .declaration_by_semantic(MachineSemanticKind::PackedConvertF16x8ToF32x8Reg)
            .unwrap();
        assert_eq!(declaration.constraint, key);
        assert_eq!(declaration.alternatives.len(), 1);
        assert_eq!(
            declaration.alternatives[0].size,
            MachineSizeKnowledge::ExactBytes(36)
        );
        assert_eq!(declaration.alternatives[0].encoded, expected);
    }
}

#[test]
fn wrapping_remainder_catalog_preserves_inputs_and_flags() {
    let constraints = constraints();
    for target in [NativeTarget::linux_arm64(), NativeTarget::macos_arm64()] {
        let catalog = catalog_for(target, &constraints);
        let declaration = catalog
            .declaration_by_semantic(MachineSemanticKind::WrappingRemainderI64)
            .unwrap();
        assert_eq!(
            declaration.constraint,
            crate::register_model::AARCH64_REMAINDER_I64
        );
        assert_eq!(
            declaration.alternatives[0].size,
            MachineSizeKnowledge::ExactBytes(8)
        );
        assert_eq!(
            declaration.alternatives[0].encoded,
            MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2])
        );
        for corruption in 0..3 {
            assert_alt_corruption_rejected(
                target,
                &constraints,
                &catalog,
                MachineSemanticKind::WrappingRemainderI64,
                &format!("wrapping remainder corruption {corruption}"),
                |alternative| match corruption {
                    0 => alternative.encoded.external_operand_reads.truncate(1),
                    1 => alternative.size = MachineSizeKnowledge::ExactBytes(4),
                    _ => alternative.key.family = MachineSemanticKind::ExactDivideU64.into(),
                },
            );
        }
    }
}

#[test]
fn bitwise_xor_catalog_binds_family_size_and_pure_effects() {
    let constraints = constraints();
    for target in [NativeTarget::linux_arm64(), NativeTarget::macos_arm64()] {
        let catalog = catalog_for(target, &constraints);
        validate_aarch64_machine_effect_catalog(target, &constraints, catalog.clone()).unwrap();
        let declaration = catalog
            .declaration_by_semantic(MachineSemanticKind::BitwiseXorI64)
            .unwrap();
        assert_eq!(declaration.alternatives.len(), 1);
        let alternative = &declaration.alternatives[0];
        assert_eq!(
            alternative.key.family,
            MachineSemanticKind::BitwiseXorI64.into()
        );
        assert_eq!(alternative.size, MachineSizeKnowledge::ExactBytes(4));
        assert_eq!(
            alternative.encoded,
            MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2])
        );
        for corruption in 0..3 {
            assert_alt_corruption_rejected(
                target,
                &constraints,
                &catalog,
                MachineSemanticKind::BitwiseXorI64,
                &format!("bitwise xor corruption {corruption}"),
                |alternative| match corruption {
                    0 => alternative.key.family = MachineSemanticKind::BitwiseAndI64.into(),
                    1 => alternative.encoded.external_operand_reads.truncate(1),
                    _ => alternative.size = MachineSizeKnowledge::ExactBytes(8),
                },
            );
        }
    }
}

#[test]
fn integer_normalization_catalog_binds_identity_size_and_effects() {
    let constraints = constraints();
    for target in [NativeTarget::linux_arm64(), NativeTarget::macos_arm64()] {
        let catalog = catalog_for(target, &constraints);
        validate_aarch64_machine_effect_catalog(target, &constraints, catalog.clone()).unwrap();
        for semantic in [
            MachineSemanticKind::ZeroExtendU16,
            MachineSemanticKind::SignExtendI8,
            MachineSemanticKind::SignExtendI16,
            MachineSemanticKind::SignExtendI32,
        ] {
            let declaration = catalog.declaration_by_semantic(semantic).unwrap();
            assert_eq!(declaration.constraint, AARCH64_COPY_I64);
            assert_eq!(declaration.alternatives.len(), 1);
            let alternative = &declaration.alternatives[0];
            assert_eq!(alternative.key.family, semantic.into());
            assert_eq!(alternative.size, MachineSizeKnowledge::ExactBytes(4));
            assert_eq!(
                alternative.encoded,
                MachineEncodedEffects::fallthrough_v1(vec![0], vec![1])
            );
            for corruption in 0..3 {
                assert_alt_corruption_rejected(
                    target,
                    &constraints,
                    &catalog,
                    semantic,
                    &format!("{semantic:?} corruption {corruption}"),
                    |alternative| match corruption {
                        0 => alternative.key.family = MachineSemanticKind::CopyI64.into(),
                        1 => alternative.size = MachineSizeKnowledge::ExactBytes(1),
                        _ => alternative.encoded.external_operand_reads.clear(),
                    },
                );
            }
        }
    }
}

#[test]
fn catalog_declares_one_flag_transparent_subtraction_alternative() {
    let constraints = constraints();
    let branch_size = MachineSizeKnowledge::EncoderResolved {
        minimum_bytes: 4,
        maximum_bytes: Some(8),
    };
    for target in [NativeTarget::linux_arm64(), NativeTarget::macos_arm64()] {
        let catalog = catalog_for(target, &constraints);
        let subtract = catalog
            .declaration_by_semantic(MachineSemanticKind::ExactSubtractI64)
            .unwrap();
        assert_eq!(subtract.constraint, AARCH64_SUBTRACT_I64);
        let register_effects = constraints
            .catalog()
            .constraint(subtract.constraint)
            .unwrap();
        assert!(register_effects.implicit_uses.is_empty());
        assert!(register_effects.implicit_defs.is_empty());
        assert!(register_effects.clobbers.is_empty());
        assert_eq!(subtract.alternatives.len(), 1);
        assert_eq!(
            subtract.alternatives[0].applicability,
            MachineAlternativeApplicability::Always
        );
        assert_eq!(
            subtract.alternatives[0].size,
            MachineSizeKnowledge::ExactBytes(4)
        );
        let less_than_branch = catalog
            .declaration_by_semantic(MachineSemanticKind::ConditionalBranchU64LessThan)
            .unwrap();
        let signed_less_than_branch = catalog
            .declaration_by_semantic(MachineSemanticKind::ConditionalBranchI64LessThan)
            .unwrap();
        assert_eq!(less_than_branch.constraint, AARCH64_CONDITIONAL_BRANCH);
        assert_eq!(less_than_branch.barrier, MachineBarrier::ControlFlow);
        assert_eq!(less_than_branch.alternatives.len(), 1);
        assert_eq!(less_than_branch.alternatives[0].size, branch_size);
        assert_eq!(
            less_than_branch.alternatives[0].encoded.control,
            MachineEncodedControlEffect::ConditionalRelativeBranchV1
        );
        assert_eq!(
            signed_less_than_branch.constraint,
            AARCH64_CONDITIONAL_BRANCH
        );
        assert_eq!(signed_less_than_branch.alternatives.len(), 1);
        assert_eq!(
            signed_less_than_branch.alternatives[0].key.family,
            selected_instructions::MachineAlternativeFamily::ConditionalBranchI64LessThan
        );
        assert_eq!(signed_less_than_branch.alternatives[0].size, branch_size);
        let scalar_call = catalog
            .declaration_by_semantic(MachineSemanticKind::CallScalar)
            .expect("supported target declares scalar call");
        assert_eq!(
            scalar_call.call,
            MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment: 16,
            }
        );
        assert_eq!(
            scalar_call.alternatives[0].size,
            MachineSizeKnowledge::ExactBytes(4)
        );
        assert_eq!(
            scalar_call.alternatives[0].encoded.control,
            MachineEncodedControlEffect::DirectRelativeCallV1
        );
        assert_eq!(
            scalar_call.alternatives[0].encoded.stack,
            MachineEncodedStackEffect::UnchangedV1
        );
        assert!(validate_aarch64_machine_effect_catalog(target, &constraints, catalog).is_ok());
        let return_unit = catalog_for(target, &constraints)
            .declaration_by_semantic(MachineSemanticKind::ReturnUnit)
            .unwrap()
            .constraint;
        assert!(
            constraints
                .catalog()
                .constraint(return_unit)
                .unwrap()
                .operands
                .is_empty()
        );
    }
}

#[test]
fn semantic_validator_rejects_invented_alias_or_size_semantics() {
    let target = NativeTarget::linux_arm64();
    let constraints = constraints();
    let base = catalog_for(target, &constraints);

    for (semantic, mutate) in [
        (
            MachineSemanticKind::ExactSubtractI64,
            (|alternative: &mut selected_instructions::MachineAlternative| {
                alternative.applicability = MachineAlternativeApplicability::ResultAliasesOperand {
                    result: 2,
                    operand: 0,
                };
            }) as fn(&mut selected_instructions::MachineAlternative),
        ),
        (
            MachineSemanticKind::MaterializeI64,
            (|alternative: &mut selected_instructions::MachineAlternative| {
                alternative.size = MachineSizeKnowledge::ExactBytes(4);
            }) as fn(&mut selected_instructions::MachineAlternative),
        ),
    ] {
        let mut wrong = base.clone();
        wrong
            .declaration_by_semantic_mut(semantic)
            .unwrap()
            .edit_alternatives(|alts| mutate(&mut alts[0]));
        assert_eq!(
            validate_aarch64_machine_effect_catalog(target, &constraints, wrong),
            Err(Aarch64MachineEffectCatalogValidationError::TargetSemanticMismatch)
        );
    }
}

#[test]
fn selected_keys_declare_the_supported_aarch64_pairs() {
    let constraints = constraints();
    for (target, darwin, return_i64, return_unit, exit, write) in [
        (
            NativeTarget::linux_arm64(),
            false,
            AARCH64_AAPCS64_RETURN,
            AARCH64_AAPCS64_RETURN_UNIT,
            crate::AARCH64_HOSTED_EXIT_PROCESS_I32,
            crate::AARCH64_HOSTED_WRITE_BYTE_I32,
        ),
        (
            NativeTarget::macos_arm64(),
            true,
            AARCH64_DARWIN_RETURN,
            AARCH64_DARWIN_RETURN_UNIT,
            crate::AARCH64_DARWIN_HOSTED_EXIT_PROCESS_I32,
            crate::AARCH64_DARWIN_HOSTED_WRITE_BYTE_I32,
        ),
    ] {
        let keys = catalog_for(target, &constraints).selected_keys;
        assert_eq!(keys.return_i64, return_i64);
        assert_eq!(keys.return_unit, return_unit);
        assert_eq!(keys.hosted_exit_process_i32, Some(exit));
        assert_eq!(keys.hosted_write_byte_i32, Some(write));
        for form in selected_instructions::IeeeFloatArithmeticForm::ALL {
            if form.operation.rounding_direction().is_some() && form.operand_count() == 3 {
                assert_eq!(
                    keys.for_semantic(MachineSemanticKind::NearestIeeeFloatArithmetic(form)),
                    Some(crate::AARCH64_IEEE_FLOAT_TERNARY)
                );
            }
        }
        assert_eq!(
            keys.call_unit,
            if darwin {
                crate::aarch64_darwin_register_unit_call_keys()
            } else {
                crate::aarch64_aapcs64_register_unit_call_keys()
            }
        );
        assert_eq!(
            keys.call_unit_mixed,
            (if darwin {
                crate::aarch64_darwin_mixed_unit_call_keys()
            } else {
                crate::aarch64_aapcs64_mixed_unit_call_keys()
            })
            .into_iter()
            .chain(crate::aarch64_vector128_unit_call_keys(darwin))
            .collect::<Vec<_>>()
        );
        let mut expected_scalar = if darwin {
            crate::aarch64_darwin_register_call_keys()
        } else {
            crate::aarch64_aapcs64_register_call_keys()
        };
        expected_scalar.extend(crate::aarch64_float_scalar_call_keys(darwin));
        expected_scalar.extend(crate::aarch64_vector128_scalar_call_keys(darwin));
        assert_eq!(keys.call_scalar, expected_scalar);
        assert_eq!(
            keys.call_aggregate,
            crate::aarch64_register_aggregate_call_keys(darwin)
                .into_iter()
                .chain(crate::aarch64_mixed_aggregate_call_keys(darwin))
                .chain(crate::aarch64_indirect_aggregate_call_keys(darwin))
                .chain(crate::aarch64_vector128_aggregate_call_keys(darwin))
                .collect::<Vec<_>>()
        );
        assert_eq!(
            keys.return_aggregate,
            crate::aarch64_register_aggregate_return_keys(darwin)
                .into_iter()
                .chain(std::iter::once(crate::aarch64_vector128_return_key(darwin)))
                .collect::<Vec<_>>()
        );
        assert_eq!(
            keys.return_float,
            crate::aarch64_float_scalar_return_keys(darwin)
        );
    }
}

#[test]
fn windows_arm64_keeps_x18_reserved_and_declares_no_system_calls() {
    let constraints = constraints();
    let windows = catalog_for(NativeTarget::windows_arm64(), &constraints).selected_keys;
    let darwin = catalog_for(NativeTarget::macos_arm64(), &constraints).selected_keys;
    // Windows reserves x18 for the TEB exactly as Darwin reserves it, so
    // both select the call rows that preserve x18.
    assert_eq!(windows.return_i64, AARCH64_DARWIN_RETURN);
    assert_eq!(windows.call_scalar, darwin.call_scalar);
    assert_eq!(windows.call_aggregate, darwin.call_aggregate);
    assert_eq!(windows.hosted_exit_process_i32, None);
    assert_eq!(windows.hosted_write_byte_i32, None);
}

#[test]
fn hosted_rows_follow_the_declared_target_not_the_format_shape() {
    let constraints = constraints();
    for (base_target, return_i64) in [
        (NativeTarget::linux_arm64(), AARCH64_AAPCS64_RETURN),
        (NativeTarget::macos_arm64(), AARCH64_DARWIN_RETURN),
    ] {
        let undeclared = NativeTarget {
            pointer_size: 4,
            pointer_alignment: 4,
            ..base_target
        };
        let keys = catalog_for(undeclared, &constraints).selected_keys;
        assert_eq!(keys.return_i64, return_i64);
        assert!(keys.hosted_write_byte_i32.is_none());
        assert!(keys.hosted_exit_process_i32.is_none());
    }
}

#[test]
fn tail_call_instantiation_strips_link_register_and_sets_four_byte_branch() {
    let constraints = constraints();
    let physical = crate::validated_aarch64_physical_register_model();
    let link_units = units_named("x30");
    let catalog = catalog_for(NativeTarget::macos_arm64(), &constraints);
    let unit_key = catalog.selected_keys.call_unit[2];
    let unit_row = constraints.constraint(unit_key).unwrap();
    assert!(
        unit_row
            .clobbers
            .iter()
            .any(|unit| link_units.contains(unit))
            || unit_row
                .implicit_defs
                .iter()
                .any(|unit| link_units.contains(unit)),
        "ordinary AArch64 bl row must clobber/def x30"
    );
    let tail_constraint =
        selected_instructions::calls::tail_call::instantiate_constraint(unit_row, physical)
            .expect("unit-call row instantiates a tail-call constraint");
    assert!(
        tail_constraint
            .implicit_defs
            .iter()
            .all(|unit| !link_units.contains(unit)),
        "tail call must not def x30"
    );
    assert!(
        tail_constraint
            .clobbers
            .iter()
            .all(|unit| !link_units.contains(unit)),
        "tail call must not clobber x30"
    );

    let scalar_row = constraints
        .constraint(catalog.selected_keys.call_scalar[0])
        .unwrap();
    assert!(
        selected_instructions::calls::tail_call::instantiate_constraint(scalar_row, physical)
            .is_none(),
        "tail-call constraints must reject rows carrying a result Def operand"
    );

    let base_declaration = catalog
        .declarations
        .iter()
        .find(|row| row.semantic == MachineSemanticKind::TailCall && row.constraint == unit_key)
        .expect("AArch64 catalog declares TailCall for every unit-call key");
    let declaration = selected_instructions::calls::tail_call::instantiate_declaration(
        base_declaration,
        &tail_constraint,
        physical,
    )
    .expect("tail-call declaration instantiates cleanly");
    assert_eq!(declaration.barrier, MachineBarrier::Call);
    let alternative = &declaration.alternatives[0];
    assert_eq!(
        alternative.key.family,
        selected_instructions::MachineAlternativeFamily::TailCall
    );
    assert_eq!(alternative.size, MachineSizeKnowledge::ExactBytes(4));
    assert_eq!(
        alternative.encoded.memory,
        super::MachineEncodedMemoryEffect::NoneV1
    );
    assert_eq!(
        alternative.encoded.stack,
        MachineEncodedStackEffect::UnchangedV1
    );
    assert_eq!(
        alternative.encoded.control,
        MachineEncodedControlEffect::DirectRelativeTailCallV1
    );
    assert!(
        alternative
            .encoded
            .implicit_unit_defs
            .iter()
            .all(|unit| !link_units.contains(unit))
            && alternative
                .encoded
                .implicit_unit_clobbers
                .iter()
                .all(|unit| !link_units.contains(unit))
    );
}
