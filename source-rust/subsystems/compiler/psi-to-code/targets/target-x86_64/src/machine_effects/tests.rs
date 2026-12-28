// Unit tests for x86-64 machine-effect catalog declarations, size bounds, barriers, tail calls, and corruption checks.

use super::{
    Architecture, MachineAlternativeApplicability, MachineBarrier, MachineCallEffect,
    MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect,
    MachineEncodedStackEffect, MachineEncodedTrapBehavior, MachineMemoryEffect,
    MachineTrapBehavior, NativeTarget, ObjectFormat, PreparedRegisterConstraintCatalog, Semantic,
    Size, X86_64_CONDITIONAL_BRANCH, X86_64_COPY_I64, X86_64_MICROSOFT_RETURN,
    X86_64_MICROSOFT_RETURN_UNIT, X86_64_SUBTRACT_I64, X86_64_SYSTEM_V_RETURN,
    X86_64_SYSTEM_V_RETURN_UNIT, X86_64MachineEffectCatalogValidationError,
    validate_x86_64_machine_effect_catalog, x86_64_machine_effect_catalog,
    x86_64_system_v_register_call_keys,
};
use crate::{
    X86_64RegisterConstraintCatalogValidationError, validate_x86_64_register_constraint_catalog,
    x86_64_register_constraint_catalog,
};
use selected_instructions::{
    IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, IeeeFloatToIntegerDomain,
    MachineAlternativeFamily, MachineEffectCatalogValidationError, SaturatingCarrier,
    SaturatingOperation, TrappingForm, TrappingOperation,
};

#[test]
fn effect_classification_keeps_operand_and_implicit_effects_together() {
    let comparison = super::encoded_effects(Semantic::CompareI64, 0).unwrap();
    assert_eq!(comparison.external_operand_reads, [0, 1]);
    assert_eq!(
        comparison.implicit_unit_defs,
        super::units("condition_flags")
    );

    let subtract = super::encoded_effects(Semantic::WrappingSubtractI64, 0).unwrap();
    assert!(subtract.external_operand_reads.is_empty());
    assert_eq!(subtract.external_operand_writes, [2]);
    assert_eq!(
        subtract.implicit_unit_clobbers,
        super::units("condition_flags")
    );

    // LEA-based addition and ordinary moves preserve the comparison flags.
    for semantic in [Semantic::ExactAddI64, Semantic::CopyI64] {
        let effects = super::encoded_effects(semantic, 0).unwrap();
        assert!(effects.implicit_unit_uses.is_empty());
        assert!(effects.implicit_unit_defs.is_empty());
        assert!(effects.implicit_unit_clobbers.is_empty());
    }
    let zero = super::encoded_effects(Semantic::MaterializeI64, 1).unwrap();
    assert_eq!(zero.implicit_unit_clobbers, super::units("condition_flags"));

    let returned = super::encoded_effects(Semantic::ReturnScalar, 0).unwrap();
    assert_eq!(
        returned.control,
        MachineEncodedControlEffect::ReturnFromActivationStackV1
    );
    assert!(matches!(
        returned.stack,
        MachineEncodedStackEffect::PopBytesV1 { byte_count: 8, .. }
    ));
}

#[test]
fn effect_classification_requires_context_for_calls_and_memory_forms() {
    for semantic in [
        Semantic::CallScalar,
        Semantic::NormalizedForeignCall,
        Semantic::Load64,
    ] {
        assert!(matches!(
            super::encoded_effects(semantic, 0),
            Err(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)
        ));
    }
}

fn constraints() -> PreparedRegisterConstraintCatalog {
    let physical = crate::validated_x86_64_physical_register_model();
    validate_x86_64_register_constraint_catalog(
        x86_64_register_constraint_catalog(physical),
        physical,
    )
    .unwrap_or_else(|error: X86_64RegisterConstraintCatalogValidationError| panic!("{error}"))
}

macro_rules! eq {
    ($left:expr => $right:expr) => {
        assert_eq!($left, $right);
    };
}

#[test]
fn catalog_rejects_lost_control_and_segment_clobbers() {
    use selected_instructions::ImplicitMachineState as State;
    let target = NativeTarget::linux_x64();
    let constraints = constraints();
    let catalog = x86_64_machine_effect_catalog(target, &constraints).unwrap();
    for (semantic, missing) in [
        (Semantic::ControlRegisterWrite, State::ControlRead),
        (Semantic::SwapGsBase, State::None),
    ] {
        let mut changed = catalog.clone();
        changed
            .declaration_by_semantic_mut(semantic)
            .unwrap()
            .edit_alternatives(|alternatives| alternatives[0].encoded.implicit_state = missing);
        assert!(matches!(
            validate_x86_64_machine_effect_catalog(target, &constraints, changed),
            Err(X86_64MachineEffectCatalogValidationError::Structural(
                MachineEffectCatalogValidationError::InvalidEncodedEffects(kind)
            )) if kind == semantic
        ));
    }
}

#[test]
fn raw_bit_classification_catalog_admits_real_flag_clobbers() {
    let constraints = constraints();
    let catalog = x86_64_machine_effect_catalog(NativeTarget::linux_x64(), &constraints).unwrap();
    let physical = crate::x86_64_physical_register_model_ref();
    let flags = &physical.view_named("condition_flags").unwrap().units;
    for format in [
        selected_instructions::IeeeFloatFormat::Binary32,
        selected_instructions::IeeeFloatFormat::Binary64,
    ] {
        for operation in [
            IeeeFloatArithmeticOperation::IsNan,
            IeeeFloatArithmeticOperation::IsInfinite,
            IeeeFloatArithmeticOperation::IsFinite,
            IeeeFloatArithmeticOperation::IsNormal,
            IeeeFloatArithmeticOperation::IsSubnormal,
            IeeeFloatArithmeticOperation::Classify,
        ] {
            let row = catalog
                .declaration_by_semantic(Semantic::NearestIeeeFloatArithmetic(
                    IeeeFloatArithmeticForm { operation, format },
                ))
                .unwrap();
            assert_eq!(row.constraint, crate::X86_64_IEEE_FLOAT_CONVERSION_CONTROL);
            let encoded = &row.alternatives[0].encoded;
            assert!(
                flags
                    .iter()
                    .all(|unit| encoded.implicit_unit_clobbers.contains(unit))
            );
            assert_eq!(encoded.external_operand_reads, [0]);
            assert_eq!(encoded.external_operand_writes, [1]);
        }
    }
}

#[test]
fn saturating_catalog_binds_key_size_and_effects_for_every_carrier() {
    use SaturatingCarrier::{I64, U64};
    use SaturatingOperation::{Add, Divide, Multiply, Remainder, Subtract};
    let constraints = constraints();
    let physical = crate::x86_64_physical_register_model_ref();
    let rflags = physical
        .view_named("condition_flags")
        .unwrap()
        .units
        .clone();
    let rdx = physical.view_named("rdx").unwrap().units.clone();
    for target in [NativeTarget::linux_x64(), NativeTarget::windows_x64()] {
        let catalog = x86_64_machine_effect_catalog(target, &constraints).unwrap();
        for operation in [Add, Subtract, Divide, Remainder, Multiply] {
            for carrier in SaturatingCarrier::ALL {
                let semantic = match operation {
                    Add => Semantic::SaturatingAdd(carrier),
                    Subtract => Semantic::SaturatingSubtract(carrier),
                    Divide => Semantic::SaturatingDivide(carrier),
                    Remainder => Semantic::SaturatingRemainder(carrier),
                    Multiply => Semantic::SaturatingMultiply(carrier),
                };
                let (key, size) = match (operation, carrier.is_signed(), carrier) {
                    (Add, _, U64) => (crate::register_model::X86_64_SATURATING_ADD_U64, 19),
                    (Add, true, I64) => (crate::register_model::X86_64_SATURATING_ADD_CLAMPED, 25),
                    (Add, true, _) => (crate::register_model::X86_64_SATURATING_ADD_CLAMPED, 40),
                    (Add, false, _) => (crate::register_model::X86_64_SATURATING_ADD_CLAMPED, 23),
                    (Subtract, false, _) => (
                        crate::register_model::X86_64_SATURATING_SUBTRACT_UNSIGNED,
                        13,
                    ),
                    (Subtract, true, I64) => (
                        crate::register_model::X86_64_SATURATING_SUBTRACT_CLAMPED,
                        25,
                    ),
                    (Subtract, true, _) => (
                        crate::register_model::X86_64_SATURATING_SUBTRACT_CLAMPED,
                        40,
                    ),
                    (Divide, false, _) => (crate::register_model::X86_64_DIVIDE_U64, 3),
                    (Divide, true, I64) => {
                        (crate::register_model::X86_64_SATURATING_DIVIDE_SIGNED, 26)
                    }
                    (Divide, true, _) => {
                        (crate::register_model::X86_64_SATURATING_DIVIDE_SIGNED, 22)
                    }
                    (Remainder, false, _) => (crate::register_model::X86_64_REMAINDER_U64, 8),
                    (Remainder, true, _) => (crate::register_model::X86_64_REMAINDER_I64, 16),
                    (Multiply, _, U64) => {
                        (crate::register_model::X86_64_SATURATING_MULTIPLY_U64, 9)
                    }
                    (Multiply, true, I64) => (
                        crate::register_model::X86_64_SATURATING_MULTIPLY_CLAMPED,
                        29,
                    ),
                    (Multiply, true, _) => (
                        crate::register_model::X86_64_SATURATING_MULTIPLY_CLAMPED,
                        41,
                    ),
                    (Multiply, false, _) => (
                        crate::register_model::X86_64_SATURATING_MULTIPLY_CLAMPED,
                        24,
                    ),
                };
                let division = operation == Divide;
                let remainder = operation == Remainder;
                let three_operand = (operation, carrier) == (Add, U64)
                    || (operation == Subtract && !carrier.is_signed());
                let (reads, writes): (Vec<u16>, Vec<u16>) = if division {
                    (vec![0, 1, 3], vec![2])
                } else if three_operand {
                    (vec![0, 1], vec![2])
                } else {
                    (vec![0, 1], vec![2, 3])
                };
                let declaration = catalog
                    .declaration_by_semantic(semantic)
                    .unwrap_or_else(|| panic!("{semantic:?} declared"));
                assert_eq!(declaration.constraint, key, "{semantic:?}");
                assert_eq!(declaration.alternatives.len(), 1);
                let alternative = &declaration.alternatives[0];
                assert_eq!(
                    alternative.key.family,
                    selected_instructions::MachineAlternativeFamily::from(semantic)
                );
                assert_eq!(alternative.size, Size::ExactBytes(size), "{semantic:?}");
                eq!(alternative.applicability => MachineAlternativeApplicability::Always);
                assert_eq!(
                    alternative.encoded.external_operand_reads, reads,
                    "{semantic:?}"
                );
                assert_eq!(
                    alternative.encoded.external_operand_writes, writes,
                    "{semantic:?}"
                );
                let mut clobbers = rflags.clone();
                if division {
                    clobbers.extend(rdx.iter().copied());
                    clobbers.sort_unstable();
                    clobbers.dedup();
                }
                assert_eq!(alternative.encoded.implicit_unit_clobbers, clobbers);
                assert_eq!(
                    alternative.encoded.trap == MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
                    division || remainder,
                    "{semantic:?}"
                );
                if target != NativeTarget::linux_x64() {
                    continue;
                }
                for corruption in 0..4 {
                    let mut changed = catalog.clone();
                    changed
                        .declaration_by_semantic_mut(semantic)
                        .unwrap()
                        .edit_alternatives(|alts| {
                            let alternative = &mut alts[0];
                            match corruption {
                                0 if division => alternative.encoded.external_operand_reads.truncate(2),
                                0 if three_operand => {
                                    alternative.encoded.external_operand_reads.truncate(1);
                                }
                                0 => alternative.encoded.external_operand_writes.truncate(1),
                                1 => alternative.encoded.implicit_unit_clobbers.clear(),
                                2 => alternative.size = Size::ExactBytes(size + 1),
                                _ => {
                                    let sibling = SaturatingCarrier::ALL[(usize::from(carrier.ordinal())
                                        + 1)
                                        % SaturatingCarrier::ALL.len()];
                                    alternative.key.family = match operation {
                                        Add => selected_instructions::MachineAlternativeFamily::SaturatingAdd(sibling),
                                        Subtract => selected_instructions::MachineAlternativeFamily::SaturatingSubtract(sibling),
                                        Divide => selected_instructions::MachineAlternativeFamily::SaturatingDivide(sibling),
                                        Remainder => selected_instructions::MachineAlternativeFamily::SaturatingRemainder(sibling),
                                        Multiply => selected_instructions::MachineAlternativeFamily::SaturatingMultiply(sibling),
                                    };
                                }
                            }
                        });
                    assert!(
                        validate_x86_64_machine_effect_catalog(target, &constraints, changed)
                            .is_err(),
                        "{semantic:?} corruption {corruption}"
                    );
                }
            }
        }
    }
}

const TRAPPING_SIZES: [[u16; 8]; 9] = [
    [17, 17, 16, 10, 17, 17, 17, 10],
    [17, 17, 16, 10, 17, 17, 17, 10],
    [18, 18, 17, 11, 18, 18, 18, 7],
    [26, 28, 28, 26, 12, 12, 12, 12],
    [29, 31, 31, 29, 15, 15, 15, 15],
    [25, 25, 24, 27, 25, 25, 25, 27],
    [14, 14, 14, 14, 14, 14, 14, 14],
    [14, 14, 13, 3, 14, 14, 14, 14],
    [14, 14, 14, 14, 14, 14, 14, 3],
];

#[test]
fn trapping_catalog_binds_row_size_and_trap_effects_for_every_form() {
    let constraints = constraints();
    let rflags = crate::x86_64_physical_register_model_ref()
        .view_named("condition_flags")
        .unwrap()
        .units
        .clone();
    for target in [NativeTarget::linux_x64(), NativeTarget::windows_x64()] {
        let catalog = x86_64_machine_effect_catalog(target, &constraints).unwrap();
        validate_x86_64_machine_effect_catalog(target, &constraints, catalog.clone()).unwrap();
        for form in TrappingForm::ALL {
            let semantic = Semantic::TrappingInteger(form);
            let (key, reads, writes): (_, Vec<u16>, Vec<u16>) = match (form.operation, form.carrier)
            {
                (TrappingOperation::Divide | TrappingOperation::Remainder, _)
                | (TrappingOperation::Multiply, SaturatingCarrier::U64) => {
                    (crate::X86_64_TRAPPING_FIXED_PAIR, vec![0, 1], vec![2, 3])
                }
                (TrappingOperation::ShiftLeft | TrappingOperation::ShiftRight, _) => {
                    (crate::X86_64_TRAPPING_SHIFT, vec![0, 1], vec![2, 3])
                }
                (TrappingOperation::Convert { .. }, _) => {
                    (crate::X86_64_TRAPPING_CONVERT, vec![0], vec![1, 2])
                }
                _ => (crate::X86_64_TRAPPING_BINARY, vec![0, 1], vec![2, 3]),
            };
            let size = TRAPPING_SIZES[usize::from(form.operation.ordinal())]
                [usize::from(form.carrier.ordinal())];
            let declaration = catalog
                .declaration_by_semantic(semantic)
                .unwrap_or_else(|| panic!("{form:?} declared"));
            assert_eq!(declaration.constraint, key, "{form:?}");
            assert_eq!(declaration.barrier, MachineBarrier::ExternalEffect);
            assert_eq!(declaration.trap, MachineTrapBehavior::TrappingIntegerV1);
            assert_eq!(declaration.memory, MachineMemoryEffect::NoneV1);
            assert_eq!(declaration.call, MachineCallEffect::NoneV1);
            assert_eq!(declaration.alternatives.len(), 1);
            let alternative = &declaration.alternatives[0];
            eq!(alternative.key.family => MachineAlternativeFamily::TrappingInteger(form));
            assert_eq!(alternative.key.variant, 0);
            eq!(alternative.applicability => MachineAlternativeApplicability::Always);
            assert_eq!(alternative.size, Size::ExactBytes(size), "{form:?}");
            assert_eq!(
                alternative.encoded,
                MachineEncodedEffects {
                    external_operand_reads: reads,
                    external_operand_writes: writes,
                    implicit_state: selected_instructions::ImplicitMachineState::None,
                    implicit_unit_uses: vec![],
                    implicit_unit_defs: vec![],
                    implicit_unit_clobbers: rflags.clone(),
                    memory: MachineEncodedMemoryEffect::NoneV1,
                    stack: MachineEncodedStackEffect::UnchangedV1,
                    trap: MachineEncodedTrapBehavior::TrappingIntegerV1,
                    control: MachineEncodedControlEffect::FallThroughOrTrapV1,
                },
                "{form:?}"
            );
            if target != NativeTarget::linux_x64() {
                continue;
            }
            let corruption = form.carrier.ordinal();
            let mut changed = catalog.clone();
            let row = changed.declaration_by_semantic_mut(semantic).unwrap();
            match corruption {
                0 => row.edit_alternatives(|alts| {
                    alts[0].encoded.external_operand_writes.truncate(1);
                }),
                1 => row.edit_alternatives(|alts| {
                    alts[0].encoded.implicit_unit_clobbers.clear();
                }),
                2 => row.edit_alternatives(|alts| {
                    alts[0].size = Size::ExactBytes(size + 1);
                }),
                3 => row.edit_alternatives(|alts| {
                    alts[0].encoded.trap = MachineEncodedTrapBehavior::NeverV1;
                }),
                4 => row.edit_alternatives(|alts| {
                    alts[0].encoded.control = MachineEncodedControlEffect::FallThroughV1;
                }),
                5 => row.edit_alternatives(|alts| {
                    alts[0].key.family = MachineAlternativeFamily::TrappingInteger(
                        TrappingForm::ALL[(usize::from(form.ordinal()) + 1) % TrappingForm::COUNT],
                    );
                }),
                6 => row.trap = MachineTrapBehavior::NeverV1,
                _ => row.barrier = MachineBarrier::None,
            }
            assert!(
                validate_x86_64_machine_effect_catalog(target, &constraints, changed).is_err(),
                "{form:?} corruption {corruption}"
            );
        }
    }
}

#[test]
fn wrapping_remainder_catalog_defines_scratch_and_clobbers_flags() {
    let constraints = constraints();
    for target in [NativeTarget::linux_x64(), NativeTarget::windows_x64()] {
        let catalog = x86_64_machine_effect_catalog(target, &constraints).unwrap();
        let declaration = catalog
            .declaration_by_semantic(Semantic::WrappingRemainderI64)
            .unwrap();
        eq!(declaration.constraint => crate::register_model::X86_64_REMAINDER_I64);
        let alternative = &declaration.alternatives[0];
        assert_eq!(alternative.size, Size::ExactBytes(16));
        assert_eq!(alternative.encoded.external_operand_reads, [0, 1]);
        assert_eq!(alternative.encoded.external_operand_writes, [2, 3]);
        assert_eq!(
            alternative.encoded.implicit_unit_clobbers,
            crate::x86_64_physical_register_model_ref()
                .view_named("condition_flags")
                .unwrap()
                .units
        );
        for corruption in 0..3 {
            let mut changed = catalog.clone();
            changed
                .declaration_by_semantic_mut(Semantic::WrappingRemainderI64)
                .unwrap()
                .edit_alternatives(|alts| {
                    let alternative = &mut alts[0];
                    match corruption {
                        0 => alternative.encoded.external_operand_writes.truncate(1),
                        1 => alternative.encoded.implicit_unit_clobbers.clear(),
                        _ => alternative.size = Size::ExactBytes(3),
                    }
                });
            assert!(validate_x86_64_machine_effect_catalog(target, &constraints, changed).is_err());
        }
    }
}

#[test]
fn bit_count_sizes_account_for_optional_rex_prefix() {
    let catalog = x86_64_machine_effect_catalog(NativeTarget::linux_x64(), &constraints()).unwrap();
    for (semantic, size) in [
        (Semantic::Bmi1TrailingZerosU64, Size::ExactBytes(5)),
        (Semantic::LzcntU64, Size::ExactBytes(5)),
        (Semantic::LzcntU32, crate::encoder_resolved(4, Some(5))),
        (Semantic::TrailingZerosNonZeroU64, Size::ExactBytes(4)),
        (
            Semantic::TrailingZerosNonZeroU32,
            crate::encoder_resolved(3, Some(4)),
        ),
        (
            Semantic::LeadingZerosNonZeroU64,
            crate::encoder_resolved(7, Some(8)),
        ),
        (
            Semantic::LeadingZerosNonZeroU32,
            crate::encoder_resolved(6, Some(8)),
        ),
        (
            Semantic::Bmi1TrailingZerosU32,
            crate::encoder_resolved(4, Some(5)),
        ),
        (
            Semantic::TrailingZerosU64,
            crate::encoder_resolved(11, Some(12)),
        ),
        (
            Semantic::TrailingZerosU32,
            crate::encoder_resolved(10, Some(12)),
        ),
        (
            Semantic::LeadingZerosU64,
            crate::encoder_resolved(14, Some(16)),
        ),
        (
            Semantic::LeadingZerosU32,
            crate::encoder_resolved(13, Some(16)),
        ),
    ] {
        let row = catalog.declaration_by_semantic(semantic).unwrap();
        assert_eq!(row.alternatives[0].size, size, "{semantic:?}");
    }
}

#[test]
fn integer_normalization_catalog_binds_identity_size_and_effects() {
    for target in [NativeTarget::linux_x64(), NativeTarget::windows_x64()] {
        let constraints = constraints();
        let catalog = x86_64_machine_effect_catalog(target, &constraints).unwrap();
        validate_x86_64_machine_effect_catalog(target, &constraints, catalog.clone()).unwrap();
        for (semantic, expected_size) in [
            (Semantic::ZeroExtendU16, crate::encoder_resolved(3, Some(4))),
            (Semantic::SignExtendI8, Size::ExactBytes(4)),
            (Semantic::SignExtendI16, Size::ExactBytes(4)),
            (Semantic::SignExtendI32, Size::ExactBytes(3)),
        ] {
            let declaration = catalog.declaration_by_semantic(semantic).unwrap();
            assert_eq!(declaration.constraint, X86_64_COPY_I64);
            assert_eq!(declaration.alternatives.len(), 1);
            let alternative = &declaration.alternatives[0];
            assert_eq!(alternative.key.family, semantic.into());
            assert_eq!(alternative.size, expected_size);
            eq!(alternative.encoded => MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]));
            for corruption in 0..3 {
                let mut changed = catalog.clone();
                let row = changed.declaration_by_semantic_mut(semantic).unwrap();
                row.edit_alternatives(|alts| match corruption {
                    0 => alts[0].key.family = Semantic::CopyI64.into(),
                    1 => alts[0].size = Size::ExactBytes(1),
                    _ => alts[0].encoded.external_operand_reads.clear(),
                });
                assert!(
                    validate_x86_64_machine_effect_catalog(target, &constraints, changed).is_err()
                );
            }
        }
    }
}

#[test]
fn catalog_declares_alias_safe_subtraction_and_control_barriers() {
    for target in [NativeTarget::linux_x64(), NativeTarget::windows_x64()] {
        let constraints = constraints();
        let catalog = x86_64_machine_effect_catalog(target, &constraints).unwrap();
        let subtract = catalog
            .declaration_by_semantic(Semantic::ExactSubtractI64)
            .unwrap();
        let add = catalog
            .declaration_by_semantic(Semantic::ExactAddI64)
            .unwrap();
        let less_than_branch = catalog
            .declaration_by_semantic(Semantic::ConditionalBranchU64LessThan)
            .unwrap();
        let signed_less_than_branch = catalog
            .declaration_by_semantic(Semantic::ConditionalBranchI64LessThan)
            .unwrap();
        assert_eq!(less_than_branch.constraint, X86_64_CONDITIONAL_BRANCH);
        assert_eq!(less_than_branch.alternatives.len(), 1);
        eq!(less_than_branch.alternatives[0].size => Size::ExactBytes(6));
        assert_eq!(
            less_than_branch.alternatives[0].encoded.control,
            MachineEncodedControlEffect::ConditionalRelativeBranchV1
        );
        eq!(signed_less_than_branch.constraint => X86_64_CONDITIONAL_BRANCH);
        assert_eq!(signed_less_than_branch.alternatives.len(), 1);
        assert_eq!(
            signed_less_than_branch.alternatives[0].key.family,
            selected_instructions::MachineAlternativeFamily::ConditionalBranchI64LessThan
        );
        eq!(signed_less_than_branch.alternatives[0].size => Size::ExactBytes(6));
        eq!(add.alternatives[0].applicability => MachineAlternativeApplicability::Always);
        assert_eq!(subtract.constraint, X86_64_SUBTRACT_I64);
        let register_effects = constraints
            .catalog()
            .constraint(subtract.constraint)
            .unwrap();
        assert!(register_effects.implicit_uses.is_empty());
        assert!(register_effects.implicit_defs.is_empty());
        assert!(!register_effects.clobbers.is_empty());
        assert_eq!(subtract.alternatives.len(), 4);
        assert_eq!(
            subtract.alternatives[0].applicability,
            MachineAlternativeApplicability::ResultAliasesOperands {
                result: 2,
                left: 0,
                right: 1,
            }
        );
        assert_eq!(
            subtract.alternatives[1].applicability,
            MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
                result: 2,
                aliased_operand: 0,
                distinct_operand: 1,
            }
        );
        assert_eq!(
            subtract.alternatives[2].applicability,
            MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
                result: 2,
                aliased_operand: 1,
                distinct_operand: 0,
            }
        );
        assert_eq!(
            subtract.alternatives[3].applicability,
            MachineAlternativeApplicability::ResultDistinctFromOperands {
                result: 2,
                left: 0,
                right: 1,
            }
        );
        #[allow(clippy::wildcard_enum_match_arm)]
        // Subset dispatch over 600+ variant ISA catalog enum.
        let expected_barrier = |semantic: Semantic| match semantic {
            Semantic::ConditionalBranchNonZero
            | Semantic::ConditionalBranchU64LessThan
            | Semantic::ConditionalBranchI64LessThan
            | Semantic::ConditionalBranchU64GreaterOrEqual
            | Semantic::ConditionalBranchI64GreaterOrEqual
            | Semantic::ConditionalBranchU64LessOrEqual
            | Semantic::ConditionalBranchU64GreaterThan
            | Semantic::ReturnScalar
            | Semantic::ReturnAggregate
            | Semantic::Jump
            | Semantic::ReturnUnit
            | Semantic::ConditionalBranchZero
            | Semantic::Crash
            | Semantic::PrivilegedCrash => MachineBarrier::ControlFlow,
            Semantic::CallScalar
            | Semantic::InvokeNoNormal
            | Semantic::CallUnit
            | Semantic::TailCall
            | Semantic::CallAggregate
            | Semantic::NormalizedForeignCall => MachineBarrier::Call,
            Semantic::SaveFloatingControl
            | Semantic::RestoreFloatingControl
            | Semantic::HostedWriteByteI32
            | Semantic::HostedExitProcessI32
            | Semantic::TrappingInteger(_)
            | Semantic::PortWrite
            | Semantic::SystemRegisterRead
            | Semantic::SystemRegisterWrite
            | Semantic::ControlRegisterRead
            | Semantic::ControlRegisterWrite
            | Semantic::GlobalDescriptorTableLoad
            | Semantic::GlobalDescriptorTableStore
            | Semantic::FxStateSave
            | Semantic::FxStateRestore
            | Semantic::PrivilegeInterruptReturn
            | Semantic::PrivilegeInterruptReturnFullContext
            | Semantic::PrivilegeSystemReturn
            | Semantic::PrivilegeSystemReturnFullContext
            | Semantic::TaskRegisterActivate
            | Semantic::TaskRegisterRead
            | Semantic::CodeSegmentReload
            | Semantic::DataSegmentReload
            | Semantic::SegmentSelectorRead
            | Semantic::InstalledInterruptCpuCheck
            | Semantic::InstalledInterruptTaskCommit
            | Semantic::InstalledInterruptTablePublication
            | Semantic::PortRegisterRead
            | Semantic::PortRegisterWrite
            | Semantic::ModelSpecificRead
            | Semantic::ModelSpecificWrite
            | Semantic::ProcessorHalt
            | Semantic::SwapGsBase
            | Semantic::CpuFeatureProbe
            | Semantic::TimeStampCounterRead
            | Semantic::SoftwareInterrupt
            | Semantic::InterruptControl
            | Semantic::CpuPause
            | Semantic::PrefetchRead
            | Semantic::MemoryFence
            | Semantic::AtomicFence
            | Semantic::AtomicAccess(_)
            | Semantic::AccessorScalarAccess(_) => MachineBarrier::ExternalEffect,
            Semantic::NearestIeeeFloatArithmetic(IeeeFloatArithmeticForm {
                operation:
                    IeeeFloatArithmeticOperation::TruncateToInteger {
                        domain: IeeeFloatToIntegerDomain::Trapping,
                        ..
                    },
                ..
            }) => MachineBarrier::ExternalEffect,
            Semantic::FloatResultPolicy(form) if form.can_trap() => MachineBarrier::ExternalEffect,
            _ => MachineBarrier::None,
        };
        for row in &catalog.declarations {
            assert_eq!(
                row.barrier,
                expected_barrier(row.semantic),
                "{:?}",
                row.semantic
            );
        }
        assert!(catalog.declarations.iter().any(|row| matches!(
            row.semantic,
            Semantic::NearestIeeeFloatArithmetic(IeeeFloatArithmeticForm {
                operation: IeeeFloatArithmeticOperation::TruncateToInteger {
                    domain: IeeeFloatToIntegerDomain::Trapping,
                    ..
                },
                ..
            })
        )));
        assert!(catalog.declarations.iter().any(|row| matches!(
            row.semantic,
            Semantic::FloatResultPolicy(form) if form.can_trap()
        )));
        assert!(catalog.declarations.iter().any(|row| matches!(
            row.semantic,
            Semantic::FloatResultPolicy(form) if !form.can_trap()
        )));
        let scalar_call = catalog.declaration_by_semantic(Semantic::CallScalar);
        {
            let scalar_call = scalar_call.expect("supported target declares scalar call");
            assert_eq!(
                scalar_call.call,
                MachineCallEffect::InternalNormalReturnV1 {
                    pre_call_stack_alignment: 16,
                }
            );
            eq!(scalar_call.alternatives[0].size => Size::ExactBytes(5));
            assert!(matches!(
                scalar_call.alternatives[0].encoded.memory,
                MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
                    byte_count: 8,
                    ..
                }
            ));
            assert!(matches!(
                scalar_call.alternatives[0].encoded.stack,
                MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
                    return_address_byte_count: 8,
                    ..
                }
            ));
        }
        let return_unit = catalog
            .declaration_by_semantic(Semantic::ReturnUnit)
            .unwrap();
        assert!(
            constraints
                .catalog()
                .constraint(return_unit.constraint)
                .unwrap()
                .operands
                .is_empty()
        );
        assert!(validate_x86_64_machine_effect_catalog(target, &constraints, catalog).is_ok());
        let ordinary = x86_64_machine_effect_catalog(target, &constraints).unwrap();
        for semantic in [
            Semantic::Load64,
            Semantic::Store64,
            Semantic::FrameAddress,
            Semantic::CallUnit,
        ] {
            assert!(
                ordinary
                    .declarations
                    .iter()
                    .any(|row| row.semantic == semantic)
            );
        }
        let load = ordinary.declaration_by_semantic(Semantic::Load64).unwrap();
        assert_eq!(load.memory, MachineMemoryEffect::ReadPointerV1);
        assert_eq!(
            load.alternatives[0].encoded.memory,
            MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: 8
            }
        );
        assert_eq!(
            load.alternatives[0].encoded.trap,
            MachineEncodedTrapBehavior::MayArchitecturalFaultV1
        );
    }
}

#[test]
fn semantic_validator_rejects_structural_and_target_specific_corruption() {
    let target = NativeTarget::linux_x64();
    let constraints = constraints();
    let mut missing = x86_64_machine_effect_catalog(target, &constraints).unwrap();
    missing.declarations.pop();
    assert!(matches!(
        validate_x86_64_machine_effect_catalog(target, &constraints, missing),
        Err(X86_64MachineEffectCatalogValidationError::Structural(
            MachineEffectCatalogValidationError::DeclarationRosterMismatch
        ))
    ));

    let mut wrong_size = x86_64_machine_effect_catalog(target, &constraints).unwrap();
    wrong_size
        .declaration_by_semantic_mut(Semantic::ExactSubtractI64)
        .unwrap()
        .edit_alternatives(|alts| {
            alts[0].size = Size::ExactBytes(4);
        });
    assert_eq!(
        validate_x86_64_machine_effect_catalog(target, &constraints, wrong_size),
        Err(X86_64MachineEffectCatalogValidationError::TargetSemanticMismatch)
    );

    let mut bad_alias = x86_64_machine_effect_catalog(target, &constraints).unwrap();
    bad_alias
        .declaration_by_semantic_mut(Semantic::ExactSubtractI64)
        .unwrap()
        .edit_alternatives(|alts| {
            alts[0].applicability = MachineAlternativeApplicability::ResultAliasesOperand {
                result: 9,
                operand: 0,
            };
        });
    assert!(matches!(
        validate_x86_64_machine_effect_catalog(target, &constraints, bad_alias),
        Err(X86_64MachineEffectCatalogValidationError::Structural(
            MachineEffectCatalogValidationError::InvalidAlternativeApplicability(
                Semantic::ExactSubtractI64
            )
        ))
    ));

    let target = NativeTarget::windows_x64();
    let mut wrong_memory = x86_64_machine_effect_catalog(target, &constraints).unwrap();
    wrong_memory
        .declaration_by_semantic_mut(Semantic::Store64)
        .unwrap()
        .edit_alternatives(|alts| {
            alts[0].encoded.memory = MachineEncodedMemoryEffect::NoneV1;
        });
    assert!(validate_x86_64_machine_effect_catalog(target, &constraints, wrong_memory).is_err());
}

#[test]
fn selected_keys_declare_the_supported_x86_64_pairs() {
    let constraints = constraints();
    let sysv_call = x86_64_system_v_register_call_keys()[0];
    let microsoft_call = crate::x86_64_microsoft_register_call_keys()[0];
    for (target, return_i64, return_unit, call) in [
        (
            NativeTarget::linux_x64(),
            X86_64_SYSTEM_V_RETURN,
            X86_64_SYSTEM_V_RETURN_UNIT,
            sysv_call,
        ),
        (
            NativeTarget::macos_x64(),
            X86_64_SYSTEM_V_RETURN,
            X86_64_SYSTEM_V_RETURN_UNIT,
            sysv_call,
        ),
        (
            NativeTarget::windows_x64(),
            X86_64_MICROSOFT_RETURN,
            X86_64_MICROSOFT_RETURN_UNIT,
            microsoft_call,
        ),
        (
            NativeTarget::uefi_x64(),
            X86_64_MICROSOFT_RETURN,
            X86_64_MICROSOFT_RETURN_UNIT,
            microsoft_call,
        ),
    ] {
        let catalog = x86_64_machine_effect_catalog(target, &constraints).unwrap();
        let keys = &catalog.selected_keys;
        for form in selected_instructions::IeeeFloatArithmeticForm::ALL {
            if form.operation.rounding_direction().is_some() && form.operand_count() == 3 {
                assert_eq!(
                    keys.for_semantic(Semantic::NearestIeeeFloatArithmetic(form)),
                    None
                );
            }
        }
        assert_eq!(keys.return_i64, return_i64);
        assert_eq!(keys.return_unit, return_unit);
        assert!(keys.call_scalar.contains(&call));
        assert_eq!(keys.call_scalar[0], call);
        let hosted = target == NativeTarget::linux_x64() || target == NativeTarget::macos_x64();
        assert_eq!(
            keys.hosted_write_byte_i32.is_some(),
            hosted,
            "hosted write byte is declared only for the exact Linux and Intel macOS targets"
        );
        assert_eq!(keys.hosted_exit_process_i32.is_some(), hosted);
    }
}

#[test]
fn selected_keys_fail_closed_on_undeclared_pairs() {
    let constraints = constraints();
    let aarch64_elf = NativeTarget {
        architecture: Architecture::Aarch64,
        object_format: ObjectFormat::Elf,
        pointer_size: 8,
        pointer_alignment: 8,
    };
    assert_eq!(
        x86_64_machine_effect_catalog(aarch64_elf, &constraints),
        Err(X86_64MachineEffectCatalogValidationError::TargetArchitectureMismatch)
    );
    assert_eq!(
        crate::machine_effects::x86_64_selected_abi(aarch64_elf),
        Err(X86_64MachineEffectCatalogValidationError::UnsupportedTargetAbi)
    );
}

#[test]
fn hosted_rows_follow_the_declared_target_not_the_format_shape() {
    let constraints = constraints();
    let undeclared_elf = NativeTarget {
        pointer_size: 4,
        pointer_alignment: 4,
        ..NativeTarget::linux_x64()
    };
    let keys = x86_64_machine_effect_catalog(undeclared_elf, &constraints)
        .unwrap()
        .selected_keys;
    assert_eq!(keys.return_i64, X86_64_SYSTEM_V_RETURN);
    assert!(keys.hosted_write_byte_i32.is_none());
    assert!(keys.hosted_exit_process_i32.is_none());
}

#[test]
fn tail_call_instantiation_sets_five_byte_jump_without_stack_push() {
    let constraints = constraints();
    let physical = crate::validated_x86_64_physical_register_model();
    let catalog = x86_64_machine_effect_catalog(NativeTarget::linux_x64(), &constraints).unwrap();
    let unit_key = catalog.selected_keys.call_unit[2];
    let unit_row = constraints.constraint(unit_key).unwrap();
    let tail_constraint =
        selected_instructions::calls::tail_call::instantiate_constraint(unit_row, physical)
            .expect("unit-call row instantiates a tail-call constraint");
    assert_eq!(tail_constraint.operands.len(), 2);
    assert_eq!(tail_constraint.clobbers, unit_row.clobbers);

    let scalar_key = catalog.selected_keys.call_scalar[0];
    let scalar_row = constraints.constraint(scalar_key).unwrap();
    assert!(
        selected_instructions::calls::tail_call::instantiate_constraint(scalar_row, physical)
            .is_none(),
        "tail-call constraints must reject rows carrying a result Def operand"
    );

    let base_declaration = catalog
        .declarations
        .iter()
        .find(|row| row.semantic == Semantic::TailCall && row.constraint == unit_key)
        .expect("x86-64 catalog declares TailCall for every unit-call key");
    let declaration = selected_instructions::calls::tail_call::instantiate_declaration(
        base_declaration,
        &tail_constraint,
        physical,
    )
    .expect("tail-call declaration instantiates cleanly");
    assert_eq!(declaration.barrier, MachineBarrier::Call);
    let alt = &declaration.alternatives[0];
    assert_eq!(alt.key.family, MachineAlternativeFamily::TailCall);
    assert_eq!(alt.size, Size::ExactBytes(5));
    assert_eq!(alt.encoded.memory, MachineEncodedMemoryEffect::NoneV1);
    assert_eq!(alt.encoded.stack, MachineEncodedStackEffect::UnchangedV1);
    assert_eq!(
        alt.encoded.control,
        MachineEncodedControlEffect::DirectRelativeTailCallV1
    );
}

#[test]
fn scan_byte_sequence_declares_compact_low_gpr_minimum_bytes() {
    let constraints = constraints();
    let catalog = x86_64_machine_effect_catalog(NativeTarget::windows_x64(), &constraints).unwrap();
    let declaration = catalog
        .declaration_by_semantic(Semantic::ScanByteSequence)
        .expect("ScanByteSequence declaration present");
    assert_eq!(
        declaration.alternatives[0].size,
        crate::encoder_resolved(13, None)
    );
}

#[test]
fn accessor_scalar_access_size_bounds_cover_all_encoded_widths_and_registers() {
    use isa_x86_64::encode_x86_64_selected_memory_form;
    use selected_instructions::{
        AccessorScalarForm, MachineAlternativeKey, SelectedInstructionKind,
    };

    let constraints = constraints();
    let physical = crate::validated_x86_64_physical_register_model();
    let catalog = x86_64_machine_effect_catalog(NativeTarget::linux_x64(), &constraints).unwrap();
    let view = |name: &str| physical.model().view_named(name).unwrap().id;
    let register_pairs = [
        [view("rax"), view("rcx")],
        [view("rsi"), view("rdi")],
        [view("rbp"), view("rax")],
        [view("r12"), view("r15")],
    ];
    let displacements = [0u32, 4, 1024];

    for form in AccessorScalarForm::ALL {
        let decl = catalog
            .declaration_by_semantic(Semantic::AccessorScalarAccess(form))
            .expect("AccessorScalarAccess declaration present");
        let Size::EncoderResolved {
            minimum_bytes,
            maximum_bytes: Some(maximum_bytes),
        } = decl.alternatives[0].size
        else {
            panic!("expected bounded EncoderResolved size for {form:?}");
        };
        let key = MachineAlternativeKey {
            family: MachineAlternativeFamily::AccessorScalarAccess(form),
            variant: 0,
        };
        let mut observed_min = usize::MAX;
        let mut observed_max = 0usize;
        for ops in register_pairs {
            for byte_offset in displacements {
                let kind = SelectedInstructionKind::AccessorScalarAccess {
                    form,
                    byte_offset,
                    contract: [7; 32],
                };
                let encoded = encode_x86_64_selected_memory_form(
                    physical,
                    kind,
                    key,
                    &ops,
                    i64::from(byte_offset),
                )
                .unwrap();
                let len = encoded.bytes().len();
                assert!(
                    len >= usize::from(minimum_bytes) && len <= usize::from(maximum_bytes),
                    "encoded length {len} outside declared [{minimum_bytes}, {maximum_bytes}] for {form:?} disp={byte_offset}"
                );
                observed_min = observed_min.min(len);
                observed_max = observed_max.max(len);
            }
        }
        assert_eq!(observed_min, usize::from(minimum_bytes), "{form:?}");
        assert_eq!(observed_max, usize::from(maximum_bytes), "{form:?}");
    }
}
