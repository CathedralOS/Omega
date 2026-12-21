// Unit tests verifying declaration, operand-custody, control-flow, memory, stack, and foreign-call validation rules.

use super::{
    MachineAlternativeApplicability, MachineBarrier, MachineEffectCatalogValidationError,
    MachineEffectDeclaration, MachineEncodedControlEffect, MachineEncodedEffects,
    MachineEncodedMemoryEffect, MachineEncodedStackEffect, MachineEncodedTrapBehavior,
    MachineSemanticKind, MachineSizeKnowledge, RegisterInstructionConstraint,
    RegisterOperandAccess, validate_declaration,
};
use crate::MachineMemoryEffect::NoneV1;
use crate::MachineTrapBehavior::NeverV1;
use crate::{MachineAlternative, MachineAlternativeKey, MachineLatencyKnowledge};
use register_model::RegisterUnitId;
use register_model::{
    RegisterClassId, RegisterConstraintFamily, RegisterConstraintId, RegisterConstraintKey,
    RegisterOperandConstraint, RegisterViewId,
};

fn instruction_constraint(
    variant: u32,
    accesses: &[RegisterOperandAccess],
) -> RegisterInstructionConstraint {
    RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: RegisterConstraintKey::instruction(variant),
        operands: accesses
            .iter()
            .enumerate()
            .map(|(operand, access)| operand_row(operand as u16, *access))
            .collect(),
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
    }
}

fn operand_row(operand: u16, access: RegisterOperandAccess) -> RegisterOperandConstraint {
    RegisterOperandConstraint {
        operand,
        access,
        class: RegisterClassId(0),
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    }
}

fn always_alternative(
    family: impl Into<crate::MachineAlternativeFamily>,
    bytes: u16,
    encoded: MachineEncodedEffects,
) -> MachineAlternative {
    MachineAlternative {
        key: MachineAlternativeKey {
            family: family.into(),
            variant: 0,
        },
        applicability: MachineAlternativeApplicability::Always,
        size: MachineSizeKnowledge::ExactBytes(bytes),
        latency: MachineLatencyKnowledge::StableBaselineUnavailable,
        encoded,
    }
}

#[test]
fn float_conversion_policy_traps_require_the_exact_control_surface() {
    use crate::{
        IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, IeeeFloatFormat,
        IeeeFloatIntegerCarrier, IeeeFloatToIntegerDomain,
    };
    let mut constraint = instruction_constraint(
        42,
        &[RegisterOperandAccess::Use, RegisterOperandAccess::Def],
    );
    constraint.clobbers = vec![RegisterUnitId(1)];
    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
    encoded.implicit_unit_clobbers = constraint.clobbers.clone();
    encoded.trap = MachineEncodedTrapBehavior::TrappingIntegerV1;
    encoded.control = MachineEncodedControlEffect::FallThroughOrTrapV1;
    let semantic = |domain| {
        MachineSemanticKind::NearestIeeeFloatArithmetic(IeeeFloatArithmeticForm {
            operation: IeeeFloatArithmeticOperation::TruncateToInteger {
                target: IeeeFloatIntegerCarrier::I32,
                domain,
            },
            format: IeeeFloatFormat::Binary64,
        })
    };
    let source = MachineEffectDeclaration {
        semantic: semantic(IeeeFloatToIntegerDomain::Trapping),
        constraint: constraint.key,
        memory: NoneV1,
        trap: crate::MachineTrapBehavior::TrappingIntegerV1,
        barrier: MachineBarrier::ExternalEffect,
        call: crate::MachineCallEffect::NoneV1,
        cleanup: crate::MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(
                semantic(IeeeFloatToIntegerDomain::Trapping),
                32,
                encoded,
            )]
            .map(std::sync::Arc::new),
        ),
    };
    validate_declaration(target::Architecture::X86_64, &constraint, &source).unwrap();
    for mutation in 0..7 {
        let mut changed = source.clone();
        match mutation {
            0 => changed.barrier = MachineBarrier::None,
            1 => changed.trap = NeverV1,
            2 => changed.edit_alternatives(|alts| {
                alts[0].encoded.trap = MachineEncodedTrapBehavior::NeverV1;
            }),
            3 => changed.edit_alternatives(|alts| {
                alts[0].encoded.control = MachineEncodedControlEffect::FallThroughV1;
            }),
            4 => changed.edit_alternatives(|alts| {
                alts[0].encoded.implicit_unit_clobbers.clear();
            }),
            _ => {
                changed.semantic = semantic(if mutation == 5 {
                    IeeeFloatToIntegerDomain::Exact
                } else {
                    IeeeFloatToIntegerDomain::Saturating
                });
                let family = changed.semantic.into();
                changed.edit_alternatives(|alts| {
                    alts[0].key.family = family;
                });
            }
        }
        assert!(
            validate_declaration(target::Architecture::X86_64, &constraint, &changed).is_err(),
            "mutation {mutation}"
        );
    }
}

#[test]
fn byte_copy_catalog_requires_dynamic_operands_and_early_clobbers() {
    let mut constraint = instruction_constraint(
        42,
        &[
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Def,
            RegisterOperandAccess::Def,
        ],
    );
    for row in constraint.operands.iter_mut().skip(3) {
        row.early_clobber = true;
    }
    constraint.clobbers = vec![RegisterUnitId(0)];
    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1, 2], vec![3, 4]);
    encoded.memory = MachineEncodedMemoryEffect::CopyBytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
        count_operand: 2,
    };
    encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    encoded.implicit_unit_clobbers = constraint.clobbers.clone();
    let source = MachineEffectDeclaration {
        semantic: MachineSemanticKind::CopyBytes,
        constraint: constraint.key,
        memory: crate::MachineMemoryEffect::CopyBytesV1,
        trap: crate::MachineTrapBehavior::MayArchitecturalFaultV1,
        barrier: MachineBarrier::None,
        call: crate::MachineCallEffect::NoneV1,
        cleanup: crate::MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(
                MachineSemanticKind::CopyBytes,
                28,
                encoded,
            )]
            .map(std::sync::Arc::new),
        ),
    };
    validate_declaration(target::Architecture::X86_64, &constraint, &source).unwrap();
    for mutation in 0..8 {
        let mut changed = source.clone();
        if mutation == 0 {
            changed.memory = NoneV1;
        }
        changed.edit_alternatives(|alts| {
            let encoded = &mut alts[0].encoded;
            match mutation {
                0 => encoded.memory = MachineEncodedMemoryEffect::NoneV1,
                1 => {
                    encoded.memory = MachineEncodedMemoryEffect::CopyBytesV1 {
                        source_pointer_operand: 1,
                        destination_pointer_operand: 0,
                        count_operand: 2,
                    }
                }
                2 => {
                    encoded.memory = MachineEncodedMemoryEffect::CopyBytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                        count_operand: 3,
                    }
                }
                3 => encoded.implicit_unit_clobbers.clear(),
                4 => encoded.external_operand_reads.truncate(2),
                5 => encoded.external_operand_writes.truncate(1),
                6 => encoded.trap = MachineEncodedTrapBehavior::NeverV1,
                _ => encoded.external_operand_writes.push(0),
            }
        });
        assert!(
            validate_declaration(target::Architecture::X86_64, &constraint, &changed).is_err(),
            "mutation {mutation}"
        );
    }
    for operand in 0..5 {
        let mut changed = constraint.clone();
        changed.operands[operand].early_clobber = !changed.operands[operand].early_clobber;
        assert!(validate_declaration(target::Architecture::X86_64, &changed, &source).is_err());
    }
}

#[test]
fn zero_fill_catalog_requires_dynamic_operands_and_early_clobber_cursor() {
    let mut constraint = instruction_constraint(
        43,
        &[
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Def,
        ],
    );
    for row in constraint.operands.iter_mut().skip(2) {
        row.early_clobber = true;
    }
    constraint.clobbers = vec![RegisterUnitId(0)];
    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
    encoded.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
        destination_pointer_operand: 0,
        count_operand: 1,
    };
    encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    encoded.implicit_unit_clobbers = constraint.clobbers.clone();
    let source = MachineEffectDeclaration {
        semantic: MachineSemanticKind::ZeroBytes,
        constraint: constraint.key,
        memory: crate::MachineMemoryEffect::ZeroBytesV1,
        trap: crate::MachineTrapBehavior::MayArchitecturalFaultV1,
        barrier: MachineBarrier::None,
        call: crate::MachineCallEffect::NoneV1,
        cleanup: crate::MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(
                MachineSemanticKind::ZeroBytes,
                24,
                encoded,
            )]
            .map(std::sync::Arc::new),
        ),
    };
    validate_declaration(target::Architecture::Aarch64, &constraint, &source).unwrap();
    for mutation in 0..9 {
        let mut changed = source.clone();
        match mutation {
            0 => {
                changed.memory = NoneV1;
                changed.edit_alternatives(|alts| {
                    alts[0].encoded.memory = MachineEncodedMemoryEffect::NoneV1;
                });
            }
            1 => changed.edit_alternatives(|alts| {
                alts[0].encoded.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
                    destination_pointer_operand: 1,
                    count_operand: 0,
                };
            }),
            2 => changed.edit_alternatives(|alts| {
                alts[0].encoded.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
                    destination_pointer_operand: 0,
                    count_operand: 2,
                };
            }),
            3 => changed.edit_alternatives(|alts| {
                alts[0].encoded.implicit_unit_clobbers.clear();
            }),
            4 => changed.edit_alternatives(|alts| {
                alts[0].encoded.external_operand_reads.truncate(1);
            }),
            5 => changed.edit_alternatives(|alts| {
                alts[0].encoded.external_operand_writes.clear();
            }),
            6 => changed.edit_alternatives(|alts| {
                alts[0].encoded.trap = MachineEncodedTrapBehavior::NeverV1;
            }),
            7 => {
                changed.memory = crate::MachineMemoryEffect::CopyBytesV1;
            }
            _ => changed.edit_alternatives(|alts| {
                alts[0].encoded.external_operand_writes.push(0);
            }),
        }
        assert!(
            validate_declaration(target::Architecture::Aarch64, &constraint, &changed).is_err(),
            "mutation {mutation}"
        );
    }
    for operand in 0..3 {
        let mut changed = constraint.clone();
        changed.operands[operand].early_clobber = !changed.operands[operand].early_clobber;
        assert!(validate_declaration(target::Architecture::Aarch64, &changed, &source).is_err());
    }
}

#[test]
fn pointer_load_catalog_requires_the_semantic_exact_width() {
    let constraint = instruction_constraint(
        32,
        &[RegisterOperandAccess::Use, RegisterOperandAccess::Def],
    );
    for (semantic, byte_count) in [
        (MachineSemanticKind::LoadPacked3, 3),
        (MachineSemanticKind::LoadPacked5, 5),
        (MachineSemanticKind::LoadPacked6, 6),
        (MachineSemanticKind::LoadPacked7, 7),
        (MachineSemanticKind::Load8, 1),
        (MachineSemanticKind::Load16, 2),
        (MachineSemanticKind::Load32, 4),
        (MachineSemanticKind::Load64, 8),
    ] {
        let mut constraint = constraint.clone();
        let packed = matches!(byte_count, 3 | 5 | 6 | 7);
        if packed {
            constraint.operands[1].early_clobber = true;
            let mut scratch = constraint.operands[1];
            scratch.operand = 2;
            constraint.operands.push(scratch);
        }
        let mut encoded = MachineEncodedEffects::fallthrough_v1(
            vec![0],
            if packed { vec![1, 2] } else { vec![1] },
        );
        encoded.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
            pointer_operand: 0,
            byte_count,
        };
        encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
        let mut declaration = MachineEffectDeclaration {
            semantic,
            constraint: constraint.key,
            memory: crate::MachineMemoryEffect::ReadPointerV1,
            trap: crate::MachineTrapBehavior::MayArchitecturalFaultV1,
            barrier: MachineBarrier::None,
            call: crate::MachineCallEffect::NoneV1,
            cleanup: crate::MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from(
                [always_alternative(semantic, 4, encoded)].map(std::sync::Arc::new),
            ),
        };
        validate_declaration(target::Architecture::X86_64, &constraint, &declaration).unwrap();
        if packed {
            for operand in [1, 2] {
                let mut weakened = constraint.clone();
                weakened.operands[operand].early_clobber = false;
                assert!(
                    validate_declaration(target::Architecture::X86_64, &weakened, &declaration)
                        .is_err()
                );
            }
            let mut stripped = declaration.clone();
            stripped.edit_alternatives(|alts| {
                alts[0].encoded.external_operand_writes.pop();
            });
            assert!(
                validate_declaration(target::Architecture::X86_64, &constraint, &stripped).is_err()
            );
        }
        declaration.edit_alternatives(|alts| {
            alts[0].encoded.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: if byte_count == 4 { 8 } else { 4 },
            };
        });
        assert!(
            validate_declaration(target::Architecture::X86_64, &constraint, &declaration).is_err()
        );
    }
}

#[test]
fn linux_write_catalog_rejects_stripped_memory_trap_and_operand_effects() {
    let constraint = instruction_constraint(31, &[RegisterOperandAccess::Use]);
    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new());
    encoded.memory = MachineEncodedMemoryEffect::HostedWriteByteV1 {
        stack_pointer: RegisterViewId(7),
    };
    encoded.control = MachineEncodedControlEffect::HostedWriteReturnOrTrapV1;
    encoded.trap = MachineEncodedTrapBehavior::HostedWriteFailureV1;
    let source = MachineEffectDeclaration {
        semantic: MachineSemanticKind::HostedWriteByteI32,
        constraint: constraint.key,
        memory: crate::MachineMemoryEffect::HostedWriteByteV1,
        trap: crate::MachineTrapBehavior::HostedWriteFailureV1,
        barrier: MachineBarrier::ExternalEffect,
        call: crate::MachineCallEffect::NoneV1,
        cleanup: crate::MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(
                MachineSemanticKind::HostedWriteByteI32,
                40,
                encoded,
            )]
            .map(std::sync::Arc::new),
        ),
    };
    validate_declaration(target::Architecture::X86_64, &constraint, &source).unwrap();
    for mutation in 0..5 {
        let mut changed = source.clone();
        match mutation {
            0 => {
                changed.memory = NoneV1;
                changed.edit_alternatives(|alts| {
                    alts[0].encoded.memory = MachineEncodedMemoryEffect::NoneV1;
                });
            }
            1 => {
                changed.trap = NeverV1;
                changed.edit_alternatives(|alts| {
                    alts[0].encoded.trap = MachineEncodedTrapBehavior::NeverV1;
                });
            }
            2 => changed.edit_alternatives(|alts| {
                alts[0].encoded.external_operand_reads.clear();
            }),
            3 => changed.edit_alternatives(|alts| {
                alts[0].encoded.external_operand_writes.push(0);
            }),
            _ => changed.edit_alternatives(|alts| {
                alts[0].encoded.control = MachineEncodedControlEffect::FallThroughV1;
            }),
        }
        assert!(validate_declaration(target::Architecture::X86_64, &constraint, &changed).is_err());
    }
}

#[test]
fn control_flow_rows_pin_their_encoded_control_shape() {
    let constraint = instruction_constraint(7, &[]);
    let declaration = |semantic, control| {
        let mut encoded = MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());
        encoded.control = control;
        encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
        MachineEffectDeclaration {
            semantic,
            constraint: constraint.key,
            memory: NoneV1,
            trap: NeverV1,
            barrier: MachineBarrier::ControlFlow,
            call: crate::MachineCallEffect::NoneV1,
            cleanup: crate::MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from(
                [always_alternative(semantic, 5, encoded)].map(std::sync::Arc::new),
            ),
        }
    };
    validate_declaration(
        target::Architecture::X86_64,
        &constraint,
        &declaration(
            MachineSemanticKind::Jump,
            MachineEncodedControlEffect::UnconditionalRelativeBranchV1,
        ),
    )
    .unwrap();
    validate_declaration(
        target::Architecture::X86_64,
        &constraint,
        &declaration(
            MachineSemanticKind::ConditionalBranchNonZero,
            MachineEncodedControlEffect::ConditionalRelativeBranchV1,
        ),
    )
    .unwrap();
    for (semantic, control) in [
        (
            MachineSemanticKind::Jump,
            MachineEncodedControlEffect::ConditionalRelativeBranchV1,
        ),
        (
            MachineSemanticKind::Jump,
            MachineEncodedControlEffect::ReturnFromActivationStackV1,
        ),
        (
            MachineSemanticKind::ConditionalBranchNonZero,
            MachineEncodedControlEffect::UnconditionalRelativeBranchV1,
        ),
        (
            MachineSemanticKind::ConditionalBranchU64LessThan,
            MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
                target: RegisterViewId(9),
            },
        ),
    ] {
        assert!(
            validate_declaration(
                target::Architecture::X86_64,
                &constraint,
                &declaration(semantic, control)
            )
            .is_err(),
            "{semantic:?} borrowed control shape {control:?}"
        );
    }
    let mut hosted_trap = declaration(
        MachineSemanticKind::Jump,
        MachineEncodedControlEffect::UnconditionalRelativeBranchV1,
    );
    hosted_trap.edit_alternatives(|alts| {
        alts[0].encoded.trap = MachineEncodedTrapBehavior::HostedExitReturnedV1;
    });
    assert!(validate_declaration(target::Architecture::X86_64, &constraint, &hosted_trap).is_err());
}

#[test]
fn returns_and_calls_reject_each_others_stack_effects() {
    let stack_pointer = RegisterViewId(5);
    let constraint =
        |variant, access: RegisterOperandAccess| instruction_constraint(variant, &[access]);
    let declaration = |semantic, key, barrier, reads, writes, memory, stack, control| {
        let mut encoded = MachineEncodedEffects::fallthrough_v1(reads, writes);
        encoded.memory = memory;
        encoded.stack = stack;
        encoded.control = control;
        encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
        MachineEffectDeclaration {
            semantic,
            constraint: key,
            memory: NoneV1,
            trap: NeverV1,
            barrier,
            call: if barrier == MachineBarrier::Call {
                crate::MachineCallEffect::InternalNormalReturnV1 {
                    pre_call_stack_alignment: 16,
                }
            } else {
                crate::MachineCallEffect::NoneV1
            },
            cleanup: crate::MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from(
                [always_alternative(semantic, 5, encoded)].map(std::sync::Arc::new),
            ),
        }
    };
    let activation_stack = (
        MachineEncodedMemoryEffect::ReadActivationStackV1 {
            stack_pointer,
            byte_count: 8,
        },
        MachineEncodedStackEffect::PopBytesV1 {
            stack_pointer,
            byte_count: 8,
        },
    );
    let call_return_address = (
        MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
            stack_pointer,
            byte_count: 8,
        },
        MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
            stack_pointer,
            return_address_byte_count: 8,
        },
    );
    let return_constraint = constraint(11, RegisterOperandAccess::Use);
    validate_declaration(
        target::Architecture::X86_64,
        &return_constraint,
        &declaration(
            MachineSemanticKind::ReturnScalar,
            return_constraint.key,
            MachineBarrier::ControlFlow,
            Vec::new(),
            Vec::new(),
            activation_stack.0,
            activation_stack.1,
            MachineEncodedControlEffect::ReturnFromActivationStackV1,
        ),
    )
    .unwrap();
    assert!(
        validate_declaration(
            target::Architecture::X86_64,
            &return_constraint,
            &declaration(
                MachineSemanticKind::ReturnScalar,
                return_constraint.key,
                MachineBarrier::ControlFlow,
                Vec::new(),
                Vec::new(),
                call_return_address.0,
                call_return_address.1,
                MachineEncodedControlEffect::ReturnFromActivationStackV1,
            ),
        )
        .is_err()
    );
    let call_constraint = constraint(13, RegisterOperandAccess::Def);
    validate_declaration(
        target::Architecture::X86_64,
        &call_constraint,
        &declaration(
            MachineSemanticKind::CallScalar,
            call_constraint.key,
            MachineBarrier::Call,
            Vec::new(),
            vec![0],
            call_return_address.0,
            call_return_address.1,
            MachineEncodedControlEffect::DirectRelativeCallV1,
        ),
    )
    .unwrap();
    assert!(
        validate_declaration(
            target::Architecture::X86_64,
            &call_constraint,
            &declaration(
                MachineSemanticKind::CallScalar,
                call_constraint.key,
                MachineBarrier::Call,
                Vec::new(),
                vec![0],
                activation_stack.0,
                activation_stack.1,
                MachineEncodedControlEffect::DirectRelativeCallV1,
            ),
        )
        .is_err()
    );
}

#[test]
fn explicit_crash_requires_operand_free_unconditional_no_cleanup_effects() {
    let constraint = RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: RegisterConstraintKey {
            family: RegisterConstraintFamily::Instruction,
            variant: 780,
        },
        operands: Vec::new(),
        implicit_uses: vec![RegisterUnitId(7)],
        implicit_defs: vec![RegisterUnitId(7)],
        clobbers: Vec::new(),
    };
    let source = MachineEffectDeclaration {
        semantic: MachineSemanticKind::Crash,
        constraint: constraint.key,
        memory: NoneV1,
        trap: crate::MachineTrapBehavior::ExplicitCrashV1,
        barrier: MachineBarrier::ControlFlow,
        call: crate::MachineCallEffect::NoneV1,
        cleanup: crate::MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(
                crate::MachineAlternativeFamily::Crash,
                2,
                MachineEncodedEffects {
                    trap: MachineEncodedTrapBehavior::ExplicitCrashV1,
                    control: MachineEncodedControlEffect::CrashV1,
                    implicit_state: crate::ImplicitMachineState::None,
                    implicit_unit_uses: constraint.implicit_uses.clone(),
                    implicit_unit_defs: constraint.implicit_defs.clone(),
                    ..MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new())
                },
            )]
            .map(std::sync::Arc::new),
        ),
    };
    validate_declaration(target::Architecture::X86_64, &constraint, &source).unwrap();
    for mutation in 0..13 {
        let mut candidate = source.clone();
        match mutation {
            0 => candidate.trap = NeverV1,
            1 => candidate.barrier = MachineBarrier::None,
            2 => {
                candidate.call = crate::MachineCallEffect::InternalNormalReturnV1 {
                    pre_call_stack_alignment: 16,
                }
            }
            3 => candidate.edit_alternatives(|alts| {
                alts[0].encoded.trap = MachineEncodedTrapBehavior::HostedExitReturnedV1;
            }),
            4 => candidate.edit_alternatives(|alts| {
                alts[0].encoded.control = MachineEncodedControlEffect::FallThroughV1;
            }),
            5 => candidate.edit_alternatives(|alts| {
                alts[0].encoded.control = MachineEncodedControlEffect::ReturnFromActivationStackV1;
            }),
            6 => candidate.edit_alternatives(|alts| {
                alts[0].encoded.external_operand_reads.push(0);
            }),
            7 => candidate.edit_alternatives(|alts| {
                alts[0].encoded.external_operand_writes.push(0);
            }),
            8 => candidate.edit_alternatives(|alts| {
                alts[0]
                    .encoded
                    .implicit_unit_clobbers
                    .push(RegisterUnitId(0));
            }),
            9 => candidate.edit_alternatives(|alts| {
                alts[0].encoded.stack = MachineEncodedStackEffect::PopBytesV1 {
                    stack_pointer: RegisterViewId(0),
                    byte_count: 8,
                };
            }),
            10 => candidate.semantic = MachineSemanticKind::ReturnUnit,
            11 => candidate.edit_alternatives(|alts| {
                alts[0].encoded.implicit_unit_uses.clear();
            }),
            12 => candidate.edit_alternatives(|alts| {
                alts[0].encoded.implicit_unit_defs.clear();
            }),
            _ => unreachable!(),
        }
        assert!(
            validate_declaration(target::Architecture::X86_64, &constraint, &candidate).is_err(),
            "mutation {mutation}"
        );
    }
    let mut changed_constraint = constraint;
    changed_constraint.operands.push(RegisterOperandConstraint {
        operand: 0,
        access: RegisterOperandAccess::Use,
        class: RegisterClassId(0),
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    });
    assert!(
        validate_declaration(target::Architecture::X86_64, &changed_constraint, &source).is_err()
    );
}

#[test]
fn indexed_and_frame_memory_rows_reject_foreign_semantics() {
    let constraint = instruction_constraint(
        13,
        &[
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Def,
        ],
    );
    let mut indexed = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
    indexed.memory = MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
        pointer_operand: 0,
        index_operand: 1,
        byte_count: 1,
    };
    indexed.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    let declaration =
        |semantic, memory, trap, encoded: &MachineEncodedEffects| MachineEffectDeclaration {
            semantic,
            constraint: constraint.key,
            memory,
            trap,
            barrier: MachineBarrier::None,
            call: crate::MachineCallEffect::NoneV1,
            cleanup: crate::MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from(
                [always_alternative(semantic, 9, encoded.clone())].map(std::sync::Arc::new),
            ),
        };
    validate_declaration(
        target::Architecture::X86_64,
        &constraint,
        &declaration(
            MachineSemanticKind::Load8Indexed,
            crate::MachineMemoryEffect::ReadPointerV1,
            crate::MachineTrapBehavior::MayArchitecturalFaultV1,
            &indexed,
        ),
    )
    .unwrap();
    for semantic in [
        MachineSemanticKind::Load64,
        MachineSemanticKind::ExactAddI64,
    ] {
        assert!(
            validate_declaration(
                target::Architecture::X86_64,
                &constraint,
                &declaration(
                    semantic,
                    crate::MachineMemoryEffect::ReadPointerV1,
                    crate::MachineTrapBehavior::MayArchitecturalFaultV1,
                    &indexed,
                ),
            )
            .is_err(),
            "{semantic:?} borrowed the indexed-load footprint"
        );
    }
    let mut pointer_read = MachineEncodedEffects::fallthrough_v1(vec![0], vec![2]);
    pointer_read.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
        pointer_operand: 0,
        byte_count: 8,
    };
    pointer_read.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    assert!(
        validate_declaration(
            target::Architecture::X86_64,
            &constraint,
            &declaration(
                MachineSemanticKind::Load64,
                crate::MachineMemoryEffect::ReadPointerV1,
                NeverV1,
                &pointer_read,
            ),
        )
        .is_err()
    );
    assert!(
        validate_declaration(
            target::Architecture::X86_64,
            &constraint,
            &declaration(
                MachineSemanticKind::ExactAddI64,
                NoneV1,
                crate::MachineTrapBehavior::HostedWriteFailureV1,
                &MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]),
            ),
        )
        .is_err()
    );
    let mut store_constraint = instruction_constraint(29, &[RegisterOperandAccess::Use]);
    store_constraint.implicit_uses = vec![RegisterUnitId(9)];
    let mut frame_store = MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new());
    frame_store.memory = MachineEncodedMemoryEffect::WriteFrameStorageV1 {
        stack_pointer: RegisterViewId(5),
        byte_count: 8,
    };
    frame_store.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    frame_store.implicit_unit_uses = store_constraint.implicit_uses.clone();
    validate_declaration(
        target::Architecture::X86_64,
        &store_constraint,
        &declaration(
            MachineSemanticKind::Store64,
            crate::MachineMemoryEffect::WriteFrameStorageV1,
            crate::MachineTrapBehavior::MayArchitecturalFaultV1,
            &frame_store,
        ),
    )
    .unwrap();
    let offset_constraint = instruction_constraint(
        31,
        &[RegisterOperandAccess::Use, RegisterOperandAccess::Def],
    );
    let mut borrowed = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
    borrowed.memory = frame_store.memory;
    borrowed.trap = frame_store.trap;
    assert!(
        validate_declaration(
            target::Architecture::X86_64,
            &offset_constraint,
            &declaration(
                MachineSemanticKind::AddressOffset,
                crate::MachineMemoryEffect::WriteFrameStorageV1,
                crate::MachineTrapBehavior::MayArchitecturalFaultV1,
                &borrowed,
            ),
        )
        .is_err()
    );
}

#[test]
fn encoded_rows_restate_the_contracted_operand_custody() {
    let constraint = instruction_constraint;
    let declaration = |semantic, key, applicability, reads: Vec<u16>, writes: Vec<u16>| {
        MachineEffectDeclaration {
            semantic,
            constraint: key,
            memory: NoneV1,
            trap: NeverV1,
            barrier: MachineBarrier::None,
            call: crate::MachineCallEffect::NoneV1,
            cleanup: crate::MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from(
                [MachineAlternative {
                    key: MachineAlternativeKey {
                        family: semantic.into(),
                        variant: 0,
                    },
                    applicability,
                    size: MachineSizeKnowledge::ExactBytes(4),
                    latency: MachineLatencyKnowledge::StableBaselineUnavailable,
                    encoded: MachineEncodedEffects::fallthrough_v1(reads, writes),
                }]
                .map(std::sync::Arc::new),
            ),
        }
    };
    let arithmetic = constraint(
        41,
        &[
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Def,
        ],
    );
    validate_declaration(
        target::Architecture::X86_64,
        &arithmetic,
        &declaration(
            MachineSemanticKind::ExactAddI64,
            arithmetic.key,
            MachineAlternativeApplicability::Always,
            vec![0, 1],
            vec![2],
        ),
    )
    .unwrap();
    for (reads, writes) in [
        (vec![0], vec![2]),
        (vec![1], vec![2]),
        (vec![0, 1], vec![]),
        (vec![0, 1], vec![0]),
        (vec![0, 1, 2], vec![2]),
    ] {
        assert!(
            validate_declaration(
                target::Architecture::X86_64,
                &arithmetic,
                &declaration(
                    MachineSemanticKind::ExactAddI64,
                    arithmetic.key,
                    MachineAlternativeApplicability::Always,
                    reads.clone(),
                    writes.clone(),
                ),
            )
            .is_err(),
            "reads {reads:?} writes {writes:?}"
        );
    }
    let read_write = constraint(
        43,
        &[RegisterOperandAccess::UseDef, RegisterOperandAccess::Use],
    );
    validate_declaration(
        target::Architecture::X86_64,
        &read_write,
        &declaration(
            MachineSemanticKind::CopyI64,
            read_write.key,
            MachineAlternativeApplicability::Always,
            vec![0, 1],
            vec![0],
        ),
    )
    .unwrap();
    for (reads, writes) in [(vec![1], vec![0]), (vec![0, 1], vec![])] {
        assert!(
            validate_declaration(
                target::Architecture::X86_64,
                &read_write,
                &declaration(
                    MachineSemanticKind::CopyI64,
                    read_write.key,
                    MachineAlternativeApplicability::Always,
                    reads.clone(),
                    writes.clone(),
                ),
            )
            .is_err(),
            "reads {reads:?} writes {writes:?}"
        );
    }
    let returned = constraint(45, &[RegisterOperandAccess::Use]);
    let mut return_row = declaration(
        MachineSemanticKind::ReturnScalar,
        returned.key,
        MachineAlternativeApplicability::Always,
        Vec::new(),
        Vec::new(),
    );
    return_row.barrier = MachineBarrier::ControlFlow;
    return_row.edit_alternatives(|alts| {
        alts[0].encoded.control = MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
            target: RegisterViewId(9),
        };
        alts[0].encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    });
    validate_declaration(target::Architecture::X86_64, &returned, &return_row).unwrap();
    return_row.edit_alternatives(|alts| {
        alts[0].encoded.external_operand_reads = vec![0];
    });
    assert!(validate_declaration(target::Architecture::X86_64, &returned, &return_row).is_err());
    let subtract = constraint(
        47,
        &[
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Def,
        ],
    );
    let all_aliased = MachineAlternativeApplicability::ResultAliasesOperands {
        result: 2,
        left: 0,
        right: 1,
    };
    validate_declaration(
        target::Architecture::X86_64,
        &subtract,
        &declaration(
            MachineSemanticKind::ExactSubtractI64,
            subtract.key,
            all_aliased,
            Vec::new(),
            vec![2],
        ),
    )
    .unwrap();
    for (applicability, reads) in [
        (all_aliased, vec![0]),
        (
            MachineAlternativeApplicability::ResultAliasesOperandAndDistinctFromOperand {
                result: 2,
                aliased_operand: 0,
                distinct_operand: 1,
            },
            vec![0],
        ),
        (
            MachineAlternativeApplicability::ResultDistinctFromOperands {
                result: 2,
                left: 0,
                right: 1,
            },
            vec![0],
        ),
    ] {
        assert!(
            validate_declaration(
                target::Architecture::X86_64,
                &subtract,
                &declaration(
                    MachineSemanticKind::ExactSubtractI64,
                    subtract.key,
                    applicability,
                    reads.clone(),
                    vec![2],
                ),
            )
            .is_err(),
            "subtract applicability {applicability:?} reads {reads:?}"
        );
    }
    assert!(
        validate_declaration(
            target::Architecture::X86_64,
            &subtract,
            &declaration(
                MachineSemanticKind::ExactAddI64,
                subtract.key,
                all_aliased,
                Vec::new(),
                vec![2],
            ),
        )
        .is_err()
    );
}

#[test]
fn encoded_rows_restate_the_contracted_implicit_custody() {
    let unit = |id| RegisterUnitId(id);
    let constraint = |variant,
                      accesses: &[RegisterOperandAccess],
                      uses: &[u16],
                      defs: &[u16],
                      clobbers: &[u16]| {
        let mut row = instruction_constraint(variant, accesses);
        row.implicit_uses = uses.iter().map(|id| unit(*id)).collect();
        row.implicit_defs = defs.iter().map(|id| unit(*id)).collect();
        row.clobbers = clobbers.iter().map(|id| unit(*id)).collect();
        row
    };
    let declaration = |semantic, key, encoded| MachineEffectDeclaration {
        semantic,
        constraint: key,
        memory: NoneV1,
        trap: NeverV1,
        barrier: MachineBarrier::None,
        call: crate::MachineCallEffect::NoneV1,
        cleanup: crate::MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(semantic, 4, encoded)].map(std::sync::Arc::new),
        ),
    };
    let row = constraint(
        53,
        &[RegisterOperandAccess::Use, RegisterOperandAccess::Def],
        &[7, 9],
        &[11],
        &[13],
    );
    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
    encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    encoded.implicit_unit_uses = row.implicit_uses.clone();
    encoded.implicit_unit_defs = row.implicit_defs.clone();
    encoded.implicit_unit_clobbers = row.clobbers.clone();
    validate_declaration(
        target::Architecture::X86_64,
        &row,
        &declaration(MachineSemanticKind::ExactAddI64, row.key, encoded.clone()),
    )
    .unwrap();
    for mutation in 0..6 {
        let mut changed = encoded.clone();
        let (list, foreign) = match mutation {
            0 | 1 => (&mut changed.implicit_unit_uses, unit(8)),
            2 | 3 => (&mut changed.implicit_unit_defs, unit(12)),
            _ => (&mut changed.implicit_unit_clobbers, unit(14)),
        };
        if mutation % 2 == 0 {
            list.pop();
        } else {
            list.push(foreign);
            list.sort_unstable();
        }
        assert!(
            validate_declaration(
                target::Architecture::X86_64,
                &row,
                &declaration(MachineSemanticKind::ExactAddI64, row.key, changed),
            )
            .is_err(),
            "mutation {mutation}"
        );
    }
    let returned = constraint(55, &[RegisterOperandAccess::Use], &[5, 9], &[11], &[]);
    let mut return_encoded = MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());
    return_encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    return_encoded.control = MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
        target: RegisterViewId(9),
    };
    return_encoded.implicit_unit_uses = vec![unit(9)];
    return_encoded.implicit_unit_defs = returned.implicit_defs.clone();
    let mut return_row = declaration(
        MachineSemanticKind::ReturnScalar,
        returned.key,
        return_encoded,
    );
    return_row.barrier = MachineBarrier::ControlFlow;
    validate_declaration(target::Architecture::X86_64, &returned, &return_row).unwrap();
    return_row.edit_alternatives(|alts| {
        alts[0].encoded.implicit_unit_uses = returned.implicit_uses.clone();
    });
    validate_declaration(target::Architecture::X86_64, &returned, &return_row).unwrap();
    for mutation in 0..4 {
        let mut changed = return_row.clone();
        changed.edit_alternatives(|alts| {
            let encoded = &mut alts[0].encoded;
            match mutation {
                0 => encoded.implicit_unit_uses.clear(),
                1 => encoded.implicit_unit_uses = vec![unit(4)],
                2 => encoded.implicit_unit_defs.clear(),
                _ => encoded.implicit_unit_clobbers.push(unit(15)),
            }
        });
        assert!(
            validate_declaration(target::Architecture::X86_64, &returned, &changed).is_err(),
            "mutation {mutation}"
        );
    }
    let mut stack_return = return_row.clone();
    stack_return.edit_alternatives(|alts| {
        alts[0].encoded.control = MachineEncodedControlEffect::ReturnFromActivationStackV1;
    });
    validate_declaration(target::Architecture::X86_64, &returned, &stack_return).unwrap();
    stack_return.edit_alternatives(|alts| {
        alts[0].encoded.implicit_unit_uses = vec![unit(9)];
    });
    assert!(validate_declaration(target::Architecture::X86_64, &returned, &stack_return).is_err());
}

#[test]
fn declared_memory_and_trap_surfaces_bind_the_selected_semantic() {
    let constraint = instruction_constraint;
    let declaration =
        |semantic, key, memory, trap, barrier, call, encoded| MachineEffectDeclaration {
            semantic,
            constraint: key,
            memory,
            trap,
            barrier,
            call,
            cleanup: crate::MachineCleanupEffect::NoneV1,
            alternatives: std::sync::Arc::from(
                [always_alternative(semantic, 4, encoded)].map(std::sync::Arc::new),
            ),
        };
    let arithmetic = constraint(
        61,
        &[
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Use,
            RegisterOperandAccess::Def,
        ],
    );
    let add = declaration(
        MachineSemanticKind::ExactAddI64,
        arithmetic.key,
        NoneV1,
        NeverV1,
        MachineBarrier::None,
        crate::MachineCallEffect::NoneV1,
        MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]),
    );
    validate_declaration(target::Architecture::X86_64, &arithmetic, &add).unwrap();
    for (memory, trap) in [
        (NoneV1, crate::MachineTrapBehavior::MayArchitecturalFaultV1),
        (NoneV1, crate::MachineTrapBehavior::HostedWriteFailureV1),
        (crate::MachineMemoryEffect::ReadPointerV1, NeverV1),
        (
            crate::MachineMemoryEffect::WriteFrameStorageV1,
            crate::MachineTrapBehavior::MayArchitecturalFaultV1,
        ),
    ] {
        let mut forged = add.clone();
        forged.memory = memory;
        forged.trap = trap;
        assert!(
            validate_declaration(target::Architecture::X86_64, &arithmetic, &forged).is_err(),
            "memory {memory:?} trap {trap:?}"
        );
    }
    let load = constraint(
        63,
        &[RegisterOperandAccess::Use, RegisterOperandAccess::Def],
    );
    let mut load_encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
    load_encoded.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
        pointer_operand: 0,
        byte_count: 8,
    };
    load_encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    let load64 = declaration(
        MachineSemanticKind::Load64,
        load.key,
        crate::MachineMemoryEffect::ReadPointerV1,
        crate::MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::None,
        crate::MachineCallEffect::NoneV1,
        load_encoded,
    );
    validate_declaration(target::Architecture::X86_64, &load, &load64).unwrap();
    for (memory, trap) in [
        (crate::MachineMemoryEffect::ReadPointerV1, NeverV1),
        (
            crate::MachineMemoryEffect::ReadPointerV1,
            crate::MachineTrapBehavior::HostedWriteFailureV1,
        ),
        (
            crate::MachineMemoryEffect::WritePointerV1,
            crate::MachineTrapBehavior::MayArchitecturalFaultV1,
        ),
        (NoneV1, crate::MachineTrapBehavior::MayArchitecturalFaultV1),
    ] {
        let mut forged = load64.clone();
        forged.memory = memory;
        forged.trap = trap;
        assert!(
            validate_declaration(target::Architecture::X86_64, &load, &forged).is_err(),
            "memory {memory:?} trap {trap:?}"
        );
    }
    let returned = constraint(65, &[RegisterOperandAccess::Use]);
    let stack_pointer = RegisterViewId(5);
    let mut return_encoded = MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());
    return_encoded.memory = MachineEncodedMemoryEffect::ReadActivationStackV1 {
        stack_pointer,
        byte_count: 8,
    };
    return_encoded.stack = MachineEncodedStackEffect::PopBytesV1 {
        stack_pointer,
        byte_count: 8,
    };
    return_encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    return_encoded.control = MachineEncodedControlEffect::ReturnFromActivationStackV1;
    let returned_row = declaration(
        MachineSemanticKind::ReturnScalar,
        returned.key,
        NoneV1,
        NeverV1,
        MachineBarrier::ControlFlow,
        crate::MachineCallEffect::NoneV1,
        return_encoded,
    );
    validate_declaration(target::Architecture::X86_64, &returned, &returned_row).unwrap();
    for (memory, trap) in [
        (crate::MachineMemoryEffect::ReadPointerV1, NeverV1),
        (NoneV1, crate::MachineTrapBehavior::MayArchitecturalFaultV1),
    ] {
        let mut forged = returned_row.clone();
        forged.memory = memory;
        forged.trap = trap;
        assert!(
            validate_declaration(target::Architecture::X86_64, &returned, &forged).is_err(),
            "memory {memory:?} trap {trap:?}"
        );
    }
    let called = constraint(
        67,
        &[RegisterOperandAccess::Use, RegisterOperandAccess::Def],
    );
    let mut call_encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
    call_encoded.memory = MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
        stack_pointer,
        byte_count: 8,
    };
    call_encoded.stack = MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
        stack_pointer,
        return_address_byte_count: 8,
    };
    call_encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    call_encoded.control = MachineEncodedControlEffect::DirectRelativeCallV1;
    let call_row = declaration(
        MachineSemanticKind::CallScalar,
        called.key,
        NoneV1,
        NeverV1,
        MachineBarrier::Call,
        crate::MachineCallEffect::InternalNormalReturnV1 {
            pre_call_stack_alignment: 16,
        },
        call_encoded,
    );
    validate_declaration(target::Architecture::X86_64, &called, &call_row).unwrap();
    for (memory, trap) in [
        (crate::MachineMemoryEffect::WritePointerV1, NeverV1),
        (NoneV1, crate::MachineTrapBehavior::MayArchitecturalFaultV1),
    ] {
        let mut forged = call_row.clone();
        forged.memory = memory;
        forged.trap = trap;
        assert!(
            validate_declaration(target::Architecture::X86_64, &called, &forged).is_err(),
            "memory {memory:?} trap {trap:?}"
        );
    }
}

/// A port write may fault, so its encoding must say so: installation binding skips the
/// installed fault check for any alternative encoded as never trapping.
#[test]
fn may_fault_declarations_cannot_encode_a_never_trapping_alternative() {
    let constraint = instruction_constraint(71, &[]);
    let mut encoded = MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());
    encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    let port_write = MachineEffectDeclaration {
        semantic: MachineSemanticKind::PortWrite,
        constraint: constraint.key,
        memory: NoneV1,
        trap: crate::MachineTrapBehavior::MayArchitecturalFaultV1,
        barrier: MachineBarrier::ExternalEffect,
        call: crate::MachineCallEffect::NoneV1,
        cleanup: crate::MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(
                MachineSemanticKind::PortWrite,
                27,
                encoded,
            )]
            .map(std::sync::Arc::new),
        ),
    };
    validate_declaration(target::Architecture::X86_64, &constraint, &port_write).unwrap();
    let mut understated = port_write;
    understated.edit_alternatives(|alts| {
        alts[0].encoded.trap = MachineEncodedTrapBehavior::NeverV1;
    });
    assert_eq!(
        validate_declaration(target::Architecture::X86_64, &constraint, &understated),
        Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            MachineSemanticKind::PortWrite
        ))
    );
}

#[test]
fn hosted_exit_cannot_fall_through_to_the_plain_surface_row() {
    let constraint = instruction_constraint(
        17,
        &[RegisterOperandAccess::Use, RegisterOperandAccess::Use],
    );
    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], Vec::new());
    encoded.control = MachineEncodedControlEffect::HostedExitOrTrapV1;
    encoded.trap = MachineEncodedTrapBehavior::HostedExitReturnedV1;
    let declaration = MachineEffectDeclaration {
        semantic: MachineSemanticKind::HostedExitProcessI32,
        constraint: constraint.key,
        memory: NoneV1,
        trap: crate::MachineTrapBehavior::HostedExitReturnedV1,
        barrier: MachineBarrier::ExternalEffect,
        call: crate::MachineCallEffect::NoneV1,
        cleanup: crate::MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(
                MachineSemanticKind::HostedExitProcessI32,
                5,
                encoded,
            )]
            .map(std::sync::Arc::new),
        ),
    };
    assert!(validate_declaration(target::Architecture::X86_64, &constraint, &declaration).is_err());
}

#[test]
fn normalized_foreign_call_declarations_bind_external_call_effects() {
    let unit = |id| RegisterUnitId(id);
    let foreign_row = |variant: u32, arity: u16, result: bool| RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: RegisterConstraintKey {
            family: RegisterConstraintFamily::Call,
            variant,
        },
        operands: (0..arity)
            .map(|operand| RegisterOperandConstraint {
                operand,
                access: RegisterOperandAccess::Use,
                class: RegisterClassId(0),
                fixed_view: Some(RegisterViewId(operand)),
                tied_to: None,
                early_clobber: false,
            })
            .chain(result.then_some(RegisterOperandConstraint {
                operand: arity,
                access: RegisterOperandAccess::Def,
                class: RegisterClassId(0),
                fixed_view: Some(RegisterViewId(arity)),
                tied_to: None,
                early_clobber: false,
            }))
            .collect(),
        implicit_uses: vec![unit(4)],
        implicit_defs: Vec::new(),
        clobbers: vec![unit(0), unit(1)],
    };
    let declaration = |key, encoded: MachineEncodedEffects| MachineEffectDeclaration {
        semantic: MachineSemanticKind::NormalizedForeignCall,
        constraint: key,
        memory: NoneV1,
        trap: NeverV1,
        barrier: MachineBarrier::Call,
        call: crate::MachineCallEffect::ExternalNormalReturnV1 {
            pre_call_stack_alignment: 16,
        },
        cleanup: crate::MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(
                MachineSemanticKind::NormalizedForeignCall,
                5,
                encoded,
            )]
            .map(std::sync::Arc::new),
        ),
    };
    let encoded = |row: &RegisterInstructionConstraint| {
        let mut encoded = MachineEncodedEffects::fallthrough_v1(
            row.operands
                .iter()
                .filter(|operand| operand.access == RegisterOperandAccess::Use)
                .map(|operand| operand.operand)
                .collect(),
            row.operands
                .iter()
                .filter(|operand| operand.access == RegisterOperandAccess::Def)
                .map(|operand| operand.operand)
                .collect(),
        );
        encoded.implicit_unit_uses = row.implicit_uses.clone();
        encoded.implicit_unit_defs = row.implicit_defs.clone();
        encoded.implicit_unit_clobbers = row.clobbers.clone();
        encoded.memory = MachineEncodedMemoryEffect::WriteReturnAddressBelowStackPointerV1 {
            stack_pointer: RegisterViewId(9),
            byte_count: 8,
        };
        encoded.stack = MachineEncodedStackEffect::CallReturnAddressLifecycleV1 {
            stack_pointer: RegisterViewId(9),
            return_address_byte_count: 8,
        };
        encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
        encoded.control = MachineEncodedControlEffect::DirectRelativeCallV1;
        encoded
    };
    let row = foreign_row(3000, 2, true);
    let source = declaration(row.key, encoded(&row));
    validate_declaration(target::Architecture::X86_64, &row, &source).unwrap();
    let mut table = source.clone();
    table.memory = crate::MachineMemoryEffect::ReadPointerV1;
    table.trap = crate::MachineTrapBehavior::MayArchitecturalFaultV1;
    table.edit_alternatives(|alts| {
        alts[0].size = MachineSizeKnowledge::ExactBytes(20);
        alts[0].encoded.memory = MachineEncodedMemoryEffect::ReadTableFieldV1 {
            pointer_operand: 0,
            byte_offset: 8,
        };
        alts[0].encoded.stack = MachineEncodedStackEffect::UnchangedV1;
        alts[0].encoded.control = MachineEncodedControlEffect::IndirectExternalCallV1;
    });
    validate_declaration(target::Architecture::Aarch64, &row, &table).unwrap();
    assert!(validate_declaration(target::Architecture::X86_64, &row, &table).is_err());
    let mut wrong_stack = table.clone();
    let source_stack = source.alternatives[0].encoded.stack;
    wrong_stack.edit_alternatives(|alts| {
        alts[0].encoded.stack = source_stack;
    });
    assert!(validate_declaration(target::Architecture::Aarch64, &row, &wrong_stack).is_err());
    let mut wrong_pointer = table.clone();
    wrong_pointer.edit_alternatives(|alts| {
        alts[0].encoded.memory = MachineEncodedMemoryEffect::ReadTableFieldV1 {
            pointer_operand: 2,
            byte_offset: 8,
        };
    });
    assert!(validate_declaration(target::Architecture::Aarch64, &row, &wrong_pointer).is_err());
    let mut missing_fault = table;
    missing_fault.trap = NeverV1;
    assert!(validate_declaration(target::Architecture::Aarch64, &row, &missing_fault).is_err());
    let unit_row = foreign_row(3010, 1, false);
    validate_declaration(
        target::Architecture::X86_64,
        &unit_row,
        &declaration(unit_row.key, encoded(&unit_row)),
    )
    .unwrap();

    for call in [
        crate::MachineCallEffect::NoneV1,
        crate::MachineCallEffect::InternalNormalReturnV1 {
            pre_call_stack_alignment: 16,
        },
    ] {
        let mut changed = source.clone();
        changed.call = call;
        assert_eq!(
            validate_declaration(target::Architecture::X86_64, &row, &changed),
            Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
                MachineSemanticKind::NormalizedForeignCall
            )),
            "{call:?} must reject on a foreign declaration"
        );
    }
    let mut changed = source.clone();
    changed.barrier = MachineBarrier::None;
    assert_eq!(
        validate_declaration(target::Architecture::X86_64, &row, &changed),
        Err(MachineEffectCatalogValidationError::BarrierMismatch(
            MachineSemanticKind::NormalizedForeignCall
        ))
    );
    let mut unpinned = row.clone();
    unpinned.operands[0].fixed_view = None;
    assert_eq!(
        validate_declaration(target::Architecture::X86_64, &unpinned, &source),
        Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            MachineSemanticKind::NormalizedForeignCall
        ))
    );
    let mut doubled = row.clone();
    doubled.operands.push(RegisterOperandConstraint {
        operand: 3,
        access: RegisterOperandAccess::Def,
        class: RegisterClassId(0),
        fixed_view: Some(RegisterViewId(3)),
        tied_to: None,
        early_clobber: false,
    });
    assert_eq!(
        validate_declaration(target::Architecture::X86_64, &doubled, &source),
        Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            MachineSemanticKind::NormalizedForeignCall
        ))
    );
    validate_declaration(
        target::Architecture::X86_64,
        &doubled,
        &declaration(doubled.key, encoded(&doubled)),
    )
    .unwrap();
    let mut reordered = declaration(doubled.key, encoded(&doubled));
    reordered.edit_alternatives(|alts| {
        alts[0].encoded.external_operand_writes.reverse();
    });
    assert!(validate_declaration(target::Architecture::X86_64, &doubled, &reordered).is_err());
    let mut changed = source.clone();
    changed.edit_alternatives(|alts| {
        alts[0].encoded.control = MachineEncodedControlEffect::FallThroughV1;
    });
    assert_eq!(
        validate_declaration(target::Architecture::X86_64, &row, &changed),
        Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            MachineSemanticKind::NormalizedForeignCall
        ))
    );
    let mut changed = source;
    changed.edit_alternatives(|alts| {
        alts[0].encoded.implicit_unit_clobbers.pop();
    });
    assert_eq!(
        validate_declaration(target::Architecture::X86_64, &row, &changed),
        Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            MachineSemanticKind::NormalizedForeignCall
        ))
    );
}

#[test]
fn directed_stack_effect_cannot_borrow_unbalanced_or_nearest_custody() {
    let key = register_model::RegisterConstraintKey {
        family: register_model::RegisterConstraintFamily::Instruction,
        variant: 1,
    };
    let constraint = register_model::RegisterInstructionConstraint {
        id: register_model::RegisterConstraintId(0),
        key,
        operands: (0..3)
            .map(|operand| register_model::RegisterOperandConstraint {
                operand,
                access: if operand == 2 {
                    RegisterOperandAccess::Def
                } else {
                    RegisterOperandAccess::Use
                },
                class: register_model::RegisterClassId(1),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            })
            .collect(),
        implicit_uses: vec![RegisterUnitId(1)],
        implicit_defs: vec![],
        clobbers: vec![],
    };
    let form = crate::IeeeFloatArithmeticForm {
        operation: crate::IeeeFloatArithmeticOperation::ALL[54],
        format: crate::IeeeFloatFormat::Binary64,
    };
    let semantic = MachineSemanticKind::NearestIeeeFloatArithmetic(form);
    let pointer = register_model::RegisterViewId(1);
    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
    encoded.implicit_unit_uses = constraint.implicit_uses.clone();
    encoded.memory = MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
        stack_pointer: pointer,
        byte_count: 16,
    };
    encoded.stack = MachineEncodedStackEffect::TemporaryBytesV1 {
        stack_pointer: pointer,
        byte_count: 16,
    };
    encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    let source = MachineEffectDeclaration {
        semantic,
        constraint: key,
        memory: crate::MachineMemoryEffect::TemporaryStackStorageV1,
        trap: crate::MachineTrapBehavior::MayArchitecturalFaultV1,
        barrier: MachineBarrier::None,
        call: crate::MachineCallEffect::NoneV1,
        cleanup: crate::MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(semantic, 64, encoded)].map(std::sync::Arc::new),
        ),
    };
    validate_declaration(target::Architecture::X86_64, &constraint, &source).unwrap();
    assert!(validate_declaration(target::Architecture::Aarch64, &constraint, &source).is_err());
    for mutation in 0..5 {
        let mut changed = source.clone();
        match mutation {
            0 => changed.edit_alternatives(|alts| {
                alts[0].encoded.stack = MachineEncodedStackEffect::UnchangedV1;
            }),
            1 => changed.edit_alternatives(|alts| {
                alts[0].encoded.memory = MachineEncodedMemoryEffect::NoneV1;
            }),
            2 => changed.edit_alternatives(|alts| {
                alts[0].encoded.stack = MachineEncodedStackEffect::TemporaryBytesV1 {
                    stack_pointer: pointer,
                    byte_count: 32,
                };
            }),
            3 => changed.edit_alternatives(|alts| {
                alts[0].encoded.memory = MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
                    stack_pointer: register_model::RegisterViewId(2),
                    byte_count: 16,
                };
            }),
            4 => {
                changed.semantic = MachineSemanticKind::NearestIeeeFloatArithmetic(
                    crate::IeeeFloatArithmeticForm {
                        operation: crate::IeeeFloatArithmeticOperation::Divide,
                        ..form
                    },
                );
                let family = changed.semantic.into();
                changed.edit_alternatives(|alts| {
                    alts[0].key.family = family;
                });
            }
            _ => unreachable!(),
        }
        assert!(validate_declaration(target::Architecture::X86_64, &constraint, &changed).is_err());
    }
}
