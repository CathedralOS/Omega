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
use crate::{
    MachineAlternative, MachineAlternativeKey, MachineCallEffect, MachineCleanupEffect,
    MachineLatencyKnowledge, MachineMemoryEffect, MachineTrapBehavior,
};
use register_model::{
    RegisterClassId, RegisterConstraintFamily, RegisterConstraintId, RegisterConstraintKey,
    RegisterOperandConstraint, RegisterUnitId, RegisterViewId,
};
use target::Architecture;

const DEF: RegisterOperandAccess = RegisterOperandAccess::Def;
const USE: RegisterOperandAccess = RegisterOperandAccess::Use;
const USE_DEF: RegisterOperandAccess = RegisterOperandAccess::UseDef;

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

#[allow(clippy::too_many_arguments)]
fn make_decl(
    semantic: MachineSemanticKind,
    constraint: RegisterConstraintKey,
    memory: MachineMemoryEffect,
    trap: MachineTrapBehavior,
    barrier: MachineBarrier,
    call: MachineCallEffect,
    bytes: u16,
    encoded: MachineEncodedEffects,
) -> MachineEffectDeclaration {
    MachineEffectDeclaration {
        semantic,
        constraint,
        memory,
        trap,
        barrier,
        call,
        cleanup: MachineCleanupEffect::NoneV1,
        alternatives: std::sync::Arc::from(
            [always_alternative(semantic, bytes, encoded)].map(std::sync::Arc::new),
        ),
    }
}

fn plain_decl(
    semantic: MachineSemanticKind,
    constraint: RegisterConstraintKey,
    bytes: u16,
    encoded: MachineEncodedEffects,
) -> MachineEffectDeclaration {
    make_decl(
        semantic,
        constraint,
        NoneV1,
        NeverV1,
        MachineBarrier::None,
        MachineCallEffect::NoneV1,
        bytes,
        encoded,
    )
}

fn with_encoded(
    source: &MachineEffectDeclaration,
    mutate: impl FnOnce(&mut MachineEncodedEffects),
) -> MachineEffectDeclaration {
    let mut changed = source.clone();
    changed.edit_alternatives(|alts| mutate(&mut alts[0].encoded));
    changed
}

fn with_semantic(
    source: &MachineEffectDeclaration,
    semantic: MachineSemanticKind,
) -> MachineEffectDeclaration {
    let mut changed = source.clone();
    changed.semantic = semantic;
    changed.edit_alternatives(|alts| {
        alts[0].key.family = semantic.into();
    });
    changed
}

fn assert_ok(
    architecture: Architecture,
    constraint: &RegisterInstructionConstraint,
    declaration: &MachineEffectDeclaration,
) {
    validate_declaration(architecture, constraint, declaration).unwrap();
}

fn assert_err(
    architecture: Architecture,
    constraint: &RegisterInstructionConstraint,
    declaration: &MachineEffectDeclaration,
    label: impl std::fmt::Display,
) {
    assert!(
        validate_declaration(architecture, constraint, declaration).is_err(),
        "{label}"
    );
}

#[test]
fn float_conversion_policy_traps_require_the_exact_control_surface() {
    use crate::{
        IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, IeeeFloatFormat,
        IeeeFloatIntegerCarrier, IeeeFloatToIntegerDomain,
    };
    let mut constraint = instruction_constraint(42, &[USE, DEF]);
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
    let source = make_decl(
        semantic(IeeeFloatToIntegerDomain::Trapping),
        constraint.key,
        NoneV1,
        MachineTrapBehavior::TrappingIntegerV1,
        MachineBarrier::ExternalEffect,
        MachineCallEffect::NoneV1,
        32,
        encoded,
    );
    assert_ok(Architecture::X86_64, &constraint, &source);
    let mut no_barrier = source.clone();
    no_barrier.barrier = MachineBarrier::None;
    let mut no_trap = source.clone();
    no_trap.trap = NeverV1;
    for (mutation, changed) in [
        no_barrier,
        no_trap,
        with_encoded(&source, |enc| {
            enc.trap = MachineEncodedTrapBehavior::NeverV1
        }),
        with_encoded(&source, |enc| {
            enc.control = MachineEncodedControlEffect::FallThroughV1
        }),
        with_encoded(&source, |enc| enc.implicit_unit_clobbers.clear()),
        with_semantic(&source, semantic(IeeeFloatToIntegerDomain::Exact)),
        with_semantic(&source, semantic(IeeeFloatToIntegerDomain::Saturating)),
    ]
    .into_iter()
    .enumerate()
    {
        assert_err(
            Architecture::X86_64,
            &constraint,
            &changed,
            format_args!("mutation {mutation}"),
        );
    }
}

#[test]
fn byte_copy_catalog_requires_dynamic_operands_and_early_clobbers() {
    let mut constraint = instruction_constraint(42, &[USE, USE, USE, DEF, DEF]);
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
    let source = make_decl(
        MachineSemanticKind::CopyBytes,
        constraint.key,
        MachineMemoryEffect::CopyBytesV1,
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::None,
        MachineCallEffect::NoneV1,
        28,
        encoded,
    );
    assert_ok(Architecture::X86_64, &constraint, &source);
    let mut no_mem = with_encoded(&source, |enc| {
        enc.memory = MachineEncodedMemoryEffect::NoneV1
    });
    no_mem.memory = NoneV1;
    for (mutation, changed) in [
        no_mem,
        with_encoded(&source, |enc| {
            enc.memory = MachineEncodedMemoryEffect::CopyBytesV1 {
                source_pointer_operand: 1,
                destination_pointer_operand: 0,
                count_operand: 2,
            }
        }),
        with_encoded(&source, |enc| {
            enc.memory = MachineEncodedMemoryEffect::CopyBytesV1 {
                source_pointer_operand: 0,
                destination_pointer_operand: 1,
                count_operand: 3,
            }
        }),
        with_encoded(&source, |enc| enc.implicit_unit_clobbers.clear()),
        with_encoded(&source, |enc| enc.external_operand_reads.truncate(2)),
        with_encoded(&source, |enc| enc.external_operand_writes.truncate(1)),
        with_encoded(&source, |enc| {
            enc.trap = MachineEncodedTrapBehavior::NeverV1
        }),
        with_encoded(&source, |enc| enc.external_operand_writes.push(0)),
    ]
    .into_iter()
    .enumerate()
    {
        assert_err(
            Architecture::X86_64,
            &constraint,
            &changed,
            format_args!("mutation {mutation}"),
        );
    }
    for operand in 0..5 {
        let mut changed = constraint.clone();
        changed.operands[operand].early_clobber = !changed.operands[operand].early_clobber;
        assert_err(Architecture::X86_64, &changed, &source, operand);
    }
}

#[test]
fn zero_fill_catalog_requires_dynamic_operands_and_early_clobber_cursor() {
    let mut constraint = instruction_constraint(43, &[USE, USE, DEF]);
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
    let source = make_decl(
        MachineSemanticKind::ZeroBytes,
        constraint.key,
        MachineMemoryEffect::ZeroBytesV1,
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::None,
        MachineCallEffect::NoneV1,
        24,
        encoded,
    );
    assert_ok(Architecture::Aarch64, &constraint, &source);
    let mut no_mem = with_encoded(&source, |enc| {
        enc.memory = MachineEncodedMemoryEffect::NoneV1
    });
    no_mem.memory = NoneV1;
    let mut wrong_mem = source.clone();
    wrong_mem.memory = MachineMemoryEffect::CopyBytesV1;
    for (mutation, changed) in [
        no_mem,
        with_encoded(&source, |enc| {
            enc.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
                destination_pointer_operand: 1,
                count_operand: 0,
            }
        }),
        with_encoded(&source, |enc| {
            enc.memory = MachineEncodedMemoryEffect::ZeroBytesV1 {
                destination_pointer_operand: 0,
                count_operand: 2,
            }
        }),
        with_encoded(&source, |enc| enc.implicit_unit_clobbers.clear()),
        with_encoded(&source, |enc| enc.external_operand_reads.truncate(1)),
        with_encoded(&source, |enc| enc.external_operand_writes.clear()),
        with_encoded(&source, |enc| {
            enc.trap = MachineEncodedTrapBehavior::NeverV1
        }),
        wrong_mem,
        with_encoded(&source, |enc| enc.external_operand_writes.push(0)),
    ]
    .into_iter()
    .enumerate()
    {
        assert_err(
            Architecture::Aarch64,
            &constraint,
            &changed,
            format_args!("mutation {mutation}"),
        );
    }
    for operand in 0..3 {
        let mut changed = constraint.clone();
        changed.operands[operand].early_clobber = !changed.operands[operand].early_clobber;
        assert_err(Architecture::Aarch64, &changed, &source, operand);
    }
}

#[test]
fn pointer_load_catalog_requires_the_semantic_exact_width() {
    let base = instruction_constraint(32, &[USE, DEF]);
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
        let mut constraint = base.clone();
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
        let declaration = make_decl(
            semantic,
            constraint.key,
            MachineMemoryEffect::ReadPointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            MachineBarrier::None,
            MachineCallEffect::NoneV1,
            4,
            encoded,
        );
        assert_ok(Architecture::X86_64, &constraint, &declaration);
        if packed {
            for operand in [1, 2] {
                let mut weakened = constraint.clone();
                weakened.operands[operand].early_clobber = false;
                assert_err(Architecture::X86_64, &weakened, &declaration, operand);
            }
            let stripped = with_encoded(&declaration, |enc| {
                enc.external_operand_writes.pop();
            });
            assert_err(Architecture::X86_64, &constraint, &stripped, "stripped");
        }
        let wrong_width = with_encoded(&declaration, |enc| {
            enc.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
                pointer_operand: 0,
                byte_count: if byte_count == 4 { 8 } else { 4 },
            };
        });
        assert_err(Architecture::X86_64, &constraint, &wrong_width, "width");
    }
}

#[test]
fn linux_write_catalog_rejects_stripped_memory_trap_and_operand_effects() {
    let constraint = instruction_constraint(31, &[USE]);
    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new());
    encoded.memory = MachineEncodedMemoryEffect::HostedWriteByteV1 {
        stack_pointer: RegisterViewId(7),
    };
    encoded.control = MachineEncodedControlEffect::HostedWriteReturnOrTrapV1;
    encoded.trap = MachineEncodedTrapBehavior::HostedWriteFailureV1;
    let source = make_decl(
        MachineSemanticKind::HostedWriteByteI32,
        constraint.key,
        MachineMemoryEffect::HostedWriteByteV1,
        MachineTrapBehavior::HostedWriteFailureV1,
        MachineBarrier::ExternalEffect,
        MachineCallEffect::NoneV1,
        40,
        encoded,
    );
    assert_ok(Architecture::X86_64, &constraint, &source);
    let mut no_mem = with_encoded(&source, |enc| {
        enc.memory = MachineEncodedMemoryEffect::NoneV1
    });
    no_mem.memory = NoneV1;
    let mut no_trap = with_encoded(&source, |enc| {
        enc.trap = MachineEncodedTrapBehavior::NeverV1
    });
    no_trap.trap = NeverV1;
    for (idx, changed) in [
        no_mem,
        no_trap,
        with_encoded(&source, |enc| enc.external_operand_reads.clear()),
        with_encoded(&source, |enc| enc.external_operand_writes.push(0)),
        with_encoded(&source, |enc| {
            enc.control = MachineEncodedControlEffect::FallThroughV1
        }),
    ]
    .into_iter()
    .enumerate()
    {
        assert_err(Architecture::X86_64, &constraint, &changed, idx);
    }
}

#[test]
fn control_flow_rows_pin_their_encoded_control_shape() {
    let constraint = instruction_constraint(7, &[]);
    let declaration = |semantic, control| {
        let mut encoded = MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());
        encoded.control = control;
        encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
        make_decl(
            semantic,
            constraint.key,
            NoneV1,
            NeverV1,
            MachineBarrier::ControlFlow,
            MachineCallEffect::NoneV1,
            5,
            encoded,
        )
    };
    assert_ok(
        Architecture::X86_64,
        &constraint,
        &declaration(
            MachineSemanticKind::Jump,
            MachineEncodedControlEffect::UnconditionalRelativeBranchV1,
        ),
    );
    assert_ok(
        Architecture::X86_64,
        &constraint,
        &declaration(
            MachineSemanticKind::ConditionalBranchNonZero,
            MachineEncodedControlEffect::ConditionalRelativeBranchV1,
        ),
    );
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
        assert_err(
            Architecture::X86_64,
            &constraint,
            &declaration(semantic, control),
            format_args!("{semantic:?} borrowed control shape {control:?}"),
        );
    }
    let hosted_trap = with_encoded(
        &declaration(
            MachineSemanticKind::Jump,
            MachineEncodedControlEffect::UnconditionalRelativeBranchV1,
        ),
        |enc| enc.trap = MachineEncodedTrapBehavior::HostedExitReturnedV1,
    );
    assert_err(
        Architecture::X86_64,
        &constraint,
        &hosted_trap,
        "hosted_trap",
    );
}

#[test]
fn returns_and_calls_reject_each_others_stack_effects() {
    let stack_pointer = RegisterViewId(5);
    let declaration = |semantic, key, barrier, reads, writes, memory, stack, control| {
        let mut encoded = MachineEncodedEffects::fallthrough_v1(reads, writes);
        encoded.memory = memory;
        encoded.stack = stack;
        encoded.control = control;
        encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
        let call = if barrier == MachineBarrier::Call {
            MachineCallEffect::InternalNormalReturnV1 {
                pre_call_stack_alignment: 16,
            }
        } else {
            MachineCallEffect::NoneV1
        };
        make_decl(semantic, key, NoneV1, NeverV1, barrier, call, 5, encoded)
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
    let return_constraint = instruction_constraint(11, &[USE]);
    assert_ok(
        Architecture::X86_64,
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
    );
    assert_err(
        Architecture::X86_64,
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
        "return with call stack",
    );
    let call_constraint = instruction_constraint(13, &[DEF]);
    assert_ok(
        Architecture::X86_64,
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
    );
    assert_err(
        Architecture::X86_64,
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
        "call with return stack",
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
    let source = make_decl(
        MachineSemanticKind::Crash,
        constraint.key,
        NoneV1,
        MachineTrapBehavior::ExplicitCrashV1,
        MachineBarrier::ControlFlow,
        MachineCallEffect::NoneV1,
        2,
        MachineEncodedEffects {
            trap: MachineEncodedTrapBehavior::ExplicitCrashV1,
            control: MachineEncodedControlEffect::CrashV1,
            implicit_state: crate::ImplicitMachineState::None,
            implicit_unit_uses: constraint.implicit_uses.clone(),
            implicit_unit_defs: constraint.implicit_defs.clone(),
            ..MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new())
        },
    );
    assert_ok(Architecture::X86_64, &constraint, &source);
    let mut no_trap = source.clone();
    no_trap.trap = NeverV1;
    let mut no_barrier = source.clone();
    no_barrier.barrier = MachineBarrier::None;
    let mut with_call = source.clone();
    with_call.call = MachineCallEffect::InternalNormalReturnV1 {
        pre_call_stack_alignment: 16,
    };
    let mut as_ret = source.clone();
    as_ret.semantic = MachineSemanticKind::ReturnUnit;
    for (mutation, candidate) in [
        no_trap,
        no_barrier,
        with_call,
        with_encoded(&source, |enc| {
            enc.trap = MachineEncodedTrapBehavior::HostedExitReturnedV1
        }),
        with_encoded(&source, |enc| {
            enc.control = MachineEncodedControlEffect::FallThroughV1
        }),
        with_encoded(&source, |enc| {
            enc.control = MachineEncodedControlEffect::ReturnFromActivationStackV1
        }),
        with_encoded(&source, |enc| enc.external_operand_reads.push(0)),
        with_encoded(&source, |enc| enc.external_operand_writes.push(0)),
        with_encoded(&source, |enc| {
            enc.implicit_unit_clobbers.push(RegisterUnitId(0))
        }),
        with_encoded(&source, |enc| {
            enc.stack = MachineEncodedStackEffect::PopBytesV1 {
                stack_pointer: RegisterViewId(0),
                byte_count: 8,
            }
        }),
        as_ret,
        with_encoded(&source, |enc| enc.implicit_unit_uses.clear()),
        with_encoded(&source, |enc| enc.implicit_unit_defs.clear()),
    ]
    .into_iter()
    .enumerate()
    {
        assert_err(
            Architecture::X86_64,
            &constraint,
            &candidate,
            format_args!("mutation {mutation}"),
        );
    }
    let mut changed_constraint = constraint;
    changed_constraint.operands.push(operand_row(0, USE));
    assert_err(
        Architecture::X86_64,
        &changed_constraint,
        &source,
        "operand_added",
    );
}

#[test]
fn indexed_and_frame_memory_rows_reject_foreign_semantics() {
    let constraint = instruction_constraint(13, &[USE, USE, DEF]);
    let mut indexed = MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
    indexed.memory = MachineEncodedMemoryEffect::ReadIndexedPointerV1 {
        pointer_operand: 0,
        index_operand: 1,
        byte_count: 1,
    };
    indexed.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    let declaration = |semantic, memory, trap, encoded: &MachineEncodedEffects| {
        make_decl(
            semantic,
            constraint.key,
            memory,
            trap,
            MachineBarrier::None,
            MachineCallEffect::NoneV1,
            9,
            encoded.clone(),
        )
    };
    assert_ok(
        Architecture::X86_64,
        &constraint,
        &declaration(
            MachineSemanticKind::Load8Indexed,
            MachineMemoryEffect::ReadPointerV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            &indexed,
        ),
    );
    for semantic in [
        MachineSemanticKind::Load64,
        MachineSemanticKind::ExactAddI64,
    ] {
        assert_err(
            Architecture::X86_64,
            &constraint,
            &declaration(
                semantic,
                MachineMemoryEffect::ReadPointerV1,
                MachineTrapBehavior::MayArchitecturalFaultV1,
                &indexed,
            ),
            format_args!("{semantic:?} borrowed the indexed-load footprint"),
        );
    }
    let mut pointer_read = MachineEncodedEffects::fallthrough_v1(vec![0], vec![2]);
    pointer_read.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
        pointer_operand: 0,
        byte_count: 8,
    };
    pointer_read.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    assert_err(
        Architecture::X86_64,
        &constraint,
        &declaration(
            MachineSemanticKind::Load64,
            MachineMemoryEffect::ReadPointerV1,
            NeverV1,
            &pointer_read,
        ),
        "load64 never trap",
    );
    assert_err(
        Architecture::X86_64,
        &constraint,
        &declaration(
            MachineSemanticKind::ExactAddI64,
            NoneV1,
            MachineTrapBehavior::HostedWriteFailureV1,
            &MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]),
        ),
        "add hosted trap",
    );
    let mut store_constraint = instruction_constraint(29, &[USE]);
    store_constraint.implicit_uses = vec![RegisterUnitId(9)];
    let mut frame_store = MachineEncodedEffects::fallthrough_v1(vec![0], Vec::new());
    frame_store.memory = MachineEncodedMemoryEffect::WriteFrameStorageV1 {
        stack_pointer: RegisterViewId(5),
        byte_count: 8,
    };
    frame_store.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    frame_store.implicit_unit_uses = store_constraint.implicit_uses.clone();
    assert_ok(
        Architecture::X86_64,
        &store_constraint,
        &declaration(
            MachineSemanticKind::Store64,
            MachineMemoryEffect::WriteFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            &frame_store,
        ),
    );
    let offset_constraint = instruction_constraint(31, &[USE, DEF]);
    let mut borrowed = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
    borrowed.memory = frame_store.memory;
    borrowed.trap = frame_store.trap;
    assert_err(
        Architecture::X86_64,
        &offset_constraint,
        &declaration(
            MachineSemanticKind::AddressOffset,
            MachineMemoryEffect::WriteFrameStorageV1,
            MachineTrapBehavior::MayArchitecturalFaultV1,
            &borrowed,
        ),
        "offset borrowed frame store",
    );
}

#[test]
fn encoded_rows_restate_the_contracted_operand_custody() {
    let declaration = |semantic, key, applicability, reads: Vec<u16>, writes: Vec<u16>| {
        let mut decl = plain_decl(
            semantic,
            key,
            4,
            MachineEncodedEffects::fallthrough_v1(reads, writes),
        );
        decl.edit_alternatives(|alts| alts[0].applicability = applicability);
        decl
    };
    let arithmetic = instruction_constraint(41, &[USE, USE, DEF]);
    assert_ok(
        Architecture::X86_64,
        &arithmetic,
        &declaration(
            MachineSemanticKind::ExactAddI64,
            arithmetic.key,
            MachineAlternativeApplicability::Always,
            vec![0, 1],
            vec![2],
        ),
    );
    for (reads, writes) in [
        (vec![0], vec![2]),
        (vec![1], vec![2]),
        (vec![0, 1], vec![]),
        (vec![0, 1], vec![0]),
        (vec![0, 1, 2], vec![2]),
    ] {
        assert_err(
            Architecture::X86_64,
            &arithmetic,
            &declaration(
                MachineSemanticKind::ExactAddI64,
                arithmetic.key,
                MachineAlternativeApplicability::Always,
                reads.clone(),
                writes.clone(),
            ),
            format_args!("reads {reads:?} writes {writes:?}"),
        );
    }
    let read_write = instruction_constraint(43, &[USE_DEF, USE]);
    assert_ok(
        Architecture::X86_64,
        &read_write,
        &declaration(
            MachineSemanticKind::CopyI64,
            read_write.key,
            MachineAlternativeApplicability::Always,
            vec![0, 1],
            vec![0],
        ),
    );
    for (reads, writes) in [(vec![1], vec![0]), (vec![0, 1], vec![])] {
        assert_err(
            Architecture::X86_64,
            &read_write,
            &declaration(
                MachineSemanticKind::CopyI64,
                read_write.key,
                MachineAlternativeApplicability::Always,
                reads.clone(),
                writes.clone(),
            ),
            format_args!("reads {reads:?} writes {writes:?}"),
        );
    }
    let returned = instruction_constraint(45, &[USE]);
    let mut return_row = declaration(
        MachineSemanticKind::ReturnScalar,
        returned.key,
        MachineAlternativeApplicability::Always,
        Vec::new(),
        Vec::new(),
    );
    return_row.barrier = MachineBarrier::ControlFlow;
    return_row = with_encoded(&return_row, |enc| {
        enc.control = MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
            target: RegisterViewId(9),
        };
        enc.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    });
    assert_ok(Architecture::X86_64, &returned, &return_row);
    let with_read = with_encoded(&return_row, |enc| enc.external_operand_reads = vec![0]);
    assert_err(Architecture::X86_64, &returned, &with_read, "return read");
    let subtract = instruction_constraint(47, &[USE, USE, DEF]);
    let all_aliased = MachineAlternativeApplicability::ResultAliasesOperands {
        result: 2,
        left: 0,
        right: 1,
    };
    assert_ok(
        Architecture::X86_64,
        &subtract,
        &declaration(
            MachineSemanticKind::ExactSubtractI64,
            subtract.key,
            all_aliased,
            Vec::new(),
            vec![2],
        ),
    );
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
        assert_err(
            Architecture::X86_64,
            &subtract,
            &declaration(
                MachineSemanticKind::ExactSubtractI64,
                subtract.key,
                applicability,
                reads.clone(),
                vec![2],
            ),
            format_args!("subtract applicability {applicability:?} reads {reads:?}"),
        );
    }
    assert_err(
        Architecture::X86_64,
        &subtract,
        &declaration(
            MachineSemanticKind::ExactAddI64,
            subtract.key,
            all_aliased,
            Vec::new(),
            vec![2],
        ),
        "add with aliased subtract",
    );
}

#[test]
fn encoded_rows_restate_the_contracted_implicit_custody() {
    let unit = RegisterUnitId;
    let constraint = |variant,
                      accesses: &[RegisterOperandAccess],
                      uses: &[u16],
                      defs: &[u16],
                      clobbers: &[u16]| {
        let mut row = instruction_constraint(variant, accesses);
        row.implicit_uses = uses.iter().map(|&id| unit(id)).collect();
        row.implicit_defs = defs.iter().map(|&id| unit(id)).collect();
        row.clobbers = clobbers.iter().map(|&id| unit(id)).collect();
        row
    };
    let row = constraint(53, &[USE, DEF], &[7, 9], &[11], &[13]);
    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
    encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    encoded.implicit_unit_uses = row.implicit_uses.clone();
    encoded.implicit_unit_defs = row.implicit_defs.clone();
    encoded.implicit_unit_clobbers = row.clobbers.clone();
    assert_ok(
        Architecture::X86_64,
        &row,
        &plain_decl(
            MachineSemanticKind::ExactAddI64,
            row.key,
            4,
            encoded.clone(),
        ),
    );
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
        assert_err(
            Architecture::X86_64,
            &row,
            &plain_decl(MachineSemanticKind::ExactAddI64, row.key, 4, changed),
            format_args!("mutation {mutation}"),
        );
    }
    let returned = constraint(55, &[USE], &[5, 9], &[11], &[]);
    let mut return_encoded = MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());
    return_encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    return_encoded.control = MachineEncodedControlEffect::ReturnIndirectRegisterV1 {
        target: RegisterViewId(9),
    };
    return_encoded.implicit_unit_uses = vec![unit(9)];
    return_encoded.implicit_unit_defs = returned.implicit_defs.clone();
    let mut return_row = plain_decl(
        MachineSemanticKind::ReturnScalar,
        returned.key,
        4,
        return_encoded,
    );
    return_row.barrier = MachineBarrier::ControlFlow;
    assert_ok(Architecture::X86_64, &returned, &return_row);
    let full_uses = with_encoded(&return_row, |enc| {
        enc.implicit_unit_uses = returned.implicit_uses.clone();
    });
    assert_ok(Architecture::X86_64, &returned, &full_uses);
    for (mutation, changed) in [
        with_encoded(&full_uses, |enc| enc.implicit_unit_uses.clear()),
        with_encoded(&full_uses, |enc| enc.implicit_unit_uses = vec![unit(4)]),
        with_encoded(&full_uses, |enc| enc.implicit_unit_defs.clear()),
        with_encoded(&full_uses, |enc| enc.implicit_unit_clobbers.push(unit(15))),
    ]
    .into_iter()
    .enumerate()
    {
        assert_err(
            Architecture::X86_64,
            &returned,
            &changed,
            format_args!("mutation {mutation}"),
        );
    }
    let stack_return = with_encoded(&full_uses, |enc| {
        enc.control = MachineEncodedControlEffect::ReturnFromActivationStackV1;
    });
    assert_ok(Architecture::X86_64, &returned, &stack_return);
    let partial_stack = with_encoded(&stack_return, |enc| {
        enc.implicit_unit_uses = vec![unit(9)];
    });
    assert_err(
        Architecture::X86_64,
        &returned,
        &partial_stack,
        "partial_stack",
    );
}

#[test]
fn declared_memory_and_trap_surfaces_bind_the_selected_semantic() {
    let assert_forged =
        |constraint: &RegisterInstructionConstraint,
         base: &MachineEffectDeclaration,
         forged_cases: &[(MachineMemoryEffect, MachineTrapBehavior)]| {
            assert_ok(Architecture::X86_64, constraint, base);
            for &(memory, trap) in forged_cases {
                let mut forged = base.clone();
                forged.memory = memory;
                forged.trap = trap;
                assert_err(
                    Architecture::X86_64,
                    constraint,
                    &forged,
                    format_args!("memory {memory:?} trap {trap:?}"),
                );
            }
        };
    let arithmetic = instruction_constraint(61, &[USE, USE, DEF]);
    let add = plain_decl(
        MachineSemanticKind::ExactAddI64,
        arithmetic.key,
        4,
        MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]),
    );
    assert_forged(
        &arithmetic,
        &add,
        &[
            (NoneV1, MachineTrapBehavior::MayArchitecturalFaultV1),
            (NoneV1, MachineTrapBehavior::HostedWriteFailureV1),
            (MachineMemoryEffect::ReadPointerV1, NeverV1),
            (
                MachineMemoryEffect::WriteFrameStorageV1,
                MachineTrapBehavior::MayArchitecturalFaultV1,
            ),
        ],
    );
    let load = instruction_constraint(63, &[USE, DEF]);
    let mut load_encoded = MachineEncodedEffects::fallthrough_v1(vec![0], vec![1]);
    load_encoded.memory = MachineEncodedMemoryEffect::ReadPointerV1 {
        pointer_operand: 0,
        byte_count: 8,
    };
    load_encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    let load64 = make_decl(
        MachineSemanticKind::Load64,
        load.key,
        MachineMemoryEffect::ReadPointerV1,
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::None,
        MachineCallEffect::NoneV1,
        4,
        load_encoded,
    );
    assert_forged(
        &load,
        &load64,
        &[
            (MachineMemoryEffect::ReadPointerV1, NeverV1),
            (
                MachineMemoryEffect::ReadPointerV1,
                MachineTrapBehavior::HostedWriteFailureV1,
            ),
            (
                MachineMemoryEffect::WritePointerV1,
                MachineTrapBehavior::MayArchitecturalFaultV1,
            ),
            (NoneV1, MachineTrapBehavior::MayArchitecturalFaultV1),
        ],
    );
    let returned = instruction_constraint(65, &[USE]);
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
    let returned_row = make_decl(
        MachineSemanticKind::ReturnScalar,
        returned.key,
        NoneV1,
        NeverV1,
        MachineBarrier::ControlFlow,
        MachineCallEffect::NoneV1,
        4,
        return_encoded,
    );
    assert_forged(
        &returned,
        &returned_row,
        &[
            (MachineMemoryEffect::ReadPointerV1, NeverV1),
            (NoneV1, MachineTrapBehavior::MayArchitecturalFaultV1),
        ],
    );
    let called = instruction_constraint(67, &[USE, DEF]);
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
    let call_row = make_decl(
        MachineSemanticKind::CallScalar,
        called.key,
        NoneV1,
        NeverV1,
        MachineBarrier::Call,
        MachineCallEffect::InternalNormalReturnV1 {
            pre_call_stack_alignment: 16,
        },
        4,
        call_encoded,
    );
    assert_forged(
        &called,
        &call_row,
        &[
            (MachineMemoryEffect::WritePointerV1, NeverV1),
            (NoneV1, MachineTrapBehavior::MayArchitecturalFaultV1),
        ],
    );
}

/// A port write may fault, so its encoding must say so: installation binding skips the
/// installed fault check for any alternative encoded as never trapping.
#[test]
fn may_fault_declarations_cannot_encode_a_never_trapping_alternative() {
    let constraint = instruction_constraint(71, &[]);
    let mut encoded = MachineEncodedEffects::fallthrough_v1(Vec::new(), Vec::new());
    encoded.trap = MachineEncodedTrapBehavior::MayArchitecturalFaultV1;
    let port_write = make_decl(
        MachineSemanticKind::PortWrite,
        constraint.key,
        NoneV1,
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::ExternalEffect,
        MachineCallEffect::NoneV1,
        27,
        encoded,
    );
    assert_ok(Architecture::X86_64, &constraint, &port_write);
    let understated = with_encoded(&port_write, |enc| {
        enc.trap = MachineEncodedTrapBehavior::NeverV1;
    });
    assert_eq!(
        validate_declaration(Architecture::X86_64, &constraint, &understated),
        Err(MachineEffectCatalogValidationError::InvalidEncodedEffects(
            MachineSemanticKind::PortWrite
        ))
    );
}

#[test]
fn hosted_exit_cannot_fall_through_to_the_plain_surface_row() {
    let constraint = instruction_constraint(17, &[USE, USE]);
    let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![0, 1], Vec::new());
    encoded.control = MachineEncodedControlEffect::HostedExitOrTrapV1;
    encoded.trap = MachineEncodedTrapBehavior::HostedExitReturnedV1;
    let declaration = make_decl(
        MachineSemanticKind::HostedExitProcessI32,
        constraint.key,
        NoneV1,
        MachineTrapBehavior::HostedExitReturnedV1,
        MachineBarrier::ExternalEffect,
        MachineCallEffect::NoneV1,
        5,
        encoded,
    );
    assert_err(
        Architecture::X86_64,
        &constraint,
        &declaration,
        "hosted_exit",
    );
}

#[test]
fn normalized_foreign_call_declarations_bind_external_call_effects() {
    let foreign_row = |variant: u32, arity: u16, result: bool| RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key: RegisterConstraintKey {
            family: RegisterConstraintFamily::Call,
            variant,
        },
        operands: (0..arity)
            .map(|operand| RegisterOperandConstraint {
                fixed_view: Some(RegisterViewId(operand)),
                ..operand_row(operand, USE)
            })
            .chain(result.then_some(RegisterOperandConstraint {
                fixed_view: Some(RegisterViewId(arity)),
                ..operand_row(arity, DEF)
            }))
            .collect(),
        implicit_uses: vec![RegisterUnitId(4)],
        implicit_defs: Vec::new(),
        clobbers: vec![RegisterUnitId(0), RegisterUnitId(1)],
    };
    let declaration = |key, encoded: MachineEncodedEffects| {
        make_decl(
            MachineSemanticKind::NormalizedForeignCall,
            key,
            NoneV1,
            NeverV1,
            MachineBarrier::Call,
            MachineCallEffect::ExternalNormalReturnV1 {
                pre_call_stack_alignment: 16,
            },
            5,
            encoded,
        )
    };
    let encoded = |row: &RegisterInstructionConstraint| {
        let mut encoded = MachineEncodedEffects::fallthrough_v1(
            row.operands
                .iter()
                .filter(|operand| operand.access == USE)
                .map(|operand| operand.operand)
                .collect(),
            row.operands
                .iter()
                .filter(|operand| operand.access == DEF)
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
    assert_ok(Architecture::X86_64, &row, &source);
    let mut table = source.clone();
    table.memory = MachineMemoryEffect::ReadPointerV1;
    table.trap = MachineTrapBehavior::MayArchitecturalFaultV1;
    table.edit_alternatives(|alts| {
        alts[0].size = MachineSizeKnowledge::ExactBytes(20);
        alts[0].encoded.memory = MachineEncodedMemoryEffect::ReadTableFieldV1 {
            pointer_operand: 0,
            byte_offset: 8,
        };
        alts[0].encoded.stack = MachineEncodedStackEffect::UnchangedV1;
        alts[0].encoded.control = MachineEncodedControlEffect::IndirectExternalCallV1;
    });
    assert_ok(Architecture::Aarch64, &row, &table);
    assert_err(Architecture::X86_64, &row, &table, "table x86_64");
    let source_stack = source.alternatives[0].encoded.stack;
    assert_err(
        Architecture::Aarch64,
        &row,
        &with_encoded(&table, |enc| enc.stack = source_stack),
        "wrong_stack",
    );
    assert_err(
        Architecture::Aarch64,
        &row,
        &with_encoded(&table, |enc| {
            enc.memory = MachineEncodedMemoryEffect::ReadTableFieldV1 {
                pointer_operand: 2,
                byte_offset: 8,
            };
        }),
        "wrong_pointer",
    );
    table.trap = NeverV1;
    assert_err(Architecture::Aarch64, &row, &table, "missing_fault");
    let unit_row = foreign_row(3010, 1, false);
    assert_ok(
        Architecture::X86_64,
        &unit_row,
        &declaration(unit_row.key, encoded(&unit_row)),
    );

    let invalid = MachineEffectCatalogValidationError::InvalidEncodedEffects(
        MachineSemanticKind::NormalizedForeignCall,
    );
    for call in [
        MachineCallEffect::NoneV1,
        MachineCallEffect::InternalNormalReturnV1 {
            pre_call_stack_alignment: 16,
        },
    ] {
        let mut changed = source.clone();
        changed.call = call;
        assert_eq!(
            validate_declaration(Architecture::X86_64, &row, &changed),
            Err(invalid),
            "{call:?} must reject on a foreign declaration"
        );
    }
    let mut changed = source.clone();
    changed.barrier = MachineBarrier::None;
    assert_eq!(
        validate_declaration(Architecture::X86_64, &row, &changed),
        Err(MachineEffectCatalogValidationError::BarrierMismatch(
            MachineSemanticKind::NormalizedForeignCall
        ))
    );
    let mut unpinned = row.clone();
    unpinned.operands[0].fixed_view = None;
    assert_eq!(
        validate_declaration(Architecture::X86_64, &unpinned, &source),
        Err(invalid)
    );
    let mut doubled = row.clone();
    doubled.operands.push(RegisterOperandConstraint {
        fixed_view: Some(RegisterViewId(3)),
        ..operand_row(3, DEF)
    });
    assert_eq!(
        validate_declaration(Architecture::X86_64, &doubled, &source),
        Err(invalid)
    );
    let doubled_declaration = declaration(doubled.key, encoded(&doubled));
    assert_ok(Architecture::X86_64, &doubled, &doubled_declaration);
    assert_err(
        Architecture::X86_64,
        &doubled,
        &with_encoded(&doubled_declaration, |enc| {
            enc.external_operand_writes.reverse()
        }),
        "reordered",
    );
    assert_eq!(
        validate_declaration(
            Architecture::X86_64,
            &row,
            &with_encoded(&source, |enc| {
                enc.control = MachineEncodedControlEffect::FallThroughV1
            }),
        ),
        Err(invalid)
    );
    assert_eq!(
        validate_declaration(
            Architecture::X86_64,
            &row,
            &with_encoded(&source, |enc| {
                enc.implicit_unit_clobbers.pop();
            }),
        ),
        Err(invalid)
    );
}

#[test]
fn directed_stack_effect_cannot_borrow_unbalanced_or_nearest_custody() {
    let key = RegisterConstraintKey::instruction(1);
    let constraint = RegisterInstructionConstraint {
        id: RegisterConstraintId(0),
        key,
        operands: (0..3)
            .map(|operand| RegisterOperandConstraint {
                class: RegisterClassId(1),
                ..operand_row(operand, if operand == 2 { DEF } else { USE })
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
    let pointer = RegisterViewId(1);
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
    let source = make_decl(
        semantic,
        key,
        MachineMemoryEffect::TemporaryStackStorageV1,
        MachineTrapBehavior::MayArchitecturalFaultV1,
        MachineBarrier::None,
        MachineCallEffect::NoneV1,
        64,
        encoded,
    );
    assert_ok(Architecture::X86_64, &constraint, &source);
    assert_err(Architecture::Aarch64, &constraint, &source, "aarch64");
    for (idx, changed) in [
        with_encoded(&source, |enc| {
            enc.stack = MachineEncodedStackEffect::UnchangedV1
        }),
        with_encoded(&source, |enc| {
            enc.memory = MachineEncodedMemoryEffect::NoneV1
        }),
        with_encoded(&source, |enc| {
            enc.stack = MachineEncodedStackEffect::TemporaryBytesV1 {
                stack_pointer: pointer,
                byte_count: 32,
            }
        }),
        with_encoded(&source, |enc| {
            enc.memory = MachineEncodedMemoryEffect::TemporaryStackStorageV1 {
                stack_pointer: RegisterViewId(2),
                byte_count: 16,
            }
        }),
        with_semantic(
            &source,
            MachineSemanticKind::NearestIeeeFloatArithmetic(crate::IeeeFloatArithmeticForm {
                operation: crate::IeeeFloatArithmeticOperation::Divide,
                ..form
            }),
        ),
    ]
    .into_iter()
    .enumerate()
    {
        assert_err(Architecture::X86_64, &constraint, &changed, idx);
    }
}
