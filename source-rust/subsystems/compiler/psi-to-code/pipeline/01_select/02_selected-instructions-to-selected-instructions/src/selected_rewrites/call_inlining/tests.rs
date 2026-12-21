// Support test suite for `call_inlining`: exercises acyclic inlining, tail-call
// demotion, provenance splitting, stack-slot remapping, CFG cleanup, and the
// independent `copied_calls` witness verifier.

use super::inline_and_simplify;
use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
use operation_evidence::provenance::{EffectLink, PsiProvenance, WorkSettlement};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedCallContract, SelectedCallTarget, SelectedFunction, SelectedFunctionContracts,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedLocalStorageSlot, SelectedOperand, SelectedSuccessor,
    SelectedSuccessorRole, SelectedTerminator, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, ScalarType, ValueId};
use std::sync::Arc;
use target::NativeTarget;
use target_vocabulary::{
    CallSiteOwner, LegalizedScalarCall, NativeCallOrigin, NativeCallTarget, TerminalPsiProvenance,
};

fn i64_type() -> ScalarType {
    ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 64)
            .unwrap(),
    )
}

/// A caller that passes one scalar to an acyclic callee, which takes the
/// address of one stack slot and returns its argument.
pub(crate) struct CallerAndCallee {
    pub(crate) caller: SelectedFunction,
    pub(crate) callee: SelectedFunction,
    pub(crate) caller_op: OperationId,
    pub(crate) caller_b0: BlockId,
    pub(crate) caller_b1: BlockId,
}

pub(crate) fn caller_and_callee(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> CallerAndCallee {
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let caller_machine = MachineId::new(1).unwrap();
    let callee_machine = MachineId::new(2).unwrap();
    let caller_op = OperationId::new(10).unwrap();
    let caller_ret_edge = EdgeId::new(100).unwrap();
    let callee_ret_edge = EdgeId::new(200).unwrap();
    let caller_b0 = BlockId::new(1).unwrap();
    let caller_b1 = BlockId::new(2).unwrap();
    let callee_b0 = BlockId::new(1).unwrap();
    let callee_op = OperationId::new(20).unwrap();

    let call_row = keys
        .call_scalar
        .iter()
        .filter_map(|key| environment.constraint(*key))
        .find(|row| {
            row.operands
                .iter()
                .filter(|op| op.access == RegisterOperandAccess::Use)
                .count()
                == 1
                && row
                    .operands
                    .iter()
                    .filter(|op| op.access == RegisterOperandAccess::Def)
                    .count()
                    == 1
        })
        .unwrap();
    let arg_view = call_row
        .operands
        .iter()
        .find(|op| op.access == RegisterOperandAccess::Use)
        .unwrap()
        .fixed_view
        .unwrap();
    let ret_view = call_row
        .operands
        .iter()
        .find(|op| op.access == RegisterOperandAccess::Def)
        .unwrap()
        .fixed_view
        .unwrap();

    let caller_arg = VirtualRegisterId(0);
    let caller_ret = VirtualRegisterId(1);
    let call_id = SelectedInstructionId(0);
    let caller = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: caller_machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![caller_op],
                edges: vec![caller_ret_edge, EdgeId::new(101).unwrap()],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: vec![SelectedCallContract {
                instruction: call_id,
                owner: CallSiteOwner::Operation(caller_op),
                call: LegalizedScalarCall {
                    suspension_crossing: None,
                    source: NativeCallOrigin::Authored,
                    target: NativeCallTarget::Machine(callee_machine),
                    arguments: Vec::new(),
                    result_placement: None,
                    structural_result: None,
                    call_plan: evaluate_call_plan(
                        CallingPolicy::MicrosoftX64,
                        &CallSignature {
                            parameters: Vec::new(),
                            result: None,
                        },
                    )
                    .unwrap(),
                    descriptor_origins: Vec::new(),
                    access_bindings: Vec::new(),
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new(),
                inline_path: Default::default(),
            }],
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: caller_arg,
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(arg_view),
                },
                VirtualRegister {
                    id: caller_ret,
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: call_id,
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(caller_b0),
                instructions: vec![SelectedInstruction {
                    id: call_id,
                    kind: SelectedInstructionKind::CallScalar {
                        target: SelectedCallTarget::Machine(callee_machine),
                    },
                    constraint: call_row.key,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: caller_arg,
                            access: RegisterOperandAccess::Use,
                            class: gp_class,
                            fixed_view: Some(arg_view),
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: caller_ret,
                            access: RegisterOperandAccess::Def,
                            class: gp_class,
                            fixed_view: Some(ret_view),
                            tied_to: None,
                            early_clobber: true,
                        },
                    ],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::from_data(
                        selected_instructions::SelectedInstructionProvenanceData {
                            operations: vec![caller_op],
                            ..Default::default()
                        },
                    ),
                }],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(101).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: caller_b1,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(caller_b1),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: vec![SelectedOperand {
                            operand: 0,
                            virtual_register: caller_ret,
                            access: RegisterOperandAccess::Use,
                            class: gp_class,
                            fixed_view: Some(ret_view),
                            tied_to: None,
                            early_clobber: false,
                        }],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: caller_ret_edge,
                },
            },
        ]
        .into(),
    };

    let callee_slot = LocalStorageSlotId::Boundary {
        operation: callee_op,
    };
    let callee_param = VirtualRegisterId(0);
    let callee_addr = VirtualRegisterId(1);
    let callee = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: callee_machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![callee_op],
                edges: vec![callee_ret_edge],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: vec![SelectedLocalStorageSlot {
                id: callee_slot,
                byte_size: 8,
                alignment: 8,
            }],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: callee_param,
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(10).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(arg_view),
                },
                VirtualRegister {
                    id: callee_addr,
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(11).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(callee_b0),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(callee_slot),
                        byte_offset: 0,
                    },
                    constraint: keys.copy_i64,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: callee_addr,
                        access: RegisterOperandAccess::Def,
                        class: gp_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::from_data(
                        selected_instructions::SelectedInstructionProvenanceData {
                            operations: vec![callee_op],
                            ..Default::default()
                        },
                    ),
                }],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::from_data(
                            selected_instructions::SelectedInstructionProvenanceData {
                                edges: vec![EdgeId::new(201).unwrap()],
                                ..Default::default()
                            },
                        ),
                    },
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(201).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: vec![WorkSettlement {
                            site: PsiProvenance::Edge(EdgeId::new(201).unwrap()),
                            units: 1,
                        }],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: vec![SelectedOperand {
                            operand: 0,
                            virtual_register: callee_param,
                            access: RegisterOperandAccess::Use,
                            class: gp_class,
                            fixed_view: Some(ret_view),
                            tied_to: None,
                            early_clobber: false,
                        }],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: callee_ret_edge,
                },
            },
        ]
        .into(),
    };

    CallerAndCallee {
        caller,
        callee,
        caller_op,
        caller_b0,
        caller_b1,
    }
}

#[test]
fn keeps_the_call_at_which_a_parked_parent_resumes() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee {
        mut caller, callee, ..
    } = caller_and_callee(&environment);
    let crossing = semantic_vocabulary::SuspensionCrossingId::new(4).unwrap();
    let ordinary = caller.calls[0].call.canonical_bytes();
    caller.calls[0].call.suspension_crossing = Some(crossing);
    assert_ne!(ordinary, caller.calls[0].call.canonical_bytes());
    let expected = caller.calls[0].clone();
    let mut functions = [caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
    assert_eq!(functions[0].calls.as_slice(), &[expected]);
}

#[test]
fn rejects_substitution_at_the_parameter_copy_even_when_no_child_call_survives() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee {
        mut caller, callee, ..
    } = caller_and_callee(&environment);
    assert!(callee.calls.is_empty());
    let mut other = caller.virtual_registers[0].clone();
    other.id = VirtualRegisterId(2);
    other.origin = VirtualRegisterOrigin::EntryParameter {
        source_value: ValueId::new(3).unwrap(),
        parameter_index: 1,
    };
    other.entry_fixed_view = None;
    caller.virtual_registers.push(other);
    caller.blocks[0].instructions[0].provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![OperationId::new(10).unwrap()],
            obligations: vec![semantic_vocabulary::ObligationId::new(7).unwrap()],
            ..Default::default()
        },
    );
    let site = super::CallSitePosition::Body(0);
    let witness = super::copied_calls::Source::capture(&caller, 0, site).unwrap();
    let inline_env = super::baseline_simd::build_inline_env(&environment).unwrap();
    assert!(
        super::try_inline_call_site(&mut caller, &callee, 0, site, 1, &mut 0, &inline_env).unwrap()
    );
    let verify = |body: &SelectedFunction| witness.check(body, &callee, &environment);
    assert_eq!(verify(&caller), Ok(()));
    let mut changed = caller.clone();
    let transfer = &mut changed.blocks[0].instructions[0];
    assert_eq!(transfer.kind, SelectedInstructionKind::CopyI64);
    assert_eq!(transfer.operands[0].virtual_register, VirtualRegisterId(0));
    transfer.operands[0].virtual_register = VirtualRegisterId(2);
    assert_eq!(verify(&changed), Err("changed parameter source"));
    let mut changed = caller.clone();
    changed.blocks[0].instructions[0].operands[1].virtual_register = VirtualRegisterId(2);
    assert_eq!(verify(&changed), Err("changed parameter destination"));
    let mut changed = caller.clone();
    changed.blocks[0].instructions[0].provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![OperationId::new(10).unwrap()],
            ..Default::default()
        },
    );
    assert_eq!(verify(&changed), Err("changed parameter obligations"));
    let mut changed = caller.clone();
    changed.blocks[0].instructions[0].kind = SelectedInstructionKind::ZeroExtendU16;
    assert_eq!(verify(&changed), Err("changed parameter instruction"));
    let mut changed = caller.clone();
    changed.blocks[0].instructions.clear();
    assert_eq!(verify(&changed), Err("missing parameter copy"));
    let mut changed = caller.clone();
    changed.virtual_registers[3].origin = changed.virtual_registers[0].origin;
    assert_eq!(verify(&changed), Err("changed parameter receiver"));
    let mut changed = callee.clone();
    changed.virtual_registers[0].entry_fixed_view = None;
    assert_eq!(
        witness.check(&caller, &changed, &environment),
        Err("missing formal view")
    );
    let mut changed = callee.clone();
    let mut duplicate = changed.virtual_registers[0].clone();
    duplicate.id = VirtualRegisterId(changed.virtual_registers.len() as u32);
    changed.virtual_registers.push(duplicate);
    assert_eq!(
        witness.check(&caller, &changed, &environment),
        Err("repeated formal view")
    );
}

#[test]
fn inlines_acyclic_callee_and_contracts_single_predecessor_fallthrough_blocks() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee {
        caller,
        callee,
        caller_op,
        caller_b0,
        caller_b1,
    } = caller_and_callee(&environment);
    assert_ne!(caller_b0, caller_b1);
    let mut with_binding = [caller.clone(), callee.clone()];
    let SelectedTerminator::Jump { successor, .. } = &mut with_binding[1].blocks[0].terminator
    else {
        unreachable!()
    };
    let binding = selected_instructions::SelectedValueBinding {
        semantic: operation_operands::values::ValueBinding {
            parameter: ValueId::new(3).unwrap(),
            argument: ValueId::new(1).unwrap(),
            scalar_type: i64_type(),
        },
        transport: selected_instructions::SelectedValueTransport::Unused,
    };
    successor.bindings.push(binding.clone());
    inline_and_simplify(&mut with_binding, &environment, |_| false).unwrap();
    assert!(with_binding[0].calls.is_empty());
    assert!(with_binding[0].ids_are_positions());

    // A call that passes an argument on the stack maps outgoing slots to inlined
    // local storage slots and clears `outgoing_arguments` once inlined.
    let mut stack_passed = [caller.clone(), callee.clone()];
    stack_passed[0]
        .outgoing_arguments
        .push(selected_instructions::SelectedOutgoingArgumentSlot {
            id: selected_instructions::OutgoingArgumentSlotId {
                invocation_site: semantic_vocabulary::InvocationSite::Operation(caller_op),
                argument_index: 4,
                role: selected_instructions::OutgoingArgumentSlotRole::ValueCopy,
            },
            byte_size: 48,
            alignment: 16,
            abi_stack_byte_offset: 32,
        });
    inline_and_simplify(&mut stack_passed, &environment, |_| false).unwrap();
    assert!(stack_passed[0].calls.is_empty());
    assert!(stack_passed[0].outgoing_arguments.is_empty());
    assert!(stack_passed[0].ids_are_positions());

    let mut hardware_return = [caller.clone(), callee.clone()];
    inline_and_simplify(&mut hardware_return, &environment, |machine| {
        machine == callee.machine
    })
    .unwrap();
    assert_eq!(hardware_return[0].calls.as_slice(), caller.calls.as_slice());

    let mut functions = vec![caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();

    let inlined_caller = &functions[0];
    assert!(inlined_caller.ids_are_positions());
    assert!(inlined_caller.calls.is_empty());
    assert_eq!(inlined_caller.blocks.len(), 1);
    assert_eq!(
        inlined_caller.blocks[0].origin,
        SelectedBlockOrigin::Source(caller_b0)
    );
    assert_eq!(
        inlined_caller.local_storage_slots[0].id,
        LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        }
    );
    assert!(
        inlined_caller
            .instructions()
            .all(|inst| !matches!(inst.kind, SelectedInstructionKind::CallScalar { .. }))
    );
    assert!(inlined_caller.instructions().any(|inst| matches!(
        inst.kind,
        SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(LocalStorageSlotId::Inlined {
                call_site: 0,
                slot_index: 0,
            }),
            ..
        }
    )));
}

#[test]
fn inlines_callee_with_edge_transfer_structural_bindings_and_single_pred_block_param() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let CallerAndCallee {
        caller,
        mut callee,
        caller_op,
        ..
    } = caller_and_callee(&environment);
    let _ = caller_op;

    let callee_b0 = BlockId::new(1).unwrap();
    let callee_b1 = BlockId::new(2).unwrap();
    let callee_b2 = BlockId::new(3).unwrap();
    let edge_taken = EdgeId::new(210).unwrap();
    let edge_fall = EdgeId::new(211).unwrap();
    let edge_join = EdgeId::new(212).unwrap();
    let ret_view = callee.blocks[1].terminator.clone();
    let SelectedTerminator::Return {
        instruction: ret_inst,
        psi_return_edge,
    } = ret_view
    else {
        unreachable!()
    };

    let callee_param = VirtualRegisterId(0);
    let branch_param = VirtualRegisterId(2);
    let fall_param = VirtualRegisterId(3);
    let branch_val = ValueId::new(12).unwrap();
    let fall_val = ValueId::new(13).unwrap();
    {
        let contracts = Arc::make_mut(&mut callee.contracts);
        contracts.virtual_registers.push(VirtualRegister {
            id: branch_param,
            scalar_type: i64_type(),
            class: gp_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: branch_val,
                block: SelectedBlockId(2),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        contracts.virtual_registers.push(VirtualRegister {
            id: fall_param,
            scalar_type: i64_type(),
            class: gp_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: fall_val,
                block: SelectedBlockId(3),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }

    let cbr_row = environment.constraint(keys.conditional_branch).unwrap();
    let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
    let structural_binding = selected_instructions::SelectedStructuralBinding {
        semantic: operation_operands::values::AbstractStructuralBinding {
            parameter: semantic_vocabulary::PlaceId::new(1).unwrap(),
            argument: terminal_psi::StructuralArgument::whole(
                semantic_vocabulary::PlaceId::new(2).unwrap(),
                terminal_psi::StructuralAccess::SharedBorrow,
            ),
        },
        transport: selected_instructions::SelectedStructuralTransport::Unused,
        source_indices: Vec::new(),
    };
    let unused_binding = selected_instructions::SelectedValueBinding {
        semantic: operation_operands::values::ValueBinding {
            parameter: ValueId::new(99).unwrap(),
            argument: ValueId::new(10).unwrap(),
            scalar_type: i64_type(),
        },
        transport: selected_instructions::SelectedValueTransport::Unused,
    };

    let mut ret_taken = ret_inst.clone();
    ret_taken.id = SelectedInstructionId(3);
    ret_taken.operands[0].virtual_register = branch_param;
    let mut ret_fall = ret_inst;
    ret_fall.id = SelectedInstructionId(4);
    ret_fall.operands[0].virtual_register = fall_param;

    callee.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(callee_b0),
            instructions: vec![
                callee.blocks[0].instructions[0].clone(),
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: cmp_row.key,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: callee_param,
                        access: RegisterOperandAccess::Use,
                        class: gp_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: cbr_row.key,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(edge_taken),
                    block: SelectedBlockId(1),
                    source_target: callee_b1,
                    bindings: vec![unused_binding.clone()],
                    structural_bindings: vec![structural_binding],
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(edge_fall),
                    block: SelectedBlockId(3),
                    source_target: callee_b2,
                    bindings: vec![selected_instructions::SelectedValueBinding {
                        semantic: operation_operands::values::ValueBinding {
                            parameter: fall_val,
                            argument: ValueId::new(10).unwrap(),
                            scalar_type: i64_type(),
                        },
                        transport: selected_instructions::SelectedValueTransport::Registers {
                            argument: callee_param,
                            parameter: fall_param,
                        },
                    }],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::EdgeTransfer {
                edge: edge_taken,
                target: callee_b1,
            },
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::EdgeTransferContinuation,
                    psi_edge: Some(edge_join),
                    block: SelectedBlockId(2),
                    source_target: callee_b1,
                    bindings: vec![
                        unused_binding,
                        selected_instructions::SelectedValueBinding {
                            semantic: operation_operands::values::ValueBinding {
                                parameter: branch_val,
                                argument: ValueId::new(10).unwrap(),
                                scalar_type: i64_type(),
                            },
                            transport: selected_instructions::SelectedValueTransport::Registers {
                                argument: callee_param,
                                parameter: branch_param,
                            },
                        },
                    ],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(callee_b1),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: ret_taken,
                psi_return_edge,
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(callee_b2),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: ret_fall,
                psi_return_edge,
            },
        },
    ]
    .into();

    let mut functions = vec![caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();

    let inlined = &functions[0];
    assert!(inlined.calls.is_empty());
    assert!(inlined.ids_are_positions());
    for block in &inlined.blocks {
        assert!(!matches!(
            block.origin,
            SelectedBlockOrigin::EdgeTransfer { .. }
        ));
        for succ in selected_instructions::terminator_successors(&block.terminator) {
            if matches!(
                succ.role,
                SelectedSuccessorRole::OperationContinuation { .. }
            ) {
                assert!(succ.bindings.is_empty());
                assert!(succ.structural_bindings.is_empty());
                assert!(succ.structural_case.is_none());
                assert!(succ.psi_edge.is_none());
                assert!(succ.work.is_empty());
            }
        }
    }
    // Both callee BlockParameters became InstructionResults and EdgeTransfer collapsed.
    assert!(
        inlined
            .virtual_registers
            .iter()
            .all(|reg| { !matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. }) })
    );
}

#[test]
fn inlines_multi_level_bottom_up_chain_with_internal_branches() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;

    let CallerAndCallee {
        mut caller,
        callee: leaf_base,
        ..
    } = caller_and_callee(&environment);
    let mid_machine = MachineId::new(3).unwrap();
    let mid_op = OperationId::new(30).unwrap();
    let leaf_machine = leaf_base.machine;

    // Make leaf have an internal ConditionalBranch + EdgeTransfer + BlockParameter.
    let mut leaf = leaf_base;
    let leaf_b0 = BlockId::new(1).unwrap();
    let leaf_b1 = BlockId::new(2).unwrap();
    let leaf_b2 = BlockId::new(3).unwrap();
    let leaf_param = VirtualRegisterId(0);
    let join_param = VirtualRegisterId(2);
    let join_val = ValueId::new(14).unwrap();
    Arc::make_mut(&mut leaf.contracts)
        .virtual_registers
        .push(VirtualRegister {
            id: join_param,
            scalar_type: i64_type(),
            class: gp_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: join_val,
                block: SelectedBlockId(2),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    let SelectedTerminator::Return {
        instruction: ret_inst,
        psi_return_edge,
    } = leaf.blocks[1].terminator.clone()
    else {
        unreachable!()
    };
    let mut ret_b = ret_inst.clone();
    ret_b.operands[0].virtual_register = join_param;
    let cbr_row = environment.constraint(keys.conditional_branch).unwrap();
    let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
    leaf.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(leaf_b0),
            instructions: vec![
                leaf.blocks[0].instructions[0].clone(),
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: cmp_row.key,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: leaf_param,
                        access: RegisterOperandAccess::Use,
                        class: gp_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: cbr_row.key,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(220).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: leaf_b1,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(221).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: leaf_b2,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::EdgeTransfer {
                edge: EdgeId::new(220).unwrap(),
                target: leaf_b1,
            },
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::EdgeTransferContinuation,
                    psi_edge: Some(EdgeId::new(222).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: leaf_b1,
                    bindings: vec![selected_instructions::SelectedValueBinding {
                        semantic: operation_operands::values::ValueBinding {
                            parameter: join_val,
                            argument: ValueId::new(10).unwrap(),
                            scalar_type: i64_type(),
                        },
                        transport: selected_instructions::SelectedValueTransport::Registers {
                            argument: leaf_param,
                            parameter: join_param,
                        },
                    }],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(leaf_b1),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: ret_b.clone(),
                psi_return_edge,
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(leaf_b2),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: ret_inst,
                psi_return_edge,
            },
        },
    ]
    .into();

    // Build `mid` calling `leaf`, and point `caller` at `mid`.
    let mut mid = caller.clone();
    {
        let mid_c = Arc::make_mut(&mut mid.contracts);
        mid_c.machine = mid_machine;
        mid_c.calls[0].owner = CallSiteOwner::Operation(mid_op);
        mid_c.calls[0].call.target = NativeCallTarget::Machine(leaf_machine);
    }
    mid.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(leaf_machine),
    };
    mid.blocks[0].instructions[0].provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![mid_op],
            ..Default::default()
        },
    );

    {
        let caller_c = Arc::make_mut(&mut caller.contracts);
        caller_c.calls[0].call.target = NativeCallTarget::Machine(mid_machine);
    }
    caller.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(mid_machine),
    };

    // Place caller first so bottom-up order must process leaf -> mid -> caller.
    let mut functions = vec![caller, mid, leaf];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();

    assert!(functions[1].calls.is_empty());
    assert!(functions[0].calls.is_empty());
    assert!(functions[0].ids_are_positions());
}

#[test]
fn inlines_callee_with_case_dispatch_and_structural_case_payload() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let CallerAndCallee {
        caller, mut callee, ..
    } = caller_and_callee(&environment);

    let callee_slot = callee.local_storage_slots[0].id;
    let callee_param = VirtualRegisterId(0);
    let payload_param = VirtualRegisterId(2);
    let payload_val = ValueId::new(15).unwrap();
    Arc::make_mut(&mut callee.contracts)
        .virtual_registers
        .push(VirtualRegister {
            id: payload_param,
            scalar_type: i64_type(),
            class: gp_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: payload_val,
                block: SelectedBlockId(1),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    let SelectedTerminator::Return {
        mut instruction,
        psi_return_edge,
    } = callee.blocks[1].terminator.clone()
    else {
        unreachable!()
    };
    instruction.operands[0].virtual_register = payload_param;
    let target_block = BlockId::new(2).unwrap();
    let case_edge = selected_instructions::SelectedStructuralCaseEdge {
        source: selected_instructions::SelectedCaseDispatchSource::Local { slot: callee_slot },
        case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
        case_tag: 0,
        payloads: vec![selected_instructions::SelectedCasePayloadBinding {
            semantic: target_vocabulary::LegalizedStructuralCasePayload {
                field: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                field_byte_offset: 0,
                parameter: target_vocabulary::LegalizedValueDefinition {
                    value: payload_val,
                    scalar_type: semantic_vocabulary::ClosedScalarType::Integer(
                        semantic_vocabulary::ClosedIntegerType::new(
                            semantic_vocabulary::IntegerSign::Signed,
                            64,
                        )
                        .unwrap(),
                    ),
                    definition_site:
                        operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                            block: target_block,
                            position: 0,
                        },
                },
            },
            transport: selected_instructions::SelectedCasePayloadTransport::Registers {
                argument: callee_param,
                parameter: payload_param,
            },
        }],
        cleanup_actions: Vec::new(),
    };
    callee.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::Jump,
            constraint: keys.jump,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::CaseDispatchContinuation,
            psi_edge: Some(EdgeId::new(201).unwrap()),
            block: SelectedBlockId(1),
            source_target: target_block,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: Some(case_edge),
            work: Vec::new(),
        },
    };
    callee.blocks[1].terminator = SelectedTerminator::Return {
        instruction,
        psi_return_edge,
    };

    let mut functions = vec![caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
    assert!(functions[0].calls.is_empty());
    assert!(functions[0].ids_are_positions());
    assert!(
        functions[0]
            .virtual_registers
            .iter()
            .all(|reg| { !matches!(reg.origin, VirtualRegisterOrigin::BlockParameter { .. }) })
    );
}

#[test]
fn inlines_non_loop_diamond_join_with_block_parameter_and_refuses_loop_header_param() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let CallerAndCallee {
        caller,
        callee: base_callee,
        ..
    } = caller_and_callee(&environment);
    let cbr_row = environment.constraint(keys.conditional_branch).unwrap();
    let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
    let SelectedTerminator::Return {
        instruction: ret_inst,
        psi_return_edge,
    } = base_callee.blocks[1].terminator.clone()
    else {
        unreachable!()
    };

    // 1. Non-loop diamond join: pred_counts[join] == 2, not in cycle.
    let mut diamond = base_callee.clone();
    let callee_param = VirtualRegisterId(0);
    let join_param = VirtualRegisterId(2);
    let join_val = ValueId::new(16).unwrap();
    Arc::make_mut(&mut diamond.contracts)
        .virtual_registers
        .push(VirtualRegister {
            id: join_param,
            scalar_type: i64_type(),
            class: gp_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: join_val,
                block: SelectedBlockId(3),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    let b0 = BlockId::new(1).unwrap();
    let b1 = BlockId::new(2).unwrap();
    let b2 = BlockId::new(3).unwrap();
    let b3 = BlockId::new(4).unwrap();
    let mut join_ret = ret_inst.clone();
    join_ret.operands[0].virtual_register = join_param;
    let join_binding = selected_instructions::SelectedValueBinding {
        semantic: operation_operands::values::ValueBinding {
            parameter: join_val,
            argument: ValueId::new(10).unwrap(),
            scalar_type: i64_type(),
        },
        transport: selected_instructions::SelectedValueTransport::Registers {
            argument: callee_param,
            parameter: join_param,
        },
    };
    diamond.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0),
            instructions: vec![
                diamond.blocks[0].instructions[0].clone(),
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: cmp_row.key,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: callee_param,
                        access: RegisterOperandAccess::Use,
                        class: gp_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: cbr_row.key,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(230).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: b1,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(231).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: b2,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(b1),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(232).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: b3,
                    bindings: vec![join_binding.clone()],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(b2),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(233).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: b3,
                    bindings: vec![join_binding.clone()],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(b3),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: join_ret,
                psi_return_edge,
            },
        },
    ]
    .into();

    // The register-fed join adds no frame home, so a callee whose locals fill
    // the whole inlined-frame budget still inlines.
    let limit = super::MAX_INLINED_CALLEE_LOCAL_BYTES as u32;
    for (existing_bytes, should_inline) in [(limit, true), (limit + 8, false)] {
        let mut framed_diamond = diamond.clone();
        framed_diamond.local_storage_slots[0].byte_size = existing_bytes;
        let mut functions = vec![caller.clone(), framed_diamond];
        inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
        assert_eq!(functions[0].calls.is_empty(), should_inline);
    }

    let mut diamond_run = vec![caller.clone(), diamond];
    inline_and_simplify(&mut diamond_run, &environment, |_| false).unwrap();
    assert!(diamond_run[0].calls.is_empty());
    assert!(diamond_run[0].ids_are_positions());
    // Both arms copy into one shared destination register instead of storing
    // to a frame slot that the join reloads.
    let inlined_slots = diamond_run[0]
        .local_storage_slots
        .iter()
        .filter(|slot| matches!(slot.id, LocalStorageSlotId::Inlined { .. }))
        .count();
    assert_eq!(inlined_slots, 1, "only the callee's own local is cloned");
    assert!(
        !diamond_run[0]
            .instructions()
            .any(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
    );
    let mut copy_destinations = std::collections::BTreeMap::new();
    for instruction in diamond_run[0].instructions() {
        if instruction.kind == SelectedInstructionKind::CopyI64 {
            let destination = instruction
                .operands
                .iter()
                .find(|operand| operand.access == RegisterOperandAccess::Def)
                .unwrap()
                .virtual_register;
            *copy_destinations.entry(destination).or_insert(0usize) += 1;
        }
    }
    assert!(copy_destinations.values().any(|&count| count >= 2));

    // 2. Small CFG cycle loop header with register-only BlockParameter inlines in registers (never spilled).
    let mut loop_callee = base_callee;
    let loop_param = VirtualRegisterId(2);
    Arc::make_mut(&mut loop_callee.contracts)
        .virtual_registers
        .push(VirtualRegister {
            id: loop_param,
            scalar_type: i64_type(),
            class: gp_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: join_val,
                block: SelectedBlockId(1),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    let mut loop_ret = ret_inst;
    loop_ret.operands[0].virtual_register = loop_param;
    let loop_binding = selected_instructions::SelectedValueBinding {
        semantic: operation_operands::values::ValueBinding {
            parameter: join_val,
            argument: ValueId::new(10).unwrap(),
            scalar_type: i64_type(),
        },
        transport: selected_instructions::SelectedValueTransport::Registers {
            argument: callee_param,
            parameter: loop_param,
        },
    };
    let back_binding = selected_instructions::SelectedValueBinding {
        semantic: operation_operands::values::ValueBinding {
            parameter: join_val,
            argument: join_val,
            scalar_type: i64_type(),
        },
        transport: selected_instructions::SelectedValueTransport::Registers {
            argument: loop_param,
            parameter: loop_param,
        },
    };
    loop_callee.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0),
            instructions: vec![loop_callee.blocks[0].instructions[0].clone()],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(240).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: b1,
                    bindings: vec![loop_binding],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(b1),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: cmp_row.key,
                operands: vec![SelectedOperand {
                    operand: 0,
                    virtual_register: loop_param,
                    access: RegisterOperandAccess::Use,
                    class: gp_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }],
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: cbr_row.key,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(241).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: b1,
                    bindings: vec![back_binding],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(242).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: b2,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(b2),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: loop_ret,
                psi_return_edge,
            },
        },
    ]
    .into();

    let expected_slots = caller.local_storage_slots.len() + loop_callee.local_storage_slots.len();
    let mut loop_run = vec![caller.clone(), loop_callee];
    inline_and_simplify(&mut loop_run, &environment, |_| false).unwrap();
    assert!(
        loop_run[0].calls.is_empty(),
        "small register-only loop header callee should inline: {:?}",
        loop_run[0].calls
    );
    assert_eq!(
        loop_run[0].local_storage_slots.len(),
        expected_slots,
        "register-only loop header BlockParameter must never spill to an extra frame slot: {:?}",
        loop_run[0].local_storage_slots
    );
}

#[test]
fn inlines_stack_passed_argument_between_outgoing_and_incoming_and_refuses_unmatched() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let CallerAndCallee {
        mut caller,
        mut callee,
        caller_op,
        ..
    } = caller_and_callee(&environment);

    let out_id = selected_instructions::OutgoingArgumentSlotId {
        invocation_site: semantic_vocabulary::InvocationSite::Operation(caller_op),
        argument_index: 4,
        role: selected_instructions::OutgoingArgumentSlotRole::Argument,
    };
    {
        let caller_c = Arc::make_mut(&mut caller.contracts);
        caller_c
            .outgoing_arguments
            .push(selected_instructions::SelectedOutgoingArgumentSlot {
                id: out_id,
                byte_size: 16,
                alignment: 8,
                abi_stack_byte_offset: 32,
            });
        caller_c
            .memory_accesses
            .push(selected_instructions::SelectedMemoryAccess {
                instruction: SelectedInstructionId(99),
                origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(caller_op),
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                byte_offset: 0,
                byte_count: 16,
                role: selected_instructions::SelectedMemoryAccessRole::AddressOutgoing {
                    slot: out_id,
                },
            });
    }
    let out_addr_vreg = VirtualRegisterId(2);
    Arc::make_mut(&mut caller.contracts)
        .virtual_registers
        .push(VirtualRegister {
            id: out_addr_vreg,
            scalar_type: i64_type(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(99),
                source_value: ValueId::new(88).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    caller.blocks[0].instructions.insert(
        0,
        SelectedInstruction {
            id: SelectedInstructionId(99),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Outgoing(out_id),
                byte_offset: 0,
            },
            constraint: keys.frame_address.unwrap(),
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: out_addr_vreg,
                access: RegisterOperandAccess::Def,
                class: gp_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        },
    );

    callee.blocks[0].instructions[0].kind = SelectedInstructionKind::FrameAddress {
        slot: FrameStorageSlotId::Incoming {
            parameter_index: 4,
            abi_stack_byte_offset: 40,
        },
        byte_offset: 0,
    };

    // Inspect the expansion before cleanup can remove address computations.
    let site = super::CallSitePosition::Body(1);
    let witness = super::copied_calls::Source::capture(&caller, 0, site).unwrap();
    let inline_env = super::baseline_simd::build_inline_env(&environment).unwrap();
    let mut expanded = caller.clone();
    assert!(
        super::try_inline_call_site(&mut expanded, &callee, 0, site, 1, &mut 0, &inline_env)
            .unwrap()
    );
    let check = |body: &SelectedFunction| witness.check(body, &callee, &environment);
    assert_eq!(check(&expanded), Ok(()));
    let first = caller.blocks.len();
    let mut changed = expanded.clone();
    let destination = changed.blocks[first].instructions[0]
        .kind
        .frame_slot_mut()
        .unwrap();
    *destination.1 = 0;
    assert_eq!(check(&changed), Err("changed cloned stack access"));
    let mut changed = expanded.clone();
    changed.blocks[first].instructions[0].operands[0].virtual_register = VirtualRegisterId(0);
    assert_eq!(check(&changed), Err("changed cloned stack access"));
    let mut changed = expanded.clone();
    let previous = changed.local_storage_slots[caller.local_storage_slots.len()].id;
    *changed.blocks[0].instructions[0]
        .kind
        .frame_slot_mut()
        .unwrap()
        .0 = FrameStorageSlotId::Local(previous);
    assert_eq!(check(&changed), Err("changed outgoing stack access"));
    let mut changed = expanded.clone();
    changed.local_storage_slots.last_mut().unwrap().id = previous;
    assert_eq!(
        check(&changed),
        Err("changed or aliased private stack slot")
    );
    let mut changed = expanded.clone();
    changed.local_storage_slots.last_mut().unwrap().byte_size = 8;
    assert_eq!(
        check(&changed),
        Err("changed or aliased private stack slot")
    );
    let mut different_parameter = callee.clone();
    different_parameter.blocks[0].instructions[0].kind = SelectedInstructionKind::FrameAddress {
        slot: FrameStorageSlotId::Incoming {
            parameter_index: 5,
            abi_stack_byte_offset: 40,
        },
        byte_offset: 0,
    };
    assert_eq!(
        witness.check(&expanded, &different_parameter, &environment),
        Err("missing matching stack argument")
    );
    different_parameter.blocks[0].instructions[0].kind = SelectedInstructionKind::Load64Frame {
        slot: FrameStorageSlotId::Incoming {
            parameter_index: 4,
            abi_stack_byte_offset: 40,
        },
        byte_offset: 1,
    };
    assert_eq!(
        witness.check(&expanded, &different_parameter, &environment),
        Err("stack access outside private slot")
    );
    *different_parameter.blocks[0].instructions[0]
        .kind
        .frame_slot_mut()
        .unwrap()
        .1 = 0;
    assert_eq!(
        witness.check(&expanded, &different_parameter, &environment),
        Err("incoming load without stack store")
    );

    // This site clones eight callee-local bytes and converts a 16-byte outgoing slot.
    let limit = super::MAX_CALLER_LOCAL_BYTES_AFTER_INLINE as u32;
    for (available, should_inline) in [(24, true), (16, false)] {
        let mut framed_caller = caller.clone();
        framed_caller
            .local_storage_slots
            .push(SelectedLocalStorageSlot {
                id: LocalStorageSlotId::Boundary {
                    operation: caller_op,
                },
                byte_size: limit - available,
                alignment: 8,
            });
        let mut functions = vec![framed_caller, callee.clone()];
        inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
        assert_eq!(functions[0].calls.is_empty(), should_inline);
        assert_eq!(functions[0].outgoing_arguments.is_empty(), should_inline);
    }

    let mut matched = vec![caller.clone(), callee.clone()];
    inline_and_simplify(&mut matched, &environment, |_| false).unwrap();
    assert!(matched[0].calls.is_empty());
    assert!(matched[0].outgoing_arguments.is_empty());
    assert!(matched[0].instructions().any(|i| {
        matches!(
            i.kind,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(LocalStorageSlotId::Inlined { slot_index: 1, .. }),
                byte_offset: 8,
            }
        )
    }));
    assert!(matched[0].memory_accesses.iter().any(|m| {
        matches!(
            m.role,
            selected_instructions::SelectedMemoryAccessRole::AddressLocal {
                slot: LocalStorageSlotId::Inlined { slot_index: 1, .. }
            }
        )
    }));

    // Negative twin: callee Incoming offset has no matching caller Outgoing slot.
    let mut unmatched_callee = callee;
    unmatched_callee.blocks[0].instructions[0].kind = SelectedInstructionKind::FrameAddress {
        slot: FrameStorageSlotId::Incoming {
            parameter_index: 5,
            abi_stack_byte_offset: 64,
        },
        byte_offset: 0,
    };
    let mut unmatched = vec![caller.clone(), unmatched_callee];
    inline_and_simplify(&mut unmatched, &environment, |_| false).unwrap();
    assert_eq!(unmatched[0].calls.len(), 1);
    assert_eq!(unmatched[0].calls[0].owner, caller.calls[0].owner);
    assert_eq!(unmatched[0].outgoing_arguments.len(), 1);
}

#[test]
fn inlines_float32_and_float64_parameter_and_return_via_bit_transfers() {
    check_float_inline(NativeTarget::macos_arm64(), false);
}

#[test]
fn verifies_x86_float_arguments_in_their_direct_register_class() {
    check_float_inline(NativeTarget::linux_x64(), true);
    check_float_inline(NativeTarget::windows_x64(), true);
}

fn check_float_inline(target: NativeTarget, direct: bool) {
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    for (format, to_bits_key) in [
        (
            selected_instructions::IeeeFloatFormat::Binary32,
            keys.float32_to_bits.unwrap(),
        ),
        (
            selected_instructions::IeeeFloatFormat::Binary64,
            keys.float64_to_bits.unwrap(),
        ),
    ] {
        let float_type = ScalarType::IeeeFloat(format);
        let float_class = environment.constraint(to_bits_key).unwrap().operands[0].class;
        let float_call_row = keys
            .call_scalar
            .iter()
            .filter_map(|k| environment.constraint(*k))
            .find(|row| {
                row.operands.len() == 2
                    && row.operands[0].access == RegisterOperandAccess::Use
                    && row.operands[1].access == RegisterOperandAccess::Def
                    && row.operands[0].class == float_class
                    && row.operands[1].class == float_class
            })
            .unwrap();
        let arg_view = float_call_row.operands[0].fixed_view.unwrap();
        let ret_view = float_call_row.operands[1].fixed_view.unwrap();
        let ret_float_key = keys
            .return_float
            .iter()
            .copied()
            .find(|k| {
                environment.constraint(*k).is_some_and(|r| {
                    r.operands.len() == 1 && r.operands[0].fixed_view == Some(ret_view)
                })
            })
            .unwrap();

        let CallerAndCallee {
            mut caller,
            mut callee,
            caller_op,
            ..
        } = caller_and_callee(&environment);
        {
            let cc = Arc::make_mut(&mut caller.contracts);
            cc.virtual_registers[0].scalar_type = float_type;
            cc.virtual_registers[0].class = float_class;
            cc.virtual_registers[0].entry_fixed_view = Some(arg_view);
            cc.virtual_registers[1].scalar_type = float_type;
            cc.virtual_registers[1].class = float_class;
        }
        let call_inst = &mut caller.blocks[0].instructions[0];
        let charge = WorkSettlement {
            site: PsiProvenance::Operation(caller_op),
            units: 7,
        };
        call_inst.provenance.work.push(charge);
        call_inst.constraint = float_call_row.key;
        call_inst.operands[0].class = float_class;
        call_inst.operands[0].fixed_view = Some(arg_view);
        call_inst.operands[1].class = float_class;
        call_inst.operands[1].fixed_view = Some(ret_view);
        if let SelectedTerminator::Return { instruction, .. } = &mut caller.blocks[1].terminator {
            instruction.kind = SelectedInstructionKind::ReturnScalar;
            instruction.constraint = ret_float_key;
            instruction.operands[0].class = float_class;
            instruction.operands[0].fixed_view = Some(ret_view);
        }

        {
            let kc = Arc::make_mut(&mut callee.contracts);
            kc.virtual_registers[0].scalar_type = float_type;
            kc.virtual_registers[0].class = float_class;
            kc.virtual_registers[0].entry_fixed_view = Some(arg_view);
        }
        if let SelectedTerminator::Return { instruction, .. } = &mut callee.blocks[1].terminator {
            instruction.kind = SelectedInstructionKind::ReturnScalar;
            instruction.constraint = ret_float_key;
            instruction.operands[0].class = float_class;
            instruction.operands[0].fixed_view = Some(ret_view);
        }

        if direct {
            let mut other = caller.virtual_registers[0].clone();
            other.id = VirtualRegisterId(2);
            other.origin = VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(3).unwrap(),
                parameter_index: 1,
            };
            other.entry_fixed_view = None;
            caller.virtual_registers.push(other);
        }
        let mut expanded = caller.clone();
        let site = super::CallSitePosition::Body(0);
        let witness = super::copied_calls::Source::capture(&caller, 0, site).unwrap();
        let inline_env = super::baseline_simd::build_inline_env(&environment).unwrap();
        assert!(
            super::try_inline_call_site(&mut expanded, &callee, 0, site, 1, &mut 0, &inline_env)
                .unwrap()
        );
        let expected_to_bits = match format {
            selected_instructions::IeeeFloatFormat::Binary32 => {
                SelectedInstructionKind::Float32ToBits
            }
            selected_instructions::IeeeFloatFormat::Binary64 => {
                SelectedInstructionKind::Float64ToBits
            }
        };
        if direct {
            let copy = &expanded.blocks[0].instructions[0];
            assert_eq!(copy.kind, SelectedInstructionKind::PackedCopy128Reg);
            assert_eq!(Some(copy.constraint), keys.packed_copy_128_reg);
            assert_eq!(copy.operands[1].virtual_register, VirtualRegisterId(3));
        }
        assert_eq!(witness.check(&expanded, &callee, &environment), Ok(()));
        let copies = &expanded.blocks[0].instructions;
        assert_eq!(copies[0].provenance.work, [charge]);
        let mut changed = expanded.clone();
        changed.blocks[0].instructions[0].provenance.clear_work();
        assert_eq!(
            witness.check(&changed, &callee, &environment),
            Err("changed parameter work")
        );
        if direct {
            let verify = |body: &SelectedFunction| witness.check(body, &callee, &environment);
            let mut changed = expanded.clone();
            changed.blocks[0].instructions[0].operands[0].virtual_register = VirtualRegisterId(2);
            assert_eq!(verify(&changed), Err("changed parameter source"));
            let mut changed = expanded.clone();
            let copy = &mut changed.blocks[0].instructions[0];
            copy.kind = expected_to_bits;
            copy.constraint = to_bits_key;
            assert_eq!(verify(&changed), Err("changed parameter instruction"));
            expanded.virtual_registers[3].scalar_type = ScalarType::IeeeFloat(match format {
                selected_instructions::IeeeFloatFormat::Binary32 => {
                    selected_instructions::IeeeFloatFormat::Binary64
                }
                selected_instructions::IeeeFloatFormat::Binary64 => {
                    selected_instructions::IeeeFloatFormat::Binary32
                }
            });
            assert_eq!(verify(&expanded), Err("changed parameter receiver"));
        } else {
            assert!(copies[1].provenance.work.is_empty());
            let mut duplicate = expanded.clone();
            duplicate.blocks[0].instructions[1]
                .provenance
                .work
                .push(charge);
            assert_eq!(
                witness.check(&duplicate, &callee, &environment),
                Err("changed conversion work")
            );
            let mut changed = expanded.clone();
            changed.blocks[0].instructions[1].operands[0].virtual_register = VirtualRegisterId(0);
            assert_eq!(
                witness.check(&changed, &callee, &environment),
                Err("changed parameter source")
            );
            let scratch = expanded.blocks[0].instructions[0].operands[1].virtual_register;
            expanded.virtual_registers[scratch.0 as usize].entry_fixed_view = Some(arg_view);
            assert_eq!(
                witness.check(&expanded, &callee, &environment),
                Err("changed bit transfer")
            );
        }
        let mut functions = vec![caller, callee];
        inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
        assert!(functions[0].calls.is_empty());
        assert!(functions[0].ids_are_positions());
        let settled = functions[0]
            .instructions()
            .flat_map(|instruction| &instruction.provenance.work)
            .filter(|settlement| settlement.site == charge.site)
            .copied()
            .collect::<Vec<_>>();
        assert_eq!(settled, [charge]);
        assert!(
            functions[0]
                .instructions()
                .any(|instruction| instruction.kind
                    == if direct {
                        SelectedInstructionKind::PackedCopy128Reg
                    } else {
                        expected_to_bits
                    })
        );
    }
}

#[test]
fn inlines_without_colliding_when_caller_already_has_inlined_slots() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee {
        mut caller, callee, ..
    } = caller_and_callee(&environment);
    Arc::make_mut(&mut caller.contracts)
        .local_storage_slots
        .push(SelectedLocalStorageSlot {
            id: LocalStorageSlotId::Inlined {
                call_site: 0,
                slot_index: 0,
            },
            byte_size: 8,
            alignment: 8,
        });
    let mut functions = vec![caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
    assert!(functions[0].calls.is_empty());
    assert!(functions[0].local_storage_slots.iter().any(|s| {
        s.id == LocalStorageSlotId::Inlined {
            call_site: 1,
            slot_index: 0,
        }
    }));
}

#[test]
fn keeps_call_consumed_by_foreign_call_scalar_home() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee {
        mut caller,
        callee,
        caller_op,
        ..
    } = caller_and_callee(&environment);
    let shape = calling_conventions::ValueShape::integer(8, 8);
    let boundary_entry_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature {
            parameters: vec![shape],
            result: None,
        },
    )
    .unwrap()
    .plan()
    .clone();
    let placement = boundary_entry_plan.call.parameters[0].clone();
    caller
        .normalized_foreign_calls
        .push(selected_instructions::SelectedNormalizedForeignCall {
            transport: Default::default(),
            instruction: SelectedInstructionId(1),
            invocation_site: semantic_vocabulary::InvocationSite::Operation(
                OperationId::new(11).unwrap(),
            ),
            call: target_vocabulary::LegalizedNormalizedForeignCall {
                suspension_crossing: None,
                boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                provider_execution:
                    target_vocabulary::ProviderExecutionBinding::from_execution_record(
                        target_vocabulary::ProviderPlanReportIdentity::new(1).unwrap(),
                        1,
                        2,
                        3,
                        4,
                    )
                    .unwrap()
                    .into(),
                binding: target_vocabulary::NormalizedForeignCallBinding {
                    boundary_entry_plan,
                    mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                        stack: target_vocabulary::NativeBindingStack::Hosted,
                        locator: target::normalize_foreign_locator(
                            target::ForeignLocatorCandidate::ElfVersioned {
                                object: b"libtest.so".to_vec(),
                                symbol: b"dup_handle".to_vec(),
                                version: b"TEST_1".to_vec(),
                            },
                            target::TargetProfile::LinuxX64,
                        )
                        .unwrap(),
                        receipt: [0u8; 32],
                        requirement_identity: "DuplicateHandle".to_string(),
                    },
                },
                scalar_arguments: vec![target_vocabulary::TargetUnitScalarCallArgument {
                    parameter_index: 0,
                    source: target_vocabulary::TargetUnitScalarArgumentSource::Home(
                        target_vocabulary::TargetUnitScalarHomeRequirement {
                            defining_operation: caller_op,
                            source_value: ValueId::new(2).unwrap(),
                            scalar_type: i64_type(),
                            shape,
                        },
                    ),
                    placement,
                }],
                structural_arguments: Vec::new(),
                structural_indices: Vec::new(),
                descriptor_input: None,
                result: target_vocabulary::TargetBoundaryResult::Unit,
                callbacks: Vec::new(),
            },
            effect: EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new(),
        });

    let expected_calls = caller.calls.clone();
    let mut functions = [caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
    assert_eq!(
        functions[0].calls.as_slice(),
        expected_calls.as_slice(),
        "internal call whose scalar result feeds a foreign-call Home argument must stay un-inlined"
    );
}

#[test]
fn inlines_non_leaf_callee_with_recursive_call_and_remaps_owner_and_outgoing_args() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee {
        mut caller,
        callee: wrapper_template,
        caller_op,
        ..
    } = caller_and_callee(&environment);

    let wrapper_machine = MachineId::new(2).unwrap();
    let cold_machine = MachineId::new(3).unwrap();
    let wrapper_op = OperationId::new(20).unwrap();
    let cold_op = OperationId::new(30).unwrap();

    // Build a self-recursive `cold` machine so it stays un-inlined (in_cycle == true).
    let mut cold = caller.clone();
    cold.machine = cold_machine;
    {
        let cold_c = Arc::make_mut(&mut cold.contracts);
        cold_c.calls[0].owner = CallSiteOwner::Operation(cold_op);
        cold_c.calls[0].call.target = NativeCallTarget::Machine(cold_machine);
    }
    cold.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(cold_machine),
    };

    // Build `wrapper` (non-leaf): has an outgoing argument slot + a call to `cold`.
    let mut wrapper = caller.clone();
    wrapper.machine = wrapper_machine;
    let wrapper_out_slot = selected_instructions::OutgoingArgumentSlotId {
        invocation_site: semantic_vocabulary::InvocationSite::Operation(wrapper_op),
        argument_index: 4,
        role: selected_instructions::OutgoingArgumentSlotRole::Argument,
    };
    {
        let wrapper_c = Arc::make_mut(&mut wrapper.contracts);
        wrapper_c.calls[0].owner = CallSiteOwner::Operation(wrapper_op);
        wrapper_c.calls[0].call.target = NativeCallTarget::Machine(cold_machine);
        wrapper_c
            .outgoing_arguments
            .push(selected_instructions::SelectedOutgoingArgumentSlot {
                id: wrapper_out_slot,
                byte_size: 8,
                alignment: 8,
                abi_stack_byte_offset: 32,
            });
    }
    wrapper.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(cold_machine),
    };
    // Add a FrameAddress referencing `wrapper_out_slot` before the call.
    let keys = environment.selected_keys();
    let fa_row = environment.constraint(keys.frame_address.unwrap()).unwrap();
    let gp_class = fa_row.operands[0].class;
    let fa_vreg = VirtualRegisterId(wrapper.virtual_registers.len() as u32);
    let fa_inst_id = SelectedInstructionId(99);
    wrapper.virtual_registers.push(VirtualRegister {
        id: fa_vreg,
        scalar_type: i64_type(),
        class: gp_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: fa_inst_id,
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    let fa_inst = crate::selected_rewrites::structural_rewrites::instruction_from_row(
        fa_inst_id,
        SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Outgoing(wrapper_out_slot),
            byte_offset: 0,
        },
        &[fa_vreg],
        SelectedInstructionProvenance::default(),
        fa_row,
    )
    .unwrap();
    wrapper.blocks[0].instructions.insert(0, fa_inst);
    wrapper
        .memory_accesses
        .push(selected_instructions::SelectedMemoryAccess {
            instruction: fa_inst_id,
            origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(wrapper_op),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            role: selected_instructions::SelectedMemoryAccessRole::AddressOutgoing {
                slot: wrapper_out_slot,
            },
            byte_offset: 0,
            byte_count: 8,
        });
    selected_instructions::compaction::renumber_function(&mut wrapper);

    // Caller calls `wrapper`.
    {
        let caller_c = Arc::make_mut(&mut caller.contracts);
        caller_c.calls[0].call.target = NativeCallTarget::Machine(wrapper_machine);
    }
    caller.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(wrapper_machine),
    };

    let _ = wrapper_template;
    let mut functions = vec![caller, wrapper, cold];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();

    // `wrapper` was inlined into `caller`, so `caller` now directly calls `cold`.
    assert_eq!(functions[0].calls.len(), 1);
    assert_eq!(
        functions[0].calls[0].call.target,
        NativeCallTarget::Machine(cold_machine)
    );
    assert_eq!(
        functions[0].calls[0].owner,
        CallSiteOwner::Operation(caller_op)
    );
    let call_inst_id = functions[0].calls[0].instruction;
    assert!(functions[0].instructions().any(|inst| {
        inst.id == call_inst_id
            && inst.kind
                == SelectedInstructionKind::CallScalar {
                    target: SelectedCallTarget::Machine(cold_machine),
                }
    }));

    // Outgoing argument slot, FrameAddress, and memory_accesses were remapped to `caller_op`.
    let expected_slot = selected_instructions::OutgoingArgumentSlotId {
        invocation_site: semantic_vocabulary::InvocationSite::Operation(caller_op),
        argument_index: 4,
        role: selected_instructions::OutgoingArgumentSlotRole::Argument,
    };
    assert_eq!(functions[0].outgoing_arguments.len(), 1);
    assert_eq!(functions[0].outgoing_arguments[0].id, expected_slot);
    assert!(functions[0].instructions().any(|inst| {
        inst.kind
            == SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Outgoing(expected_slot),
                byte_offset: 0,
            }
    }));
    assert!(functions[0].memory_accesses.iter().any(|access| {
        access.role
            == selected_instructions::SelectedMemoryAccessRole::AddressOutgoing {
                slot: expected_slot,
            }
    }));
}

#[test]
fn refuses_non_leaf_callee_with_two_distinct_outgoing_argument_sites() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee { mut caller, .. } = caller_and_callee(&environment);

    let wrapper_machine = MachineId::new(2).unwrap();
    let cold_machine = MachineId::new(3).unwrap();
    let wrapper_op_a = OperationId::new(20).unwrap();
    let wrapper_op_b = OperationId::new(21).unwrap();
    let cold_op = OperationId::new(30).unwrap();

    let mut cold = caller.clone();
    cold.machine = cold_machine;
    {
        let cold_c = Arc::make_mut(&mut cold.contracts);
        cold_c.calls[0].owner = CallSiteOwner::Operation(cold_op);
        cold_c.calls[0].call.target = NativeCallTarget::Machine(cold_machine);
    }
    cold.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(cold_machine),
    };

    let mut wrapper = caller.clone();
    wrapper.machine = wrapper_machine;
    {
        let wrapper_c = Arc::make_mut(&mut wrapper.contracts);
        wrapper_c.calls[0].owner = CallSiteOwner::Operation(wrapper_op_a);
        wrapper_c.calls[0].call.target = NativeCallTarget::Machine(cold_machine);
        wrapper_c
            .outgoing_arguments
            .push(selected_instructions::SelectedOutgoingArgumentSlot {
                id: selected_instructions::OutgoingArgumentSlotId {
                    invocation_site: semantic_vocabulary::InvocationSite::Operation(wrapper_op_a),
                    argument_index: 4,
                    role: selected_instructions::OutgoingArgumentSlotRole::Argument,
                },
                byte_size: 8,
                alignment: 8,
                abi_stack_byte_offset: 32,
            });
        wrapper_c
            .outgoing_arguments
            .push(selected_instructions::SelectedOutgoingArgumentSlot {
                id: selected_instructions::OutgoingArgumentSlotId {
                    invocation_site: semantic_vocabulary::InvocationSite::Operation(wrapper_op_b),
                    argument_index: 4,
                    role: selected_instructions::OutgoingArgumentSlotRole::Argument,
                },
                byte_size: 8,
                alignment: 8,
                abi_stack_byte_offset: 32,
            });
    }
    wrapper.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(cold_machine),
    };

    {
        let caller_c = Arc::make_mut(&mut caller.contracts);
        caller_c.calls[0].call.target = NativeCallTarget::Machine(wrapper_machine);
    }
    caller.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(wrapper_machine),
    };

    let expected_calls = caller.calls.clone();
    let mut functions = vec![caller, wrapper, cold];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
    assert_eq!(functions[0].calls.as_slice(), expected_calls.as_slice());
}

#[test]
fn inlines_non_leaf_callee_with_structural_argument_call_and_marks_cloned_contract() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee {
        mut caller,
        caller_op,
        ..
    } = caller_and_callee(&environment);

    let wrapper_machine = MachineId::new(2).unwrap();
    let cold_machine = MachineId::new(3).unwrap();
    let wrapper_op = OperationId::new(20).unwrap();
    let cold_op = OperationId::new(30).unwrap();

    let mut cold = caller.clone();
    cold.machine = cold_machine;
    {
        let cold_c = Arc::make_mut(&mut cold.contracts);
        cold_c.calls[0].owner = CallSiteOwner::Operation(cold_op);
        cold_c.calls[0].call.target = NativeCallTarget::Machine(cold_machine);
    }
    cold.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(cold_machine),
    };

    let shape = calling_conventions::ValueShape::borrowed_reference(16, 8);
    let placement = evaluate_call_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature {
            parameters: vec![shape],
            result: None,
        },
    )
    .unwrap()
    .parameters[0]
        .clone();
    let place = semantic_vocabulary::PlaceId::new(1).unwrap();
    let structural_arg = target_vocabulary::LegalizedScalarArgument::Structural {
        semantic: terminal_psi::StructuralArgument {
            place,
            path: Vec::new(),
            access: terminal_psi::StructuralAccess::MutableBorrow,
        },
        target: target_vocabulary::TargetStructuralArgument {
            opened_referent: None,
            place,
            access: terminal_psi::StructuralAccess::MutableBorrow,
            path: Vec::new(),
            root_structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            shape: placement.shape,
            source_byte_offset: 0,
            fixed_array_length: None,
            element_stride: None,
            indices: Vec::new(),
            source: target_vocabulary::TargetStructuralArgumentSource::Placement(placement.clone()),
            destination: placement,
        },
        indices: Vec::new(),
    };

    let mut wrapper = caller.clone();
    wrapper.machine = wrapper_machine;
    {
        let wrapper_c = Arc::make_mut(&mut wrapper.contracts);
        wrapper_c.calls[0].owner = CallSiteOwner::Operation(wrapper_op);
        wrapper_c.calls[0].call.target = NativeCallTarget::Machine(cold_machine);
        wrapper_c.calls[0].call.arguments.push(structural_arg);
        assert!(wrapper_c.calls[0].call.structural_result.is_none());
    }
    wrapper.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(cold_machine),
    };

    {
        let caller_c = Arc::make_mut(&mut caller.contracts);
        caller_c.calls[0].call.target = NativeCallTarget::Machine(wrapper_machine);
    }
    caller.blocks[0].instructions[0].kind = SelectedInstructionKind::CallScalar {
        target: SelectedCallTarget::Machine(wrapper_machine),
    };

    let mut functions = vec![caller, wrapper, cold];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();

    // `wrapper` was inlined into `caller`, and the copied call keeps its original owner.
    assert_eq!(functions[0].calls.len(), 1);
    assert_eq!(
        functions[0].calls[0].call.target,
        NativeCallTarget::Machine(cold_machine)
    );
    assert_eq!(
        functions[0].calls[0].owner,
        CallSiteOwner::Operation(caller_op)
    );
    assert_eq!(
        functions[0].calls[0].inline_path.iter().collect::<Vec<_>>(),
        [(wrapper_machine, wrapper_op)]
    );
}

#[test]
fn merges_cross_source_single_pred_blocks_with_work_and_bypasses_edge_transfer_self_loop() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::{
        LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedInstructionProvenanceData, SelectedMemoryAccess,
        SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedSuccessor,
        SelectedSuccessorRole, SelectedTerminator, VirtualRegisterOrigin,
    };

    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;
    let br_key = keys.conditional_branch;
    let br_row = environment.constraint(br_key).unwrap();
    let mat_key = keys.materialize_i64;
    let mat_row = environment.constraint(mat_key).unwrap();

    let mut function = caller_and_callee(&environment).caller;
    function.calls.clear();
    let reg0 = VirtualRegisterId(0);
    Arc::make_mut(&mut function.contracts).virtual_registers = vec![VirtualRegister {
        id: reg0,
        class: gp_class,
        scalar_type: i64_type(),
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(0),
            source_value: ValueId::new(1).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    }];

    let e1 = EdgeId::new(10).unwrap();
    let e2 = EdgeId::new(11).unwrap();
    let op1 = semantic_vocabulary::OperationId::new(10).unwrap();
    let b1_src = BlockId::new(1).unwrap();
    let b2_src = BlockId::new(2).unwrap();
    let b3_src = BlockId::new(3).unwrap();

    // Cross-source chain b0 (Source(1)) -> b1 (Source(2)) with work on both Jump provenance and edge,
    // followed by b2 (Source(3)) protected by StructuralBlockParameter `AddressLocal`.
    function.entry_block = SelectedBlockId(0);
    function.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b1_src),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(7),
                },
                constraint: mat_key,
                operands: vec![selected_instructions::SelectedOperand {
                    operand: mat_row.operands[0].operand,
                    virtual_register: reg0,
                    access: mat_row.operands[0].access,
                    class: mat_row.operands[0].class,
                    fixed_view: mat_row.operands[0].fixed_view,
                    tied_to: mat_row.operands[0].tied_to,
                    early_clobber: mat_row.operands[0].early_clobber,
                }],
                implicit_uses: mat_row.implicit_uses.clone(),
                implicit_defs: mat_row.implicit_defs.clone(),
                clobbers: mat_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::from_data(
                        SelectedInstructionProvenanceData {
                            operations: vec![op1],
                            edges: vec![e1],
                            work: vec![WorkSettlement {
                                site: PsiProvenance::Edge(e1),
                                units: 1,
                            }],
                            ..Default::default()
                        },
                    ),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: b2_src,
                    psi_edge: Some(e1),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Edge(e1),
                        units: 1,
                    }],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(b2_src),
            instructions: vec![],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: b3_src,
                    psi_edge: Some(e2),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(b3_src),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(12).unwrap(),
            },
        },
    ]
    .into();
    function.memory_accesses = vec![SelectedMemoryAccess {
        instruction: SelectedInstructionId(3),
        origin: SelectedMemoryAccessOrigin::Block(b3_src),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        role: SelectedMemoryAccessRole::AddressLocal {
            slot: LocalStorageSlotId::StructuralBlockParameter {
                block: b3_src,
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            },
        },
        byte_offset: 0,
        byte_count: 16,
    }];

    super::merge_single_predecessor_blocks(&mut function);

    // `b1` merged into `b0`, coalescing the `e1` work (1 + 1 = 2) on `b0`'s terminator while keeping `b2` separate.
    assert_eq!(function.blocks.len(), 2);
    assert_eq!(function.blocks[0].id, SelectedBlockId(0));
    assert_eq!(function.blocks[1].id, SelectedBlockId(2));
    let SelectedTerminator::Jump { instruction, .. } = &function.blocks[0].terminator else {
        panic!("expected Jump terminator");
    };
    assert!(instruction.provenance.work_settles_only_claimed_sites());
    assert_eq!(
        instruction.provenance.work,
        vec![WorkSettlement {
            site: PsiProvenance::Edge(e1),
            units: 2,
        }]
    );

    // Empty EdgeTransfer loop latch `A (b0) -> E (b1) -> A (b0)` carrying edge work collapses to `A -> A`.
    let copy_i64_row = environment.constraint(keys.copy_i64).unwrap();
    let edge_copy_rows = super::EdgeCopyRows {
        copy_i64_row,
        copy_i64_class: gp_class,
        copy_128: None,
        copy_256: None,
        copy_512: None,
    };
    let mut loop_fn = caller_and_callee(&environment).caller;
    loop_fn.calls.clear();
    loop_fn.entry_block = SelectedBlockId(0);
    loop_fn.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b1_src),
            instructions: vec![],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: br_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: b2_src,
                    psi_edge: Some(e1),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(3),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: b3_src,
                    psi_edge: Some(e2),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(b2_src),
            instructions: vec![],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::EdgeTransferContinuation,
                    source_target: b1_src,
                    psi_edge: Some(e1),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Edge(e1),
                        units: 1,
                    }],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::EdgeTransfer {
                edge: e1,
                target: b2_src,
            },
            instructions: vec![],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::from_data(
                        SelectedInstructionProvenanceData {
                            edges: vec![e1],
                            work: vec![WorkSettlement {
                                site: PsiProvenance::Edge(e1),
                                units: 1,
                            }],
                            ..Default::default()
                        },
                    ),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: b2_src,
                    psi_edge: Some(e1),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(b3_src),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(12).unwrap(),
            },
        },
    ]
    .into();
    super::fold_edge_transfer_chains(&mut loop_fn, &edge_copy_rows).unwrap();
    assert_eq!(loop_fn.blocks.len(), 3);
    assert!(loop_fn.blocks.iter().all(|b| b.id != SelectedBlockId(2)));
    let SelectedTerminator::Jump {
        instruction: latch_inst,
        successor: latch_succ,
    } = &loop_fn.blocks[1].terminator
    else {
        panic!("expected bypassed latch Jump");
    };
    assert_eq!(latch_succ.block, SelectedBlockId(1));
    assert!(latch_inst.provenance.work_settles_only_claimed_sites());
    assert_eq!(
        latch_inst.provenance.work,
        vec![WorkSettlement {
            site: PsiProvenance::Edge(e1),
            units: 2,
        }]
    );
}

#[test]
fn inlines_tail_call_chain_bottom_up_into_caller() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let call_row = keys
        .call_scalar
        .iter()
        .filter_map(|key| environment.constraint(*key))
        .find(|row| {
            row.operands
                .iter()
                .filter(|op| op.access == RegisterOperandAccess::Use)
                .count()
                == 1
                && row
                    .operands
                    .iter()
                    .filter(|op| op.access == RegisterOperandAccess::Def)
                    .count()
                    == 1
        })
        .unwrap();
    let arg_view = call_row
        .operands
        .iter()
        .find(|op| op.access == RegisterOperandAccess::Use)
        .unwrap()
        .fixed_view
        .unwrap();
    let ret_view = call_row
        .operands
        .iter()
        .find(|op| op.access == RegisterOperandAccess::Def)
        .unwrap()
        .fixed_view
        .unwrap();

    let caller_machine = MachineId::new(1).unwrap();
    let mid_machine = MachineId::new(2).unwrap();
    let leaf_machine = MachineId::new(3).unwrap();
    let caller_op = OperationId::new(10).unwrap();
    let mid_op = OperationId::new(20).unwrap();
    let caller_ret_edge = EdgeId::new(100).unwrap();
    let mid_ret_edge = EdgeId::new(200).unwrap();
    let leaf_ret_edge = EdgeId::new(300).unwrap();
    let b0 = BlockId::new(1).unwrap();

    let make_contract = |inst_id: SelectedInstructionId,
                         owner_op: OperationId,
                         target: MachineId| SelectedCallContract {
        instruction: inst_id,
        owner: CallSiteOwner::Operation(owner_op),
        call: LegalizedScalarCall {
            suspension_crossing: None,
            source: NativeCallOrigin::Authored,
            target: NativeCallTarget::Machine(target),
            arguments: Vec::new(),
            result_placement: None,
            structural_result: None,
            call_plan: evaluate_call_plan(
                CallingPolicy::SystemVAMD64,
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap(),
            descriptor_origins: Vec::new(),
            access_bindings: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
        effect: EffectLink {
            input: 0,
            output: 1,
        },
        ownership: Vec::new(),
        inline_path: Default::default(),
    };

    // caller: r1 = CallScalar(mid, r0); ReturnScalar(r1)
    let caller = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: caller_machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![caller_op],
                edges: vec![caller_ret_edge],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: vec![make_contract(
                SelectedInstructionId(0),
                caller_op,
                mid_machine,
            )],
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(arg_view),
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::CallScalar {
                    target: SelectedCallTarget::Machine(mid_machine),
                },
                constraint: call_row.key,
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gp_class,
                        fixed_view: Some(arg_view),
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: VirtualRegisterId(1),
                        access: RegisterOperandAccess::Def,
                        class: gp_class,
                        fixed_view: Some(ret_view),
                        tied_to: None,
                        early_clobber: false,
                    },
                ],
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(1),
                        access: RegisterOperandAccess::Use,
                        class: gp_class,
                        fixed_view: Some(ret_view),
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: caller_ret_edge,
            },
        }]
        .into(),
    };

    // mid: TailCall(leaf, r0)
    let mid = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: mid_machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![mid_op],
                edges: vec![mid_ret_edge],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: vec![make_contract(
                SelectedInstructionId(0),
                mid_op,
                leaf_machine,
            )],
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: i64_type(),
                class: gp_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: Some(arg_view),
            }],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0),
            instructions: Vec::new(),
            terminator: SelectedTerminator::TailCall {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::TailCall {
                        target: SelectedCallTarget::Machine(leaf_machine),
                    },
                    constraint: call_row.key,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gp_class,
                        fixed_view: Some(arg_view),
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: mid_ret_edge,
            },
        }]
        .into(),
    };

    // leaf: ReturnScalar(r0)
    let leaf = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: leaf_machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: Vec::new(),
                edges: vec![leaf_ret_edge],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: i64_type(),
                class: gp_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: Some(arg_view),
            }],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gp_class,
                        fixed_view: Some(ret_view),
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: leaf_ret_edge,
            },
        }]
        .into(),
    };

    let mut functions = vec![caller, mid, leaf];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();

    // `leaf` was inlined into `mid` (eliminating `mid`'s TailCall and keeping `mid_ret_edge`).
    assert!(functions[1].calls.is_empty());
    assert!(matches!(
        functions[1].blocks[0].terminator,
        SelectedTerminator::Return {
            psi_return_edge,
            ..
        } if psi_return_edge == mid_ret_edge
    ));
    // And `mid` (now free of TailCall) was inlined into `caller` bottom-up.
    assert!(functions[0].calls.is_empty());
    assert_eq!(functions[0].blocks.len(), 1);
    assert!(matches!(
        functions[0].blocks[0].terminator,
        SelectedTerminator::Return {
            psi_return_edge,
            ..
        } if psi_return_edge == caller_ret_edge
    ));
}

#[test]
fn inlines_tail_call_splitting_return_edge_and_entry_work_provenance_and_refuses_unclaimed_work() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::SelectedInstructionProvenanceData;

    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let call_row = keys
        .call_scalar
        .iter()
        .filter_map(|key| environment.constraint(*key))
        .find(|row| {
            row.operands
                .iter()
                .filter(|op| op.access == RegisterOperandAccess::Use)
                .count()
                == 1
                && row
                    .operands
                    .iter()
                    .filter(|op| op.access == RegisterOperandAccess::Def)
                    .count()
                    == 1
        })
        .unwrap();
    let arg_view = call_row
        .operands
        .iter()
        .find(|op| op.access == RegisterOperandAccess::Use)
        .unwrap()
        .fixed_view
        .unwrap();
    let ret_view = call_row
        .operands
        .iter()
        .find(|op| op.access == RegisterOperandAccess::Def)
        .unwrap()
        .fixed_view
        .unwrap();

    let caller_machine = MachineId::new(1).unwrap();
    let mid_machine = MachineId::new(2).unwrap();
    let leaf_machine = MachineId::new(3).unwrap();
    let b0 = BlockId::new(1).unwrap();
    let caller_op = OperationId::new(1).unwrap();
    let mid_op = OperationId::new(2).unwrap();
    let caller_ret_edge = EdgeId::new(1).unwrap();
    let mid_entry_edge = EdgeId::new(2).unwrap();
    let mid_ret_edge = EdgeId::new(3).unwrap();
    let leaf_ret_edge = EdgeId::new(4).unwrap();
    let unclaimed_edge = EdgeId::new(9).unwrap();

    let make_contract = |inst_id: SelectedInstructionId,
                         owner_op: OperationId,
                         target: MachineId| SelectedCallContract {
        instruction: inst_id,
        owner: CallSiteOwner::Operation(owner_op),
        call: LegalizedScalarCall {
            suspension_crossing: None,
            source: NativeCallOrigin::Authored,
            target: NativeCallTarget::Machine(target),
            arguments: Vec::new(),
            result_placement: None,
            structural_result: None,
            call_plan: evaluate_call_plan(
                CallingPolicy::SystemVAMD64,
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap(),
            descriptor_origins: Vec::new(),
            access_bindings: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
        effect: EffectLink {
            input: 0,
            output: 1,
        },
        ownership: Vec::new(),
        inline_path: Default::default(),
    };

    let build_pair = |tail_provenance: SelectedInstructionProvenance| {
        let caller = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: caller_machine,
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: vec![caller_op],
                    edges: vec![caller_ret_edge],
                },
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: vec![make_contract(
                    SelectedInstructionId(0),
                    caller_op,
                    mid_machine,
                )],
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: i64_type(),
                        class: gp_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: Some(arg_view),
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        scalar_type: i64_type(),
                        class: gp_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(0),
                            source_value: ValueId::new(2).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(b0),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::CallScalar {
                        target: SelectedCallTarget::Machine(mid_machine),
                    },
                    constraint: call_row.key,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gp_class,
                            fixed_view: Some(arg_view),
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Def,
                            class: gp_class,
                            fixed_view: Some(ret_view),
                            tied_to: None,
                            early_clobber: false,
                        },
                    ],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Use,
                            class: gp_class,
                            fixed_view: Some(ret_view),
                            tied_to: None,
                            early_clobber: false,
                        }],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: caller_ret_edge,
                },
            }]
            .into(),
        };

        let mid = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: mid_machine,
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: vec![mid_op],
                    edges: vec![mid_entry_edge, mid_ret_edge],
                },
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: vec![make_contract(
                    SelectedInstructionId(0),
                    mid_op,
                    leaf_machine,
                )],
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(arg_view),
                }],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(b0),
                instructions: Vec::new(),
                terminator: SelectedTerminator::TailCall {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::TailCall {
                            target: SelectedCallTarget::Machine(leaf_machine),
                        },
                        constraint: call_row.key,
                        operands: vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gp_class,
                            fixed_view: Some(arg_view),
                            tied_to: None,
                            early_clobber: false,
                        }],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: tail_provenance,
                    },
                    psi_return_edge: mid_ret_edge,
                },
            }]
            .into(),
        };

        let leaf = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: leaf_machine,
                attachment: None,
                provenance: TerminalPsiProvenance {
                    operations: Vec::new(),
                    edges: vec![leaf_ret_edge],
                },
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(arg_view),
                }],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(b0),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gp_class,
                            fixed_view: Some(ret_view),
                            tied_to: None,
                            early_clobber: false,
                        }],
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: leaf_ret_edge,
                },
            }]
            .into(),
        };

        vec![caller, mid, leaf]
    };

    // Positive: Stage 05 TailCall carrying contracted entry-edge work, op work, and return-edge work.
    let valid_prov = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![mid_op],
        edges: vec![mid_entry_edge, mid_ret_edge],
        work: vec![
            WorkSettlement {
                site: PsiProvenance::Operation(mid_op),
                units: 1,
            },
            WorkSettlement {
                site: PsiProvenance::Edge(mid_entry_edge),
                units: 1,
            },
            WorkSettlement {
                site: PsiProvenance::Edge(mid_ret_edge),
                units: 1,
            },
        ],
        ..Default::default()
    });
    let mut expanded = build_pair(valid_prov.clone());
    let leaf = expanded.pop().unwrap();
    let mut middle = expanded.pop().unwrap();
    let site = super::CallSitePosition::TailCall;
    let witness = super::copied_calls::Source::capture(&middle, 0, site).unwrap();
    let inline_env = super::baseline_simd::build_inline_env(&environment).unwrap();
    assert!(
        super::try_inline_call_site(&mut middle, &leaf, 0, site, 1, &mut 0, &inline_env).unwrap()
    );
    let verify = |body: &SelectedFunction| witness.check(body, &leaf, &environment);
    assert_eq!(verify(&middle), Ok(()));
    let mut changed = middle.clone();
    changed.blocks[0].instructions[0].provenance.work[1].site = PsiProvenance::Edge(mid_ret_edge);
    assert_eq!(verify(&changed), Err("changed parameter work"));
    let mut changed = middle.clone();
    changed.blocks[0].instructions[0]
        .provenance
        .edges
        .push(mid_ret_edge);
    assert_eq!(verify(&changed), Err("changed parameter edges"));
    let SelectedTerminator::Return { instruction, .. } = &mut middle.blocks[1].terminator else {
        unreachable!()
    };
    instruction.provenance.work[0].units += 1;
    assert_eq!(verify(&middle), Err("changed tail exit provenance"));

    for defect in 0..3 {
        let mut invalid = valid_prov.clone();
        match defect {
            0 => invalid.work[2].units = 0,
            1 => invalid.work.push(valid_prov.work[2]),
            _ => invalid.edges.retain(|edge| *edge != mid_ret_edge),
        }
        let mut functions = build_pair(invalid);
        inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
        assert_eq!(functions[1].calls.len(), 1);
    }
    let mut positive = build_pair(valid_prov);
    inline_and_simplify(&mut positive, &environment, |_| false).unwrap();

    assert!(
        positive[1].calls.is_empty(),
        "leaf should inline into TailCall with valid return/entry edge work"
    );
    let mid_entry_inst = &positive[1].blocks[0].instructions[0];
    assert!(mid_entry_inst.provenance.work_settles_only_claimed_sites());
    assert_eq!(
        mid_entry_inst.provenance.edges.as_slice(),
        &[mid_entry_edge]
    );
    assert!(mid_entry_inst.provenance.work.contains(&WorkSettlement {
        site: PsiProvenance::Operation(mid_op),
        units: 1,
    }));
    assert!(mid_entry_inst.provenance.work.contains(&WorkSettlement {
        site: PsiProvenance::Edge(mid_entry_edge),
        units: 1,
    }));
    let mid_term = selected_instructions::terminator_instruction(&positive[1].blocks[0].terminator);
    assert!(mid_term.provenance.work_settles_only_claimed_sites());
    assert_eq!(mid_term.provenance.edges.as_slice(), &[mid_ret_edge]);
    assert_eq!(
        mid_term.provenance.work.as_slice(),
        &[WorkSettlement {
            site: PsiProvenance::Edge(mid_ret_edge),
            units: 1,
        }]
    );
    assert!(
        positive[0].calls.is_empty(),
        "tail-call-free wrapper should inline into caller bottom-up"
    );

    // Negative twin: TailCall work settles an unclaimed edge -> must refuse inlining.
    let invalid_prov =
        SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: vec![mid_op],
            edges: vec![mid_ret_edge],
            work: vec![WorkSettlement {
                site: PsiProvenance::Edge(unclaimed_edge),
                units: 1,
            }],
            ..Default::default()
        });
    let mut negative = build_pair(invalid_prov);
    inline_and_simplify(&mut negative, &environment, |_| false).unwrap();

    assert_eq!(
        negative[1].calls.len(),
        1,
        "TailCall with unclaimed work site must not inline"
    );
    assert!(
        negative[0].calls.is_empty(),
        "body caller inlines small tail-calling wrapper by demoting its TailCall and inlining the leaf"
    );
}

#[test]
fn inlines_tail_call_preserving_cyclic_callee_tail_call_and_demotes_body_call_to_tail_calling_callee()
 {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let call_row = keys
        .call_scalar
        .iter()
        .filter_map(|key| environment.constraint(*key))
        .find(|row| {
            row.operands
                .iter()
                .filter(|op| op.access == RegisterOperandAccess::Use)
                .count()
                == 1
                && row
                    .operands
                    .iter()
                    .filter(|op| op.access == RegisterOperandAccess::Def)
                    .count()
                    == 1
        })
        .unwrap();
    let arg_view = call_row
        .operands
        .iter()
        .find(|op| op.access == RegisterOperandAccess::Use)
        .unwrap()
        .fixed_view
        .unwrap();
    let ret_view = call_row
        .operands
        .iter()
        .find(|op| op.access == RegisterOperandAccess::Def)
        .unwrap()
        .fixed_view
        .unwrap();

    let tail_caller_machine = MachineId::new(1).unwrap();
    let body_caller_machine = MachineId::new(2).unwrap();
    let mid_machine = MachineId::new(3).unwrap();
    let cyclic_machine = MachineId::new(4).unwrap();
    let tail_caller_op = OperationId::new(10).unwrap();
    let body_caller_op = OperationId::new(11).unwrap();
    let mid_op = OperationId::new(20).unwrap();
    let cyclic_op = OperationId::new(30).unwrap();
    let tail_ret_edge = EdgeId::new(100).unwrap();
    let body_ret_edge = EdgeId::new(101).unwrap();
    let mid_ret_edge = EdgeId::new(200).unwrap();
    let cyclic_ret_edge = EdgeId::new(300).unwrap();
    let b0 = BlockId::new(1).unwrap();

    let make_contract = |inst_id: SelectedInstructionId,
                         owner_op: OperationId,
                         target: MachineId| SelectedCallContract {
        instruction: inst_id,
        owner: CallSiteOwner::Operation(owner_op),
        call: LegalizedScalarCall {
            suspension_crossing: None,
            source: NativeCallOrigin::Authored,
            target: NativeCallTarget::Machine(target),
            arguments: Vec::new(),
            result_placement: None,
            structural_result: None,
            call_plan: evaluate_call_plan(
                CallingPolicy::SystemVAMD64,
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap(),
            descriptor_origins: Vec::new(),
            access_bindings: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
        effect: EffectLink {
            input: 0,
            output: 1,
        },
        ownership: Vec::new(),
        inline_path: Default::default(),
    };

    let make_tail_caller = |machine: MachineId,
                            op: OperationId,
                            ret_edge: EdgeId,
                            target: MachineId| SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![op],
                edges: vec![ret_edge],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: vec![make_contract(SelectedInstructionId(0), op, target)],
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: i64_type(),
                class: gp_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: Some(arg_view),
            }],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0),
            instructions: Vec::new(),
            terminator: SelectedTerminator::TailCall {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::TailCall {
                        target: SelectedCallTarget::Machine(target),
                    },
                    constraint: call_row.key,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gp_class,
                        fixed_view: Some(arg_view),
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: ret_edge,
            },
        }]
        .into(),
    };

    let tail_caller = make_tail_caller(
        tail_caller_machine,
        tail_caller_op,
        tail_ret_edge,
        mid_machine,
    );
    let mid = make_tail_caller(mid_machine, mid_op, mid_ret_edge, cyclic_machine);
    // cyclic self-tail-calls so it is marked `in_cycle` and stays un-inlined.
    let cyclic = make_tail_caller(cyclic_machine, cyclic_op, cyclic_ret_edge, cyclic_machine);

    // body_caller calls `mid` via a regular CallScalar (must NOT inline `mid` while `mid` ends in TailCall).
    let body_caller = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: body_caller_machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![body_caller_op],
                edges: vec![body_ret_edge],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: vec![make_contract(
                SelectedInstructionId(0),
                body_caller_op,
                mid_machine,
            )],
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(arg_view),
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::CallScalar {
                    target: SelectedCallTarget::Machine(mid_machine),
                },
                constraint: call_row.key,
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gp_class,
                        fixed_view: Some(arg_view),
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: VirtualRegisterId(1),
                        access: RegisterOperandAccess::Def,
                        class: gp_class,
                        fixed_view: Some(ret_view),
                        tied_to: None,
                        early_clobber: false,
                    },
                ],
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(1),
                        access: RegisterOperandAccess::Use,
                        class: gp_class,
                        fixed_view: Some(ret_view),
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: body_ret_edge,
            },
        }]
        .into(),
    };

    let mut functions = vec![tail_caller, body_caller, mid, cyclic];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();

    // Positive: `tail_caller` inlined `mid`, directly tail-calling `cyclic` with `tail_caller`'s owner & return edge.
    assert_eq!(functions[0].calls.len(), 1);
    assert_eq!(
        functions[0].calls[0].call.target,
        NativeCallTarget::Machine(cyclic_machine)
    );
    assert_eq!(
        functions[0].calls[0].owner,
        CallSiteOwner::Operation(tail_caller_op)
    );
    assert_eq!(
        functions[0].calls[0].inline_path.iter().collect::<Vec<_>>(),
        [(mid_machine, mid_op)]
    );
    assert!(matches!(
        functions[0].blocks[0].terminator,
        SelectedTerminator::TailCall {
            ref instruction,
            psi_return_edge,
        } if psi_return_edge == tail_ret_edge
            && instruction.kind
                == SelectedInstructionKind::TailCall {
                    target: SelectedCallTarget::Machine(cyclic_machine)
                }
    ));

    // Body caller: `body_caller` inlined `mid`, demoting `mid`'s `TailCall(cyclic)` into a body
    // `CallScalar(cyclic)` that writes `body_caller`'s call result and jumps to the continuation.
    assert_eq!(functions[1].calls.len(), 1);
    assert_eq!(
        functions[1].calls[0].call.target,
        NativeCallTarget::Machine(cyclic_machine)
    );
    assert_eq!(
        functions[1].calls[0].inline_path.iter().collect::<Vec<_>>(),
        [(mid_machine, mid_op)]
    );
    assert!(functions[1].instructions().any(|inst| {
        inst.id == functions[1].calls[0].instruction
            && inst.kind
                == SelectedInstructionKind::CallScalar {
                    target: SelectedCallTarget::Machine(cyclic_machine),
                }
            && inst
                .operands
                .iter()
                .enumerate()
                .all(|(idx, op)| op.operand == idx as u16)
            && inst
                .operands
                .last()
                .is_some_and(|op| op.access == RegisterOperandAccess::Def)
    }));
}

#[test]
fn demotes_tail_call_with_different_arity_and_restores_aarch64_link_clobber() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let call1_row = keys
        .call_scalar
        .iter()
        .filter_map(|key| environment.constraint(*key))
        .find(|row| {
            row.operands.len() == 2
                && row.operands[0].access == RegisterOperandAccess::Use
                && row.operands[0].class == gp_class
                && row.operands[1].access == RegisterOperandAccess::Def
                && row.operands[1].class == gp_class
        })
        .unwrap();
    let call2_row = keys
        .call_scalar
        .iter()
        .filter_map(|key| environment.constraint(*key))
        .find(|row| {
            row.operands.len() == 3
                && row.operands[0].access == RegisterOperandAccess::Use
                && row.operands[0].class == gp_class
                && row.operands[1].access == RegisterOperandAccess::Use
                && row.operands[1].class == gp_class
                && row.operands[2].access == RegisterOperandAccess::Def
                && row.operands[2].class == gp_class
        })
        .unwrap();
    let tail2_base_row = keys
        .call_unit
        .iter()
        .filter_map(|key| environment.constraint(*key))
        .find(|row| {
            row.operands.len() == 2
                && row.operands[0].fixed_view == call2_row.operands[0].fixed_view
                && row.operands[1].fixed_view == call2_row.operands[1].fixed_view
        })
        .unwrap();
    let tail2_constraint = selected_instructions::calls::tail_call::instantiate_constraint(
        tail2_base_row,
        environment.physical(),
    )
    .unwrap();
    let link_units = &environment
        .physical()
        .model()
        .view_named("x30")
        .unwrap()
        .units;
    assert!(
        tail2_constraint
            .clobbers
            .iter()
            .all(|u| !link_units.contains(u)),
        "TailCall constraint should not clobber x30"
    );

    let caller_machine = MachineId::new(1).unwrap();
    let mid_machine = MachineId::new(2).unwrap();
    let cyclic_machine = MachineId::new(3).unwrap();
    let caller_op = OperationId::new(10).unwrap();
    let mid_op = OperationId::new(20).unwrap();
    let cyclic_op = OperationId::new(30).unwrap();
    let caller_ret_edge = EdgeId::new(100).unwrap();
    let mid_ret_edge = EdgeId::new(200).unwrap();
    let cyclic_ret_edge = EdgeId::new(300).unwrap();
    let b0 = BlockId::new(1).unwrap();

    let make_contract = |inst_id: SelectedInstructionId,
                         owner_op: OperationId,
                         target: MachineId| SelectedCallContract {
        instruction: inst_id,
        owner: CallSiteOwner::Operation(owner_op),
        call: LegalizedScalarCall {
            suspension_crossing: None,
            source: NativeCallOrigin::Authored,
            target: NativeCallTarget::Machine(target),
            arguments: Vec::new(),
            result_placement: None,
            structural_result: None,
            call_plan: evaluate_call_plan(
                CallingPolicy::DarwinAapcs64,
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap(),
            descriptor_origins: Vec::new(),
            access_bindings: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
        effect: EffectLink {
            input: 0,
            output: 1,
        },
        ownership: Vec::new(),
        inline_path: Default::default(),
    };

    let caller_fn = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: caller_machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![caller_op],
                edges: vec![caller_ret_edge],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: vec![make_contract(
                SelectedInstructionId(0),
                caller_op,
                mid_machine,
            )],
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: call1_row.operands[0].fixed_view,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::CallScalar {
                    target: SelectedCallTarget::Machine(mid_machine),
                },
                constraint: call1_row.key,
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        class: gp_class,
                        access: RegisterOperandAccess::Use,
                        fixed_view: call1_row.operands[0].fixed_view,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: VirtualRegisterId(1),
                        class: gp_class,
                        access: RegisterOperandAccess::Def,
                        fixed_view: call1_row.operands[1].fixed_view,
                        tied_to: None,
                        early_clobber: false,
                    },
                ],
                implicit_uses: call1_row.implicit_uses.clone(),
                implicit_defs: call1_row.implicit_defs.clone(),
                clobbers: call1_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(1),
                        class: gp_class,
                        access: RegisterOperandAccess::Use,
                        fixed_view: call1_row.operands[1].fixed_view,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: caller_ret_edge,
            },
        }]
        .into(),
    };

    let make_tail_2arg = |machine: MachineId,
                          op: OperationId,
                          ret_edge: EdgeId,
                          target: MachineId| SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![op],
                edges: vec![ret_edge],
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: vec![make_contract(SelectedInstructionId(0), op, target)],
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: i64_type(),
                class: gp_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: call1_row.operands[0].fixed_view,
            }],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0),
            instructions: Vec::new(),
            terminator: SelectedTerminator::TailCall {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::TailCall {
                        target: SelectedCallTarget::Machine(target),
                    },
                    constraint: tail2_base_row.key,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            class: gp_class,
                            access: RegisterOperandAccess::Use,
                            fixed_view: tail2_base_row.operands[0].fixed_view,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(0),
                            class: gp_class,
                            access: RegisterOperandAccess::Use,
                            fixed_view: tail2_base_row.operands[1].fixed_view,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ],
                    implicit_uses: tail2_constraint.implicit_uses.clone(),
                    implicit_defs: tail2_constraint.implicit_defs.clone(),
                    clobbers: tail2_constraint.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: ret_edge,
            },
        }]
        .into(),
    };

    let mid_fn = make_tail_2arg(mid_machine, mid_op, mid_ret_edge, cyclic_machine);
    let cyclic_fn = make_tail_2arg(cyclic_machine, cyclic_op, cyclic_ret_edge, cyclic_machine);

    let mut expanded = caller_fn.clone();
    let site = super::CallSitePosition::Body(0);
    let witness = super::copied_calls::Source::capture(&expanded, 0, site).unwrap();
    let inline_env = super::baseline_simd::build_inline_env(&environment).unwrap();
    assert!(
        super::try_inline_call_site(&mut expanded, &mid_fn, 0, site, 1, &mut 0, &inline_env)
            .unwrap()
    );
    let verify = |body: &SelectedFunction| witness.check(body, &mid_fn, &environment);
    assert_eq!(verify(&expanded), Ok(()));
    let block = caller_fn.blocks.len();
    let mutate = |edit: fn(&mut SelectedInstruction)| {
        let mut invalid = expanded.clone();
        edit(invalid.blocks[block].instructions.last_mut().unwrap());
        verify(&invalid)
    };
    assert_eq!(
        mutate(|call| {
            call.operands[2].virtual_register = call.operands[0].virtual_register;
        }),
        Err("wrong demoted result")
    );
    assert_eq!(
        mutate(|call| {
            let target = call.kind.call_target().unwrap();
            call.kind = SelectedInstructionKind::CallUnit { target };
            call.operands.pop();
        }),
        Err("wrong demoted result")
    );
    assert_eq!(
        mutate(|call| {
            call.clobbers.clear();
            call.implicit_defs.clear();
        }),
        Err("wrong demoted constraint or effects")
    );
    assert_eq!(
        mutate(|call| {
            assert_eq!(
                call.operands[0].virtual_register,
                call.operands[1].virtual_register
            );
            assert_ne!(call.operands[0].virtual_register, VirtualRegisterId(0));
            call.operands[0].virtual_register = VirtualRegisterId(0);
        }),
        Err("changed call operand")
    );
    let mut invalid = expanded.clone();
    invalid.virtual_registers[caller_fn.virtual_registers.len()].scalar_type = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 32)
            .unwrap(),
    );
    assert_eq!(verify(&invalid), Err("changed call register"));
    let mut changed_result = expanded.clone();
    changed_result.virtual_registers[1].scalar_type =
        invalid.virtual_registers[caller_fn.virtual_registers.len()].scalar_type;
    assert_eq!(verify(&changed_result), Err("changed demoted register"));
    let mut changed_source = expanded.clone();
    let SelectedTerminator::Jump { successor, .. } = &mut changed_source.blocks[block].terminator
    else {
        panic!("expected continuation")
    };
    successor.source_target = BlockId::new(999).unwrap();
    assert_eq!(verify(&changed_source), Err("wrong call continuation"));
    let mut invalid = expanded.clone();
    let SelectedTerminator::Jump { successor, .. } = &mut invalid.blocks[block].terminator else {
        panic!("expected continuation")
    };
    successor.block = SelectedBlockId(0);
    assert_eq!(verify(&invalid), Err("wrong call continuation"));

    let mut functions = vec![caller_fn, mid_fn, cyclic_fn];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();

    assert_eq!(functions[0].calls.len(), 1);
    assert_eq!(
        functions[0].calls[0].call.target,
        NativeCallTarget::Machine(cyclic_machine)
    );
    let demoted = functions[0]
        .instructions()
        .find(|inst| inst.id == functions[0].calls[0].instruction)
        .expect("demoted CallScalar instruction must exist");
    assert_eq!(
        demoted.kind,
        SelectedInstructionKind::CallScalar {
            target: SelectedCallTarget::Machine(cyclic_machine),
        }
    );
    assert_eq!(demoted.constraint, call2_row.key);
    assert_eq!(demoted.operands.len(), 3);
    for (idx, op) in demoted.operands.iter().enumerate() {
        assert_eq!(op.operand, idx as u16);
    }
    assert_eq!(demoted.operands[2].access, RegisterOperandAccess::Def);
    assert!(
        link_units
            .iter()
            .all(|u| demoted.clobbers.contains(u) || demoted.implicit_defs.contains(u)),
        "demoted AArch64 CallScalar must restore x30 link register clobber/def"
    );
}

#[test]
fn merges_consecutive_inlined_operation_continuation_chains() {
    use operation_evidence::provenance::WorkSettlement;
    use selected_instructions::SelectedInstructionProvenanceData;
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId};

    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;
    let src_block = BlockId::new(1).unwrap();
    let op1 = OperationId::new(10).unwrap();
    let op2 = OperationId::new(20).unwrap();
    let ret_edge = EdgeId::new(1).unwrap();

    let op_jump = |id: u32, op: OperationId, target: u32| SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: jump_key,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::from_data(
                SelectedInstructionProvenanceData {
                    operations: vec![op],
                    ..Default::default()
                },
            ),
        },
        successor: SelectedSuccessor {
            block: SelectedBlockId(target),
            role: SelectedSuccessorRole::OperationContinuation { operation: op },
            source_target: src_block,
            psi_edge: None,
            structural_case: None,
            bindings: vec![],
            structural_bindings: vec![],
            work: vec![],
        },
    };

    // Simulate two consecutive inlined SIMD helpers in one source block:
    // B0 (Source) --op1--> B1 (Operation op1) --op1--> B2 (Operation op1) --op2--> B3 (Operation op2) --op2--> B4 (Return)
    let mut func = SelectedFunction {
        contracts: Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: vec![op1, op2],
                edges: vec![ret_edge],
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vec![],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(src_block),
                instructions: vec![],
                terminator: op_jump(0, op1, 1),
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Operation {
                    source: src_block,
                    operation: op1,
                },
                instructions: vec![],
                terminator: op_jump(1, op1, 2),
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Operation {
                    source: src_block,
                    operation: op1,
                },
                instructions: vec![],
                terminator: op_jump(2, op2, 3),
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Operation {
                    source: src_block,
                    operation: op2,
                },
                instructions: vec![],
                terminator: op_jump(3, op2, 4),
            },
            SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Operation {
                    source: src_block,
                    operation: op2,
                },
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: ret_edge,
                },
            },
        ]
        .into(),
    };

    super::merge_single_predecessor_blocks(&mut func);

    assert_eq!(
        func.blocks.len(),
        1,
        "consecutive single-predecessor OperationContinuation jumps must collapse into one block"
    );
    let SelectedTerminator::Return { instruction, .. } = &func.blocks[0].terminator else {
        panic!("expected merged block to terminate in Return");
    };
    assert!(instruction.provenance.operations.contains(&op1));
    assert!(instruction.provenance.operations.contains(&op2));
    assert!(instruction.provenance.work.is_empty());

    // Negative check: a Jump carrying work cannot be merged into an OperationContinuation
    // terminator because Stage 15 attribution requires OperationContinuation jumps to have
    // empty work/edges.
    let mut work_guarded = SelectedFunction {
        contracts: Arc::clone(&func.contracts),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(src_block),
                instructions: vec![],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::Jump,
                        constraint: jump_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::from_data(
                            SelectedInstructionProvenanceData {
                                operations: vec![op1],
                                work: vec![WorkSettlement {
                                    site: PsiProvenance::Operation(op1),
                                    units: 1,
                                }],
                                ..Default::default()
                            },
                        ),
                    },
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(1),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: src_block,
                        psi_edge: Some(ret_edge),
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Operation {
                    source: src_block,
                    operation: op2,
                },
                instructions: vec![],
                terminator: op_jump(1, op2, 2),
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Operation {
                    source: src_block,
                    operation: op2,
                },
                instructions: vec![],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::Jump,
                        constraint: jump_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(2),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: src_block,
                        psi_edge: Some(ret_edge),
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                },
            },
        ]
        .into(),
    };
    super::merge_single_predecessor_blocks(&mut work_guarded);
    assert_eq!(
        work_guarded.blocks.len(),
        3,
        "work-bearing Jump must not merge onto an OperationContinuation terminator"
    );
}

#[test]
fn merge_single_predecessor_preserves_tail_call_owner_operation_last() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let jump_key = keys.jump;
    let call_key = keys.call_unit[0];
    let src_block = BlockId::new(1).unwrap();
    let inlined_op = OperationId::new(1).unwrap();
    let work_op = OperationId::new(2).unwrap();
    let tail_op = OperationId::new(3).unwrap();
    let ret_edge = EdgeId::new(10).unwrap();
    let callee_machine = MachineId::new(2).unwrap();

    // B0 (Operation inlined_op) --Jump carrying inlined_op + work_op work--> B1 (TailCall owned by tail_op).
    // Merging B1 into B0 must prepend absorbed operations before `tail_op` so Stage 14 text
    // placement (`provenance.operations.last() == Some(&tail_op)`) still matches `CallSiteOwner::Operation(tail_op)`.
    let mut func = SelectedFunction {
        contracts: Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: vec![inlined_op, work_op, tail_op],
                edges: vec![ret_edge],
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vec![],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Operation {
                    source: src_block,
                    operation: inlined_op,
                },
                instructions: vec![],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::Jump,
                        constraint: jump_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::from_data(
                            selected_instructions::SelectedInstructionProvenanceData {
                                operations: vec![inlined_op],
                                work: vec![WorkSettlement {
                                    site: PsiProvenance::Operation(work_op),
                                    units: 1,
                                }],
                                ..Default::default()
                            },
                        ),
                    },
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(1),
                        role: SelectedSuccessorRole::OperationContinuation {
                            operation: inlined_op,
                        },
                        source_target: src_block,
                        psi_edge: None,
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(src_block),
                instructions: vec![],
                terminator: SelectedTerminator::TailCall {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::TailCall {
                            target: SelectedCallTarget::Machine(callee_machine),
                        },
                        constraint: call_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::from_data(
                            selected_instructions::SelectedInstructionProvenanceData {
                                operations: vec![tail_op],
                                edges: vec![ret_edge],
                                ..Default::default()
                            },
                        ),
                    },
                    psi_return_edge: ret_edge,
                },
            },
        ]
        .into(),
    };

    super::merge_single_predecessor_blocks(&mut func);

    assert_eq!(func.blocks.len(), 1);
    let SelectedTerminator::TailCall { instruction, .. } = &func.blocks[0].terminator else {
        panic!("expected merged block to terminate in TailCall");
    };
    assert_eq!(
        instruction.provenance.operations,
        vec![inlined_op, work_op, tail_op],
        "absorbed predecessor operations must precede the TailCall's own owning operation"
    );
    assert_eq!(instruction.provenance.operations.last(), Some(&tail_op));
    assert!(instruction.provenance.work_settles_only_claimed_sites());
}

#[test]
fn shared_call_op_inlines_without_outgoing_slots_and_refuses_with_outgoing_slots() {
    use selected_instructions::{
        OutgoingArgumentSlotId, OutgoingArgumentSlotRole, SelectedCallContract,
        SelectedOutgoingArgumentSlot,
    };
    use target_vocabulary::{CallSiteOwner, NativeCallOrigin, NativeCallTarget};

    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .expect("target environment");
    let keys = environment.selected_keys();
    let call_key = keys.call_unit[0];
    let ret_key = keys.return_unit;
    let shared_op = OperationId::new(1).unwrap();
    let callee_machine = MachineId::new(2).unwrap();

    let make_call = |id: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Machine(callee_machine),
        },
        constraint: call_key,
        operands: vec![],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![shared_op],
                ..Default::default()
            },
        ),
    };
    let make_contract = |id: u32| SelectedCallContract {
        instruction: SelectedInstructionId(id),
        owner: CallSiteOwner::Operation(shared_op),
        inline_path: selected_instructions::InlineCallPath::default().through(
            MachineId::new(3).unwrap(),
            OperationId::new(u64::from(id) + 1).unwrap(),
            &Default::default(),
        ),
        call: LegalizedScalarCall {
            suspension_crossing: None,
            source: NativeCallOrigin::Authored,
            target: NativeCallTarget::Machine(callee_machine),
            arguments: Vec::new(),
            result_placement: None,
            structural_result: None,
            call_plan: evaluate_call_plan(
                CallingPolicy::Aapcs64,
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap(),
            descriptor_origins: Vec::new(),
            access_bindings: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
        effect: EffectLink {
            input: 0,
            output: 1,
        },
        ownership: Vec::new(),
    };
    let build_pair = |with_outgoing: bool| -> Vec<SelectedFunction> {
        let outgoing_arguments = if with_outgoing {
            vec![SelectedOutgoingArgumentSlot {
                id: OutgoingArgumentSlotId {
                    invocation_site: semantic_vocabulary::InvocationSite::Operation(shared_op),
                    argument_index: 0,
                    role: OutgoingArgumentSlotRole::Argument,
                },
                abi_stack_byte_offset: 0,
                byte_size: 8,
                alignment: 8,
            }]
        } else {
            vec![]
        };
        let caller = SelectedFunction {
            contracts: Arc::new(selected_instructions::SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: vec![shared_op],
                    edges: vec![EdgeId::new(1).unwrap()],
                },
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments,
                calls: vec![make_contract(0), make_contract(1)],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![make_call(0), make_call(1)],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        };
        let callee = SelectedFunction {
            contracts: Arc::new(selected_instructions::SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: callee_machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance {
                    operations: vec![],
                    edges: vec![EdgeId::new(2).unwrap()],
                },
                structural: None,
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers: vec![],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(2).unwrap(),
                },
            }]
            .into(),
        };
        vec![caller, callee]
    };

    // Inline an already copied call whose callee contains two copies of
    // the same terminal call. Only their intermediate operation differs.
    let mut pair = build_pair(false);
    let mut parent = pair.pop().unwrap();
    let mut wrapper = pair.pop().unwrap();
    let empty = selected_instructions::InlineCallPath::default();
    let terminal = empty.through(MachineId::new(6).unwrap(), shared_op, &empty);
    for (index, contract) in wrapper.calls.iter_mut().enumerate() {
        contract.inline_path = empty.through(
            MachineId::new(3).unwrap(),
            OperationId::new(index as u64 + 4).unwrap(),
            &terminal,
        );
    }
    // The instruction links, not contract vector positions, identify the copies.
    wrapper.calls.reverse();
    parent.machine = MachineId::new(4).unwrap();
    let mut outer = make_contract(0);
    outer.inline_path = empty.through(MachineId::new(5).unwrap(), shared_op, &empty);
    outer.call.target = NativeCallTarget::Machine(wrapper.machine);
    parent.calls.push(outer.clone());
    let mut instruction = make_call(0);
    instruction.kind = SelectedInstructionKind::CallUnit {
        target: SelectedCallTarget::Machine(wrapper.machine),
    };
    parent.blocks[0].instructions.push(instruction);
    selected_instructions::terminator_instruction_mut(&mut parent.blocks[0].terminator).id =
        SelectedInstructionId(1);
    let site = super::CallSitePosition::Body(0);
    let witness = super::copied_calls::Source::capture(&parent, 0, site).unwrap();
    let inline_env = super::baseline_simd::build_inline_env(&environment).unwrap();
    assert!(
        super::try_inline_call_site(&mut parent, &wrapper, 0, site, 1, &mut 0, &inline_env)
            .unwrap()
    );
    let verify = |body: &SelectedFunction| witness.check(body, &wrapper, &environment);
    let copied = &parent;
    assert_eq!(copied.calls.len(), 2);
    assert_eq!(verify(copied), Ok(()));
    for (index, call) in copied
        .instructions()
        .filter(|instruction| instruction.kind.call_target().is_some())
        .enumerate()
    {
        let contract = copied.call(call.id).unwrap();
        assert_eq!(
            contract
                .inline_path
                .iter()
                .map(|(machine, operation)| (machine.get(), operation.get()))
                .collect::<Vec<_>>(),
            [(5, 1), (1, 1), (3, index as u64 + 4), (6, 1)]
        );
    }
    let mut duplicate = copied.clone();
    duplicate.blocks[1].instructions[1].id = duplicate.blocks[1].instructions[0].id;
    assert_eq!(verify(&duplicate), Err("reused call occurrence"));
    let mut swapped = copied.clone();
    let (left, right) = swapped.calls.split_at_mut(1);
    std::mem::swap(&mut left[0].inline_path, &mut right[0].inline_path);
    assert_eq!(verify(&swapped), Err("wrong call occurrence"));
    let mut changed = copied.clone();
    changed.calls[0].effect.output += 1;
    assert_eq!(verify(&changed), Err("changed call contract"));
    let mut missing = copied.clone();
    missing.calls.pop();
    assert_eq!(verify(&missing), Err("wrong call inventory"));
    let mut orphan = copied.clone();
    let mut excess = orphan.calls[0].clone();
    excess.instruction = SelectedInstructionId(999);
    orphan.calls.push(excess);
    assert_eq!(verify(&orphan), Err("wrong call inventory"));
    let mut changed = copied.clone();
    changed.blocks[1].instructions[0].provenance = SelectedInstructionProvenance::default();
    assert_eq!(verify(&changed), Err("wrong copied operation"));
    let mut renumbered = copied.clone();
    selected_instructions::compaction::renumber_function(&mut renumbered);
    for (before, after) in copied.instructions().zip(renumbered.instructions()) {
        if before.kind.call_target().is_some() {
            assert_eq!(
                copied.call(before.id).unwrap().inline_path,
                renumbered.call(after.id).unwrap().inline_path
            );
        }
    }

    // Positive: two calls sharing `CallSiteOwner::Operation(shared_op)` with zero
    // outgoing stack slots both inline cleanly.
    let mut no_outgoing = build_pair(false);
    super::inline_and_simplify(&mut no_outgoing, &environment, |_| false).unwrap();
    assert!(
        no_outgoing[0].calls.is_empty(),
        "register-only shared-op calls must both inline"
    );

    // Negative twin: outgoing stack slot on `shared_op` keeps both calls un-inlined.
    let mut with_outgoing = build_pair(true);
    super::inline_and_simplify(&mut with_outgoing, &environment, |_| false).unwrap();
    assert_eq!(
        with_outgoing[0].calls.len(),
        2,
        "shared-op calls with outgoing stack slots must stay un-inlined to avoid slot aliasing"
    );
}

#[test]
fn small_leaf_callee_inlines_above_general_caller_budget_while_non_leaf_stops() {
    use selected_instructions::SelectedCallContract;
    use target_vocabulary::{CallSiteOwner, NativeCallOrigin, NativeCallTarget};

    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .expect("target environment");
    let keys = environment.selected_keys();
    let call_key = keys.call_unit[0];
    let ret_key = keys.return_unit;
    let mat_row = environment.constraint(keys.materialize_i64).unwrap();
    let gpr_class = mat_row.operands[0].class;

    let leaf_machine = MachineId::new(2).unwrap();
    let non_leaf_machine = MachineId::new(3).unwrap();
    let external_machine = MachineId::new(4).unwrap();
    let op_leaf = OperationId::new(1).unwrap();
    let op_non_leaf = OperationId::new(2).unwrap();
    let op_inner = OperationId::new(3).unwrap();

    let make_contract = |inst_id: SelectedInstructionId,
                         owner_op: OperationId,
                         target: MachineId| SelectedCallContract {
        instruction: inst_id,
        owner: CallSiteOwner::Operation(owner_op),
        inline_path: Default::default(),
        call: LegalizedScalarCall {
            suspension_crossing: None,
            source: NativeCallOrigin::Authored,
            target: NativeCallTarget::Machine(target),
            arguments: Vec::new(),
            result_placement: None,
            structural_result: None,
            call_plan: evaluate_call_plan(
                CallingPolicy::Aapcs64,
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap(),
            descriptor_origins: Vec::new(),
            access_bindings: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
        effect: EffectLink {
            input: 0,
            output: 1,
        },
        ownership: Vec::new(),
    };

    // Pad caller above `MAX_CALLER_INSTRUCTIONS_AFTER_INLINE` (24576) but below
    // `MAX_CALLER_INSTRUCTIONS_AFTER_SMALL_LEAF_INLINE` (32768).
    let pad_count = super::MAX_CALLER_INSTRUCTIONS_AFTER_INLINE + 16;
    let mut caller_insts = Vec::with_capacity(pad_count + 2);
    let mut caller_vregs = Vec::with_capacity(pad_count);
    for idx in 0..pad_count {
        let vr = VirtualRegisterId(idx as u32);
        caller_vregs.push(VirtualRegister {
            id: vr,
            scalar_type: i64_type(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(idx as u32),
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        caller_insts.push(SelectedInstruction {
            id: SelectedInstructionId(idx as u32),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(0),
            },
            constraint: mat_row.key,
            operands: vec![SelectedOperand {
                operand: 0,
                access: RegisterOperandAccess::Def,
                class: gpr_class,
                virtual_register: vr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: mat_row.implicit_uses.clone(),
            implicit_defs: mat_row.implicit_defs.clone(),
            clobbers: mat_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    let leaf_call_id = SelectedInstructionId(pad_count as u32);
    let non_leaf_call_id = SelectedInstructionId((pad_count + 1) as u32);
    let ret_id = SelectedInstructionId((pad_count + 2) as u32);
    caller_insts.push(SelectedInstruction {
        id: leaf_call_id,
        kind: SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Machine(leaf_machine),
        },
        constraint: call_key,
        operands: vec![],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![op_leaf],
                ..Default::default()
            },
        ),
    });
    caller_insts.push(SelectedInstruction {
        id: non_leaf_call_id,
        kind: SelectedInstructionKind::CallUnit {
            target: SelectedCallTarget::Machine(non_leaf_machine),
        },
        constraint: call_key,
        operands: vec![],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![op_non_leaf],
                ..Default::default()
            },
        ),
    });

    let caller = SelectedFunction {
        contracts: Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: vec![op_leaf, op_non_leaf],
                edges: vec![EdgeId::new(1).unwrap()],
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![
                make_contract(leaf_call_id, op_leaf, leaf_machine),
                make_contract(non_leaf_call_id, op_non_leaf, non_leaf_machine),
            ],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: caller_vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: caller_insts,
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: ret_id,
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };
    let leaf_callee = SelectedFunction {
        contracts: Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: leaf_machine,
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: vec![],
                edges: vec![EdgeId::new(2).unwrap()],
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vec![],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        }]
        .into(),
    };
    let non_leaf_callee = SelectedFunction {
        contracts: Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: non_leaf_machine,
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: vec![op_inner],
                edges: vec![EdgeId::new(3).unwrap()],
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![make_contract(
                SelectedInstructionId(0),
                op_inner,
                external_machine,
            )],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vec![],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::CallUnit {
                    target: SelectedCallTarget::Machine(external_machine),
                },
                constraint: call_key,
                operands: vec![],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        operations: vec![op_inner],
                        ..Default::default()
                    },
                ),
            }],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(3).unwrap(),
            },
        }]
        .into(),
    };

    let mut funcs = vec![caller, leaf_callee, non_leaf_callee];
    super::inline_and_simplify(&mut funcs, &environment, |_| false).unwrap();

    assert_eq!(
        funcs[0].calls.len(),
        1,
        "small leaf callee must inline above general caller cap while non-leaf callee stays un-inlined"
    );
    assert_eq!(
        funcs[0].calls[0].call.target,
        NativeCallTarget::Machine(non_leaf_machine)
    );
}

#[test]
fn inlining_remaps_all_frame_load_and_store_local_slots() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let CallerAndCallee {
        caller, mut callee, ..
    } = caller_and_callee(&environment);
    let keys = environment.selected_keys();

    let callee_slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(12).unwrap(),
        place: semantic_vocabulary::PlaceId::new(7).unwrap(),
    };
    Arc::make_mut(&mut callee.contracts)
        .local_storage_slots
        .push(SelectedLocalStorageSlot {
            id: callee_slot,
            byte_size: 16,
            alignment: 16,
        });

    let store8_row = environment.constraint(keys.store8_frame.unwrap()).unwrap();
    let store32_row = environment.constraint(keys.store32_frame.unwrap()).unwrap();
    let load8_row = environment.constraint(keys.load8_frame.unwrap()).unwrap();
    let load64_row = environment.constraint(keys.load64_frame.unwrap()).unwrap();
    let pload128_row = environment
        .constraint(keys.packed_load_128_frame.unwrap())
        .unwrap();

    let gp_class = load64_row.operands[0].class;
    let vec_class = pload128_row.operands[0].class;
    let param_reg = callee.virtual_registers[0].id;
    let mut next_vreg = callee.virtual_registers.len() as u32;
    let mut alloc_vreg = |class, inst_id, operand| {
        let id = VirtualRegisterId(next_vreg);
        next_vreg += 1;
        callee.virtual_registers.push(VirtualRegister {
            id,
            scalar_type: i64_type(),
            class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_id,
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        id
    };

    let s8_id = SelectedInstructionId(50);
    let s8_scratch = alloc_vreg(gp_class, s8_id, 1);
    let s32_id = SelectedInstructionId(51);
    let s32_scratch = alloc_vreg(gp_class, s32_id, 1);
    let l8_id = SelectedInstructionId(52);
    let l8_dst = alloc_vreg(gp_class, l8_id, 0);
    let l64_id = SelectedInstructionId(53);
    let l64_dst = alloc_vreg(gp_class, l64_id, 0);
    let pl128_id = SelectedInstructionId(54);
    let pl128_dst = alloc_vreg(vec_class, pl128_id, 0);
    let pl128_scratch = alloc_vreg(gp_class, pl128_id, 1);

    let frame_slot = FrameStorageSlotId::Local(callee_slot);
    let extra = vec![
        crate::selected_rewrites::structural_rewrites::instruction_from_row(
            s8_id,
            SelectedInstructionKind::Store8Frame {
                slot: frame_slot,
                byte_offset: 0,
            },
            &[param_reg, s8_scratch],
            SelectedInstructionProvenance::default(),
            store8_row,
        )
        .unwrap(),
        crate::selected_rewrites::structural_rewrites::instruction_from_row(
            s32_id,
            SelectedInstructionKind::Store32Frame {
                slot: frame_slot,
                byte_offset: 4,
            },
            &[param_reg, s32_scratch],
            SelectedInstructionProvenance::default(),
            store32_row,
        )
        .unwrap(),
        crate::selected_rewrites::structural_rewrites::instruction_from_row(
            l8_id,
            SelectedInstructionKind::Load8Frame {
                slot: frame_slot,
                byte_offset: 0,
            },
            &[l8_dst],
            SelectedInstructionProvenance::default(),
            load8_row,
        )
        .unwrap(),
        crate::selected_rewrites::structural_rewrites::instruction_from_row(
            l64_id,
            SelectedInstructionKind::Load64Frame {
                slot: frame_slot,
                byte_offset: 8,
            },
            &[l64_dst],
            SelectedInstructionProvenance::default(),
            load64_row,
        )
        .unwrap(),
        crate::selected_rewrites::structural_rewrites::instruction_from_row(
            pl128_id,
            SelectedInstructionKind::PackedLoad128Frame {
                slot: frame_slot,
                byte_offset: 0,
            },
            &[pl128_dst, pl128_scratch],
            SelectedInstructionProvenance::default(),
            pload128_row,
        )
        .unwrap(),
    ];
    callee.blocks[0].instructions.splice(0..0, extra);
    selected_instructions::compaction::renumber_function(&mut callee);

    let mut functions = vec![caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();

    let inlined_caller = &functions[0];
    assert!(
        inlined_caller.calls.is_empty(),
        "callee with direct frame load/store instructions must inline cleanly"
    );
    let declared_slots: std::collections::HashSet<LocalStorageSlotId> = inlined_caller
        .local_storage_slots
        .iter()
        .map(|s| s.id)
        .collect();
    let mut remapped_frame_ops = 0usize;
    for inst in inlined_caller.instructions() {
        if let Some((FrameStorageSlotId::Local(slot), _, _)) =
            super::frame_slot_and_offset(&inst.kind)
        {
            assert_ne!(
                slot, callee_slot,
                "inlined frame instruction must not retain callee's original LocalStorageSlotId: {:?}",
                inst.kind
            );
            assert!(
                declared_slots.contains(&slot),
                "inlined frame instruction slot {slot:?} must exist in caller.local_storage_slots"
            );
            if !matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. }) {
                remapped_frame_ops += 1;
            }
        }
    }
    assert_eq!(
        remapped_frame_ops, 5,
        "all 5 direct frame load/store instructions must be remapped into caller"
    );
}

#[test]
fn merge_single_predecessor_blocks_refuses_fallthrough_self_loop_and_cycle() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let gp_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let cbr_row = environment.constraint(keys.conditional_branch).unwrap();
    let cmp_row = environment.constraint(keys.compare_i64_zero).unwrap();
    let ret_row = environment.constraint(keys.return_unit).unwrap();

    let jump_term = |inst_id: u32, target: u32, source: u64, edge: u64| SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(inst_id),
            kind: SelectedInstructionKind::Jump,
            constraint: keys.jump,
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            block: SelectedBlockId(target),
            source_target: BlockId::new(source).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    let cond_term = |inst_id: u32, taken: (u32, u64, u64), fallthrough: (u32, u64, u64)| {
        SelectedTerminator::ConditionalBranch {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(inst_id),
                kind: SelectedInstructionKind::ConditionalBranchNonZero,
                constraint: cbr_row.key,
                operands: Vec::new(),
                implicit_uses: cbr_row.implicit_uses.clone(),
                implicit_defs: cbr_row.implicit_defs.clone(),
                clobbers: cbr_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            when_nonzero: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(taken.2).unwrap()),
                block: SelectedBlockId(taken.0),
                source_target: BlockId::new(taken.1).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_zero: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(fallthrough.2).unwrap()),
                block: SelectedBlockId(fallthrough.0),
                source_target: BlockId::new(fallthrough.1).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        }
    };
    let cmp_inst = |inst_id: u32, reg: VirtualRegisterId| SelectedInstruction {
        id: SelectedInstructionId(inst_id),
        kind: SelectedInstructionKind::CompareI64Zero,
        constraint: cmp_row.key,
        operands: vec![SelectedOperand {
            operand: 0,
            virtual_register: reg,
            access: RegisterOperandAccess::Use,
            class: gp_class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }],
        implicit_uses: cmp_row.implicit_uses.clone(),
        implicit_defs: cmp_row.implicit_defs.clone(),
        clobbers: cmp_row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let ret_term = |inst_id: u32, edge: u64| SelectedTerminator::Return {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(inst_id),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: ret_row.key,
            operands: Vec::new(),
            implicit_uses: ret_row.implicit_uses.clone(),
            implicit_defs: ret_row.implicit_defs.clone(),
            clobbers: ret_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        psi_return_edge: EdgeId::new(edge).unwrap(),
    };
    let param = VirtualRegisterId(0);
    let make_function = |blocks: Vec<SelectedBlock>| SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: Vec::new(),
                edges: Vec::new(),
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![VirtualRegister {
                id: param,
                scalar_type: i64_type(),
                class: gp_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            }],
        }),
        entry_block: SelectedBlockId(0),
        blocks: blocks.into(),
    };

    // Case 1 (negative): b1 -> Jump b2, b2 -> CondBranch(taken: b3, fallthrough: b1).
    // Merging b2 into b1 would create a self-fallthrough (b1 -> b1).
    let mut self_loop = make_function(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: Vec::new(),
            terminator: jump_term(0, 1, 2, 1),
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: jump_term(1, 2, 3, 2),
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![cmp_inst(2, param)],
            terminator: cond_term(3, (3, 4, 3), (1, 2, 4)),
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term(4, 5),
        },
    ]);
    super::cfg_cleanup::merge_single_predecessor_blocks(&mut self_loop);
    assert_eq!(
        self_loop.blocks.len(),
        4,
        "merging b2 into b1 must be refused when it would create a self-fallthrough"
    );

    // Case 2 (negative): b1 -> Jump b2, b2 -> CondBranch(fallthrough: b3),
    // b3 -> CondBranch(fallthrough: b1). Merging b2 into b1 would create a cycle b1 -> b3 -> b1.
    let mut cycle = make_function(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: Vec::new(),
            terminator: jump_term(0, 1, 2, 1),
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: jump_term(1, 2, 3, 2),
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![cmp_inst(2, param)],
            terminator: cond_term(3, (4, 5, 3), (3, 4, 4)),
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![cmp_inst(4, param)],
            terminator: cond_term(5, (4, 5, 5), (1, 2, 6)),
        },
        SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term(6, 7),
        },
    ]);
    super::cfg_cleanup::merge_single_predecessor_blocks(&mut cycle);
    assert_eq!(
        cycle.blocks.len(),
        5,
        "merging b2 into b1 must be refused when it would create a fallthrough cycle b1 -> b3 -> b1"
    );

    // Case 3 (positive twin): break the fallthrough edge b3 -> b1 (b3 returns instead).
    // Now b0 -> Jump b1 -> Jump b2 -> CondBranch(fallthrough: b3) is acyclic and merges cleanly.
    let mut acyclic = make_function(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: Vec::new(),
            terminator: jump_term(0, 1, 2, 1),
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: jump_term(1, 2, 3, 2),
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![cmp_inst(2, param)],
            terminator: cond_term(3, (4, 5, 3), (3, 4, 4)),
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term(4, 5),
        },
        SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term(5, 6),
        },
    ]);
    super::cfg_cleanup::merge_single_predecessor_blocks(&mut acyclic);
    assert_eq!(
        acyclic.blocks.len(),
        3,
        "acyclic single-predecessor jump chain b0 -> b1 -> b2 must merge into entry block"
    );
    assert!(matches!(
        acyclic.blocks[0].terminator,
        SelectedTerminator::ConditionalBranch { ref when_zero, .. }
            if when_zero.block == SelectedBlockId(3)
    ));
}

#[test]
fn inlining_rewrites_byte_literal_image_address_and_preserves_original_owner() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let keys = environment.selected_keys();
    let img_addr_key = keys.byte_literal_image_address.unwrap();
    let img_addr_row = environment.constraint(img_addr_key).unwrap();
    let gp_class = img_addr_row.operands[0].class;

    let lit_op = OperationId::new(77).unwrap();
    let lit_place = semantic_vocabulary::PlaceId::new(3).unwrap();

    // Case 1: ByteLiteral in callee is rewritten to InlinedByteLiteral { owner: callee.machine }.
    let CallerAndCallee {
        caller, mut callee, ..
    } = caller_and_callee(&environment);
    let callee_machine = callee.machine;
    let addr_vreg = VirtualRegisterId(callee.virtual_registers.len() as u32);
    let addr_inst_id = SelectedInstructionId(90);
    callee.virtual_registers.push(VirtualRegister {
        id: addr_vreg,
        scalar_type: i64_type(),
        class: gp_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: addr_inst_id,
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    callee.blocks[0].instructions.insert(
        0,
        crate::selected_rewrites::structural_rewrites::instruction_from_row(
            addr_inst_id,
            SelectedInstructionKind::ImageAddress {
                reference: selected_instructions::SelectedImageAddressReference::ByteLiteral {
                    operation: lit_op,
                    place: lit_place,
                },
            },
            &[addr_vreg],
            SelectedInstructionProvenance::default(),
            img_addr_row,
        )
        .unwrap(),
    );

    let mut functions = vec![caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
    assert!(
        functions[0].calls.is_empty(),
        "small leaf callee with ByteLiteral ImageAddress must inline"
    );
    assert!(
        functions[0].instructions().any(|inst| matches!(
            inst.kind,
            SelectedInstructionKind::ImageAddress {
                reference: selected_instructions::SelectedImageAddressReference::InlinedByteLiteral {
                    owner,
                    operation,
                    place,
                },
            } if owner == callee_machine && operation == lit_op && place == lit_place
        )),
        "inlined ByteLiteral must carry callee.machine as its owner"
    );

    // Case 2: Already-inlined InlinedByteLiteral preserves its original owner across further inlining.
    let CallerAndCallee {
        caller: caller2,
        callee: mut callee2,
        ..
    } = caller_and_callee(&environment);
    let original_owner = MachineId::new(999).unwrap();
    let addr_vreg2 = VirtualRegisterId(callee2.virtual_registers.len() as u32);
    callee2.virtual_registers.push(VirtualRegister {
        id: addr_vreg2,
        scalar_type: i64_type(),
        class: gp_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: addr_inst_id,
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    callee2.blocks[0].instructions.insert(
        0,
        crate::selected_rewrites::structural_rewrites::instruction_from_row(
            addr_inst_id,
            SelectedInstructionKind::ImageAddress {
                reference:
                    selected_instructions::SelectedImageAddressReference::InlinedByteLiteral {
                        owner: original_owner,
                        operation: lit_op,
                        place: lit_place,
                    },
            },
            &[addr_vreg2],
            SelectedInstructionProvenance::default(),
            img_addr_row,
        )
        .unwrap(),
    );

    let mut functions2 = vec![caller2, callee2];
    inline_and_simplify(&mut functions2, &environment, |_| false).unwrap();
    assert!(functions2[0].calls.is_empty());
    assert!(
        functions2[0].instructions().any(|inst| matches!(
            inst.kind,
            SelectedInstructionKind::ImageAddress {
                reference: selected_instructions::SelectedImageAddressReference::InlinedByteLiteral {
                    owner,
                    operation,
                    place,
                },
            } if owner == original_owner && operation == lit_op && place == lit_place
        )),
        "nested inlining must preserve original ByteLiteral owner"
    );

    // Case 3: Non-ByteLiteral ImageAddress (e.g. RetainedEntryStorageStart) remains un-inlined.
    let CallerAndCallee {
        caller: caller3,
        callee: mut callee3,
        ..
    } = caller_and_callee(&environment);
    let addr_vreg3 = VirtualRegisterId(callee3.virtual_registers.len() as u32);
    callee3.virtual_registers.push(VirtualRegister {
        id: addr_vreg3,
        scalar_type: i64_type(),
        class: gp_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: addr_inst_id,
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    });
    callee3.blocks[0].instructions.insert(
        0,
        crate::selected_rewrites::structural_rewrites::instruction_from_row(
            addr_inst_id,
            SelectedInstructionKind::ImageAddress {
                reference:
                    selected_instructions::SelectedImageAddressReference::RetainedEntryStorageStart,
            },
            &[addr_vreg3],
            SelectedInstructionProvenance::default(),
            img_addr_row,
        )
        .unwrap(),
    );

    let mut functions3 = vec![caller3, callee3];
    inline_and_simplify(&mut functions3, &environment, |_| false).unwrap();
    assert_eq!(
        functions3[0].calls.len(),
        1,
        "non-ByteLiteral ImageAddress must stay un-inlined"
    );
}

#[test]
fn a_surviving_suspension_call_keeps_a_partially_inlined_helper() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee { caller, callee, .. } = caller_and_callee(&environment);
    let mut parked = caller.clone();
    parked.machine = MachineId::new(3).unwrap();
    parked.calls[0].call.suspension_crossing =
        Some(semantic_vocabulary::SuspensionCrossingId::new(4).unwrap());
    let mut functions = [caller, callee, parked];
    let candidates = inline_and_simplify(&mut functions, &environment, |_| false)
        .unwrap()
        .pruned_candidates;
    assert!(functions[0].calls.is_empty());
    assert_eq!(functions[2].calls.len(), 1);
    assert_eq!(candidates, [false; 3]);
}

#[test]
fn packed_literal_copy_discount_is_bounded_by_body_and_call_site_cost() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let mut callee = caller_and_callee(&environment).callee;
    // Only the instruction mix matters to the cost estimate. Count the
    // terminator, and charge actual operations even in a copy-heavy body.
    let address = callee.blocks[0].instructions[0].clone();
    let mut body = callee.blocks[1].clone();
    body.id = callee.entry_block;
    body.instructions = vec![address; 163];
    callee.blocks = vec![body].into();
    let fits = |f: &SelectedFunction, sites| {
        super::packed_literal_fits(f, super::total_instructions(f), sites)
    };
    assert!(!fits(&callee, 1));
    for inst in &mut callee.blocks[0].instructions[..35] {
        inst.kind = SelectedInstructionKind::CopyI64;
    }
    assert!(!fits(&callee, 16));
    callee.blocks[0].instructions[35].kind = SelectedInstructionKind::PackedCopy128Reg;
    assert!(fits(&callee, 16));
    assert!(!fits(&callee, 17));

    for inst in &mut callee.blocks[0].instructions {
        inst.kind = SelectedInstructionKind::CopyI64;
    }
    assert!(fits(&callee, 24));
    assert!(!fits(&callee, 25));
    assert!(!fits(&callee, usize::MAX));
    let extra = caller_and_callee(&environment).callee.blocks[1].clone();
    callee.blocks = vec![callee.blocks[0].clone(), extra].into();
    assert!(!fits(&callee, 1));
}

// A chain of packed adds reads a constant vector and writes the final
// result through the parameter. Copies of temporary addresses model the
// argument transfers left by nested SIMD wrappers.
fn packed_literal_chain(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    additions: usize,
) -> CallerAndCallee {
    packed_literal_chain_with_copies(environment, additions, 1)
}

fn packed_literal_chain_with_copies(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    additions: usize,
    copies: usize,
) -> CallerAndCallee {
    use crate::selected_rewrites::structural_rewrites::instruction_from_row;
    use selected_instructions::SelectedImageAddressReference;
    let mut pair = caller_and_callee(environment);
    let callee = &mut pair.callee;
    let keys = environment.selected_keys();
    let parameter = VirtualRegisterId(0);
    let operation = callee.provenance.operations[0];
    let place = semantic_vocabulary::PlaceId::new(1).unwrap();
    let slot = LocalStorageSlotId::Structural { operation, place };
    callee.local_storage_slots[0] = SelectedLocalStorageSlot {
        id: slot,
        byte_size: 16,
        alignment: 16,
    };
    let mut block = callee.blocks[1].clone();
    block.id = callee.entry_block;
    block.origin = callee.blocks[0].origin;
    let address_register = callee.virtual_registers.pop().unwrap();
    let mut address = |body: &mut SelectedBlock, kind, key, inputs: &[VirtualRegisterId]| {
        let instruction = SelectedInstructionId(body.instructions.len() as u32);
        let id = VirtualRegisterId(callee.virtual_registers.len() as u32);
        let mut register = address_register.clone();
        register.id = id;
        register.origin = VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand: inputs.len() as u16,
        };
        callee.virtual_registers.push(register);
        let mut operands = inputs.to_vec();
        operands.push(id);
        body.instructions.push(
            instruction_from_row(
                instruction,
                kind,
                &operands,
                SelectedInstructionProvenance::default(),
                environment.constraint(key).unwrap(),
            )
            .unwrap(),
        );
        id
    };
    let temporary = address(
        &mut block,
        SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 0,
        },
        keys.frame_address.unwrap(),
        &[],
    );
    let literal = address(
        &mut block,
        SelectedInstructionKind::ImageAddress {
            reference: SelectedImageAddressReference::ByteLiteral { operation, place },
        },
        keys.byte_literal_image_address.unwrap(),
        &[],
    );
    let mut source = parameter;
    for index in 0..additions {
        let destination = if index + 1 == additions {
            parameter
        } else {
            temporary
        };
        let inputs = [source, literal, destination].map(|pointer| {
            (0..copies).fold(pointer, |pointer, _| {
                address(
                    &mut block,
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    &[pointer],
                )
            })
        });
        block.instructions.push(
            instruction_from_row(
                SelectedInstructionId(block.instructions.len() as u32),
                SelectedInstructionKind::PackedAddI16x8,
                &inputs,
                SelectedInstructionProvenance::default(),
                environment
                    .constraint(keys.packed_add_i16x8.unwrap())
                    .unwrap(),
            )
            .unwrap(),
        );
        source = destination;
    }
    super::terminator_instruction_mut(&mut block.terminator).id =
        SelectedInstructionId(block.instructions.len() as u32);
    callee.blocks = vec![block].into();
    pair
}

#[test]
fn inlines_large_packed_literal_leaf_when_promotion_removes_address_transfers() {
    for target in [NativeTarget::windows_x64(), NativeTarget::linux_arm64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let CallerAndCallee { caller, callee, .. } = packed_literal_chain(&environment, 68);
        let instructions = super::total_instructions(&callee);
        assert!(instructions > super::SMALL_LEAF_CALLEE_INSTRUCTIONS);
        let mut functions = [caller, callee.clone()];
        inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
        assert!(functions[0].calls.is_empty());
        assert_eq!(functions[1], callee);
        assert!(functions[0].instructions().any(|instruction| matches!(
            instruction.kind,
            SelectedInstructionKind::ImageAddress {
                reference: selected_instructions::SelectedImageAddressReference::InlinedByteLiteral { owner, .. },
            } if owner == callee.machine
        )));
    }
}

#[test]
fn packed_literal_leaf_still_pays_for_live_operations_and_repeated_expansion() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee { caller, callee, .. } = packed_literal_chain(&environment, 140);
    let mut functions = [caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
    assert_eq!(functions[0].calls.len(), 1);

    let callee = packed_literal_chain(&environment, 68).callee;
    let fits = |sites| {
        super::CalleeCost::new(sites)
            .footprint(&callee, &environment)
            .unwrap()
            .fits_simd_budget
    };
    assert!(fits(9));
    assert!(!fits(32));
}

#[test]
fn three_sites_inline_a_large_packed_leaf_under_both_policies() {
    for target in [NativeTarget::windows_x64(), NativeTarget::linux_arm64()] {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let CallerAndCallee { caller, callee, .. } =
            packed_literal_chain_with_copies(&environment, 68, 5);
        assert!(super::total_instructions(&callee) * 2 > super::SIMD_LEAF_MAX_GROWTH);
        for explicit in [false, true] {
            let mut second = caller.clone();
            second.machine = MachineId::new(3).unwrap();
            let mut third = caller.clone();
            third.machine = MachineId::new(4).unwrap();
            let mut functions = [caller.clone(), callee.clone(), second, third];
            let outcome = super::baseline_simd::inline_with_policy(
                &mut functions,
                &environment,
                |_| false,
                explicit,
            )
            .unwrap();
            assert_eq!(outcome.inlined_callees.len(), 3);
            assert!(functions.iter().all(|function| function.calls.is_empty()));
            assert_eq!(functions[1], callee);
        }
    }
}

#[test]
fn oversized_scalar_leaf_stays_out_of_line() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let CallerAndCallee {
        caller, mut callee, ..
    } = caller_and_callee(&environment);
    let address = callee.blocks[0].instructions[0].clone();
    callee.blocks[0]
        .instructions
        .resize(super::MAX_INLINED_CALLEE_INSTRUCTIONS, address);
    assert!(
        super::CalleeCost::new(1)
            .footprint(&callee, &environment)
            .is_none()
    );
    let mut functions = [caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
    assert_eq!(functions[0].calls.len(), 1);
}

#[test]
fn packed_leaf_with_mixed_storage_uses_promoted_cost() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let CallerAndCallee {
        mut caller,
        mut callee,
        caller_op,
        ..
    } = packed_literal_chain(&environment, 68);
    callee.local_storage_slots.push(SelectedLocalStorageSlot {
        id: LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        },
        byte_size: 8,
        alignment: 8,
    });
    let mut entry = caller_and_callee(&environment).callee.blocks[0].clone();
    entry.instructions.clear();
    callee.blocks[0].id = SelectedBlockId(1);
    callee.blocks[0].origin = SelectedBlockOrigin::Source(BlockId::new(2).unwrap());
    callee.blocks = vec![entry, callee.blocks[0].clone()].into();
    selected_instructions::compaction::renumber_function(&mut callee);
    let footprint = super::CalleeCost::new(2)
        .footprint(&callee, &environment)
        .unwrap();
    assert!(footprint.fits_simd_budget);
    assert!(footprint.local_bytes < super::local_bytes(&callee));
    // Only eight bytes remain in the caller. Charging the raw 24 bytes would
    // refuse this site before the temporary vector disappears.
    caller.local_storage_slots.push(SelectedLocalStorageSlot {
        id: LocalStorageSlotId::Boundary {
            operation: caller_op,
        },
        byte_size: (super::MAX_CALLER_LOCAL_BYTES_AFTER_INLINE - 8) as u32,
        alignment: 8,
    });
    let mut functions = [caller, callee];
    inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
    assert!(functions[0].calls.is_empty());
}

#[test]
fn packed_literal_setup_credit_requires_copies_and_stays_bounded() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let mut callee = caller_and_callee(&environment).callee;
    let address = callee.blocks[0].instructions[0].clone();
    let mut body = callee.blocks[1].clone();
    body.id = callee.entry_block;
    body.instructions = vec![address; 127];
    callee.blocks = vec![body].into();
    let fits = |f: &SelectedFunction, sites| {
        super::packed_literal_fits(f, super::total_instructions(f), sites)
    };
    assert!(!fits(&callee, 17));
    for inst in &mut callee.blocks[0].instructions[..52] {
        inst.kind = SelectedInstructionKind::CopyI64;
    }
    for inst in &mut callee.blocks[0].instructions[52..57] {
        inst.kind = SelectedInstructionKind::PackedMaterializeZero;
    }
    for inst in &mut callee.blocks[0].instructions[73..] {
        inst.kind = SelectedInstructionKind::PackedMulI16x8;
    }
    // 128 instructions minus 52 copies and at most 21 setup instructions.
    assert!(fits(&callee, 37));
    assert!(!fits(&callee, 38));
    for inst in &mut callee.blocks[0].instructions[..64] {
        inst.kind = SelectedInstructionKind::CopyI64;
    }
    for inst in &mut callee.blocks[0].instructions[73..] {
        inst.kind = SelectedInstructionKind::PackedMaterializeZero;
    }
    // Even with every instruction discounted the minimum cost is 43.
    assert!(fits(&callee, 47));
    assert!(!fits(&callee, 48));
    let extra = callee.blocks[0].instructions[0].clone();
    callee.blocks[0].instructions.push(extra);
    assert!(!fits(&callee, 32));
}

#[test]
fn inline_and_simplify_records_inlined_callee_and_preserves_callee_provenance() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let CallerAndCallee {
        caller, mut callee, ..
    } = caller_and_callee(&environment);
    let caller_machine = caller.machine;
    let callee_machine = callee.machine;
    let CallSiteOwner::Operation(call_operation) = caller.calls[0].owner else {
        panic!("expected operation call owner");
    };
    let callee_obligation = semantic_vocabulary::ObligationId::new(19).unwrap();
    callee.blocks[0].instructions[0]
        .provenance
        .obligations
        .push(callee_obligation);

    let mut functions = [caller, callee];
    let outcome = inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
    assert_eq!(outcome.pruned_candidates, [false, true]);
    assert_eq!(
        outcome.inlined_callees,
        vec![selected_instructions::InlinedCalleeRecord {
            callee: callee_machine,
            caller: caller_machine,
            call_operation,
        }]
    );
    assert!(
        functions[0]
            .instructions_and_terminators()
            .any(|instruction| instruction.provenance.inlined_machine() == Some(callee_machine)),
        "expected cloned callee instructions to retain inlined_machine provenance"
    );
    assert!(
        functions[0]
            .instructions_and_terminators()
            .any(|instruction| {
                instruction.provenance.inlined_call_chain()
                    == [selected_instructions::InlinedCalleeRecord {
                        callee: callee_machine,
                        caller: caller_machine,
                        call_operation,
                    }]
            }),
        "expected cloned callee instructions to retain inlined_call_chain provenance"
    );
    assert!(
        functions[0]
            .instructions_and_terminators()
            .any(|instruction| {
                instruction
                    .provenance
                    .inlined_obligations()
                    .contains(&(callee_machine, callee_obligation))
            }),
        "expected cloned callee obligations to survive in inlined_obligations"
    );
}

#[test]
fn independent_callers_share_the_final_callee_and_publish_in_traversal_order() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let CallerAndCallee { caller, callee, .. } = caller_and_callee(&environment);
    let mut second = caller.clone();
    second.machine = MachineId::new(900).unwrap();
    let expected = [second.machine, caller.machine];
    let run = |workers| {
        worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let mut functions = [second.clone(), callee.clone(), caller.clone()];
                let outcome = inline_and_simplify(&mut functions, &environment, |_| false).unwrap();
                assert_eq!(outcome.pruned_candidates, [false, true, false]);
                assert_eq!(
                    outcome
                        .inlined_callees
                        .iter()
                        .map(|site| site.caller)
                        .collect::<Vec<_>>(),
                    expected
                );
                (functions, outcome.inlined_callees)
            })
    };
    assert_eq!(run(1), run(4));
}
