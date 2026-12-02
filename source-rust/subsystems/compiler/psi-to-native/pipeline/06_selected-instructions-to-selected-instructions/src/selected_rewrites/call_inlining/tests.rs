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
                    provenance: SelectedInstructionProvenance {
                        operations: vec![caller_op],
                        ..Default::default()
                    },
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
                    provenance: SelectedInstructionProvenance {
                        operations: vec![callee_op],
                        ..Default::default()
                    },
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
                        provenance: SelectedInstructionProvenance {
                            edges: vec![EdgeId::new(201).unwrap()],
                            ..Default::default()
                        },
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
    assert_eq!(with_binding[0].calls.as_slice(), caller.calls.as_slice());
    let SelectedTerminator::Jump { successor, .. } = &with_binding[1].blocks[0].terminator else {
        panic!("callee lost its branch")
    };
    assert_eq!(successor.bindings, [binding]);
    assert_eq!(successor.role, SelectedSuccessorRole::Semantic);

    // A call that passes an argument on the stack stays a call: inlining
    // would remove it but leave the outgoing slot, which frame layout
    // refuses in a function without calls.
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
    assert_eq!(stack_passed[0].calls.as_slice(), caller.calls.as_slice());
    assert_eq!(stack_passed[0].outgoing_arguments.len(), 1);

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
    assert_eq!(inlined_caller.blocks.len(), 2);
    assert_eq!(
        inlined_caller.blocks[0].origin,
        SelectedBlockOrigin::Source(caller_b0)
    );
    assert_eq!(
        inlined_caller.blocks[1].origin,
        SelectedBlockOrigin::Source(caller_b1)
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
