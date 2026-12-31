// Support test suite for `call_inlining`: exercises acyclic inlining, tail-call
// demotion, provenance splitting, stack-slot remapping, CFG cleanup, and the
// independent `copied_calls` witness verifier.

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
use target_vocabulary::{
    AbstractCallTarget, CallSiteOwner, LegalizedScalarCall, NativeCallOrigin, TerminalPsiProvenance,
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
                .filter(|operand| operand.access == RegisterOperandAccess::Use)
                .count()
                == 1
                && row
                    .operands
                    .iter()
                    .filter(|operand| operand.access == RegisterOperandAccess::Def)
                    .count()
                    == 1
        })
        .unwrap();
    let argument_view = call_row
        .operands
        .iter()
        .find(|operand| operand.access == RegisterOperandAccess::Use)
        .unwrap()
        .fixed_view
        .unwrap();
    let ret_view = call_row
        .operands
        .iter()
        .find(|operand| operand.access == RegisterOperandAccess::Def)
        .unwrap()
        .fixed_view
        .unwrap();

    let caller_argument = VirtualRegisterId(0);
    let caller_ret = VirtualRegisterId(1);
    let call_id = SelectedInstructionId(0);
    let caller = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine: caller_machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: std::sync::Arc::from([caller_op]),
                edges: std::sync::Arc::from([caller_ret_edge, EdgeId::new(101).unwrap()]),
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: vec![SelectedCallContract {
                instruction: call_id,
                owner: CallSiteOwner::Operation(caller_op),
                call: std::sync::Arc::new(LegalizedScalarCall {
                    suspension_crossing: None,
                    source: NativeCallOrigin::Authored,
                    target: AbstractCallTarget::Machine(callee_machine),
                    arguments: std::sync::Arc::from([]),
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
                    descriptor_origins: std::sync::Arc::from([]),
                    access_bindings: std::sync::Arc::from([]),
                    claim_transfers: std::sync::Arc::from([]),
                    requirement_obligations: std::sync::Arc::from([]),
                    crash_continuations: std::sync::Arc::from([]),
                }),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: std::sync::Arc::from([]),
                inline_path: Default::default(),
            }],
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: caller_argument,
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(argument_view),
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
                    operands: (vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: caller_argument,
                            access: RegisterOperandAccess::Use,
                            class: gp_class,
                            fixed_view: Some(argument_view),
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
                    ])
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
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
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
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
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: caller_ret,
                            access: RegisterOperandAccess::Use,
                            class: gp_class,
                            fixed_view: Some(ret_view),
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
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
    let callee_parameter = VirtualRegisterId(0);
    let callee_address = VirtualRegisterId(1);
    let callee = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine: callee_machine,
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: std::sync::Arc::from([callee_op]),
                edges: std::sync::Arc::from([callee_ret_edge]),
            },
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: vec![SelectedLocalStorageSlot {
                id: callee_slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(callee_slot),
            }],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: callee_parameter,
                    scalar_type: i64_type(),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(10).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(argument_view),
                },
                VirtualRegister {
                    id: callee_address,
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
                        slot: FrameStorageSlotId::Local(callee_slot).into(),
                        byte_offset: 0,
                    },
                    constraint: keys.copy_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: callee_address,
                        access: RegisterOperandAccess::Def,
                        class: gp_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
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
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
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
                        operands: (vec![SelectedOperand {
                            operand: 0,
                            virtual_register: callee_parameter,
                            access: RegisterOperandAccess::Use,
                            class: gp_class,
                            fixed_view: Some(ret_view),
                            tied_to: None,
                            early_clobber: false,
                        }])
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: callee_ret_edge,
                },
            },
        ]
        .into(),
    };

    CallerAndCallee { caller, callee }
}
