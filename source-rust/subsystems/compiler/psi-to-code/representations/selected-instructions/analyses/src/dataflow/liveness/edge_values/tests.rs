// Unit tests for `edge_values` transport validation, operation-block lineage, and borrowed case-pointer edge uses.

use super::*;
use operation_evidence::provenance::WorkSettlement;
use selected_instructions::{
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance,
};
use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId};

fn function() -> SelectedFunction {
    let source = BlockId::new(1).unwrap();
    let operation = OperationId::new(2).unwrap();
    let returned = EdgeId::new(3).unwrap();
    let instruction = |id, kind| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: register_model::RegisterConstraintKey {
            family: register_model::RegisterConstraintFamily::Instruction,
            variant: 0,
        },
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![operation],
                ..Default::default()
            },
        ),
    };
    let successor = |block| SelectedSuccessor {
        role: SelectedSuccessorRole::OperationContinuation { operation },
        psi_edge: None,
        block: SelectedBlockId(block),
        source_target: source,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            payloads: Default::default(),
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: std::sync::Arc::from([operation]),
                edges: std::sync::Arc::from([returned]),
            },
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: Vec::new(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(source),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: instruction(0, SelectedInstructionKind::Jump),
                    successor: successor(1),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Operation { source, operation },
                instructions: Vec::new(),
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: instruction(1, SelectedInstructionKind::ConditionalBranchNonZero),
                    when_nonzero: successor(1),
                    when_zero: successor(2),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Operation { source, operation },
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: instruction(2, SelectedInstructionKind::ReturnUnit),
                    psi_return_edge: returned,
                },
            },
        ]
        .into(),
    }
}

#[test]
fn operation_trap_has_no_successor_and_rejects_forged_lineage() {
    let mut original = function();
    let operation = OperationId::new(2).unwrap();
    let mut instruction =
        selected_instructions::terminator_instruction(&original.blocks[2].terminator).clone();
    instruction.kind = SelectedInstructionKind::Crash;
    original.blocks[2].terminator = SelectedTerminator::OperationTrap {
        instruction,
        operation,
    };
    validate_transports(0, &original).unwrap();
    let liveness = super::super::compute::compute_function(0, &original).unwrap();
    assert!(liveness.blocks[2].successors.is_empty());
    for fault in 0..5 {
        let mut changed = original.clone();
        let SelectedTerminator::OperationTrap {
            instruction,
            operation,
        } = &mut changed.blocks[2].terminator
        else {
            panic!("trap");
        };
        match fault {
            0 => *operation = OperationId::new(9).unwrap(),
            1 => instruction.provenance.push_edge(EdgeId::new(3).unwrap()),
            2 => instruction.provenance.clear_operations(),
            3 => instruction.kind = SelectedInstructionKind::ReturnUnit,
            _ => instruction.provenance.push_work(WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(*operation),
                units: 1,
            }),
        }
        assert!(validate_transports(0, &changed).is_err());
    }
}

#[test]
fn operation_loop_liveness_retains_physical_edges_without_semantic_transfers() {
    let function = function();
    validate_transports(0, &function).unwrap();
    let liveness = super::super::compute::compute_function(0, &function).unwrap();
    assert_eq!(liveness.blocks.len(), 3);
    assert_eq!(
        liveness
            .blocks
            .iter()
            .map(|block| block.successors.len())
            .sum::<usize>(),
        3
    );
    assert!(
        liveness
            .blocks
            .iter()
            .flat_map(|block| &block.successors)
            .all(|edge| edge.psi_edge.is_none())
    );
}

#[test]
fn operation_control_rejects_semantic_authority_and_changed_owners() {
    let original = function();
    validate_transports(0, &original).unwrap();
    let changed = |edit: &dyn Fn(&mut SelectedFunction)| {
        let mut candidate = original.clone();
        edit(&mut candidate);
        assert!(validate_transports(0, &candidate).is_err());
    };
    changed(&|function| function.blocks[1].id = function.entry_block);
    changed(&|function| {
        selected_instructions::terminator_successors_mut(&mut function.blocks[0].terminator)[0]
            .psi_edge = EdgeId::new(3)
    });
    changed(&|function| {
        selected_instructions::terminator_successors_mut(&mut function.blocks[0].terminator)[0]
            .role = SelectedSuccessorRole::Semantic
    });
    changed(&|function| {
        selected_instructions::terminator_instruction_mut(&mut function.blocks[0].terminator)
            .provenance
            .clear_operations()
    });
    changed(&|function| {
        selected_instructions::terminator_instruction_mut(&mut function.blocks[0].terminator)
            .provenance
            .push_edge(EdgeId::new(3).unwrap())
    });
    changed(&|function| {
        selected_instructions::terminator_successors_mut(&mut function.blocks[0].terminator)[0]
            .work
            .push(WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(
                    OperationId::new(2).unwrap(),
                ),
                units: 1,
            })
    });
    changed(&|function| {
        function.blocks[1].origin = SelectedBlockOrigin::Operation {
            source: BlockId::new(1).unwrap(),
            operation: OperationId::new(9).unwrap(),
        }
    });
    changed(&|function| {
        function.blocks[1].origin = SelectedBlockOrigin::Source(BlockId::new(1).unwrap())
    });
    changed(&|function| {
        selected_instructions::terminator_successors_mut(&mut function.blocks[1].terminator)[0]
            .block = SelectedBlockId(0)
    });
    changed(&|function| function.entry_block = SelectedBlockId(1));
}

#[test]
fn edge_use_and_single_occurrence_checks_cover_borrowed_case_pointer() {
    use selected_instructions::{
        SelectedCaseDispatchSource, SelectedOperand, SelectedStructuralCaseEdge,
    };

    let target = VirtualRegisterId(7);
    let other = VirtualRegisterId(8);
    let mut base = function();
    base.blocks[0].instructions.push(SelectedInstruction {
        id: SelectedInstructionId(99),
        kind: SelectedInstructionKind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::unsigned(0),
        },
        constraint: register_model::RegisterConstraintKey {
            family: register_model::RegisterConstraintFamily::Instruction,
            variant: 0,
        },
        operands: (vec![SelectedOperand {
            operand: 0,
            virtual_register: target,
            class: register_model::RegisterClassId(0),
            access: register_model::RegisterOperandAccess::Def,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: Default::default(),
    });

    // Positive control: only the single defining instruction mentions `target`.
    assert!(!has_edge_use(&base, target));
    assert!(crate::rewriting::register_occurs_once(&base, target));

    // Borrowed structural-case dispatch pointer adds a second occurrence and counts as an edge use.
    let mut with_borrowed_case = base;
    selected_instructions::terminator_successors_mut(
        &mut with_borrowed_case.blocks[0].terminator,
    )[0]
    .structural_case = Some(SelectedStructuralCaseEdge {
        source: SelectedCaseDispatchSource::Borrowed {
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
            pointer: target,
            byte_size: 16,
        },
        case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
        case_tag: 0,
        payloads: Vec::new(),
        cleanup_actions: Vec::new(),
    });
    assert!(has_edge_use(&with_borrowed_case, target));
    assert!(!has_edge_use(&with_borrowed_case, other));
    assert!(!crate::rewriting::register_occurs_once(
        &with_borrowed_case,
        target
    ));
}

#[test]
fn validate_transports_admits_matching_spill_reloads_of_borrowed_case_pointer_only() {
    use register_model::{
        RegisterClassId, RegisterConstraintFamily, RegisterConstraintKey, RegisterOperandAccess,
    };
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockOrigin,
        SelectedCaseDispatchSource, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedOperand, SelectedStructuralCaseEdge, SelectedSuccessor,
        SelectedSuccessorRole, SelectedTerminator, VirtualRegister, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, PlaceId, ScalarType, StructuralCaseId,
    };

    let gp_class = RegisterClassId(0);
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let place = PlaceId::new(1).unwrap();
    let psi_edge = EdgeId::new(5).unwrap();
    let target_block = BlockId::new(2).unwrap();
    let spill_a = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(0),
    };
    let spill_b = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(1),
    };
    let key = RegisterConstraintKey {
        family: RegisterConstraintFamily::Instruction,
        variant: 0,
    };
    let make_case = |pointer: VirtualRegisterId| SelectedStructuralCaseEdge {
        source: SelectedCaseDispatchSource::Borrowed {
            place,
            pointer,
            byte_size: 16,
        },
        case: StructuralCaseId::new(1).unwrap(),
        case_tag: 0,
        payloads: Vec::new(),
        cleanup_actions: Vec::new(),
    };
    let build = |dest_slot: LocalStorageSlotId, store_before_reload: bool| {
        let mut func = function();
        func.virtual_registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: u64_ty,
                class: gp_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(0),
                    place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: u64_ty,
                class: gp_class,
                origin: VirtualRegisterOrigin::AbiTransport {
                    instruction: SelectedInstructionId(1),
                    place,
                    byte_offset: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let mut edge_insts = Vec::new();
        if store_before_reload {
            edge_insts.push(SelectedInstruction {
                id: SelectedInstructionId(9),
                kind: SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(dest_slot).into(),
                    byte_offset: 0,
                },
                constraint: key,
                operands: vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Use,
                    class: gp_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }]
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: Default::default(),
            });
        }
        edge_insts.push(SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(dest_slot).into(),
                byte_offset: 0,
            },
            constraint: key,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(1),
                access: RegisterOperandAccess::Def,
                class: gp_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }]
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: Default::default(),
        });
        func.blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::Load64Frame {
                        slot: FrameStorageSlotId::Local(spill_a).into(),
                        byte_offset: 0,
                    },
                    constraint: key,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Def,
                        class: gp_class,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }]
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: Default::default(),
                }],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::Jump,
                        constraint: key,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: Default::default(),
                    },
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(1),
                        psi_edge: Some(psi_edge),
                        source_target: target_block,
                        role: SelectedSuccessorRole::Semantic,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: Some(make_case(VirtualRegisterId(0))),
                        work: Vec::new(),
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: psi_edge,
                    target: target_block,
                },
                instructions: edge_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::Jump,
                        constraint: key,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: Default::default(),
                    },
                    successor: SelectedSuccessor {
                        block: SelectedBlockId(2),
                        psi_edge: Some(psi_edge),
                        source_target: target_block,
                        role: SelectedSuccessorRole::EdgeTransferContinuation,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: Some(make_case(VirtualRegisterId(1))),
                        work: Vec::new(),
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(target_block),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: key,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: Default::default(),
                    },
                    psi_return_edge: EdgeId::new(6).unwrap(),
                },
            },
        ]
        .into();
        func
    };

    assert!(validate_transports(0, &build(spill_a, false)).is_ok());
    assert!(validate_transports(0, &build(spill_b, false)).is_err());
    assert!(validate_transports(0, &build(spill_a, true)).is_err());
}

#[test]
fn case_payload_observed_source_unwraps_bits_to_float64_and_rejects_mismatches() {
    use register_model::{RegisterClassId, RegisterConstraintFamily, RegisterConstraintKey};
    use selected_instructions::SelectedInstructionProvenance;
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedOperand, SelectedSuccessor, SelectedSuccessorRole,
        SelectedTerminator, VirtualRegister, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IeeeFloatFormat, IntegerSign, IntegerType, PlaceId, ScalarType,
    };

    let gp_class = RegisterClassId(0);
    let fp_class = RegisterClassId(1);
    let psi_edge = EdgeId::new(7).unwrap();
    let target_block = BlockId::new(2).unwrap();
    let place = PlaceId::new(3).unwrap();
    let address_register = VirtualRegisterId(0);
    let loaded_register = VirtualRegisterId(1);
    let float_register = VirtualRegisterId(2);
    let load_inst_id = SelectedInstructionId(0);
    let conv_inst_id = SelectedInstructionId(1);
    let constraint = RegisterConstraintKey {
        family: RegisterConstraintFamily::Instruction,
        variant: 0,
    };
    let mut edge_provenance = SelectedInstructionProvenance::default();
    edge_provenance.push_edge(psi_edge);

    let mut base = function();
    base.virtual_registers = vec![
        VirtualRegister {
            id: address_register,
            scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
            class: gp_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: loaded_register,
            scalar_type: ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            class: gp_class,
            origin: VirtualRegisterOrigin::StructuralObservation {
                instruction: load_inst_id,
                place,
                byte_offset: 8,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: float_register,
            scalar_type: ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            class: fp_class,
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: conv_inst_id,
                place,
                byte_offset: 8,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let successor = SelectedSuccessor {
        block: SelectedBlockId(2),
        source_target: target_block,
        psi_edge: Some(psi_edge),
        role: SelectedSuccessorRole::EdgeTransferContinuation,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    base.blocks = vec![SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::EdgeTransfer {
            edge: psi_edge,
            target: target_block,
        },
        instructions: vec![
            SelectedInstruction {
                id: load_inst_id,
                kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
                constraint,
                operands: (vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: address_register,
                        class: gp_class,
                        access: register_model::RegisterOperandAccess::Use,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: loaded_register,
                        class: gp_class,
                        access: register_model::RegisterOperandAccess::Def,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: edge_provenance.clone(),
            },
            SelectedInstruction {
                id: conv_inst_id,
                kind: SelectedInstructionKind::BitsToFloat64,
                constraint,
                operands: (vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: loaded_register,
                        class: gp_class,
                        access: register_model::RegisterOperandAccess::Use,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: float_register,
                        class: fp_class,
                        access: register_model::RegisterOperandAccess::Def,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ])
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: edge_provenance,
            },
        ],
        terminator: SelectedTerminator::Jump {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::Jump,
                constraint,
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: Default::default(),
            },
            successor: successor.clone(),
        },
    }]
    .into();

    // Positive: valid Load64 -> BitsToFloat64 unwraps to the underlying StructuralObservation.
    let index = FunctionIndex::new(&base);
    let observed = super::case_payload::observed_source(
        &index,
        &successor,
        index.unique_register(float_register).unwrap(),
    );
    assert_eq!(observed.map(|register| register.id), Some(loaded_register));

    // Negative 1 (fail-closed): mismatched load width (Load32 feeding BitsToFloat64) is refused.
    let mut wrong_width = base.clone();
    wrong_width.blocks[0].instructions[0].kind = SelectedInstructionKind::Load32 { byte_offset: 8 };
    let wrong_width_index = FunctionIndex::new(&wrong_width);
    assert!(
        super::case_payload::observed_source(
            &wrong_width_index,
            &successor,
            wrong_width_index.unique_register(float_register).unwrap(),
        )
        .is_none()
    );

    // Negative 2 (fail-closed): same-class BitsToFloat64 (no cross-class transfer) is refused.
    let mut same_class = base;
    same_class.virtual_registers[2].class = gp_class;
    same_class.blocks[0].instructions[1].operands[1].class = gp_class;
    let same_class_index = FunctionIndex::new(&same_class);
    assert!(
        super::case_payload::observed_source(
            &same_class_index,
            &successor,
            same_class_index.unique_register(float_register).unwrap(),
        )
        .is_none()
    );
}

#[test]
fn architectural_unit_permutations_preserve_loop_flow_and_ranges() {
    use crate::liveness::compute;
    use register_model::RegisterUnitId;
    use selected_instructions::terminator_instruction_mut;

    let boundaries = [63, 64, 65, 127, 128, 129, 163, 164, 169, 255, 256, 257];
    for used in boundaries.map(RegisterUnitId) {
        for killed in boundaries.map(RegisterUnitId) {
            if used == killed {
                continue;
            }
            let mut selected = function();
            let entry = terminator_instruction_mut(&mut selected.blocks[0].terminator);
            entry.implicit_defs.push(killed);
            let exit = terminator_instruction_mut(&mut selected.blocks[2].terminator);
            exit.implicit_uses.extend([used, killed, used]);

            let inline = used.0 < 256 && killed.0 < 256;
            let (uses, upward, _, _, high, _) = selected.blocks.block_unit_masks(2).unwrap();
            assert_eq!(high, !inline);
            assert_eq!(uses, upward);
            assert_eq!(uses.contains(usize::from(used.0)), used.0 < 256);
            let flow = compute::compute_function_flow_compact(0, &selected).unwrap();
            assert_eq!(flow.can_use_unit_masks, inline);
            let mut both = [used, killed];
            both.sort_unstable();
            if flow.can_use_unit_masks {
                assert_eq!(
                    flow.blocks[0]
                        .unit_entry_mask
                        .iter_ones()
                        .map(register_model::RegisterUnitId)
                        .collect::<Vec<_>>(),
                    [used]
                );
                assert_eq!(
                    flow.blocks[0]
                        .unit_exit_mask
                        .iter_ones()
                        .map(register_model::RegisterUnitId)
                        .collect::<Vec<_>>(),
                    both
                );
                assert_eq!(
                    flow.blocks[1]
                        .unit_entry_mask
                        .iter_ones()
                        .map(register_model::RegisterUnitId)
                        .collect::<Vec<_>>(),
                    both
                );
            } else {
                assert_eq!(flow.block_unit_entry(0), [used]);
                assert_eq!(flow.block_unit_exit(0), both);
                assert_eq!(flow.block_unit_entry(1), both);
            }
            let filtered =
                compute::compute_function_units_filtered(0, &selected, &[used], &[true; 3])
                    .unwrap();
            assert_eq!(filtered.blocks[1].instructions[0].unit_live_out, [used]);
            assert_eq!(filtered.blocks[0].instructions[0].unit_live_in, [used]);

            let live = compute::compute_function(0, &selected).unwrap();
            let mut lr_scratch = crate::live_ranges::compute::LiveRangesScratch::default();
            let full = crate::live_ranges::compute::compute_function(
                0,
                &selected,
                &live,
                None,
                &mut lr_scratch,
            )
            .unwrap();
            let compact =
                crate::live_ranges::compute::compute_function_from_flow(0, &selected, &flow, None)
                    .unwrap();
            assert_eq!(
                full.architectural_units.len(),
                compact.architectural_units.len()
            );
            for (left, right) in full
                .architectural_units
                .iter()
                .zip(&compact.architectural_units)
            {
                assert_eq!(left.unit, right.unit);
                assert_eq!(full.arch_actions(left), compact.arch_actions(right));
                assert_eq!(full.arch_fragments(left), compact.arch_fragments(right));
                assert_eq!(
                    full.arch_edge_connectors(left),
                    compact.arch_edge_connectors(right)
                );
            }
            assert_eq!(
                full.architectural_units
                    .iter()
                    .map(|row| row.unit)
                    .collect::<Vec<_>>(),
                both
            );
        }
    }
}
