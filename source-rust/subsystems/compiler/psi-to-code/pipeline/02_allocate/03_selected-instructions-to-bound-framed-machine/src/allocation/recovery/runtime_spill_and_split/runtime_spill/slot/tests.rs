use super::*;

#[test]
fn small_u32_set_tracks_entries_across_inline_spill_and_growth() {
    let mut set = SmallU32Set::new();
    assert!(!set.insert(u32::MAX));
    assert!(!set.contains(u32::MAX));
    for register_index in (0u32..80).rev() {
        assert!(!set.contains(register_index));
        assert!(set.insert(register_index));
        assert!(set.contains(register_index));
        assert!(!set.insert(register_index));
    }
    for register_index in 0u32..80 {
        assert!(set.contains(register_index));
    }
    assert!(!set.contains(999));
}

#[test]
fn push_unique_indexed_preserves_order_across_spill_and_growth() {
    let mut items = Vec::new();
    let mut index_slots = None;
    for entry_index in 0usize..64 {
        push_unique_indexed(&mut items, &mut index_slots, (entry_index % 4, entry_index));
        push_unique_indexed(&mut items, &mut index_slots, (entry_index % 4, entry_index));
    }
    assert_eq!(items.len(), 64);
    assert!(index_slots.is_some());
    for (entry_index, &item) in items.iter().enumerate() {
        assert_eq!(item, (entry_index % 4, entry_index));
    }
}

#[test]
fn same_slot_binding_replacement_requires_dominance_dead_victim_and_surviving_definition() {
    use selected_instructions::{
        FrameStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
        SelectedFunctionContracts, SelectedInstructionProvenance, SelectedLocalStorageSlot,
        SelectedOperand, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
        SelectedValueBinding, SelectedValueTransport, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ValueId};
    use std::sync::Arc;
    use target_vocabulary::ValueBinding;

    let machine = MachineId::new(1).unwrap();
    let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    let gpr = RegisterClassId(0);
    let shared_slot = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(99),
    };
    let semantic_argument = ValueId::new(7).unwrap();
    let victim = VirtualRegisterId(3);
    let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: register_model::RegisterConstraintKey::instruction(1),
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };
    let op = |operand: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
        operand,
        virtual_register: VirtualRegisterId(reg),
        class: gpr,
        access,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    };
    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr,
        scalar_type: i64_ty,
        origin,
        entry_fixed_view: None,
        definition_site: None,
    };
    let mk_succ = |block: u32, edge: u32, bindings: Vec<SelectedValueBinding>| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        block: SelectedBlockId(block),
        source_target: BlockId::new(u64::from(block + 1)).unwrap(),
        psi_edge: Some(EdgeId::new(u64::from(edge)).unwrap()),
        bindings,
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    // Diamond CFG: B0 -> (B1, B2) -> B3.
    // r0 (inst 0 in B0) dominates B1 and B2.
    // r1 (inst 1 in B1) is a Load64Frame(shared_slot) feeding B3's victim param.
    // r2 (inst 2 in B2) is a sibling Load64Frame(shared_slot) with the SAME semantic_arg,
    // placed FIRST in `virtual_registers` so naive scanning would pick non-dominating r2!
    let function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine,
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: vec![SelectedLocalStorageSlot {
                id: shared_slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(shared_slot),
            }],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                mk_vreg(
                    2,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: semantic_argument,
                    },
                ),
                mk_vreg(
                    1,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: semantic_argument,
                    },
                ),
                mk_vreg(
                    0,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: semantic_argument,
                    },
                ),
                mk_vreg(
                    3,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(3),
                        parameter_index: 0,
                        source_value: ValueId::new(8).unwrap(),
                    },
                ),
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![mk_inst(
                    0,
                    SelectedInstructionKind::CopyI64,
                    vec![
                        op(0, 99, RegisterOperandAccess::Use),
                        op(1, 0, RegisterOperandAccess::Def),
                    ],
                )],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: mk_inst(
                        10,
                        SelectedInstructionKind::BranchIfNonZeroI64,
                        vec![op(0, 0, RegisterOperandAccess::Use)],
                    ),
                    when_nonzero: mk_succ(1, 1, Vec::new()),
                    when_zero: mk_succ(2, 2, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![mk_inst(
                    1,
                    SelectedInstructionKind::Load64Frame {
                        slot: FrameStorageSlotId::Local(shared_slot).into(),
                        byte_offset: 0,
                    },
                    vec![op(0, 1, RegisterOperandAccess::Def)],
                )],
                terminator: SelectedTerminator::Jump {
                    instruction: mk_inst(11, SelectedInstructionKind::Jump, Vec::new()),
                    successor: mk_succ(
                        3,
                        3,
                        vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: semantic_argument,
                                parameter: ValueId::new(8).unwrap(),
                                scalar_type: i64_ty,
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: VirtualRegisterId(1),
                                parameter: victim,
                            },
                        }],
                    ),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![mk_inst(
                    2,
                    SelectedInstructionKind::Load64Frame {
                        slot: FrameStorageSlotId::Local(shared_slot).into(),
                        byte_offset: 0,
                    },
                    vec![op(0, 2, RegisterOperandAccess::Def)],
                )],
                terminator: SelectedTerminator::Jump {
                    instruction: mk_inst(12, SelectedInstructionKind::Jump, Vec::new()),
                    successor: mk_succ(
                        3,
                        4,
                        vec![SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: semantic_argument,
                                parameter: ValueId::new(8).unwrap(),
                                scalar_type: i64_ty,
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: VirtualRegisterId(2),
                                parameter: victim,
                            },
                        }],
                    ),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(13, SelectedInstructionKind::ReturnUnit, Vec::new()),
                    psi_return_edge: EdgeId::new(5).unwrap(),
                },
            },
        ]),
    };

    let dominance = super::super::BlockDominance::of_function(0, &function).unwrap();
    let definitions = vec![StorageDefinition {
        block_index: 1,
        position: StoragePosition::AfterInstruction(SelectedInstructionId(1)),
        register: VirtualRegisterId(1),
        anchor: super::super::derivation::NO_DEFINITION_ANCHOR,
    }];

    // 1. Replacement skips non-dominating sibling r2 and picks dominating r0.
    let replacement = find_surviving_binding_replacement(&SurvivingBindingReplacementQuery {
        function: &function,
        dominance: &dominance,
        target_block_index: 1,
        semantic_argument,
        scalar_type: i64_ty,
        class: gpr,
        excluded_regs: &[VirtualRegisterId(1)],
        excluded_insts: &[SelectedInstructionId(1)],
        already_elided: &[],
    });
    assert_eq!(replacement, Some(VirtualRegisterId(0)));

    // 2. If r0's defining instruction was already elided, no replacement is returned.
    let none_when_elided = find_surviving_binding_replacement(&SurvivingBindingReplacementQuery {
        function: &function,
        dominance: &dominance,
        target_block_index: 1,
        semantic_argument,
        scalar_type: i64_ty,
        class: gpr,
        excluded_regs: &[VirtualRegisterId(1)],
        excluded_insts: &[SelectedInstructionId(1)],
        already_elided: &[(0, SelectedInstructionId(0))],
    });
    assert_eq!(none_when_elided, None);

    // 3. When victim is NOT dead after spilling (retained uses exist), Direction B
    // must not rewrite the edge binding or elide inst 1.
    let effect_bits = build_inst_effect_bits(&function);
    let live_victim_chain = find_backward_spill_load_chain(&BackwardLoadChainInputs {
        function: &function,
        block_index: 1,
        def_id: SelectedInstructionId(1),
        def_reg: VirtualRegisterId(1),
        victim,
        definitions: &definitions,
        def_idx: 0,
        dominance: &dominance,
        victim_dead_after_spill: false,
        already_elided: &[],
        protected_registers: &[],
        effect_bits: &effect_bits,
    })
    .expect("chain found");
    assert!(live_victim_chain.dead_ids().is_empty());
    assert_eq!(live_victim_chain.binding_rewrite, None);

    // 4. When victim IS dead after spilling, inst 1 is elided and rewritten to dominating r0,
    // unless r1 is protected by an earlier accepted binding rewrite.
    let dead_victim_chain = find_backward_spill_load_chain(&BackwardLoadChainInputs {
        function: &function,
        block_index: 1,
        def_id: SelectedInstructionId(1),
        def_reg: VirtualRegisterId(1),
        victim,
        definitions: &definitions,
        def_idx: 0,
        dominance: &dominance,
        victim_dead_after_spill: true,
        already_elided: &[],
        protected_registers: &[],
        effect_bits: &effect_bits,
    })
    .expect("chain found");
    assert_eq!(dead_victim_chain.dead_ids(), &[SelectedInstructionId(1)]);
    assert_eq!(
        dead_victim_chain.binding_rewrite,
        Some((VirtualRegisterId(1), VirtualRegisterId(0), victim))
    );

    let protected_chain = find_backward_spill_load_chain(&BackwardLoadChainInputs {
        function: &function,
        block_index: 1,
        def_id: SelectedInstructionId(1),
        def_reg: VirtualRegisterId(1),
        victim,
        definitions: &definitions,
        def_idx: 0,
        dominance: &dominance,
        victim_dead_after_spill: true,
        already_elided: &[],
        protected_registers: &[VirtualRegisterId(1)],
        effect_bits: &effect_bits,
    })
    .expect("chain found");
    assert!(protected_chain.dead_ids().is_empty());
    assert_eq!(protected_chain.binding_rewrite, None);
}

#[test]
fn compiler_spill_and_pure_copy_recognizers_reject_inlined_obligations() {
    let slot = LocalStorageSlotId::Spill {
        register: VirtualRegisterId(0),
    };
    let mut store = SelectedInstruction {
        id: SelectedInstructionId(0),
        kind: SelectedInstructionKind::Store64 {
            slot: selected_instructions::FrameStorageSlotId::Local(slot).into(),
            byte_offset: 0,
        },
        constraint: register_model::RegisterConstraintKey::instruction(0),
        operands: (vec![selected_instructions::SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(0),
            access: RegisterOperandAccess::Use,
            class: register_model::RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: selected_instructions::SelectedInstructionProvenance::default(),
    };
    assert_eq!(
        is_compiler_spill_store64(&store),
        Some((VirtualRegisterId(0), slot))
    );
    store.provenance.push_inlined_obligation(
        semantic_vocabulary::MachineId::new(5).unwrap(),
        semantic_vocabulary::ObligationId::new(7).unwrap(),
    );
    assert_eq!(is_compiler_spill_store64(&store), None);

    let mut load = SelectedInstruction {
        id: SelectedInstructionId(1),
        kind: SelectedInstructionKind::Load64Frame {
            slot: selected_instructions::FrameStorageSlotId::Local(slot).into(),
            byte_offset: 0,
        },
        constraint: register_model::RegisterConstraintKey::instruction(0),
        operands: (vec![selected_instructions::SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(1),
            access: RegisterOperandAccess::Def,
            class: register_model::RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: selected_instructions::SelectedInstructionProvenance::default(),
    };
    assert_eq!(
        is_compiler_spill_load64(&load),
        Some((VirtualRegisterId(1), slot))
    );
    load.provenance.push_inlined_obligation(
        semantic_vocabulary::MachineId::new(5).unwrap(),
        semantic_vocabulary::ObligationId::new(8).unwrap(),
    );
    assert_eq!(is_compiler_spill_load64(&load), None);
}

#[test]
fn binding_replacement_uses_actual_entry_block_and_rejects_same_block_terminator_def() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
        VirtualRegister, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };

    let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
    let gpr = register_model::RegisterClassId(0);
    let semantic_argument = ValueId::new(99).unwrap();
    let mk_inst = |id: u32, kind: SelectedInstructionKind| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: register_model::RegisterConstraintKey::instruction(0),
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: Default::default(),
    };
    let mk_succ = |edge: u64, block: u32| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        block: SelectedBlockId(block),
        source_target: BlockId::new(u64::from(block) + 1).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    // Block 0 is unreachable; block 1 is `entry_block` -> block 2 (target).
    let entry_parameter = VirtualRegister {
        id: VirtualRegisterId(0),
        scalar_type: i64_ty,
        class: gpr,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: semantic_argument,
            parameter_index: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let same_block_term_result = VirtualRegister {
        id: VirtualRegisterId(1),
        scalar_type: i64_ty,
        class: gpr,
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(20),
            source_value: semantic_argument,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let function = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![entry_parameter, same_block_term_result],
        }),
        entry_block: SelectedBlockId(1),
        blocks: selected_instructions::SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(10, SelectedInstructionKind::ReturnUnit),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: mk_inst(11, SelectedInstructionKind::Jump),
                    successor: mk_succ(2, 2),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(20, SelectedInstructionKind::ReturnUnit),
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            },
        ]),
    };

    let dominance = super::super::BlockDominance::of_function(0, &function).unwrap();
    // EntryParameter is valid at block 2 because entry_block (1) dominates block 2,
    // even though block 0 is unreachable and does NOT dominate block 2.
    let found_entry = find_surviving_binding_replacement(&SurvivingBindingReplacementQuery {
        function: &function,
        dominance: &dominance,
        target_block_index: 2,
        semantic_argument,
        scalar_type: i64_ty,
        class: gpr,
        excluded_regs: &[VirtualRegisterId(1)],
        excluded_insts: &[],
        already_elided: &[],
    });
    assert_eq!(found_entry, Some(VirtualRegisterId(0)));

    // Same-block terminator result (inst 20) must be rejected as a replacement in block 2.
    let rejected_term = find_surviving_binding_replacement(&SurvivingBindingReplacementQuery {
        function: &function,
        dominance: &dominance,
        target_block_index: 2,
        semantic_argument,
        scalar_type: i64_ty,
        class: gpr,
        excluded_regs: &[VirtualRegisterId(0)],
        excluded_insts: &[],
        already_elided: &[],
    });
    assert_eq!(rejected_term, None);
}
