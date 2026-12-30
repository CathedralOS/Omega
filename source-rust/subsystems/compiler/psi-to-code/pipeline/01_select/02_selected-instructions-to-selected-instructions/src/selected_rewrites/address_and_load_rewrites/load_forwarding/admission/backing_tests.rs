// Unit tests for `load_forwarding::admission`: verifies conservative backing-write
// interference and exact place/offset matching for load-to-load reuse.
use super::*;

#[test]
fn backing_write_cannot_be_disjoint_by_descriptor_identity_or_offset() {
    let forwarded = Forwarded {
        place: PlaceId::new(2).unwrap(),
        byte_offset: 0,
        byte_count: 8,
        sequence_index: None,
    };
    for place in [forwarded.place, PlaceId::new(3).unwrap()] {
        let mut access = SelectedMemoryAccess {
            instruction: SelectedInstructionId(0),
            origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(
                semantic_vocabulary::OperationId::new(1).unwrap(),
            ),
            place,
            byte_offset: 4096,
            byte_count: 8,
            role: SelectedMemoryAccessRole::WriteBacking,
        };
        assert!(interferes(
            &forwarded,
            &access,
            &[],
            &ForwardingIndex::default(),
            std::iter::once(&access)
        ));
        access.role = SelectedMemoryAccessRole::ReadBacking;
        assert!(!interferes(
            &forwarded,
            &access,
            &[],
            &ForwardingIndex::default(),
            std::iter::once(&access)
        ));
    }
}

#[test]
fn load_reuse_matches_identical_read_and_rejects_mismatched_place_or_offset() {
    let environment = register_environment::baseline_target_register_environment(
        target::NativeTarget::windows_x64(),
    )
    .expect("x86_64 register environment");
    let load64_key = environment.selected_keys().load64.expect("load64 key");
    let load64_row = environment.constraint(load64_key).expect("load64 row");
    let gp_class = load64_row.operands[0].class;

    let place = PlaceId::new(2).unwrap();
    let other_place = PlaceId::new(3).unwrap();
    let ptr_vreg = VirtualRegisterId(0);
    let first_load_vreg = VirtualRegisterId(1);
    let first_load_id = SelectedInstructionId(10);

    let load_instruction = SelectedInstruction {
        id: first_load_id,
        kind: SelectedInstructionKind::Load64 { byte_offset: 16 },
        constraint: load64_key,
        operands: (vec![
            selected_instructions::SelectedOperand {
                operand: 0,
                virtual_register: ptr_vreg,
                access: RegisterOperandAccess::Use,
                class: gp_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            },
            selected_instructions::SelectedOperand {
                operand: 1,
                virtual_register: first_load_vreg,
                access: RegisterOperandAccess::Def,
                class: gp_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            },
        ])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let function = SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            payloads: Default::default(),
            structural_block_parameters: Vec::new(),
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([]),
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![SelectedMemoryAccess {
                instruction: first_load_id,
                origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(
                    semantic_vocabulary::OperationId::new(1).unwrap(),
                ),
                place,
                byte_offset: 16,
                byte_count: 8,
                role: SelectedMemoryAccessRole::ReadPlace,
            }],
            boundary_settlements: vec![],
            virtual_registers: vec![
                selected_instructions::VirtualRegister {
                    id: ptr_vreg,
                    scalar_type: semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .unwrap(),
                    ),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 0,
                        source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                selected_instructions::VirtualRegister {
                    id: first_load_vreg,
                    scalar_type: semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .unwrap(),
                    ),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: first_load_id,
                        source_value: semantic_vocabulary::ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: selected_instructions::SelectedBlockId(0),
        blocks: vec![].into(),
    };

    let same = Forwarded {
        place,
        byte_offset: 16,
        byte_count: 8,
        sequence_index: None,
    };
    assert_eq!(
        load_reuse_source(
            &load_instruction,
            &function.memory_accesses[0],
            &same,
            &function,
            &environment,
            &ForwardingIndex::default()
        ),
        Some(first_load_vreg)
    );

    let wrong_offset = Forwarded {
        place,
        byte_offset: 24,
        byte_count: 8,
        sequence_index: None,
    };
    assert_eq!(
        load_reuse_source(
            &load_instruction,
            &function.memory_accesses[0],
            &wrong_offset,
            &function,
            &environment,
            &ForwardingIndex::default()
        ),
        None
    );

    let wrong_place = Forwarded {
        place: other_place,
        byte_offset: 16,
        byte_count: 8,
        sequence_index: None,
    };
    assert_eq!(
        load_reuse_source(
            &load_instruction,
            &function.memory_accesses[0],
            &wrong_place,
            &function,
            &environment,
            &ForwardingIndex::default()
        ),
        None
    );
}

#[test]
fn inlined_callee_access_with_colliding_place_id_never_reuses_or_skips_write_interference() {
    let environment = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .expect("macos_arm64 register environment");
    let load64_key = environment.selected_keys().load64.expect("load64 key");
    let load64_row = environment.constraint(load64_key).expect("load64 row");
    let gp_class = load64_row.operands[0].class;

    let colliding_place = PlaceId::new(1).unwrap();
    let caller_machine = semantic_vocabulary::MachineId::new(1).unwrap();
    let inlined_call_op = semantic_vocabulary::OperationId::new(50).unwrap();
    let caller_op = semantic_vocabulary::OperationId::new(10).unwrap();
    let ptr_vreg = VirtualRegisterId(0);
    let loaded_vreg = VirtualRegisterId(1);
    let load_id = SelectedInstructionId(20);

    let load_instruction = SelectedInstruction {
        id: load_id,
        kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
        constraint: load64_key,
        operands: (vec![
            selected_instructions::SelectedOperand {
                operand: 0,
                virtual_register: ptr_vreg,
                access: RegisterOperandAccess::Use,
                class: gp_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            },
            selected_instructions::SelectedOperand {
                operand: 1,
                virtual_register: loaded_vreg,
                access: RegisterOperandAccess::Def,
                class: gp_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            },
        ])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let inlined_read = SelectedMemoryAccess {
        instruction: load_id,
        origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(inlined_call_op),
        place: colliding_place,
        byte_offset: 8,
        byte_count: 8,
        role: SelectedMemoryAccessRole::ReadPlace,
    };
    let caller_read = SelectedMemoryAccess {
        origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(caller_op),
        ..inlined_read.clone()
    };
    let function = SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            payloads: Default::default(),
            structural_block_parameters: Vec::new(),
            machine: caller_machine,
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([]),
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![inlined_read.clone()],
            boundary_settlements: vec![],
            virtual_registers: vec![
                selected_instructions::VirtualRegister {
                    id: ptr_vreg,
                    scalar_type: semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .unwrap(),
                    ),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::StructuralParameter {
                        parameter_index: 0,
                        place: colliding_place,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                selected_instructions::VirtualRegister {
                    id: loaded_vreg,
                    scalar_type: semantic_vocabulary::ScalarType::Integer(
                        semantic_vocabulary::IntegerType::new(
                            semantic_vocabulary::IntegerSign::Unsigned,
                            64,
                        )
                        .unwrap(),
                    ),
                    class: gp_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: load_id,
                        source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: selected_instructions::SelectedBlockId(0),
        blocks: vec![].into(),
    };
    let inlined = [selected_instructions::InlinedCalleeRecord {
        callee: semantic_vocabulary::MachineId::new(2).unwrap(),
        caller: caller_machine,
        call_operation: inlined_call_op,
    }];
    let mut work = ForwardingWork::new(
        optimization_core::OptimizationWorkBudget::new(1, 1, 10_000, 1, 1).unwrap(),
    );
    let facts = ForwardingIndex::build(&function, &inlined, &[], &mut work).unwrap();
    let forwarded = Forwarded {
        place: colliding_place,
        byte_offset: 8,
        byte_count: 8,
        sequence_index: None,
    };

    // Positive twin: caller-owned load with matching place & offset is reusable.
    assert_eq!(
        load_reuse_source(
            &load_instruction,
            &caller_read,
            &forwarded,
            &function,
            &environment,
            &facts,
        ),
        Some(loaded_vreg)
    );
    // Negative twin: inlined load with colliding PlaceId(1) MUST NOT be reused.
    assert_eq!(
        load_reuse_source(
            &load_instruction,
            &inlined_read,
            &forwarded,
            &function,
            &environment,
            &facts,
        ),
        None
    );

    // Negative twin: inlined WritePlace at a disjoint offset (0..8 vs 8..16) with
    // colliding PlaceId(1) MUST still interfere (it may write through a shifted
    // borrowed reference into the caller's place).
    let inlined_write = SelectedMemoryAccess {
        instruction: SelectedInstructionId(21),
        origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(inlined_call_op),
        place: colliding_place,
        byte_offset: 0,
        byte_count: 8,
        role: SelectedMemoryAccessRole::WritePlace,
    };
    assert!(interferes(
        &forwarded,
        &inlined_write,
        &[],
        &facts,
        std::iter::once(&inlined_write),
    ));

    // Positive twin: inlined WriteLocal to a private `LocalStorageSlotId::Inlined`
    // slot does not interfere with caller structural places.
    let inlined_private_write = SelectedMemoryAccess {
        role: SelectedMemoryAccessRole::WriteLocal {
            slot: LocalStorageSlotId::Inlined {
                call_site: 50,
                slot_index: 0,
            },
        },
        ..inlined_write
    };
    assert!(!interferes(
        &forwarded,
        &inlined_private_write,
        &[],
        &facts,
        std::iter::once(&inlined_private_write),
    ));
}
