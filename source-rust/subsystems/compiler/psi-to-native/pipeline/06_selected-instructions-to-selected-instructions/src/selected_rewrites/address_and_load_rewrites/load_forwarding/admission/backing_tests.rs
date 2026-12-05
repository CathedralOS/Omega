use super::*;

#[test]
fn backing_write_cannot_be_disjoint_by_descriptor_identity_or_offset() {
    let function = SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: vec![],
                edges: vec![],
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
        entry_block: selected_instructions::SelectedBlockId(0),
        blocks: vec![].into(),
    };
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
            &function,
            std::iter::once(&access)
        ));
        access.role = SelectedMemoryAccessRole::ReadBacking;
        assert!(!interferes(
            &forwarded,
            &access,
            &[],
            &function,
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

    let load_inst = SelectedInstruction {
        id: first_load_id,
        kind: SelectedInstructionKind::Load64 { byte_offset: 16 },
        constraint: load64_key,
        operands: vec![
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
        ],
        implicit_uses: Vec::new(),
        implicit_defs: Vec::new(),
        clobbers: Vec::new(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let function = SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: vec![],
                edges: vec![],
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
            &load_inst,
            &function.memory_accesses[0],
            &same,
            &function,
            &environment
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
            &load_inst,
            &function.memory_accesses[0],
            &wrong_offset,
            &function,
            &environment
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
            &load_inst,
            &function.memory_accesses[0],
            &wrong_place,
            &function,
            &environment
        ),
        None
    );
}
