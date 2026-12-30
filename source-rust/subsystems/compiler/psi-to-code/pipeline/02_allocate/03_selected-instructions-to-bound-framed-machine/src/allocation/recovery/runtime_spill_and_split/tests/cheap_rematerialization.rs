// Exercise recovery with actual x86-64 register availability and live flags.
use super::*;
use semantic_vocabulary::ValueId;

fn loop_from(
    selected: &mut SelectedProgram,
    environment: &ValidatedTargetRegisterEnvironment,
    start: usize,
) {
    let keys = environment.selected_keys();
    let successor = |id: u32, edge| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        block: SelectedBlockId(id),
        source_target: BlockId::new(u64::from(id) + 1).unwrap(),
        bindings: vec![],
        structural_bindings: vec![],
        structural_case: None,
        work: vec![],
    };
    let control = |id, kind, key| {
        crate::allocation::rewrites::instruction(
            SelectedInstructionId(id),
            kind,
            environment.constraint(key).unwrap(),
            &[],
        )
    };
    let blocks = &mut Arc::make_mut(&mut selected.plan).functions[0].blocks;
    let instructions = blocks[0].instructions.split_off(start);
    let exit = std::mem::replace(
        &mut blocks[0].terminator,
        SelectedTerminator::Jump {
            instruction: control(100, SelectedInstructionKind::Jump, keys.jump),
            successor: successor(1, 2),
        },
    );
    blocks.push(SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions,
        terminator: SelectedTerminator::ConditionalBranchZero {
            instruction: control(
                101,
                SelectedInstructionKind::ConditionalBranchZero,
                keys.conditional_branch,
            ),
            when_nonzero: successor(1, 3),
            when_zero: successor(2, 4),
        },
    });
    blocks.push(SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
        instructions: vec![],
        terminator: exit,
    });
}

#[test]
fn x86_rebuilds_frequent_constants_and_frame_addresses_before_spilling_loop_state() {
    let environment = environment();
    let keys = environment.selected_keys();
    let class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    let capacity = homes_in(&environment, class) as u32;
    assert!(capacity >= 14);
    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let mut body = Body {
        environment: &environment,
        instructions: vec![],
    };
    let constant = SelectedInstructionKind::MaterializeI64 {
        value: selected_instructions::SelectedInt64Immediate::unsigned(0x1234_5678_9abc_def0),
    };
    let address = SelectedInstructionKind::FrameAddress {
        slot: slot_of(slot).into(),
        byte_offset: 0,
    };
    body.push(constant, keys.materialize_i64, &[0]);
    body.push(address, keys.frame_address.unwrap(), &[1]);
    let mut registers = vec![
        scratch(
            0,
            class,
            ScalarType::Integer(IntegerType::address(64).unwrap()),
        ),
        scratch(1, class, unsigned(64)),
    ];
    // Keep all but one GPR live on the backedge. A temporary
    // load leaves no room to carry either cheap definition around the loop.
    for register in 2..=capacity + 1 {
        let instruction = body.push(
            SelectedInstructionKind::Load64 {
                byte_offset: 8 * register,
            },
            keys.load64.unwrap(),
            &[1, register],
        );
        registers.push(VirtualRegister {
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value: ValueId::new(u64::from(register) + 2).unwrap(),
            },
            ..scratch(register, class, unsigned(64))
        });
    }
    let accumulator = capacity + 2;
    let updated = accumulator + 1;
    let parameter = ValueId::new(2).unwrap();
    registers.push(VirtualRegister {
        origin: VirtualRegisterOrigin::BlockParameter {
            source_value: parameter,
            block: SelectedBlockId(1),
            parameter_index: 0,
        },
        definition_site: Some(
            operation_evidence::provenance::ValueDefinitionSite::BlockParameter {
                block: BlockId::new(2).unwrap(),
                position: 0,
            },
        ),
        ..scratch(accumulator, class, unsigned(64))
    });
    for register in 3..=capacity + 1 {
        body.push(
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            &[register],
        );
    }
    let instruction = body.push(
        SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
        keys.add_i64_immediate,
        &[accumulator, updated],
    );
    registers.push(VirtualRegister {
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value: ValueId::new(3).unwrap(),
        },
        ..scratch(updated, class, unsigned(64))
    });
    for _ in 0..9 {
        body.push(
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            &[0],
        );
        body.push(
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            &[1],
        );
    }
    let slots = vec![SelectedLocalStorageSlot {
        id: slot,
        byte_size: 8 * (capacity + 2),
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(slot),
    }];
    let mut selected = program(&environment, slots.clone(), registers, body, vec![]);
    loop_from(&mut selected, &environment, (capacity + 1) as usize);
    let binding = |argument, value| selected_instructions::SelectedValueBinding {
        semantic: target_vocabulary::ValueBinding {
            argument: ValueId::new(value).unwrap(),
            parameter,
            scalar_type: unsigned(64),
        },
        transport: selected_instructions::SelectedValueTransport::Registers {
            argument: VirtualRegisterId(argument),
            parameter: VirtualRegisterId(accumulator),
        },
    };
    let blocks = &mut Arc::make_mut(&mut selected.plan).functions[0].blocks;
    let SelectedTerminator::Jump { successor, .. } = &mut blocks[0].terminator else {
        unreachable!()
    };
    successor.bindings.push(binding(2, 4));
    let SelectedTerminator::ConditionalBranchZero { when_nonzero, .. } = &mut blocks[1].terminator
    else {
        unreachable!()
    };
    when_nonzero.bindings.push(binding(updated, 3));
    let (_, recovered) = recover_full_pressure(&environment, &selected);
    crate::allocation::verify_function_register_homes(
        &recovered.function,
        &recovered.ranges,
        &recovered.homes,
        &environment,
    )
    .unwrap();
    assert_eq!(recovered.function.local_storage_slots, slots);
    for block in recovered.function.blocks.iter() {
        assert!(block.instructions.iter().all(|row| !matches!(
            row.kind,
            SelectedInstructionKind::Store64 { .. } | SelectedInstructionKind::Load64Frame { .. }
        )));
    }
    let rows = &recovered.function.blocks[1].instructions;
    for kind in [constant, address] {
        assert!(rows.iter().filter(|row| row.kind == kind).count() >= 9);
    }
}

#[test]
fn x86_offsets_preserve_live_compare_flags_and_require_a_live_base() {
    let environment = environment();
    let keys = environment.selected_keys();
    let class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
    for (kind, key) in [
        (
            SelectedInstructionKind::AddressOffset { byte_offset: 24 },
            keys.address_offset.unwrap(),
        ),
        (
            SelectedInstructionKind::WrappingAddI64Immediate { offset: -8 },
            keys.add_i64_immediate,
        ),
    ] {
        for (live, overwritten) in [(true, false), (false, false), (true, true)] {
            let mut body = Body {
                environment: &environment,
                instructions: vec![],
            };
            body.push(
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(4096),
                },
                keys.materialize_i64,
                &[0],
            );
            let instruction = body.push(kind, key, &[0, 1]);
            body.push(
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                &[0],
            );
            if overwritten {
                body.push(
                    SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::unsigned(8192),
                    },
                    keys.materialize_i64,
                    &[0],
                );
            }
            body.push(
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[1, if live { 0 } else { 1 }],
            );
            let registers = vec![
                scratch(0, class, unsigned(64)),
                VirtualRegister {
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction,
                        operand: 1,
                    },
                    ..scratch(1, class, unsigned(64))
                },
            ];
            let mut selected = program(&environment, vec![], registers, body, vec![]);
            loop_from(&mut selected, &environment, 1);
            let result = rematerialize_selected_runtime_value(
                &selected,
                0,
                VirtualRegisterId(1),
                &environment,
                budget(),
                &dominance(&selected),
            );
            if !live || overwritten {
                assert!(matches!(
                    result,
                    Err(RuntimeRematerializationError::UnsupportedUse)
                ));
                continue;
            }
            let remat = result.unwrap();
            let block = &remat.selected_plan().functions[0].blocks[1];
            let [_, compare, copy, store] = block.instructions.as_slice() else {
                panic!("expected a single offset copy")
            };
            assert_eq!(compare.kind, SelectedInstructionKind::CompareI64Zero);
            assert_eq!(copy.kind, kind);
            assert!(copy.clobbers.is_empty() && copy.implicit_defs.is_empty());
            assert_eq!(copy.operands[0].virtual_register, VirtualRegisterId(0));
            assert_eq!(
                copy.operands[1].virtual_register,
                store.operands[0].virtual_register
            );
            assert!(matches!(
                block.terminator,
                SelectedTerminator::ConditionalBranchZero { .. }
            ));
            assign(&environment, &remat).unwrap();
        }
    }
}
