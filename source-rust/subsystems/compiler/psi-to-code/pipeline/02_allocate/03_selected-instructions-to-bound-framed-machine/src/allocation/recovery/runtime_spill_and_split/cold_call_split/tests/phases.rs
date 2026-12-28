use super::*;

// Each phase reads a distinct bank of runtime values. The tail consumes
// the first bank again, keeping it live across the entire second phase.
fn phases(
    env: &ValidatedTargetRegisterEnvironment,
    width: u32,
    nested: bool,
    extra_exit: bool,
) -> SelectedProgram {
    let mut program = build_loop(env.target(), env, width, LoopPath::Pressure);
    let body = &mut Arc::make_mut(&mut program.plan).functions[0];
    let keys = env.selected_keys();
    let class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let first = |index| VirtualRegisterId(2 + 2 * index);
    let mut blocks = vec![body.blocks[0].clone(), body.blocks[1].clone()];
    let registers = &mut Arc::make_mut(&mut body.contracts).virtual_registers;
    registers.truncate((1 + 4 * width) as usize);
    let mut serial = 2 + 4 * width;
    let mut instruction = |key, kind, operands: &[VirtualRegisterId]| {
        let result = make_inst(serial, env, key, kind, operands);
        serial += 1;
        result
    };
    let edge = |id, target: u32| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(id).unwrap()),
        block: SelectedBlockId(target),
        source_target: BlockId::new(u64::from(target) + 1).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    let block = |id: u32, instructions, terminator| SelectedBlock {
        id: SelectedBlockId(id),
        origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(id) + 1).unwrap()),
        instructions,
        terminator,
    };
    blocks[1].terminator = if nested {
        SelectedTerminator::Jump {
            instruction: instruction(keys.jump, SelectedInstructionKind::Jump, &[]),
            successor: edge(2, 2),
        }
    } else {
        SelectedTerminator::ConditionalBranchZero {
            instruction: instruction(
                keys.conditional_branch,
                SelectedInstructionKind::ConditionalBranchZero,
                &[],
            ),
            when_zero: edge(2, 2),
            when_nonzero: edge(3, 1),
        }
    };
    let mut preheader = Vec::new();
    let mut hot = Vec::new();
    let mut tail = Vec::new();
    let seed = first(width - 1);
    let mut previous = seed;
    for index in 0..width {
        let copy = VirtualRegisterId(registers.len() as u32);
        let value = VirtualRegisterId(copy.0 + 1);
        let duplicate = instruction(
            keys.copy_i64,
            SelectedInstructionKind::CopyI64,
            &[previous, copy],
        );
        let add = instruction(
            keys.add_i64,
            SelectedInstructionKind::WrappingAddI64,
            &[copy, seed, value],
        );
        registers.push(make_vreg(copy.0, class, duplicate.id.0));
        registers.push(make_vreg(value.0, class, add.id.0));
        preheader.extend([duplicate, add]);
        previous = value;
        // Exercise a large selected body without increasing its working set.
        for _ in 0..if nested || extra_exit { 1 } else { 144 } {
            hot.push(instruction(
                keys.compare_i64_zero,
                SelectedInstructionKind::CompareI64Zero,
                &[value],
            ));
        }
        tail.push(instruction(
            keys.compare_i64_zero,
            SelectedInstructionKind::CompareI64Zero,
            &[first(index)],
        ));
    }
    blocks.push(block(
        2,
        preheader,
        SelectedTerminator::Jump {
            instruction: instruction(keys.jump, SelectedInstructionKind::Jump, &[]),
            successor: edge(4, 3),
        },
    ));
    blocks.push(block(
        3,
        hot,
        SelectedTerminator::ConditionalBranchZero {
            instruction: instruction(
                keys.conditional_branch,
                SelectedInstructionKind::ConditionalBranchZero,
                &[],
            ),
            when_zero: edge(5, 4),
            when_nonzero: edge(6, if extra_exit { 6 } else { 3 }),
        },
    ));
    blocks.push(block(
        4,
        tail,
        if nested {
            SelectedTerminator::ConditionalBranchZero {
                instruction: instruction(
                    keys.conditional_branch,
                    SelectedInstructionKind::ConditionalBranchZero,
                    &[],
                ),
                when_zero: edge(7, 5),
                when_nonzero: edge(8, 1),
            }
        } else {
            SelectedTerminator::Jump {
                instruction: instruction(keys.jump, SelectedInstructionKind::Jump, &[]),
                successor: edge(7, 5),
            }
        },
    ));
    blocks.push(block(
        5,
        Vec::new(),
        SelectedTerminator::Return {
            instruction: instruction(keys.return_unit, SelectedInstructionKind::ReturnUnit, &[]),
            psi_return_edge: EdgeId::new(9).unwrap(),
        },
    ));
    if extra_exit {
        blocks.push(block(
            6,
            vec![instruction(
                keys.compare_i64_zero,
                SelectedInstructionKind::CompareI64Zero,
                &[previous],
            )],
            SelectedTerminator::ConditionalBranchZero {
                instruction: instruction(
                    keys.conditional_branch,
                    SelectedInstructionKind::ConditionalBranchZero,
                    &[],
                ),
                when_zero: edge(10, 5),
                when_nonzero: edge(11, 3),
            },
        ));
    }
    body.blocks = blocks.into();
    program
}

fn check_phases(target: NativeTarget, width: u32, nested: bool) {
    let env = baseline_target_register_environment(target).unwrap();
    let program = phases(&env, width, nested, false);
    let original = &program.plan.functions[0];
    let recovered = recover_and_verify(program.clone(), env);
    let mut saves = 0;
    let mut loads = 0;
    for (index, block) in recovered.blocks.iter().enumerate() {
        assert_eq!(block.terminator, original.blocks[index].terminator);
        for instruction in block
            .instructions
            .iter()
            .filter(|inst| is_spill_instruction(inst))
        {
            match (&instruction.kind, index) {
                (SelectedInstructionKind::Store64 { .. }, 2) => saves += 1,
                (SelectedInstructionKind::Load64Frame { .. }, 4) => loads += 1,
                unexpected => panic!("{target:?} unexpected phase transfer {unexpected:?}"),
            }
        }
    }
    assert!(saves > 0 && saves <= width);
    assert_eq!(loads, saves);
}

#[test]
fn sequential_twelve_word_loops_keep_both_banks_resident() {
    check_phases(NativeTarget::linux_x64(), 12, false);
}
#[test]
fn nested_loop_saves_outer_state_only_at_inner_boundaries() {
    check_phases(NativeTarget::linux_x64(), 12, true);
    check_phases(NativeTarget::macos_arm64(), 16, true);
}
#[test]
fn multiple_exits_cannot_share_an_unconditional_reload() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let program = phases(&env, 12, false, true);
    let ranges = analyze_live_ranges(&program, &analyze_liveness(&program).unwrap()).unwrap();
    let dominance = BlockDominance::of_function(0, &program.plan.functions[0]).unwrap();
    assert!(
        regions::split(
            &program,
            0,
            &ranges.plan().functions[0],
            crate::allocation::assignment::runtime_spill::recovery::candidates(&program.plan, 0)
                .into_iter()
                .map(|(_, register)| register),
            &env,
            &dominance
        )
        .is_none()
    );
}

#[test]
fn exit_reload_must_preserve_flags_from_loop_compare() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let mut program = phases(&env, 12, false, false);
    let body = &mut Arc::make_mut(&mut program.plan).functions[0];
    let capture = next_instruction_id(body).unwrap();
    let output = next_register_id(body).unwrap();
    let key = env.selected_keys().materialize_boolean;
    let class = env.constraint(key).unwrap().operands[0].class;
    Arc::make_mut(&mut body.contracts)
        .virtual_registers
        .push(make_vreg(output, class, capture));
    let mut instructions = body.blocks[4].instructions.clone();
    instructions.insert(
        0,
        make_inst(
            capture,
            &env,
            key,
            SelectedInstructionKind::MaterializeBooleanEqual,
            &[VirtualRegisterId(output)],
        ),
    );
    body.blocks
        .replace_block_contents(4, instructions, body.blocks[4].terminator.clone());
    let dominance = BlockDominance::of_function(0, body).unwrap();
    let liveness = analyze_liveness(&program).unwrap();
    let ranges = analyze_live_ranges(&program, &liveness).unwrap();
    assert!(
        regions::split(
            &program,
            0,
            &ranges.plan().functions[0],
            crate::allocation::assignment::runtime_spill::recovery::candidates(&program.plan, 0)
                .into_iter()
                .map(|(_, register)| register),
            &env,
            &dominance
        )
        .is_none()
    );
}

#[test]
fn shared_boundary_retires_first_bank_before_loading_second() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let mut program = phases(&env, 12, false, false);
    let body = &mut Arc::make_mut(&mut program.plan).functions[0];
    let second = std::mem::take(&mut body.blocks[2].instructions);
    body.blocks[0].instructions.extend(second);
    let recovered = recover_and_verify(program, env);
    for hot in [1, 3] {
        assert!(
            !recovered.blocks[hot]
                .instructions
                .iter()
                .any(is_spill_instruction)
        );
    }
    let boundary = &recovered.blocks[2].instructions;
    let saves = boundary
        .iter()
        .take_while(|row| matches!(row.kind, SelectedInstructionKind::Store64 { .. }))
        .count();
    assert!(saves > 0 && saves < boundary.len());
    assert!(
        boundary[saves..]
            .iter()
            .all(|row| matches!(row.kind, SelectedInstructionKind::Load64Frame { .. }))
    );
}

#[test]
fn multi_exit_loop_with_dedicated_trap_exit_reloads_only_on_live_exit() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let mut program = phases(&env, 12, false, true);
    // Retarget block 6's exit edge from shared merge block 5 to a brand-new
    // dedicated trap/return block 7 that does NOT use bank 1.
    let body = &mut Arc::make_mut(&mut program.plan).functions[0];
    let mut serial = next_instruction_id(body).unwrap();
    let ret_inst = make_inst(
        serial,
        &env,
        keys.return_unit,
        SelectedInstructionKind::ReturnUnit,
        &[],
    );
    serial += 1;
    let _ = serial;
    let mut blocks: Vec<_> = body.blocks.iter().cloned().collect();
    if let SelectedTerminator::ConditionalBranchZero { when_zero, .. } = &mut blocks[6].terminator {
        when_zero.block = SelectedBlockId(7);
        when_zero.source_target = BlockId::new(8).unwrap();
    } else {
        panic!("expected ConditionalBranchZero in block 6");
    }
    blocks.push(SelectedBlock {
        id: SelectedBlockId(7),
        origin: SelectedBlockOrigin::Source(BlockId::new(8).unwrap()),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Return {
            instruction: ret_inst,
            psi_return_edge: EdgeId::new(12).unwrap(),
        },
    });
    body.blocks = blocks.into();

    let recovered = recover_and_verify(program, env);
    let saves = recovered.blocks[2]
        .instructions
        .iter()
        .filter(|inst| matches!(inst.kind, SelectedInstructionKind::Store64 { .. }))
        .count();
    let normal_loads = recovered.blocks[4]
        .instructions
        .iter()
        .filter(|inst| matches!(inst.kind, SelectedInstructionKind::Load64Frame { .. }))
        .count();
    let trap_transfers = recovered.blocks[7]
        .instructions
        .iter()
        .filter(|inst| is_spill_instruction(inst))
        .count();
    assert!(saves > 0 && saves <= 12);
    assert_eq!(normal_loads, saves);
    assert_eq!(
        trap_transfers, 0,
        "dead trap exit must receive zero reloads"
    );
    for hot in [3usize, 6] {
        assert!(
            !recovered.blocks[hot]
                .instructions
                .iter()
                .any(is_spill_instruction),
            "hot loop block {hot} must stay spill-free"
        );
    }
}

#[test]
fn multi_exit_loop_with_two_dedicated_live_exits_reloads_at_both() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let mut program = phases(&env, 12, false, true);
    let body = &mut Arc::make_mut(&mut program.plan).functions[0];
    let mut serial = next_instruction_id(body).unwrap();
    let mut blocks: Vec<_> = body.blocks.iter().cloned().collect();
    if let SelectedTerminator::ConditionalBranchZero { when_zero, .. } = &mut blocks[6].terminator {
        when_zero.block = SelectedBlockId(7);
        when_zero.source_target = BlockId::new(8).unwrap();
    } else {
        panic!("expected ConditionalBranchZero in block 6");
    }
    // Second dedicated exit block 7 ALSO reads every bank-1 register before returning.
    let mut second_tail = Vec::new();
    for index in 0..12u32 {
        second_tail.push(make_inst(
            serial,
            &env,
            keys.compare_i64_zero,
            SelectedInstructionKind::CompareI64Zero,
            &[VirtualRegisterId(2 + 2 * index)],
        ));
        serial += 1;
    }
    let ret_inst = make_inst(
        serial,
        &env,
        keys.return_unit,
        SelectedInstructionKind::ReturnUnit,
        &[],
    );
    blocks.push(SelectedBlock {
        id: SelectedBlockId(7),
        origin: SelectedBlockOrigin::Source(BlockId::new(8).unwrap()),
        instructions: second_tail,
        terminator: SelectedTerminator::Return {
            instruction: ret_inst,
            psi_return_edge: EdgeId::new(12).unwrap(),
        },
    });
    body.blocks = blocks.into();

    let recovered = recover_and_verify(program, env);
    let saves = recovered.blocks[2]
        .instructions
        .iter()
        .filter(|inst| matches!(inst.kind, SelectedInstructionKind::Store64 { .. }))
        .count();
    let loads_exit_4 = recovered.blocks[4]
        .instructions
        .iter()
        .filter(|inst| matches!(inst.kind, SelectedInstructionKind::Load64Frame { .. }))
        .count();
    let loads_exit_7 = recovered.blocks[7]
        .instructions
        .iter()
        .filter(|inst| matches!(inst.kind, SelectedInstructionKind::Load64Frame { .. }))
        .count();
    assert!(saves > 0 && saves <= 12);
    assert_eq!(loads_exit_4, saves);
    assert_eq!(loads_exit_7, saves);
    for hot in [3usize, 6] {
        assert!(
            !recovered.blocks[hot]
                .instructions
                .iter()
                .any(is_spill_instruction),
            "hot loop block {hot} must stay spill-free"
        );
    }
}

#[test]
fn packed_vector_loop_phases_split_untouched_vectors_across_loop_boundaries() {
    for (target, width_bits, bank_size) in [
        (NativeTarget::linux_x64(), 128u16, 12u32),
        (NativeTarget::linux_x64(), 256u16, 12u32),
        (NativeTarget::macos_arm64(), 128u16, 20u32),
    ] {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let (load_key, add_key, add_kind) = match width_bits {
            128 => (
                keys.packed_load_128.unwrap(),
                keys.packed_add_u8x16_reg.unwrap(),
                SelectedInstructionKind::PackedAddU8x16Reg,
            ),
            256 => (
                keys.packed_load_256.unwrap(),
                keys.packed_add_f32x8_reg.unwrap(),
                SelectedInstructionKind::PackedAddU8x32Reg,
            ),
            _ => unreachable!(),
        };
        let vec_class = env
            .constraint(load_key)
            .unwrap()
            .operands
            .iter()
            .find(|op| op.access == RegisterOperandAccess::Def)
            .unwrap()
            .class;
        let vec_scalar =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, width_bits).unwrap());

        // Reuse the scalar 2-phase template with only 2 GPRs (far below GPR
        // capacity) and populate two vector banks exceeding vector capacity
        // (24 > 16 on x86-64; 40 > 32 on AArch64).
        let mut program = phases(&env, 2, false, false);
        let body = &mut Arc::make_mut(&mut program.plan).functions[0];
        let mut serial = next_instruction_id(body).unwrap();
        let mut next_reg = next_register_id(body).unwrap();
        let base_ptr = VirtualRegisterId(0);
        let vregs = &mut Arc::make_mut(&mut body.contracts).virtual_registers;

        let mut make_vec_vreg = |inst_id: u32| -> VirtualRegisterId {
            let id = VirtualRegisterId(next_reg);
            next_reg += 1;
            vregs.push(VirtualRegister {
                id,
                class: vec_class,
                scalar_type: vec_scalar,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(inst_id),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            id
        };

        let mut blocks: Vec<_> = body.blocks.iter().cloned().collect();
        let mut bank1 = Vec::new();
        for index in 0..bank_size {
            let inst_id = serial;
            serial += 1;
            let vec_reg = make_vec_vreg(inst_id);
            let kind = match width_bits {
                128 => SelectedInstructionKind::PackedLoad128 {
                    byte_offset: index * 16,
                },
                256 => SelectedInstructionKind::PackedLoad256 {
                    byte_offset: index * 32,
                },
                _ => unreachable!(),
            };
            blocks[0].instructions.push(make_inst(
                inst_id,
                &env,
                load_key,
                kind,
                &[base_ptr, vec_reg],
            ));
            bank1.push(vec_reg);
        }
        // Use bank 1 in loop 1 (block 1) and again in tail (block 4), leaving it
        // live-through and untouched across loop 2 (block 3).
        let mut acc1 = bank1[0];
        for &vec_reg in &bank1[1..] {
            let inst_id = serial;
            serial += 1;
            let next_acc = make_vec_vreg(inst_id);
            blocks[1].instructions.push(make_inst(
                inst_id,
                &env,
                add_key,
                add_kind,
                &[acc1, vec_reg, next_acc],
            ));
            acc1 = next_acc;
        }
        let mut bank2 = Vec::new();
        for index in 0..bank_size {
            let inst_id = serial;
            serial += 1;
            let vec_reg = make_vec_vreg(inst_id);
            let kind = match width_bits {
                128 => SelectedInstructionKind::PackedLoad128 {
                    byte_offset: (bank_size + index) * 16,
                },
                256 => SelectedInstructionKind::PackedLoad256 {
                    byte_offset: (bank_size + index) * 32,
                },
                _ => unreachable!(),
            };
            blocks[2].instructions.push(make_inst(
                inst_id,
                &env,
                load_key,
                kind,
                &[base_ptr, vec_reg],
            ));
            bank2.push(vec_reg);
        }
        let mut acc2 = bank2[0];
        for &vec_reg in &bank2[1..] {
            let inst_id = serial;
            serial += 1;
            let next_acc = make_vec_vreg(inst_id);
            blocks[3].instructions.push(make_inst(
                inst_id,
                &env,
                add_key,
                add_kind,
                &[acc2, vec_reg, next_acc],
            ));
            acc2 = next_acc;
        }
        let mut tail_acc = bank1[0];
        for &vec_reg in &bank1[1..] {
            let inst_id = serial;
            serial += 1;
            let next_acc = make_vec_vreg(inst_id);
            blocks[4].instructions.push(make_inst(
                inst_id,
                &env,
                add_key,
                add_kind,
                &[tail_acc, vec_reg, next_acc],
            ));
            tail_acc = next_acc;
        }
        let _ = (acc1, acc2, tail_acc);
        body.blocks = blocks.into();

        let is_packed_spill = |inst: &SelectedInstruction| {
            matches!(
                inst.kind,
                SelectedInstructionKind::PackedStore128Frame { .. }
                    | SelectedInstructionKind::PackedLoad128Frame { .. }
                    | SelectedInstructionKind::PackedStore256Frame { .. }
                    | SelectedInstructionKind::PackedLoad256Frame { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedStore256 { .. }
            )
        };
        let recovered = recover_and_verify(program, env);
        let saves_kinds: Vec<_> = recovered.blocks[2]
            .instructions
            .iter()
            .filter(|inst| is_packed_spill(inst))
            .map(|inst| inst.kind)
            .collect();
        let loads_kinds: Vec<_> = recovered.blocks[4]
            .instructions
            .iter()
            .filter(|inst| is_packed_spill(inst))
            .map(|inst| inst.kind)
            .collect();
        let saves = saves_kinds.len();
        let loads = loads_kinds.len();
        assert!(
            saves > 0 && loads == saves,
            "{target:?} {width_bits}-bit: expected balanced vector boundary splits in preheader/exit, got saves={saves} loads={loads}\npreheader={saves_kinds:?}\nexit={loads_kinds:?}"
        );
        assert!(
            !recovered.blocks[3]
                .instructions
                .iter()
                .any(|inst| is_packed_spill(inst) || is_spill_instruction(inst)),
            "{target:?} {width_bits}-bit: hot loop 2 body must remain spill-free"
        );
    }
}
