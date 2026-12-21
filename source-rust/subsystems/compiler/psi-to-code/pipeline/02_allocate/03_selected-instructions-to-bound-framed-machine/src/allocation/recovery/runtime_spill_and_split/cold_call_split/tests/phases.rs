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
