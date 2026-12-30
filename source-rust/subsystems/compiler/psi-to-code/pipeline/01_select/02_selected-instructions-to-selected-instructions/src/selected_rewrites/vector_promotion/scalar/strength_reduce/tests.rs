// Unit tests for constant-multiply strength reduction, range-check folding, and shifted ALU fusion.

use super::super::fixtures::*;
use super::collect_vreg_gpr_and_uses;
use selected_instructions::{SelectedInstructionKind as Kind, *};
use semantic_vocabulary::{EdgeId, IntegerValue, MachineId, ObligationId, OperationId, ValueId};
use target::NativeTarget;

fn single_block_unit(
    fixture: &SelectedIrFixture,
    virtual_registers: Vec<VirtualRegister>,
    instructions: Vec<SelectedInstruction>,
    return_id: u32,
) -> SelectedFunction {
    fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            instructions,
            fixture.return_unit(return_id, 1),
        )],
    )
}

fn single_block_scalar(
    fixture: &SelectedIrFixture,
    virtual_registers: Vec<VirtualRegister>,
    instructions: Vec<SelectedInstruction>,
    return_register: u32,
    return_id: u32,
) -> SelectedFunction {
    fixture.function(
        virtual_registers,
        vec![block_from_raw_ids(
            0,
            1,
            instructions,
            fixture.full_return_scalar(return_id, return_register, 1),
        )],
    )
}

fn indexed_u64_registers(
    fixture: &SelectedIrFixture,
    count: u32,
    entry_count: u32,
    scratch_instruction_base: u32,
) -> Vec<VirtualRegister> {
    (0..count)
        .map(|id| {
            let origin = if id < entry_count {
                entry_origin(id as usize, u64::from(id) + 1)
            } else {
                scratch_origin(id + scratch_instruction_base, 0)
            };
            fixture.u64_register(id, origin)
        })
        .collect()
}

#[test]
fn collect_vreg_gpr_and_uses_counts_entry_defined_vregs() {
    let fixture = SelectedIrFixture::linux_x64();
    let function = single_block_unit(
        &fixture,
        fixture.u64_registers(&[
            (0, VirtualRegisterOrigin::ActivationOwner),
            (1, scratch_origin(1, 0)),
        ]),
        vec![
            fixture.materialize_u64(0, 1, 0),
            fixture.materialize_u64(1, 2, 1),
        ],
        2,
    );

    let (_is_gpr, defs, _uses, _pinned) = collect_vreg_gpr_and_uses(&function, fixture.gpr_class);
    assert_eq!(defs[0], 2, "ActivationOwner written once must have 2 defs");
    assert_eq!(
        defs[1], 1,
        "plain InstructionScratch written once has 1 def"
    );
}

#[test]
fn collect_vreg_gpr_and_uses_marks_spill_address_and_spill_slots_used_and_pinned() {
    let fixture = SelectedIrFixture::linux_arm64();
    let function = fixture.function_with_slots(
        vec![local_storage_slot(
            LocalStorageSlotId::Spill {
                register: VirtualRegisterId(2),
            },
            8,
            8,
        )],
        Vec::new(),
        fixture.u64_registers(&[
            (0, scratch_origin(0, 0)),
            (
                1,
                VirtualRegisterOrigin::SpillAddress {
                    instruction: SelectedInstructionId(0),
                    register: VirtualRegisterId(0),
                },
            ),
            (2, scratch_origin(0, 0)),
        ]),
        vec![block_from_raw_ids(0, 1, vec![], fixture.return_unit(0, 1))],
    );

    let (_is_gpr, _defs, uses, pinned) = collect_vreg_gpr_and_uses(&function, fixture.gpr_class);
    assert!(
        uses[0] >= 1 && pinned[0],
        "SpillAddress target must be used and pinned"
    );
    assert!(
        uses[1] >= 1 && pinned[1],
        "SpillAddress vreg must be used and pinned"
    );
    assert!(
        uses[2] >= 1 && pinned[2],
        "Spill local slot register must be used and pinned"
    );
}

#[test]
fn flags_dead_after_respects_cross_block_flag_readers() {
    let fixture = SelectedIrFixture::linux_arm64();
    let flag_units = &fixture.row(fixture.keys.compare_i64).implicit_defs;
    assert!(!flag_units.is_empty(), "AArch64 compare must define flags");

    let reader_block = block_from_raw_ids(
        1,
        2,
        vec![fixture.instruction(
            2,
            Kind::MaterializeBooleanEqual,
            fixture.keys.materialize_boolean,
            &[0],
        )],
        fixture.return_unit(3, 2),
    );
    let clobber_block = block_from_raw_ids(
        1,
        2,
        vec![instruction_with_implicit_effects(
            SelectedInstructionId(2),
            Kind::CompareI64Zero,
            fixture.keys.compare_i64,
            Default::default(),
            Default::default(),
            flag_units.as_slice().into(),
            Default::default(),
        )],
        fixture.return_unit(3, 2),
    );
    let entry_block = block_from_raw_ids(
        0,
        1,
        vec![fixture.materialize_u64(0, 0, 0)],
        fixture.jump(10, 1, 2, 1),
    );

    let blocks_live: SelectedBlocks = vec![entry_block.clone(), reader_block].into();
    let live_table = super::compute_flags_live_on_entry(&blocks_live, flag_units);
    assert!(
        live_table[1],
        "successor reading flags must mark entry live"
    );
    assert!(
        !super::flags_dead_after(
            &blocks_live[0].instructions,
            &blocks_live[0].terminator,
            0,
            flag_units,
            &live_table,
        ),
        "flags must not be considered dead when Jump successor reads them"
    );

    let blocks_dead: SelectedBlocks = vec![entry_block, clobber_block].into();
    let dead_table = super::compute_flags_live_on_entry(&blocks_dead, flag_units);
    assert!(
        !dead_table[1],
        "successor overwriting flags first must mark entry dead"
    );
    assert!(
        super::flags_dead_after(
            &blocks_dead[0].instructions,
            &blocks_dead[0].terminator,
            0,
            flag_units,
            &dead_table,
        ),
        "flags are dead when every successor overwrites flags before any read"
    );
}

#[test]
fn fold_branch_range_checks_guards_cross_block_flags_and_settlements() {
    let fixture = SelectedIrFixture::linux_x64();
    let flag_units = fixture
        .environment
        .physical()
        .model()
        .view_named("condition_flags")
        .unwrap()
        .units
        .clone();

    let make_successor =
        |block: u32, edge: u64| successor_from_raw_ids(block, u64::from(block + 1), edge);
    let make_settlement = |block: u32| SelectedBoundarySettlement {
        block: SelectedBlockId(block),
        instruction_index: 1,
        settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
            edge: EdgeId::new(1).unwrap(),
            execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
            ),
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            source: ValueId::new(1).unwrap(),
        },
    };
    let make_flag_reader = |instruction_id: u32| {
        instruction_with_implicit_effects(
            SelectedInstructionId(instruction_id),
            Kind::MaterializeBooleanEqual,
            fixture.keys.materialize_boolean,
            vec![plain_register_operand(
                0,
                VirtualRegisterId(1),
                register_model::RegisterOperandAccess::Def,
                fixture.gpr_class,
            )]
            .into(),
            flag_units.as_slice().into(),
            Default::default(),
            Default::default(),
        )
    };

    let make_function =
        |flag_reader_block: Option<u32>, settled_block: Option<u32>| SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                boundary_settlements: settled_block.into_iter().map(make_settlement).collect(),
                ..empty_contracts(
                    MachineId::new(1).unwrap(),
                    fixture.u64_registers(&[(0, entry_origin(0, 1)), (1, scratch_origin(20, 0))]),
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                block_from_raw_ids(
                    0,
                    1,
                    vec![fixture.compare_immediate(1, 0, IntegerValue::Unsigned(10))],
                    fixture.branch_u64_less_than(2, make_successor(2, 1), make_successor(1, 2)),
                ),
                block_from_raw_ids(
                    1,
                    2,
                    vec![fixture.compare_immediate(3, 0, IntegerValue::Unsigned(20))],
                    fixture.branch_u64_less_than(4, make_successor(3, 3), make_successor(2, 4)),
                ),
                block_from_raw_ids(
                    2,
                    3,
                    if flag_reader_block == Some(2) {
                        vec![make_flag_reader(20)]
                    } else {
                        vec![]
                    },
                    fixture.return_unit(5, 5),
                ),
                block_from_raw_ids(
                    3,
                    4,
                    if flag_reader_block == Some(3) {
                        vec![make_flag_reader(20)]
                    } else {
                        vec![]
                    },
                    fixture.return_unit(6, 6),
                ),
            ]
            .into(),
        };

    let mut plain = make_function(None, None);
    assert!(
        super::fold_branch_range_checks(
            &mut plain,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "should fold two-block range check when flags are dead and blocks are unsettled"
    );
    assert_eq!(plain.blocks.len(), 3);

    for (label, flag_block, settled_block) in [
        ("shared successor reads flags", Some(2), None),
        ("other successor reads flags", Some(3), None),
        ("first block has settlement", None, Some(0)),
        ("second block has settlement", None, Some(1)),
    ] {
        let mut function = make_function(flag_block, settled_block);
        assert!(
            !super::fold_branch_range_checks(
                &mut function,
                &fixture.environment,
                &fixture.keys,
                fixture.gpr_class
            ),
            "must not fold range check when {label}"
        );
        assert_eq!(function.blocks.len(), 4);
    }

    // Negative twin: non-Semantic successor role on `other2` must refuse folding.
    let mut non_semantic = make_function(None, None);
    if let SelectedTerminator::ConditionalBranchU64LessThan { when_less, .. } =
        &mut non_semantic.blocks[1].terminator
    {
        when_less.role = SelectedSuccessorRole::CaseDispatchContinuation;
    }
    assert!(
        !super::fold_branch_range_checks(
            &mut non_semantic,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "must not fold range check when other2 has a non-Semantic successor role"
    );
    assert_eq!(non_semantic.blocks.len(), 4);
}

#[test]
fn fold_select_range_checks_preserves_intervening_cmp2_flag_reader() {
    let fixture = SelectedIrFixture::linux_arm64();
    let select_key = fixture.keys.select_i64.unwrap();

    let build = |with_intervening_reader: bool| {
        let mut instructions = vec![
            fixture.materialize_u64(1, 0, 2),
            fixture.compare_immediate(2, 0, IntegerValue::Unsigned(20)),
            fixture.full_instruction(
                3,
                Kind::MaterializeBooleanU64LessThan,
                fixture.keys.materialize_boolean,
                &[1],
            ),
            fixture.compare_immediate(4, 0, IntegerValue::Unsigned(10)),
        ];
        if with_intervening_reader {
            instructions.push(fixture.full_instruction(
                5,
                Kind::MaterializeBooleanU64LessThan,
                fixture.keys.materialize_boolean,
                &[4],
            ));
        }
        instructions.push(fixture.full_instruction(
            6,
            Kind::SelectI64 {
                condition: SelectI64Condition::U64GreaterOrEqual,
            },
            select_key,
            &[1, 2, 3],
        ));
        single_block_unit(
            &fixture,
            indexed_u64_registers(&fixture, 5, 1, 100),
            instructions,
            9,
        )
    };

    let mut plain = build(false);
    assert!(
        super::fold_select_range_checks(
            &mut plain,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "plain select range check should fold"
    );
    assert!(
        plain.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::MaterializeBooleanU64LessOrEqual)),
        "folded select range check should materialize u64 <= (width - 1)"
    );

    let mut blocked = build(true);
    let original_length = blocked.blocks[0].instructions.len();
    assert!(
        !super::fold_select_range_checks(
            &mut blocked,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "must not overwrite cmp2 when an instruction between cmp2 and select reads flags"
    );
    assert_eq!(blocked.blocks[0].instructions.len(), original_length);

    // Positive: dst anchored as InstructionScratch { instruction: 6, operand: 2 } is rehomed to operand 0.
    let mut rehomed = build(false);
    std::sync::Arc::make_mut(&mut rehomed.contracts).virtual_registers[3].origin =
        scratch_origin(6, 2);
    assert!(super::fold_select_range_checks(
        &mut rehomed,
        &fixture.environment,
        &fixture.keys,
        fixture.gpr_class
    ));
    assert_eq!(
        rehomed.virtual_registers[3].origin,
        scratch_origin(6, 0),
        "rewritten SelectI64 dst scratch origin must be rehomed from operand 2 to operand 0"
    );

    // Negative 1: another referenced vreg anchored to the SelectI64 instruction blocks folding.
    let mut anchored_other = build(false);
    std::sync::Arc::make_mut(&mut anchored_other.contracts).virtual_registers[2].origin =
        scratch_origin(6, 1);
    assert!(
        !super::fold_select_range_checks(
            &mut anchored_other,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "must not rewrite SelectI64 when another virtual register anchors its origin to it"
    );

    // Negative 2: early_clobber operand on SelectI64 blocks folding.
    let mut early_clobber_select = build(false);
    early_clobber_select.blocks[0].instructions[4].operands[2].early_clobber = true;
    assert!(
        !super::fold_select_range_checks(
            &mut early_clobber_select,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "must not fold SelectI64 carrying an early_clobber operand"
    );
}

#[test]
fn fold_select_range_checks_invalidates_local_consts_on_overwrite() {
    let fixture = SelectedIrFixture::linux_arm64();
    let select_key = fixture.keys.select_i64.unwrap();
    let materialize_less = |id: u32, dst: u32| {
        fixture.full_instruction(
            id,
            Kind::MaterializeBooleanU64LessThan,
            fixture.keys.materialize_boolean,
            &[dst],
        )
    };
    let select_ge = |id: u32, true_reg: u32, false_reg: u32, dst: u32| {
        fixture.full_instruction(
            id,
            Kind::SelectI64 {
                condition: SelectI64Condition::U64GreaterOrEqual,
            },
            select_key,
            &[true_reg, false_reg, dst],
        )
    };

    // Case 1: v2 starts as MaterializeI64(0), is overwritten by MaterializeBoolean,
    // and is then passed as the false arm of SelectI64. It must NOT be treated as 0.
    let mut overwritten_by_mat_bool = single_block_unit(
        &fixture,
        indexed_u64_registers(&fixture, 4, 1, 200),
        vec![
            fixture.materialize_u64(1, 0, 2),
            fixture.compare_immediate(2, 0, IntegerValue::Unsigned(5)),
            materialize_less(3, 2),
            fixture.compare_immediate(4, 0, IntegerValue::Unsigned(20)),
            materialize_less(5, 1),
            fixture.compare_immediate(6, 0, IntegerValue::Unsigned(10)),
            select_ge(7, 1, 2, 3),
        ],
        99,
    );
    assert!(
        !super::fold_select_range_checks(
            &mut overwritten_by_mat_bool,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "MaterializeBoolean overwrite must invalidate prior local constant 0"
    );

    // Case 2: v3 starts as MaterializeI64(0), is overwritten by a folded SelectI64,
    // and is then passed as the false arm of a second SelectI64. Only the first folds.
    let mut overwritten_by_select = single_block_unit(
        &fixture,
        indexed_u64_registers(&fixture, 6, 1, 200),
        vec![
            fixture.materialize_u64(1, 0, 2),
            fixture.materialize_u64(2, 0, 3),
            fixture.compare_immediate(3, 0, IntegerValue::Unsigned(20)),
            materialize_less(4, 1),
            fixture.compare_immediate(5, 0, IntegerValue::Unsigned(10)),
            select_ge(6, 1, 2, 3),
            fixture.compare_immediate(7, 0, IntegerValue::Unsigned(40)),
            materialize_less(8, 4),
            fixture.compare_immediate(9, 0, IntegerValue::Unsigned(30)),
            select_ge(10, 4, 3, 5),
        ],
        99,
    );
    assert!(
        super::fold_select_range_checks(
            &mut overwritten_by_select,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "first select range check should fold"
    );
    assert!(
        overwritten_by_select.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::SelectI64 { .. })),
        "second select range check must not fold using stale local constant 0 for v3"
    );
}

#[test]
fn shifted_alu_and_select_range_respect_inlined_obligations_traps_and_unclaimed_work() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};

    let fixture = SelectedIrFixture::linux_arm64();
    let select_key = fixture
        .keys
        .for_semantic(MachineSemanticKind::SelectI64)
        .unwrap();

    let claimed_work_provenance = || {
        let operation_id = OperationId::new(1).unwrap();
        let mut provenance = SelectedInstructionProvenance::default();
        provenance.push_operation(operation_id);
        provenance.push_work(WorkSettlement {
            site: PsiProvenance::Operation(operation_id),
            units: 1,
        });
        provenance
    };
    let inlined_obligation_provenance = || {
        let mut provenance = SelectedInstructionProvenance::default();
        provenance
            .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(1).unwrap());
        provenance
    };

    // 1. Shifted-ALU fusion: work-bearing shift must not cross trapping ExactRemainderI64,
    //    must not cross intervening inlined_obligations, and must not merge unclaimed work.
    let build_shift_add = |shift_provenance: SelectedInstructionProvenance,
                           middle: Option<SelectedInstruction>| {
        let mut instructions = vec![fixture.instruction_with_provenance(
            1,
            Kind::ShiftLeftI64Immediate { shift: 2 },
            fixture.keys.extend_integer_word,
            &[0, 2],
            shift_provenance,
        )];
        if let Some(middle_instruction) = middle {
            instructions.push(middle_instruction);
        }
        instructions.push(fixture.full_instruction(
            3,
            Kind::WrappingAddI64,
            fixture.keys.add_i64,
            &[1, 2, 3],
        ));
        single_block_unit(
            &fixture,
            indexed_u64_registers(&fixture, 5, 2, 50),
            instructions,
            99,
        )
    };

    let mut plain_shift = build_shift_add(claimed_work_provenance(), None);
    assert!(
        super::fuse_shifted_alu_and_adds(
            &mut plain_shift,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "work-bearing shift without intervening barriers should fuse"
    );

    let trap_middle = fixture.full_instruction(
        2,
        Kind::ExactRemainderI64 {
            obligation: ObligationId::new(2).unwrap(),
            accepted_fact: facts
                .exact_facts
                .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32])),
        },
        fixture.keys.add_i64,
        &[0, 1, 4],
    );
    let mut trap_shift = build_shift_add(claimed_work_provenance(), Some(trap_middle));
    assert!(
        !super::fuse_shifted_alu_and_adds(
            &mut trap_shift,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "work-bearing shift must not fuse across trapping ExactRemainderI64"
    );

    let obligation_middle = fixture.instruction_with_provenance(
        2,
        Kind::WrappingAddI64,
        fixture.keys.add_i64,
        &[0, 1, 4],
        inlined_obligation_provenance(),
    );
    let mut obligation_shift = build_shift_add(claimed_work_provenance(), Some(obligation_middle));
    assert!(
        !super::fuse_shifted_alu_and_adds(
            &mut obligation_shift,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "work-bearing shift must not fuse across intervening inlined_obligations"
    );

    let mut unclaimed_work = SelectedInstructionProvenance::default();
    unclaimed_work.push_work(WorkSettlement {
        site: PsiProvenance::Operation(OperationId::new(7).unwrap()),
        units: 1,
    });
    let mut unclaimed_shift = build_shift_add(unclaimed_work, None);
    assert!(
        !super::fuse_shifted_alu_and_adds(
            &mut unclaimed_shift,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "shift with unclaimed work site must not fuse"
    );

    // 2. Select range check folding: inlined_obligations on compare or intervening trap
    //    with work-bearing compare must block folding.
    let mut build_select_range = |compare_provenance: SelectedInstructionProvenance,
                                  middle_trap: bool| {
        let mut instructions = vec![
            fixture.materialize_u64(1, 0, 2),
            fixture.instruction_with_provenance(
                2,
                Kind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(20),
                },
                fixture.keys.compare_i64_immediate,
                &[0],
                compare_provenance,
            ),
            fixture.full_instruction(
                3,
                Kind::MaterializeBooleanU64LessThan,
                fixture.keys.materialize_boolean,
                &[3],
            ),
        ];
        if middle_trap {
            instructions.push(fixture.full_instruction(
                4,
                Kind::ExactRemainderI64 {
                    obligation: ObligationId::new(3).unwrap(),
                    accepted_fact: facts.exact_facts.push(
                        optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
                    ),
                },
                fixture.keys.add_i64,
                &[0, 1, 5],
            ));
        }
        instructions.push(fixture.compare_immediate(5, 0, IntegerValue::Unsigned(10)));
        instructions.push(fixture.full_instruction(
            6,
            Kind::SelectI64 {
                condition: SelectI64Condition::U64GreaterOrEqual,
            },
            select_key,
            &[3, 2, 4],
        ));
        single_block_unit(
            &fixture,
            indexed_u64_registers(&fixture, 6, 2, 50),
            instructions,
            99,
        )
    };

    let mut ok_select = build_select_range(claimed_work_provenance(), false);
    assert!(
        super::fold_select_range_checks(
            &mut ok_select,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "work-bearing select range check without barriers should fold"
    );

    let mut obligation_select = build_select_range(inlined_obligation_provenance(), false);
    assert!(
        !super::fold_select_range_checks(
            &mut obligation_select,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "select range check with inlined_obligations must not fold"
    );

    let mut trap_select = build_select_range(claimed_work_provenance(), true);
    assert!(
        !super::fold_select_range_checks(
            &mut trap_select,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "work-bearing select range check must not move work across trapping ExactRemainderI64"
    );
}

#[test]
fn signed_remainder_by_power_of_two_preserves_scratch_operand_invariants() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    let fixture = SelectedIrFixture::linux_arm64();
    let mut function = single_block_scalar(
        &fixture,
        fixture.i64_registers(&[
            (0, entry_origin(0, 1)),
            (1, scratch_origin(1, 0)),
            (2, result_origin(2, 2)),
        ]),
        vec![
            fixture.materialize_i64(1, 8, 1),
            fixture.full_instruction(
                2,
                Kind::ExactRemainderI64 {
                    obligation: ObligationId::new(1).unwrap(),
                    accepted_fact: facts.exact_facts.push(
                        optimization_core::AcceptedObligationFactIdentity::from_bytes([7; 32]),
                    ),
                },
                fixture.keys.remainder_i64,
                &[0, 1, 2],
            ),
        ],
        2,
        3,
    );

    assert!(
        super::strength_reduce_constant_multiplies(
            &mut function,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "signed remainder by power of two should strength-reduce"
    );
    assert!(
        function.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(
                instruction.kind,
                Kind::ShiftLeftI64Immediate { shift: 3 }
            )),
        "expected ShiftLeftI64Immediate shift=3 in lowered signed remainder"
    );
    verify_selected_function_invariants(&function)
        .expect("lowered signed remainder must preserve all InstructionScratch operand bounds");
}

#[test]
fn fuse_shifted_alu_guards_implicit_defs_and_use_early_clobber() {
    let fixture = SelectedIrFixture::linux_arm64();
    let flag_unit = fixture.row(fixture.keys.compare_i64).implicit_defs[0];

    let build = |add_implicit_def: bool, shift_use_early_clobber: bool| {
        let mut shift = fixture.full_instruction(
            1,
            Kind::ShiftLeftI64Immediate { shift: 2 },
            fixture.keys.extend_integer_word,
            &[0, 2],
        );
        if shift_use_early_clobber {
            shift.operands[0].early_clobber = true;
        }
        let mut add =
            fixture.full_instruction(2, Kind::WrappingAddI64, fixture.keys.add_i64, &[1, 2, 3]);
        if add_implicit_def {
            add.implicit_defs = vec![flag_unit].into();
        }
        single_block_scalar(
            &fixture,
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, scratch_origin(1, 1)),
                (3, scratch_origin(2, 2)),
            ]),
            vec![shift, add],
            3,
            3,
        )
    };

    let mut clean = build(false, false);
    assert!(super::fuse_shifted_alu_and_adds(
        &mut clean,
        &fixture.environment,
        &fixture.keys,
        fixture.gpr_class
    ));
    let mut implicit_def_add = build(true, false);
    assert!(
        !super::fuse_shifted_alu_and_adds(
            &mut implicit_def_add,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "must not overwrite an add instruction with non-empty implicit_defs"
    );
    let mut early_clobber_shift = build(false, true);
    assert!(
        !super::fuse_shifted_alu_and_adds(
            &mut early_clobber_shift,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class
        ),
        "must not fuse across an early_clobber shift Use operand"
    );
}

#[test]
fn strength_reduce_power_of_two_multiplies_to_shift_on_x86_and_aarch64() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let fixture = SelectedIrFixture::for_target(target);
        let make_mul_registers = || {
            fixture.i64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(0, 0)),
                (2, scratch_origin(1, 2)),
            ])
        };

        // An exact bound in the current block can prove a variable factor.
        // A two-element interval does not justify that rewrite.
        for upper in [8, 9] {
            let mut product = single_block_scalar(
                &fixture,
                fixture.i64_registers(&[
                    (0, entry_origin(0, 1)),
                    (1, entry_origin(1, 2)),
                    (2, scratch_origin(0, 2)),
                ]),
                vec![fixture.full_instruction(
                    0,
                    Kind::WrappingMultiplyI64,
                    fixture.keys.multiply_i64,
                    &[0, 1, 2],
                )],
                2,
                1,
            );
            let ranges = SelectedValueRanges {
                register_ranges: Default::default(),
                block_offsets: [0, 1].into(),
                block_entries: [(
                    VirtualRegisterId(1),
                    operation_evidence::value_ranges::ValueRange::new(8, upper).unwrap(),
                )]
                .into(),
            };
            assert_eq!(
                super::reduce_products_with_ranges(
                    &mut product,
                    &fixture.environment,
                    &fixture.keys,
                    fixture.gpr_class,
                    Some(&ranges)
                ),
                upper == 8
            );
            assert_eq!(
                product.blocks[0].instructions[0].kind,
                if upper == 8 {
                    Kind::ShiftLeftI64Immediate { shift: 3 }
                } else {
                    Kind::WrappingMultiplyI64
                }
            );
        }

        // Positive twins: WrappingMultiplyI64 by 2, 4, 8, 64 lowers to ShiftLeftI64Immediate.
        for (factor, expected_shift) in [(2u64, 1u8), (4, 2), (8, 3), (64, 6)] {
            let mut function = single_block_scalar(
                &fixture,
                make_mul_registers(),
                vec![
                    fixture.materialize_u64(0, u128::from(factor), 1),
                    fixture.full_instruction(
                        1,
                        Kind::WrappingMultiplyI64,
                        fixture.keys.multiply_i64,
                        &[0, 1, 2],
                    ),
                ],
                2,
                2,
            );
            assert!(
                super::strength_reduce_constant_multiplies(
                    &mut function,
                    &fixture.environment,
                    &fixture.keys,
                    fixture.gpr_class
                ),
                "expected strength reduction for factor {factor} on {target:?}"
            );
            assert_eq!(
                function.blocks[0].instructions[1].kind,
                Kind::ShiftLeftI64Immediate {
                    shift: expected_shift,
                },
                "expected shift {expected_shift} for factor {factor} on {target:?}"
            );
        }

        // Negative twin: non-power-of-2 factor (7) does not lower to ShiftLeftI64Immediate.
        let mut non_pow2_function = single_block_scalar(
            &fixture,
            make_mul_registers(),
            vec![
                fixture.materialize_u64(0, 7, 1),
                fixture.full_instruction(
                    1,
                    Kind::WrappingMultiplyI64,
                    fixture.keys.multiply_i64,
                    &[0, 1, 2],
                ),
            ],
            2,
            2,
        );
        super::strength_reduce_constant_multiplies(
            &mut non_pow2_function,
            &fixture.environment,
            &fixture.keys,
            fixture.gpr_class,
        );
        assert!(
            matches!(
                non_pow2_function.blocks[0].instructions[1].kind,
                Kind::WrappingMultiplyI64 | Kind::WrappingMultiplyI64Immediate { immediate: 7 }
            ),
            "non-power-of-2 multiply must remain a multiply on {target:?}"
        );

        // WrappingMultiplyI64Immediate: power-of-2/0/1 reduces, non-power-of-2 (3, 5, 6, -4) stays multiply.
        if let Some(mul_imm_key) = fixture.keys.multiply_i64_immediate
            && fixture.environment.constraint(mul_imm_key).is_some()
        {
            let build_immediate = |immediate: i32| {
                single_block_scalar(
                    &fixture,
                    fixture.i64_registers(&[(0, entry_origin(0, 1)), (1, scratch_origin(0, 1))]),
                    vec![fixture.full_instruction(
                        0,
                        Kind::WrappingMultiplyI64Immediate { immediate },
                        mul_imm_key,
                        &[0, 1],
                    )],
                    1,
                    1,
                )
            };

            for (immediate, expected_kind) in [
                (
                    0,
                    Kind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::unsigned(0),
                    },
                ),
                (1, Kind::CopyI64),
                (2, Kind::ShiftLeftI64Immediate { shift: 1 }),
                (4, Kind::ShiftLeftI64Immediate { shift: 2 }),
                (8, Kind::ShiftLeftI64Immediate { shift: 3 }),
                (64, Kind::ShiftLeftI64Immediate { shift: 6 }),
            ] {
                let mut function = build_immediate(immediate);
                assert!(super::strength_reduce_constant_multiplies(
                    &mut function,
                    &fixture.environment,
                    &fixture.keys,
                    fixture.gpr_class,
                ));
                assert_eq!(function.blocks[0].instructions[0].kind, expected_kind);
            }

            for non_pow2 in [3, 5, 6, -4] {
                let mut function = build_immediate(non_pow2);
                assert!(!super::strength_reduce_constant_multiplies(
                    &mut function,
                    &fixture.environment,
                    &fixture.keys,
                    fixture.gpr_class,
                ));
                assert_eq!(
                    function.blocks[0].instructions[0].kind,
                    Kind::WrappingMultiplyI64Immediate {
                        immediate: non_pow2,
                    }
                );
            }
        }
    }
}
