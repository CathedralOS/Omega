// Unit and integration tests for `aegraph` scalar/SIMD rewrites, Sethi-Ullman
// register-pressure DP, barrier safety, and metadata compaction.

use super::*;
use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
use register_environment::baseline_target_register_environment;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunctionContracts,
    SelectedTerminator,
};
use semantic_vocabulary::{BlockId, EdgeId, MachineId, ValueId};
use std::sync::Arc;
use target::NativeTarget;
use target_vocabulary::TerminalPsiProvenance;

fn u64_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

fn i64_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap())
}

/// Helper: build a single-block leaf function with `n_params` 64-bit entry
/// parameters (`v0..v{n-1}`), a body of instructions, and `ReturnScalar(ret_vreg)`.
pub(super) fn build_single_block_fn(
    target: NativeTarget,
    n_params: u32,
    extra_vregs: u32,
    insts: Vec<SelectedInstruction>,
    ret_vreg: VirtualRegisterId,
) -> (
    SelectedFunction,
    ValidatedTargetRegisterEnvironment,
    SelectedConstraintKeys,
    RegisterClassId,
) {
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let gpr64_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let ret_id = SelectedInstructionId(insts.len() as u32);

    let mut vregs = Vec::new();
    for i in 0..n_params {
        vregs.push(VirtualRegister {
            id: VirtualRegisterId(i),
            scalar_type: i64_type(),
            class: gpr64_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: i as usize,
                source_value: ValueId::new(u64::from(100 + i)).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }
    for i in 0..extra_vregs {
        let vid = n_params + i;
        vregs.push(VirtualRegister {
            id: VirtualRegisterId(vid),
            scalar_type: u64_type(),
            class: gpr64_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(i),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }

    let ret_inst = SelectedInstruction {
        id: ret_id,
        kind: SelectedInstructionKind::ReturnScalar,
        constraint: keys.return_i64,
        operands: make_operands(ret_row, &[ret_vreg]).into(),
        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
        clobbers: (ret_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let block = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: insts,
        terminator: SelectedTerminator::Return {
            instruction: ret_inst,
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    };

    let contracts = SelectedFunctionContracts {
        structural_block_parameters: Vec::new(),
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: TerminalPsiProvenance {
            operations: Vec::new(),
            edges: vec![EdgeId::new(1).unwrap()],
        },
        structural: None,
        local_storage_slots: Vec::new(),
        outgoing_arguments: Vec::new(),
        calls: Vec::new(),
        normalized_foreign_calls: Vec::new(),
        memory_accesses: Vec::new(),
        boundary_settlements: Vec::new(),
        virtual_registers: vregs,
    };
    let func = SelectedFunction {
        entry_block: SelectedBlockId(0),
        blocks: vec![block].into(),
        contracts: Arc::new(contracts),
    };
    (func, env, keys, gpr64_class)
}

#[test]
fn immediate_products_preserve_the_original_checked_operands() {
    use SelectedInstructionKind as Kind;
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([39; 32]);
    for factor in [
        i64::from(i32::MIN) - 1,
        i64::from(i32::MIN),
        -129,
        -128,
        17,
        48,
        127,
        129,
        i64::from(i32::MAX),
        i64::from(i32::MAX) + 2,
        i64::from(u32::MAX),
    ] {
        for (left, right) in [(0, 1), (1, 0)] {
            for checked in [false, true] {
                let build = |node, destination| {
                    rows.build_instruction(
                        node,
                        VirtualRegisterId(destination),
                        SelectedInstructionId(destination - 1),
                        SelectedInstructionProvenance::default(),
                        |child| Some(VirtualRegisterId(child.0)),
                    )
                    .unwrap()
                };
                let literal = build(ENode::Const(factor as u64), 1);
                let mut product = build(ENode::Mul(EClassId(left), EClassId(right)), 2);
                if checked {
                    product.kind = Kind::ExactMultiplyI64 {
                        obligation,
                        accepted_fact,
                    };
                }
                let (mut function, env, keys, class) = build_single_block_fn(
                    target,
                    1,
                    2,
                    vec![literal, product],
                    VirtualRegisterId(2),
                );
                optimize_function_aegraph(&mut function, &env, &keys, class, None);
                selected_instructions::verify_selected_function_invariants(&function).unwrap();
                let selected = &function.blocks[0].instructions;
                let Ok(immediate) = i32::try_from(factor) else {
                    assert!(!selected.iter().any(|row| matches!(
                        row.kind,
                        Kind::ExactMultiplyI64Immediate { .. }
                            | Kind::WrappingMultiplyI64Immediate { .. }
                    )));
                    continue;
                };
                let expected = if checked {
                    Kind::ExactMultiplyI64Immediate {
                        immediate,
                        obligation,
                        accepted_fact,
                    }
                } else {
                    Kind::WrappingMultiplyI64Immediate { immediate }
                };
                assert_eq!(selected.len(), 1, "factor {factor} {selected:?}");
                assert_eq!(selected[0].kind, expected, "factor {factor}");
                assert_eq!(
                    selected[0].operands[0].virtual_register,
                    VirtualRegisterId(0)
                );
                assert_eq!(
                    selected[0].operands[1].virtual_register,
                    VirtualRegisterId(2)
                );
            }
        }
    }
}

#[test]
fn aegraph_dp_prefers_add_shifted_left_over_mul_by_3_5_9_on_both_isas() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        for (multiplier, expected_shift) in [(3u64, 1u8), (5, 2), (9, 3)] {
            let env = baseline_target_register_environment(target).unwrap();
            let keys = env.selected_keys();
            let mat_row = env.constraint(keys.materialize_i64).unwrap();
            let mul_row = env.constraint(keys.multiply_i64).unwrap();

            let insts = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(u128::from(multiplier)),
                    },
                    constraint: keys.materialize_i64,
                    operands: make_operands(mat_row, &[VirtualRegisterId(1)]).into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::WrappingMultiplyI64,
                    constraint: keys.multiply_i64,
                    operands: make_operands(
                        mul_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(1),
                            VirtualRegisterId(2),
                        ],
                    )
                    .into(),
                    implicit_uses: (mul_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mul_row.implicit_defs.as_slice()).into(),
                    clobbers: (mul_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            let (mut func, env, keys, gpr64) =
                build_single_block_fn(target, 1, 2, insts, VirtualRegisterId(2));

            let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
            assert!(
                changed,
                "expected x * {multiplier} to optimize on {target:?}"
            );
            assert_eq!(func.blocks[0].instructions.len(), 1);
            assert_eq!(
                func.blocks[0].instructions[0].kind,
                SelectedInstructionKind::AddShiftedLeftI64 {
                    shift: expected_shift
                }
            );
            selected_instructions::verify_selected_function_invariants(&func).unwrap();
        }
    }
}

#[test]
fn aegraph_dp_fuses_multiply_add_into_madd_on_aarch64_and_keeps_valid_on_x86_64() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mul_row = env.constraint(keys.multiply_i64).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();

        // v3 = v0 * v1; v4 = v2 + v3; return v4
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::WrappingMultiplyI64,
                constraint: keys.multiply_i64,
                operands: make_operands(
                    mul_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(1),
                        VirtualRegisterId(3),
                    ],
                )
                .into(),
                implicit_uses: (mul_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mul_row.implicit_defs.as_slice()).into(),
                clobbers: (mul_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::WrappingAddI64,
                constraint: keys.add_i64,
                operands: make_operands(
                    add_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                        VirtualRegisterId(4),
                    ],
                )
                .into(),
                implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                clobbers: (add_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 3, 2, insts, VirtualRegisterId(4));

        let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
        if target.architecture == Architecture::Aarch64 {
            assert!(
                changed,
                "expected a + b * c to fuse into MultiplyAddI64 on AArch64"
            );
            assert_eq!(func.blocks[0].instructions.len(), 1);
            assert_eq!(
                func.blocks[0].instructions[0].kind,
                SelectedInstructionKind::MultiplyAddI64
            );
        } else {
            // x86-64 has no MultiplyAddI64 encoding; must NOT emit invalid madd.
            assert!(
                !func.blocks[0]
                    .instructions
                    .iter()
                    .any(|i| i.kind == SelectedInstructionKind::MultiplyAddI64)
            );
        }
        selected_instructions::verify_selected_function_invariants(&func).unwrap();
    }
}

#[test]
fn aegraph_eliminates_redundant_algebra_and_uses_proved_value_ranges() {
    let target = NativeTarget::macos_arm64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let sub_row = env.constraint(keys.subtract_i64).unwrap();
    let ext_row = env.constraint(keys.extend_integer_word).unwrap();

    // v1 = v0 ^ v0 (= 0)
    // v2 = ZeroExtendU8(v0) (elided via ProvedValueRanges: 0 <= v0 <= 255!)
    // v3 = v2 + v1 (= v0 + 0 = v0!)
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::BitwiseXorI64,
            constraint: keys.subtract_i64,
            operands: make_operands(
                sub_row,
                &[
                    VirtualRegisterId(0),
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                ],
            )
            .into(),
            implicit_uses: (sub_row.implicit_uses.as_slice()).into(),
            implicit_defs: (sub_row.implicit_defs.as_slice()).into(),
            clobbers: (sub_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::ZeroExtendU8,
            constraint: keys.extend_integer_word,
            operands: make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]).into(),
            implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
            clobbers: (ext_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: keys.add_i64,
            operands: make_operands(
                add_row,
                &[
                    VirtualRegisterId(2),
                    VirtualRegisterId(1),
                    VirtualRegisterId(3),
                ],
            )
            .into(),
            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
            clobbers: (add_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];
    let (mut func, env, keys, gpr64) =
        build_single_block_fn(target, 1, 3, insts, VirtualRegisterId(3));

    // Prove `0 <= v0 <= 200` (fits in u8!).
    let ranges = MachineValueRanges {
        parameters: vec![(ValueId::new(100).unwrap(), ValueRange::new(0, 200).unwrap())],
        return_range: None,
    };

    let changed = optimize_function_aegraph(
        &mut func,
        &env,
        &keys,
        gpr64,
        Some(EntryRanges::external(&ranges)),
    );
    assert!(changed);
    // Entire 3-instruction chain collapses to a single CopyI64(v0 -> v3)!
    assert_eq!(func.blocks[0].instructions.len(), 1);
    assert_eq!(
        func.blocks[0].instructions[0].kind,
        SelectedInstructionKind::CopyI64
    );
    assert_eq!(
        func.blocks[0].instructions[0].operands[0].virtual_register,
        VirtualRegisterId(0)
    );
    assert_eq!(
        func.blocks[0].instructions[0].operands[1].virtual_register,
        VirtualRegisterId(3)
    );
    selected_instructions::verify_selected_function_invariants(&func).unwrap();
}

#[test]
fn sibling_multiply_adds_share_one_product() {
    let mut eg = AeGraph::with_capacity(16);
    let lhs = eg.add(ENode::External(VirtualRegisterId(0)));
    let rhs = eg.add(ENode::External(VirtualRegisterId(1)));
    let product = eg.add(ENode::Mul(lhs, rhs));
    let mut roots = Vec::new();
    for reg in 2..5 {
        let addend = eg.add(ENode::External(VirtualRegisterId(reg)));
        let root = eg.add(ENode::Add(product, addend));
        assert!(eg.add_equivalent(root, ENode::Madd { lhs, rhs, addend }));
        roots.push(root);
    }
    // The product cannot depend on one of its own consumers.
    assert!(!eg.add_equivalent(product, ENode::Add(roots[0], lhs)));
    let model = TargetCostModel::for_architecture(Architecture::Aarch64);
    let tree = DpExtraction::solve(&eg, &model);
    let dag = DpExtraction::solve_roots(&eg, &model, &roots);
    let selected = |plan: &DpExtraction| {
        plan.schedule_roots(&eg, &roots)
            .into_iter()
            .map(|c| eg.node(plan.class_cost(&eg, c).unwrap().best_node))
            .filter(|n| !matches!(n, ENode::External(_)))
            .collect::<Vec<_>>()
    };
    let before = selected(&tree);
    let after = selected(&dag);
    assert_eq!(before.len(), 3);
    assert!(before.iter().all(|n| matches!(n, ENode::Madd { .. })));
    assert_eq!(after.len(), 4);
    assert_eq!(after[0], ENode::Mul(lhs, rhs));
    assert!(
        after[1..]
            .iter()
            .all(|n| matches!(n, ENode::Add(p, _) if *p == product))
    );
    let cycles = |nodes: &[ENode]| nodes.iter().map(|&n| model.node_latency(n)).sum::<u32>();
    assert_eq!((cycles(&before), cycles(&after)), (9, 6));
    assert_eq!(
        after,
        selected(&DpExtraction::solve_roots(&eg, &model, &roots))
    );

    // Speculative reuse must pay for the producer in the final comparison.
    let mut expensive_product = model;
    expensive_product.table.mul.latency = 9;
    let rejected = DpExtraction::solve_roots(&eg, &expensive_product, &roots);
    assert_eq!(before, selected(&rejected));
}

#[test]
fn sethi_ullman_dp_reorders_asymmetric_tree_to_reduce_peak_register_pressure() {
    // Build an asymmetric expression tree:
    //   left  = v0 + v1 (regs_needed = 2)
    //   right = ((v2 + v3) + (v4 + v5)) (regs_needed = 3)
    //   root  = left + right
    // Evaluating `left` first holds `left` live while computing `right` (peak = 4).
    // Sethi-Ullman schedules `right` (regs=3) BEFORE `left` (regs=2) -> peak = 3!
    let mut eg = AeGraph::with_capacity(16);
    let v0 = eg.add(ENode::External(VirtualRegisterId(0)));
    let v1 = eg.add(ENode::External(VirtualRegisterId(1)));
    let v2 = eg.add(ENode::External(VirtualRegisterId(2)));
    let v3 = eg.add(ENode::External(VirtualRegisterId(3)));
    let v4 = eg.add(ENode::External(VirtualRegisterId(4)));
    let v5 = eg.add(ENode::External(VirtualRegisterId(5)));

    let left = eg.add(ENode::Add(v0, v1));
    let r_a = eg.add(ENode::Add(v2, v3));
    let r_b = eg.add(ENode::Add(v4, v5));
    let right = eg.add(ENode::Add(r_a, r_b));
    let root = eg.add(ENode::Add(left, right));

    let model = TargetCostModel::for_architecture(Architecture::Aarch64);
    let dp = DpExtraction::solve(&eg, &model);

    assert_eq!(dp.class_cost(&eg, left).unwrap().regs_needed, 2);
    assert_eq!(dp.class_cost(&eg, right).unwrap().regs_needed, 3);
    assert_eq!(dp.class_cost(&eg, root).unwrap().regs_needed, 3);

    let schedule = dp.schedule_roots(&eg, &[root]);
    let pos_left = schedule.iter().position(|&c| c == left).unwrap();
    let pos_right = schedule.iter().position(|&c| c == right).unwrap();
    assert!(
        pos_right < pos_left,
        "Sethi-Ullman must schedule heavier child `right` (regs=3) before `left` (regs=2)"
    );

    let peak = dp_extract::measure_peak_live_regs(&eg, &dp, &schedule, &[root]);
    assert!(
        peak <= 3,
        "expected Sethi-Ullman schedule peak live regs <= 3, got {peak}"
    );
}

#[test]
fn sethi_ullman_spill_penalty_steers_choice_under_tight_register_budget() {
    // Suppose class C has two equivalent representations:
    //   Form A: Add(v0, v1) where v0, v1 are deep trees (regs_needed = 4, cycles = 4)
    //   Form B: ShlImm(v0, 1) (regs_needed = 3, cycles = 5 via chain of shifts)
    // Under a generous register budget (24), DP picks Form A (4 cycles < 5 cycles).
    // Under a tight register budget (3) with spill_penalty = 5, Form A costs
    // 4 + (4 - 3) * 5 = 9 cycles, so DP picks Form B (5 cycles, 0 spills)!
    let mut eg = AeGraph::with_capacity(16);
    let a = eg.add(ENode::External(VirtualRegisterId(0)));
    let b = eg.add(ENode::External(VirtualRegisterId(1)));
    let c = eg.add(ENode::External(VirtualRegisterId(2)));
    let d = eg.add(ENode::External(VirtualRegisterId(3)));
    // Two 2-reg subtrees -> binary combine needs 3 regs.
    let t1 = eg.add(ENode::Add(a, b));
    let t2 = eg.add(ENode::Add(c, d));
    let high_reg_root = eg.add(ENode::Add(t1, t2)); // cycles = 3, regs = 3

    // Add a slower but lower-register equivalent (regs = 2, cycles = 4):
    let s1 = eg.add(ENode::ShlImm(t1, 1));
    let s2 = eg.add(ENode::ShlImm(s1, 1));
    let s3 = eg.add(ENode::ShlImm(s2, 1)); // cycles = 4, regs = 2
    eg.union_acyclic(high_reg_root, s3);
    eg.rebuild();

    let wide_budget = TargetCostModel {
        target_reg_budget: 24,
        spill_penalty_per_reg: 5,
        ..TargetCostModel::for_architecture(Architecture::Aarch64)
    };
    let dp_wide = DpExtraction::solve(&eg, &wide_budget);
    let chosen_wide = dp_wide.class_cost(&eg, high_reg_root).unwrap();
    assert_eq!(chosen_wide.cycle_cost, 3);
    assert_eq!(chosen_wide.regs_needed, 3);

    let tight_budget = TargetCostModel {
        target_reg_budget: 2,
        spill_penalty_per_reg: 5,
        ..TargetCostModel::for_architecture(Architecture::Aarch64)
    };
    let dp_tight = DpExtraction::solve(&eg, &tight_budget);
    let chosen_tight = dp_tight.class_cost(&eg, high_reg_root).unwrap();
    assert_eq!(chosen_tight.regs_needed, 2);
    assert_eq!(chosen_tight.total_cost, 4);
}

#[test]
fn aegraph_respects_memory_and_flag_barriers_without_reordering() {
    let target = NativeTarget::linux_x64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let mul_row = env.constraint(keys.multiply_i64).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();

    // Compare sets flags -> Mul(v0, 4) runs WHILE FLAGS ARE LIVE -> MaterializeBoolean reads flags.
    // On x86-64, ShiftLeftI64Immediate clobbers RFLAGS, so aegraph MUST NOT
    // introduce ShiftLeftI64Immediate while flags are live!
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::CompareI64,
            constraint: keys.compare_i64,
            operands: make_operands(cmp_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]).into(),
            implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
            implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
            clobbers: (cmp_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(4),
            },
            constraint: keys.materialize_i64,
            operands: make_operands(mat_row, &[VirtualRegisterId(2)]).into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::WrappingMultiplyI64,
            constraint: keys.multiply_i64,
            operands: make_operands(
                mul_row,
                &[
                    VirtualRegisterId(0),
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                ],
            )
            .into(),
            implicit_uses: (mul_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mul_row.implicit_defs.as_slice()).into(),
            clobbers: (mul_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::MaterializeBooleanEqual,
            constraint: keys.materialize_boolean,
            operands: make_operands(mat_bool_row, &[VirtualRegisterId(4)]).into(),
            implicit_uses: (mat_bool_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_bool_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_bool_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let (mut func, env, keys, gpr64) =
        build_single_block_fn(target, 2, 3, insts, VirtualRegisterId(4));
    let _ = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);

    // CompareI64 must remain before MaterializeBooleanEqual, and no
    // ShiftLeftI64Immediate may have been introduced across live flags.
    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    let cmp_pos = kinds
        .iter()
        .position(|k| *k == SelectedInstructionKind::CompareI64)
        .unwrap();
    let bool_pos = kinds
        .iter()
        .position(|k| *k == SelectedInstructionKind::MaterializeBooleanEqual)
        .unwrap();
    assert!(cmp_pos < bool_pos);
    assert!(
        !kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::ShiftLeftI64Immediate { .. })),
        "must not emit flag-clobbering ShiftLeftI64Immediate while RFLAGS are live"
    );
    selected_instructions::verify_selected_function_invariants(&func).unwrap();
}

#[test]
fn aegraph_fuses_chained_shifts_and_eliminates_double_negation() {
    let target = NativeTarget::macos_arm64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let ext_row = env.constraint(keys.extend_integer_word).unwrap();

    // v1 = ~v0; v2 = ~v1 (= v0); v3 = v2 << 2; v4 = v3 << 3 (= v0 << 5)
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::BitwiseNotI64,
            constraint: keys.extend_integer_word,
            operands: make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]).into(),
            implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
            clobbers: (ext_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::BitwiseNotI64,
            constraint: keys.extend_integer_word,
            operands: make_operands(ext_row, &[VirtualRegisterId(1), VirtualRegisterId(2)]).into(),
            implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
            clobbers: (ext_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
            constraint: keys.extend_integer_word,
            operands: make_operands(ext_row, &[VirtualRegisterId(2), VirtualRegisterId(3)]).into(),
            implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
            clobbers: (ext_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
            constraint: keys.extend_integer_word,
            operands: make_operands(ext_row, &[VirtualRegisterId(3), VirtualRegisterId(4)]).into(),
            implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
            clobbers: (ext_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let (mut func, env, keys, gpr64) =
        build_single_block_fn(target, 1, 4, insts, VirtualRegisterId(4));
    let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
    assert!(changed);
    assert_eq!(func.blocks[0].instructions.len(), 1);
    assert_eq!(
        func.blocks[0].instructions[0].kind,
        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 5 }
    );
    assert_eq!(
        func.blocks[0].instructions[0].operands[0].virtual_register,
        VirtualRegisterId(0)
    );
    selected_instructions::verify_selected_function_invariants(&func).unwrap();
}

#[test]
fn aegraph_only_folds_a_shift_across_an_independent_load_with_lookback() {
    let target = NativeTarget::macos_arm64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let load_key = keys.load64.unwrap();
    let load_row = env.constraint(load_key).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let ext_row = env.constraint(keys.extend_integer_word).unwrap();

    // v1 = v0 << 2; v2 = Load64(v0); v3 = v2 + v1
    // Load64 is a memory barrier splitting v1 and v3 into separate regions;
    // Load64 must stay in order and never be moved or fused.
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
            constraint: keys.extend_integer_word,
            operands: make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(1)]).into(),
            implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
            clobbers: (ext_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load_key,
            operands: make_operands(load_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]).into(),
            implicit_uses: (load_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load_row.implicit_defs.as_slice()).into(),
            clobbers: (load_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: keys.add_i64,
            operands: make_operands(
                add_row,
                &[
                    VirtualRegisterId(2),
                    VirtualRegisterId(1),
                    VirtualRegisterId(3),
                ],
            )
            .into(),
            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
            clobbers: (add_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    for (load_base, lookback) in [(0, false), (1, false), (0, true), (1, true)] {
        let mut body = insts.clone();
        body[1].operands[0].virtual_register = VirtualRegisterId(load_base);
        let load = body[1].clone();
        let (mut function, environment, keys, class) =
            build_single_block_fn(target, 1, 3, body, VirtualRegisterId(3));
        let mut model = TargetCostModel::for_architecture(target.architecture);
        model.search.lookback = lookback;
        let machine = selected_instruction_analyses::FunctionMachineContext::baseline(
            &function,
            &environment,
        );
        optimize_function_aegraph_with_model(
            &mut function,
            &environment,
            &keys,
            class,
            None,
            &model,
            &machine,
        );
        let output = &function.blocks[0].instructions;
        if load_base == 0 && lookback {
            assert_eq!(output.len(), 2);
            assert_eq!(output[0], load);
            assert_eq!(
                output[1].kind,
                SelectedInstructionKind::AddShiftedLeftI64 { shift: 2 }
            );
            assert_eq!(output[1].operands[0].virtual_register, VirtualRegisterId(2));
            assert_eq!(output[1].operands[1].virtual_register, VirtualRegisterId(0));
        } else {
            assert_eq!(output.len(), 3);
            assert_eq!(output[0], insts[0]);
            assert_eq!(output[1], load);
        }
        selected_instructions::verify_selected_function_invariants(&function).unwrap();
    }
}

#[test]
fn calibrated_cost_tables_match_aarch64_m4_and_x86_64_zen4_specs() {
    let arm = TargetCostModel::for_architecture(Architecture::Aarch64);
    assert_eq!(arm.target_reg_budget, 24);
    assert_eq!(arm.target_vec_reg_budget, 24);
    assert_eq!(arm.table.alu.latency, 1);
    assert_eq!(arm.table.shifted_alu.latency, 1);
    assert_eq!(arm.table.mul.latency, 3);
    assert_eq!(arm.table.madd.latency, 3);
    assert_eq!(arm.table.msub.latency, 3);
    assert!(arm.table.madd.latency < arm.table.mul.latency + arm.table.alu.latency);
    assert!(arm.table.msub.latency < arm.table.mul.latency + arm.table.alu.latency);
    assert_eq!(arm.table.select.latency, 1);
    assert!(
        arm.table.simd.mla_i32.latency
            < arm.table.simd.mul_i32.latency + arm.table.simd.int_alu.latency
    );

    let x86 = TargetCostModel::for_architecture(Architecture::X86_64);
    assert_eq!(x86.target_reg_budget, 12);
    assert_eq!(x86.target_vec_reg_budget, 14);
    assert_eq!(x86.table.alu.latency, 1);
    assert_eq!(x86.table.lea_3op.latency, 1);
    assert_eq!(x86.table.mul.latency, 3);
    assert_eq!(x86.table.select.latency, 2);
    let simd = x86.table.simd;
    assert_eq!(
        simd.mla_i16.latency,
        simd.mul_i16.latency + simd.int_alu.latency
    );
    assert_eq!(
        simd.mla_i16.cycles_per_issue_quarter_cycles,
        simd.mul_i16.cycles_per_issue_quarter_cycles + simd.int_alu.cycles_per_issue_quarter_cycles
    );
    assert!(x86.spill_penalty_per_reg >= arm.spill_penalty_per_reg);
    assert_eq!(x86.vec_spill_penalty_per_reg, 6);
    assert_eq!(arm.vec_spill_penalty_per_reg, 7);
}

#[test]
fn aegraph_fuses_shifted_sub_and_bitwise_shifted_forms_on_aarch64() {
    use selected_instructions::{ShiftDirection, ShiftedAluOp};

    let cases = [
        (
            SelectedInstructionKind::WrappingSubtractI64,
            ShiftedAluOp::Subtract,
        ),
        (
            SelectedInstructionKind::BitwiseAndI64,
            ShiftedAluOp::BitwiseAnd,
        ),
        (
            SelectedInstructionKind::BitwiseOrI64,
            ShiftedAluOp::BitwiseOr,
        ),
        (
            SelectedInstructionKind::BitwiseXorI64,
            ShiftedAluOp::BitwiseXor,
        ),
    ];

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();
        let sub_row = env.constraint(keys.subtract_i64).unwrap();

        for (bin_kind, expected_op) in cases {
            // v2 = v1 << 3; v3 = v0 <op> v2
            let insts = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
                    constraint: keys.extend_integer_word,
                    operands: make_operands(ext_row, &[VirtualRegisterId(1), VirtualRegisterId(2)])
                        .into(),
                    implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
                    clobbers: (ext_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: bin_kind,
                    constraint: keys.subtract_i64,
                    operands: make_operands(
                        sub_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(2),
                            VirtualRegisterId(3),
                        ],
                    )
                    .into(),
                    implicit_uses: (sub_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (sub_row.implicit_defs.as_slice()).into(),
                    clobbers: (sub_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            let (mut func, env, keys, gpr64) =
                build_single_block_fn(target, 2, 2, insts, VirtualRegisterId(3));

            let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
            if target.architecture == Architecture::Aarch64 {
                assert!(
                    changed,
                    "expected {bin_kind:?} with shift to fuse on AArch64"
                );
                assert_eq!(func.blocks[0].instructions.len(), 1);
                assert_eq!(
                    func.blocks[0].instructions[0].kind,
                    SelectedInstructionKind::ShiftedAluI64 {
                        op: expected_op,
                        shift_kind: ShiftDirection::Left,
                        shift: 3,
                    }
                );
            } else {
                assert!(
                    !func.blocks[0]
                        .instructions
                        .iter()
                        .any(|i| matches!(i.kind, SelectedInstructionKind::ShiftedAluI64 { .. }))
                );
            }
            selected_instructions::verify_selected_function_invariants(&func).unwrap();
        }
    }
}

#[test]
fn arithmetic_select_folds_only_encodable_arms_on_aarch64() {
    use SelectedInstructionKind as K;
    use selected_instructions::{SelectArmTransform as T, SelectI64Condition as C};
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        for (kind, immediate, expected) in [
            (K::WrappingAddI64, 1, Some(T::Increment)),
            (K::WrappingAddI64, 2, None),
            (K::BitwiseNotI64, 0, Some(T::Invert)),
            (K::WrappingSubtractI64, 0, Some(T::Negate)),
            (K::WrappingSubtractI64, 1, None),
        ] {
            for on_true in [false, true] {
                let mut insts = Vec::new();
                let mut push = |kind, constraint, regs: &[u32]| {
                    let row = env.constraint(constraint).unwrap();
                    let regs = regs
                        .iter()
                        .copied()
                        .map(VirtualRegisterId)
                        .collect::<Vec<_>>();
                    insts.push(SelectedInstruction {
                        id: SelectedInstructionId(insts.len() as u32),
                        kind,
                        constraint,
                        operands: make_operands(row, &regs).into(),
                        implicit_uses: (row.implicit_uses.as_slice()).into(),
                        implicit_defs: (row.implicit_defs.as_slice()).into(),
                        clobbers: (row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    });
                };
                push(K::CompareI64, keys.compare_i64, &[0, 1]);
                push(
                    K::MaterializeI64 {
                        value: IntegerValue::Unsigned(immediate),
                    },
                    keys.materialize_i64,
                    &[2],
                );
                if kind == K::BitwiseNotI64 {
                    push(kind, keys.copy_i64, &[1, 3]);
                } else {
                    if kind == K::WrappingAddI64 {
                        push(kind, keys.add_i64, &[1, 2, 3]);
                    } else {
                        push(kind, keys.subtract_i64, &[2, 1, 3]);
                    }
                }
                push(
                    K::SelectI64 {
                        condition: C::I64LessThan,
                    },
                    keys.select_i64.unwrap(),
                    if on_true { &[3, 0, 4] } else { &[0, 3, 4] },
                );
                let (mut f, env, keys, class) =
                    build_single_block_fn(target, 2, 3, insts, VirtualRegisterId(4));
                for inst in &f.blocks[0].instructions {
                    for operand in &inst.operands {
                        if operand.access == RegisterOperandAccess::Def {
                            Arc::make_mut(&mut f.contracts).virtual_registers
                                [operand.virtual_register.0 as usize]
                                .origin = VirtualRegisterOrigin::InstructionScratch {
                                instruction: inst.id,
                                operand: operand.operand,
                            };
                        }
                    }
                }
                optimize_function_aegraph(&mut f, &env, &keys, class, None);
                let body = &f.blocks[0].instructions;
                if let Some(transform) =
                    expected.filter(|_| target.architecture == Architecture::Aarch64)
                {
                    assert_eq!(body.len(), 2, "{kind:?} {body:?}");
                    assert_eq!(
                        body[1].kind,
                        K::SelectTransformedI64 {
                            condition: if on_true {
                                C::I64GreaterOrEqual
                            } else {
                                C::I64LessThan
                            },
                            transform
                        }
                    );
                    assert_eq!(
                        body[1]
                            .operands
                            .iter()
                            .map(|o| o.virtual_register.0)
                            .collect::<Vec<_>>(),
                        [0, 1, 4]
                    );
                } else {
                    assert!(
                        !body
                            .iter()
                            .any(|i| matches!(i.kind, K::SelectTransformedI64 { .. }))
                    );
                }
            }
        }
    }
}

#[test]
fn aegraph_eliminates_identical_and_constant_condition_select_on_both_isas() {
    use selected_instructions::SelectI64Condition;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let select_key = keys.select_i64.unwrap();
        let select_row = env.constraint(select_key).unwrap();
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();

        // Case 1: select(eq, v0, v0) -> v0
        let insts_same = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::CompareI64,
                constraint: keys.compare_i64,
                operands: make_operands(cmp_row, &[VirtualRegisterId(0), VirtualRegisterId(1)])
                    .into(),
                implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                clobbers: (cmp_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::Equal,
                },
                constraint: select_key,
                operands: make_operands(
                    select_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(0),
                        VirtualRegisterId(2),
                    ],
                )
                .into(),
                implicit_uses: (select_row.implicit_uses.as_slice()).into(),
                implicit_defs: (select_row.implicit_defs.as_slice()).into(),
                clobbers: (select_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        let (mut func, env, keys, gpr64) =
            build_single_block_fn(target, 2, 1, insts_same, VirtualRegisterId(2));
        let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
        assert!(changed, "expected select(c, x, x) -> x on {target:?}");
        assert_eq!(
            func.blocks[0].instructions[1].kind,
            SelectedInstructionKind::CopyI64
        );
        assert_eq!(
            func.blocks[0].instructions[1].operands[0].virtual_register,
            VirtualRegisterId(0)
        );
        selected_instructions::verify_selected_function_invariants(&func).unwrap();

        // Case 2: cmp(7, 7) followed by select(eq, v0, v1) -> v0 and select(ne, v0, v1) -> v1
        for (cond, expected_src) in [
            (SelectI64Condition::Equal, VirtualRegisterId(0)),
            (SelectI64Condition::NotEqual, VirtualRegisterId(1)),
        ] {
            let insts_const = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(7),
                    },
                    constraint: keys.materialize_i64,
                    operands: make_operands(mat_row, &[VirtualRegisterId(2)]).into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CompareI64,
                    constraint: keys.compare_i64,
                    operands: make_operands(cmp_row, &[VirtualRegisterId(2), VirtualRegisterId(2)])
                        .into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::SelectI64 { condition: cond },
                    constraint: select_key,
                    operands: make_operands(
                        select_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(1),
                            VirtualRegisterId(3),
                        ],
                    )
                    .into(),
                    implicit_uses: (select_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (select_row.implicit_defs.as_slice()).into(),
                    clobbers: (select_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            let (mut func, env, keys, gpr64) =
                build_single_block_fn(target, 2, 2, insts_const, VirtualRegisterId(3));
            let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
            assert!(
                changed,
                "expected constant-cond select({cond:?}) to fold on {target:?}"
            );
            assert_eq!(
                func.blocks[0].instructions[2].kind,
                SelectedInstructionKind::CopyI64
            );
            assert_eq!(
                func.blocks[0].instructions[2].operands[0].virtual_register,
                expected_src
            );
            selected_instructions::verify_selected_function_invariants(&func).unwrap();
        }
    }
}

#[test]
fn aegraph_rejects_a_32_bit_immediate_mask_on_win64() {
    let environment = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, Architecture::X86_64).unwrap();
    let input = EClassId(0);

    assert!(rows.can_emit_node(ENode::AndMask(input, 31), &[]));
    // The x86-64 AND immediate sign-extends its 32-bit field.
    assert!(!rows.can_emit_node(ENode::AndMask(input, 32), &[]));
}

#[test]
fn aegraph_x86_64_lea_folds_scaled_add_and_displacement_chains() {
    let target = NativeTarget::linux_x64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let add_imm_row = env.constraint(keys.add_i64_immediate).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let ext_row = env.constraint(keys.extend_integer_word).unwrap();

    // v2 = (v0 + 16); v3 = (v1 << 2); v4 = v2 + v3; v5 = v4 + 24
    // Reassociates and folds to 2 `lea`s:
    //   t = AddShiftedLeft(v0, v1, 2); v5 = AddImm(t, 40)
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::WrappingAddI64Immediate { offset: 16 },
            constraint: keys.add_i64_immediate,
            operands: make_operands(add_imm_row, &[VirtualRegisterId(0), VirtualRegisterId(2)])
                .into(),
            implicit_uses: (add_imm_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_imm_row.implicit_defs.as_slice()).into(),
            clobbers: (add_imm_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
            constraint: keys.extend_integer_word,
            operands: make_operands(ext_row, &[VirtualRegisterId(1), VirtualRegisterId(3)]).into(),
            implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
            clobbers: (ext_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: keys.add_i64,
            operands: make_operands(
                add_row,
                &[
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                    VirtualRegisterId(4),
                ],
            )
            .into(),
            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
            clobbers: (add_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::WrappingAddI64Immediate { offset: 24 },
            constraint: keys.add_i64_immediate,
            operands: make_operands(add_imm_row, &[VirtualRegisterId(4), VirtualRegisterId(5)])
                .into(),
            implicit_uses: (add_imm_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_imm_row.implicit_defs.as_slice()).into(),
            clobbers: (add_imm_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];
    let (mut func, env, keys, gpr64) =
        build_single_block_fn(target, 2, 4, insts, VirtualRegisterId(5));
    let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
    assert!(changed, "expected x86-64 scaled-add + disp chain to fold");
    assert_eq!(func.blocks[0].instructions.len(), 2);
    assert_eq!(
        func.blocks[0].instructions[0].kind,
        SelectedInstructionKind::AddShiftedLeftI64 { shift: 2 }
    );
    assert_eq!(
        func.blocks[0].instructions[1].kind,
        SelectedInstructionKind::WrappingAddI64Immediate { offset: 40 }
    );
    selected_instructions::verify_selected_function_invariants(&func).unwrap();
}

#[test]
fn aegraph_fuses_vector_mls_sqshrun_and_tracks_vec_register_pressure() {
    let target = NativeTarget::macos_arm64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let gpr64_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let vec_copy_key = keys.packed_copy_128_reg.unwrap();
    let vec128_class = env.constraint(vec_copy_key).unwrap().operands[0].class;
    let mul16_key = keys.packed_mul_i16x8_reg.unwrap();
    let sub16_key = keys.packed_sub_i16x8_reg.unwrap();
    let sra16_key = keys.packed_shift_right_i16x8_reg.unwrap();
    let narrow_key = keys.packed_narrow_i16x8_to_u8x8_saturating_reg.unwrap();
    let to_gpr_key = keys.packed_to_gpr64.unwrap();

    let mul16_row = env.constraint(mul16_key).unwrap();
    let sub16_row = env.constraint(sub16_key).unwrap();
    let sra16_row = env.constraint(sra16_key).unwrap();
    let narrow_row = env.constraint(narrow_key).unwrap();
    let to_gpr_row = env.constraint(to_gpr_key).unwrap();
    let load_vec_key = keys.packed_load_128.unwrap();
    let load_vec_row = env.constraint(load_vec_key).unwrap();

    // v0 = ptr (GPR64); load v1, v2, v3 (Vec128);
    // v4 = v1 * v2; v5 = v3 - v4 (fuses to PackedMulSubI16x8Reg = mls.8h!);
    // v6 = v5 >> 4; v7 = narrow(v6) (fuses to sqshrun.8b #4!);
    // v8 = PackedToGpr64(v7); return v8.
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            constraint: load_vec_key,
            operands: make_operands(load_vec_row, &[VirtualRegisterId(0), VirtualRegisterId(1)])
                .into(),
            implicit_uses: (load_vec_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load_vec_row.implicit_defs.as_slice()).into(),
            clobbers: (load_vec_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
            constraint: load_vec_key,
            operands: make_operands(load_vec_row, &[VirtualRegisterId(0), VirtualRegisterId(2)])
                .into(),
            implicit_uses: (load_vec_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load_vec_row.implicit_defs.as_slice()).into(),
            clobbers: (load_vec_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 32 },
            constraint: load_vec_key,
            operands: make_operands(load_vec_row, &[VirtualRegisterId(0), VirtualRegisterId(3)])
                .into(),
            implicit_uses: (load_vec_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load_vec_row.implicit_defs.as_slice()).into(),
            clobbers: (load_vec_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::PackedMulI16x8Reg,
            constraint: mul16_key,
            operands: make_operands(
                mul16_row,
                &[
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                    VirtualRegisterId(4),
                ],
            )
            .into(),
            implicit_uses: (mul16_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mul16_row.implicit_defs.as_slice()).into(),
            clobbers: (mul16_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::PackedSubI16x8Reg,
            constraint: sub16_key,
            operands: make_operands(
                sub16_row,
                &[
                    VirtualRegisterId(3),
                    VirtualRegisterId(4),
                    VirtualRegisterId(5),
                ],
            )
            .into(),
            implicit_uses: (sub16_row.implicit_uses.as_slice()).into(),
            implicit_defs: (sub16_row.implicit_defs.as_slice()).into(),
            clobbers: (sub16_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count: 4 },
            constraint: sra16_key,
            operands: make_operands(sra16_row, &[VirtualRegisterId(5), VirtualRegisterId(6)])
                .into(),
            implicit_uses: (sra16_row.implicit_uses.as_slice()).into(),
            implicit_defs: (sra16_row.implicit_defs.as_slice()).into(),
            clobbers: (sra16_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg,
            constraint: narrow_key,
            operands: make_operands(narrow_row, &[VirtualRegisterId(6), VirtualRegisterId(7)])
                .into(),
            implicit_uses: (narrow_row.implicit_uses.as_slice()).into(),
            implicit_defs: (narrow_row.implicit_defs.as_slice()).into(),
            clobbers: (narrow_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::PackedToGpr64,
            constraint: to_gpr_key,
            operands: make_operands(to_gpr_row, &[VirtualRegisterId(7), VirtualRegisterId(8)])
                .into(),
            implicit_uses: (to_gpr_row.implicit_uses.as_slice()).into(),
            implicit_defs: (to_gpr_row.implicit_defs.as_slice()).into(),
            clobbers: (to_gpr_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let (mut func, env, keys, _) = build_single_block_fn(target, 1, 8, insts, VirtualRegisterId(8));
    // Mark v1..=v7 as Vec128 registers.
    let contracts = Arc::make_mut(&mut func.contracts);
    for vr in &mut contracts.virtual_registers {
        if (1..=7).contains(&vr.id.0) {
            vr.class = vec128_class;
            vr.scalar_type =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
        }
    }

    let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64_class, None);
    assert!(
        changed,
        "expected SIMD mls.8h + sqshrun.8b fusion on AArch64"
    );
    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedMulSubI16x8Reg),
        "expected PackedMulSubI16x8Reg (mls.8h), got {kinds:?}"
    );
    assert!(
        kinds.contains(
            &SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
                count: 4
            }
        ),
        "expected sqshrun.8b #4, got {kinds:?}"
    );
    // 4 vector ops (mul, sub, sra, narrow) fused down to 2 (mls, sqshrun)!
    assert_eq!(func.blocks[0].instructions.len(), 6);
    selected_instructions::compaction::prune_dead_metadata(&mut func);
    selected_instructions::compaction::renumber_function(&mut func);
    selected_instructions::verify_selected_function_invariants(&func).unwrap();

    // Also verify i32x4 mul + sub fuses to PackedMulSubI32x4Reg (`mls.4s`).
    let mul32_key = keys.packed_mul_i32x4_reg.unwrap();
    let sub32_key = keys.packed_sub_i32x4_reg.unwrap();
    let mul32_row = env.constraint(mul32_key).unwrap();
    let sub32_row = env.constraint(sub32_key).unwrap();
    let insts32 = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            constraint: load_vec_key,
            operands: make_operands(load_vec_row, &[VirtualRegisterId(0), VirtualRegisterId(1)])
                .into(),
            implicit_uses: (load_vec_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load_vec_row.implicit_defs.as_slice()).into(),
            clobbers: (load_vec_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
            constraint: load_vec_key,
            operands: make_operands(load_vec_row, &[VirtualRegisterId(0), VirtualRegisterId(2)])
                .into(),
            implicit_uses: (load_vec_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load_vec_row.implicit_defs.as_slice()).into(),
            clobbers: (load_vec_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 32 },
            constraint: load_vec_key,
            operands: make_operands(load_vec_row, &[VirtualRegisterId(0), VirtualRegisterId(3)])
                .into(),
            implicit_uses: (load_vec_row.implicit_uses.as_slice()).into(),
            implicit_defs: (load_vec_row.implicit_defs.as_slice()).into(),
            clobbers: (load_vec_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::PackedMulI32x4Reg,
            constraint: mul32_key,
            operands: make_operands(
                mul32_row,
                &[
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                    VirtualRegisterId(4),
                ],
            )
            .into(),
            implicit_uses: (mul32_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mul32_row.implicit_defs.as_slice()).into(),
            clobbers: (mul32_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::PackedSubI32x4Reg,
            constraint: sub32_key,
            operands: make_operands(
                sub32_row,
                &[
                    VirtualRegisterId(3),
                    VirtualRegisterId(4),
                    VirtualRegisterId(5),
                ],
            )
            .into(),
            implicit_uses: (sub32_row.implicit_uses.as_slice()).into(),
            implicit_defs: (sub32_row.implicit_defs.as_slice()).into(),
            clobbers: (sub32_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::PackedToGpr64,
            constraint: to_gpr_key,
            operands: make_operands(to_gpr_row, &[VirtualRegisterId(5), VirtualRegisterId(6)])
                .into(),
            implicit_uses: (to_gpr_row.implicit_uses.as_slice()).into(),
            implicit_defs: (to_gpr_row.implicit_defs.as_slice()).into(),
            clobbers: (to_gpr_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];
    let (mut func32, env32, keys32, _) =
        build_single_block_fn(target, 1, 6, insts32, VirtualRegisterId(6));
    let contracts32 = Arc::make_mut(&mut func32.contracts);
    for vr in &mut contracts32.virtual_registers {
        if (1..=5).contains(&vr.id.0) {
            vr.class = vec128_class;
            vr.scalar_type =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
        }
    }
    assert!(
        optimize_function_aegraph(&mut func32, &env32, &keys32, gpr64_class, None),
        "expected SIMD mls.4s fusion on AArch64"
    );
    let kinds32: Vec<_> = func32.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(
        kinds32.contains(&SelectedInstructionKind::PackedMulSubI32x4Reg),
        "expected PackedMulSubI32x4Reg (mls.4s), got {kinds32:?}"
    );
    assert!(!kinds32.contains(&SelectedInstructionKind::PackedMulI32x4Reg));
    assert!(!kinds32.contains(&SelectedInstructionKind::PackedSubI32x4Reg));
    selected_instructions::compaction::prune_dead_metadata(&mut func32);
    selected_instructions::compaction::renumber_function(&mut func32);
    selected_instructions::verify_selected_function_invariants(&func32).unwrap();

    // Also verify vector Sethi-Ullman DP tracks vec_regs_needed independently of GPRs.
    let mut eg = AeGraph::with_capacity(16);
    let va = eg.add(ENode::ExternalVec(VirtualRegisterId(0)));
    let vb = eg.add(ENode::ExternalVec(VirtualRegisterId(1)));
    let vc = eg.add(ENode::ExternalVec(VirtualRegisterId(2)));
    let vd = eg.add(ENode::ExternalVec(VirtualRegisterId(3)));
    let ve = eg.add(ENode::ExternalVec(VirtualRegisterId(4)));
    let vf = eg.add(ENode::ExternalVec(VirtualRegisterId(5)));
    let left = eg.add(ENode::VecAddF32x4(va, vb)); // vec_regs = 2
    let r1 = eg.add(ENode::VecAddF32x4(vc, vd));
    let r2 = eg.add(ENode::VecAddF32x4(ve, vf));
    let right = eg.add(ENode::VecAddF32x4(r1, r2)); // vec_regs = 3
    let root = eg.add(ENode::VecAddF32x4(left, right));
    let model = TargetCostModel::for_architecture(Architecture::Aarch64);
    let dp = DpExtraction::solve(&eg, &model);
    let root_cost = dp.class_cost(&eg, root).unwrap();
    assert_eq!(root_cost.vec_regs_needed, 3);
    assert_eq!(root_cost.gpr_regs_needed, 0);
    let sched = dp.schedule_roots(&eg, &[root]);
    let pos_l = sched.iter().position(|&c| c == left).unwrap();
    let pos_r = sched.iter().position(|&c| c == right).unwrap();
    assert!(
        pos_r < pos_l,
        "vector Sethi-Ullman must schedule heavier right subtree first"
    );
}

#[test]
fn aegraph_syncs_instruction_result_origins_for_compaction_safety() {
    // Regression test for compaction ICE: when aegraph rewrites a region
    // whose live-out virtual registers have `VirtualRegisterOrigin::InstructionResult`,
    // `prune_dead_metadata` + `renumber_function` must never drop a live vreg or panic!
    let target = NativeTarget::macos_arm64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let mul_row = env.constraint(keys.multiply_i64).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();

    // v1 = Const(6); v2 = v0 * v1; v3 = v2 + 0 (v2 is dead; v3 becomes ShlImm(AddShiftedLeft(v0, v0, 1), 1))
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(6),
            },
            constraint: keys.materialize_i64,
            operands: make_operands(mat_row, &[VirtualRegisterId(1)]).into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::WrappingMultiplyI64,
            constraint: keys.multiply_i64,
            operands: make_operands(
                mul_row,
                &[
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                ],
            )
            .into(),
            implicit_uses: (mul_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mul_row.implicit_defs.as_slice()).into(),
            clobbers: (mul_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            constraint: keys.materialize_i64,
            operands: make_operands(mat_row, &[VirtualRegisterId(3)]).into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(13),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: keys.add_i64,
            operands: make_operands(
                add_row,
                &[
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                    VirtualRegisterId(4),
                ],
            )
            .into(),
            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
            clobbers: (add_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let (mut func, env, keys, gpr64) =
        build_single_block_fn(target, 1, 4, insts, VirtualRegisterId(4));
    // Assign InstructionResult origins pointing to the original instruction IDs,
    // including an intentionally stale ID on v4 to verify full origin resync.
    let contracts = Arc::make_mut(&mut func.contracts);
    for vr in &mut contracts.virtual_registers {
        if vr.id == VirtualRegisterId(4) {
            vr.origin = VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(11),
                source_value: ValueId::new(999).unwrap(),
            };
        }
    }

    let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
    assert!(changed);
    selected_instructions::compaction::prune_dead_metadata(&mut func);
    selected_instructions::compaction::renumber_function(&mut func);
    selected_instructions::verify_selected_function_invariants(&func).unwrap();
}

#[test]
fn aegraph_range_proven_simd_width_narrowing_positive_and_negative_twins() {
    use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
    use semantic_vocabulary::ValueId;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr64_class = env.constraint(keys.add_i64).unwrap().operands[0].class;
        let widen_lo_key = keys.packed_widen_low_i16x8_to_i32x4_reg.unwrap();
        let widen_lo_row = env.constraint(widen_lo_key).unwrap();
        let widen_hi_key = keys.packed_widen_high_i16x8_to_i32x4_reg.unwrap();
        let widen_hi_row = env.constraint(widen_hi_key).unwrap();
        let mul32_key = keys.packed_mul_i32x4_reg.unwrap();
        let mul32_row = env.constraint(mul32_key).unwrap();
        let pack_key = keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg.unwrap();
        let pack_row = env.constraint(pack_key).unwrap();
        let to_gpr_key = keys.packed_to_gpr64.unwrap();
        let to_gpr_row = env.constraint(to_gpr_key).unwrap();
        let vec128_class = widen_lo_row.operands[0].class;

        let build_case = |range_a: ValueRange, range_b: ValueRange| {
            // Entry params: v0 (a: i16x8), v1 (b: i16x8).
            // v2 = WidenLow(v0), v3 = WidenHigh(v0)
            // v4 = WidenLow(v1), v5 = WidenHigh(v1)
            // v6 = MulI32x4(v2, v4), v7 = MulI32x4(v3, v5)
            // v8 = PackI32x4PairToI16x8Sat(v6, v7)
            // v9 = PackedToGpr64(v8) (return root)
            let mk = |id: u32,
                      kind: SelectedInstructionKind,
                      key: RegisterConstraintKey,
                      row: &RegisterInstructionConstraint,
                      regs: &[VirtualRegisterId]| SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands: make_operands(row, regs).into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            };
            let insts = vec![
                mk(
                    0,
                    SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                    widen_lo_key,
                    widen_lo_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                ),
                mk(
                    1,
                    SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                    widen_hi_key,
                    widen_hi_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(3)],
                ),
                mk(
                    2,
                    SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                    widen_lo_key,
                    widen_lo_row,
                    &[VirtualRegisterId(1), VirtualRegisterId(4)],
                ),
                mk(
                    3,
                    SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                    widen_hi_key,
                    widen_hi_row,
                    &[VirtualRegisterId(1), VirtualRegisterId(5)],
                ),
                mk(
                    4,
                    SelectedInstructionKind::PackedMulI32x4Reg,
                    mul32_key,
                    mul32_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(4),
                        VirtualRegisterId(6),
                    ],
                ),
                mk(
                    5,
                    SelectedInstructionKind::PackedMulI32x4Reg,
                    mul32_key,
                    mul32_row,
                    &[
                        VirtualRegisterId(3),
                        VirtualRegisterId(5),
                        VirtualRegisterId(7),
                    ],
                ),
                mk(
                    6,
                    SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                    pack_key,
                    pack_row,
                    &[
                        VirtualRegisterId(6),
                        VirtualRegisterId(7),
                        VirtualRegisterId(8),
                    ],
                ),
                mk(
                    7,
                    SelectedInstructionKind::PackedToGpr64,
                    to_gpr_key,
                    to_gpr_row,
                    &[VirtualRegisterId(8), VirtualRegisterId(9)],
                ),
            ];

            let (mut func, env, keys, _) =
                build_single_block_fn(target, 2, 8, insts, VirtualRegisterId(9));
            let val_a = ValueId::new(100).unwrap();
            let val_b = ValueId::new(101).unwrap();
            let contracts = Arc::make_mut(&mut func.contracts);
            for vr in &mut contracts.virtual_registers {
                if vr.id.0 <= 8 {
                    vr.class = vec128_class;
                    vr.scalar_type =
                        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
                }
                if vr.id == VirtualRegisterId(0) {
                    vr.origin = VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 0,
                        source_value: val_a,
                    };
                } else if vr.id == VirtualRegisterId(1) {
                    vr.origin = VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 1,
                        source_value: val_b,
                    };
                }
            }
            let ranges = MachineValueRanges {
                parameters: vec![(val_a, range_a), (val_b, range_b)],
                return_range: None,
            };
            (func, env, keys, ranges)
        };

        // Positive twin: a, b in [0, 127] => a*b in [0, 16129] <= 32767 (fits in i16).
        let (mut pos_func, pos_env, pos_keys, pos_ranges) = build_case(
            ValueRange::new(0, 127).unwrap(),
            ValueRange::new(0, 127).unwrap(),
        );
        let pos_changed = optimize_function_aegraph(
            &mut pos_func,
            &pos_env,
            &pos_keys,
            gpr64_class,
            Some(EntryRanges::external(&pos_ranges)),
        );
        assert!(
            pos_changed,
            "positive twin on {target:?} must narrow i32x4 mul-pack to i16x8"
        );
        let pos_kinds: Vec<_> = pos_func.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        assert!(
            pos_kinds.contains(&SelectedInstructionKind::PackedMulI16x8Reg),
            "expected PackedMulI16x8Reg on {target:?}, got {pos_kinds:?}"
        );
        assert!(
            !pos_kinds.contains(&SelectedInstructionKind::PackedMulI32x4Reg),
            "expected i32x4 mul eliminated on {target:?}, got {pos_kinds:?}"
        );
        assert_eq!(
            pos_func.blocks[0].instructions.len(),
            2,
            "7-op i32x4 chain + to_gpr must collapse to 2 ops (mul.8h + to_gpr)"
        );
        selected_instructions::compaction::prune_dead_metadata(&mut pos_func);
        selected_instructions::compaction::renumber_function(&mut pos_func);
        selected_instructions::verify_selected_function_invariants(&pos_func).unwrap();

        // Negative twin: a, b in [0, 255] => a*b in [0, 65025] > 32767 (can overflow i16!).
        let (mut neg_func, neg_env, neg_keys, neg_ranges) = build_case(
            ValueRange::new(0, 255).unwrap(),
            ValueRange::new(0, 255).unwrap(),
        );
        let _ = optimize_function_aegraph(
            &mut neg_func,
            &neg_env,
            &neg_keys,
            gpr64_class,
            Some(EntryRanges::external(&neg_ranges)),
        );
        let neg_kinds: Vec<_> = neg_func.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        assert!(
            !neg_kinds.contains(&SelectedInstructionKind::PackedMulI16x8Reg),
            "negative twin on {target:?} MUST NOT narrow overflowing mul to i16x8: {neg_kinds:?}"
        );
        assert!(
            neg_kinds.contains(&SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg),
            "negative twin on {target:?} must preserve saturating pack: {neg_kinds:?}"
        );
        selected_instructions::compaction::prune_dead_metadata(&mut neg_func);
        selected_instructions::compaction::renumber_function(&mut neg_func);
        selected_instructions::verify_selected_function_invariants(&neg_func).unwrap();
    }
}

#[test]
fn aegraph_range_proven_simd_narrowing_propagates_u8_widen_across_memory_barrier() {
    let target = NativeTarget::macos_arm64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let gpr64_class = env.constraint(keys.add_i64).unwrap().operands[0].class;
    let load_vec_key = keys.packed_load_128.unwrap();
    let load_vec_row = env.constraint(load_vec_key).unwrap();
    let widen_u8_key = keys.packed_widen_u8x8_to_i16x8_reg.unwrap();
    let widen_u8_row = env.constraint(widen_u8_key).unwrap();
    let widen_lo_key = keys.packed_widen_low_i16x8_to_i32x4_reg.unwrap();
    let widen_lo_row = env.constraint(widen_lo_key).unwrap();
    let widen_hi_key = keys.packed_widen_high_i16x8_to_i32x4_reg.unwrap();
    let widen_hi_row = env.constraint(widen_hi_key).unwrap();
    let add32_key = keys.packed_add_u32x4_reg.unwrap();
    let add32_row = env.constraint(add32_key).unwrap();
    let pack_key = keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg.unwrap();
    let pack_row = env.constraint(pack_key).unwrap();
    let to_gpr_key = keys.packed_to_gpr64.unwrap();
    let to_gpr_row = env.constraint(to_gpr_key).unwrap();
    let vec128_class = widen_u8_row.operands[0].class;

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              key: RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              regs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: make_operands(row, regs).into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    // Region 1: v1 = WidenU8x8ToI16x8(raw_a) -> proves [0, 255]
    //           v2 = WidenU8x8ToI16x8(raw_b) -> proves [0, 255]
    // Barrier:  v3 = PackedLoad128(ptr)       (splits pure region!)
    // Region 2: widen v1, v2 to i32x4 pairs, add ([0, 510] <= 32767), pack to i16x8.
    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load_vec_key,
            load_vec_row,
            &[VirtualRegisterId(0), VirtualRegisterId(1)],
        ),
        mk(
            1,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
            load_vec_key,
            load_vec_row,
            &[VirtualRegisterId(0), VirtualRegisterId(2)],
        ),
        mk(
            2,
            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
            widen_u8_key,
            widen_u8_row,
            &[VirtualRegisterId(1), VirtualRegisterId(3)],
        ),
        mk(
            3,
            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
            widen_u8_key,
            widen_u8_row,
            &[VirtualRegisterId(2), VirtualRegisterId(4)],
        ),
        // Memory barrier between Region 1 and Region 2!
        mk(
            4,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 32 },
            load_vec_key,
            load_vec_row,
            &[VirtualRegisterId(0), VirtualRegisterId(5)],
        ),
        mk(
            5,
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
            widen_lo_key,
            widen_lo_row,
            &[VirtualRegisterId(3), VirtualRegisterId(6)],
        ),
        mk(
            6,
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
            widen_hi_key,
            widen_hi_row,
            &[VirtualRegisterId(3), VirtualRegisterId(7)],
        ),
        mk(
            7,
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
            widen_lo_key,
            widen_lo_row,
            &[VirtualRegisterId(4), VirtualRegisterId(8)],
        ),
        mk(
            8,
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
            widen_hi_key,
            widen_hi_row,
            &[VirtualRegisterId(4), VirtualRegisterId(9)],
        ),
        mk(
            9,
            SelectedInstructionKind::PackedAddU32x4Reg,
            add32_key,
            add32_row,
            &[
                VirtualRegisterId(6),
                VirtualRegisterId(8),
                VirtualRegisterId(10),
            ],
        ),
        mk(
            10,
            SelectedInstructionKind::PackedAddU32x4Reg,
            add32_key,
            add32_row,
            &[
                VirtualRegisterId(7),
                VirtualRegisterId(9),
                VirtualRegisterId(11),
            ],
        ),
        mk(
            11,
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
            pack_key,
            pack_row,
            &[
                VirtualRegisterId(10),
                VirtualRegisterId(11),
                VirtualRegisterId(12),
            ],
        ),
        mk(
            12,
            SelectedInstructionKind::PackedToGpr64,
            to_gpr_key,
            to_gpr_row,
            &[VirtualRegisterId(12), VirtualRegisterId(13)],
        ),
    ];

    let (mut func, env, keys, _) =
        build_single_block_fn(target, 1, 13, insts, VirtualRegisterId(13));
    let contracts = Arc::make_mut(&mut func.contracts);
    for vr in &mut contracts.virtual_registers {
        if (1..=12).contains(&vr.id.0) {
            vr.class = vec128_class;
            vr.scalar_type =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
        }
    }

    let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64_class, None);
    assert!(
        changed,
        "u8->i16 range [0, 255] must propagate across barrier and narrow i32x4 add to i16x8"
    );
    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedAddI16x8Reg),
        "expected PackedAddI16x8Reg after cross-barrier narrowing, got {kinds:?}"
    );
    assert!(
        !kinds.contains(&SelectedInstructionKind::PackedAddU32x4Reg),
        "expected i32x4 add eliminated, got {kinds:?}"
    );
    selected_instructions::compaction::prune_dead_metadata(&mut func);
    selected_instructions::compaction::renumber_function(&mut func);
    selected_instructions::verify_selected_function_invariants(&func).unwrap();
}

#[test]
fn aegraph_range_proven_simd_chained_mul_add_collapses_to_single_mla_i16x8_on_aarch64() {
    use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
    use semantic_vocabulary::ValueId;

    let target = NativeTarget::macos_arm64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let gpr64_class = env.constraint(keys.add_i64).unwrap().operands[0].class;
    let widen_lo_key = keys.packed_widen_low_i16x8_to_i32x4_reg.unwrap();
    let widen_lo_row = env.constraint(widen_lo_key).unwrap();
    let widen_hi_key = keys.packed_widen_high_i16x8_to_i32x4_reg.unwrap();
    let widen_hi_row = env.constraint(widen_hi_key).unwrap();
    let mul32_key = keys.packed_mul_i32x4_reg.unwrap();
    let mul32_row = env.constraint(mul32_key).unwrap();
    let add32_key = keys.packed_add_u32x4_reg.unwrap();
    let add32_row = env.constraint(add32_key).unwrap();
    let pack_key = keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg.unwrap();
    let pack_row = env.constraint(pack_key).unwrap();
    let to_gpr_key = keys.packed_to_gpr64.unwrap();
    let to_gpr_row = env.constraint(to_gpr_key).unwrap();
    let vec128_class = widen_lo_row.operands[0].class;

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              key: RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              regs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: make_operands(row, regs).into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    // Entry params: v0 (a in [-100, 100]), v1 (b in [-100, 100]), v2 (c in [-1000, 1000]).
    // 11-op i32x4 widen-mul-add-pack chain -> must collapse to single `PackedMulAddI16x8Reg` (mla.8h)!
    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
            widen_lo_key,
            widen_lo_row,
            &[VirtualRegisterId(0), VirtualRegisterId(3)],
        ),
        mk(
            1,
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
            widen_hi_key,
            widen_hi_row,
            &[VirtualRegisterId(0), VirtualRegisterId(4)],
        ),
        mk(
            2,
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
            widen_lo_key,
            widen_lo_row,
            &[VirtualRegisterId(1), VirtualRegisterId(5)],
        ),
        mk(
            3,
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
            widen_hi_key,
            widen_hi_row,
            &[VirtualRegisterId(1), VirtualRegisterId(6)],
        ),
        mk(
            4,
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
            widen_lo_key,
            widen_lo_row,
            &[VirtualRegisterId(2), VirtualRegisterId(7)],
        ),
        mk(
            5,
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
            widen_hi_key,
            widen_hi_row,
            &[VirtualRegisterId(2), VirtualRegisterId(8)],
        ),
        mk(
            6,
            SelectedInstructionKind::PackedMulI32x4Reg,
            mul32_key,
            mul32_row,
            &[
                VirtualRegisterId(3),
                VirtualRegisterId(5),
                VirtualRegisterId(9),
            ],
        ),
        mk(
            7,
            SelectedInstructionKind::PackedMulI32x4Reg,
            mul32_key,
            mul32_row,
            &[
                VirtualRegisterId(4),
                VirtualRegisterId(6),
                VirtualRegisterId(10),
            ],
        ),
        mk(
            8,
            SelectedInstructionKind::PackedAddU32x4Reg,
            add32_key,
            add32_row,
            &[
                VirtualRegisterId(9),
                VirtualRegisterId(7),
                VirtualRegisterId(11),
            ],
        ),
        mk(
            9,
            SelectedInstructionKind::PackedAddU32x4Reg,
            add32_key,
            add32_row,
            &[
                VirtualRegisterId(10),
                VirtualRegisterId(8),
                VirtualRegisterId(12),
            ],
        ),
        mk(
            10,
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
            pack_key,
            pack_row,
            &[
                VirtualRegisterId(11),
                VirtualRegisterId(12),
                VirtualRegisterId(13),
            ],
        ),
        mk(
            11,
            SelectedInstructionKind::PackedToGpr64,
            to_gpr_key,
            to_gpr_row,
            &[VirtualRegisterId(13), VirtualRegisterId(14)],
        ),
    ];

    let (mut func, env, keys, _) =
        build_single_block_fn(target, 3, 12, insts, VirtualRegisterId(14));
    let val_a = ValueId::new(200).unwrap();
    let val_b = ValueId::new(201).unwrap();
    let val_c = ValueId::new(202).unwrap();
    let contracts = Arc::make_mut(&mut func.contracts);
    for vr in &mut contracts.virtual_registers {
        if vr.id.0 <= 13 {
            vr.class = vec128_class;
            vr.scalar_type =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
        }
        if vr.id == VirtualRegisterId(0) {
            vr.origin = VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: val_a,
            };
        } else if vr.id == VirtualRegisterId(1) {
            vr.origin = VirtualRegisterOrigin::EntryParameter {
                parameter_index: 1,
                source_value: val_b,
            };
        } else if vr.id == VirtualRegisterId(2) {
            vr.origin = VirtualRegisterOrigin::EntryParameter {
                parameter_index: 2,
                source_value: val_c,
            };
        }
    }
    let ranges = MachineValueRanges {
        parameters: vec![
            (val_a, ValueRange::new(-100, 100).unwrap()),
            (val_b, ValueRange::new(-100, 100).unwrap()),
            (val_c, ValueRange::new(-1000, 1000).unwrap()),
        ],
        return_range: None,
    };

    let changed = optimize_function_aegraph(
        &mut func,
        &env,
        &keys,
        gpr64_class,
        Some(EntryRanges::external(&ranges)),
    );
    assert!(
        changed,
        "11-op i32x4 mul-add-pack chain must collapse to mla.8h"
    );
    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::PackedMulAddI16x8Reg,
            SelectedInstructionKind::PackedToGpr64,
        ],
        "expected 11-op i32x4 chain to collapse to single PackedMulAddI16x8Reg (mla.8h)"
    );
    selected_instructions::compaction::prune_dead_metadata(&mut func);
    selected_instructions::compaction::renumber_function(&mut func);
    selected_instructions::verify_selected_function_invariants(&func).unwrap();
}

#[test]
fn aegraph_reanchors_entry_fixed_view_abi_transport_when_entry_anchor_is_folded() {
    // Indirect aggregate-return pointers arrive live-in at function entry with
    // `VirtualRegisterOrigin::AbiTransport { instruction: SelectedInstructionId(0), .. }`
    // and `entry_fixed_view: Some(...)` (no defining instruction in the body).
    // When `aegraph` folds away `SelectedInstructionId(0)` (here `MaterializeI64(8)`
    // absorbed into `x << 3`), it must re-anchor the live-in register to the entry
    // block's first surviving instruction so `prune_dead_metadata` never drops it.
    let target = NativeTarget::macos_arm64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let mul_row = env.constraint(keys.multiply_i64).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();

    // v0: live-in AbiTransport (entry_fixed_view: Some(RegisterViewId(8))), anchored at inst 0.
    // inst 0: v1 = 8             (folded away by aegraph!)
    // inst 1: v2 = v0 * v1       (rewritten to v2 = v0 << 3)
    // inst 2: v3 = v2 + v0       (uses v0 so v0 is live!)
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(8),
            },
            constraint: keys.materialize_i64,
            operands: make_operands(mat_row, &[VirtualRegisterId(1)]).into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::WrappingMultiplyI64,
            constraint: keys.multiply_i64,
            operands: make_operands(
                mul_row,
                &[
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                ],
            )
            .into(),
            implicit_uses: (mul_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mul_row.implicit_defs.as_slice()).into(),
            clobbers: (mul_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: keys.add_i64,
            operands: make_operands(
                add_row,
                &[
                    VirtualRegisterId(2),
                    VirtualRegisterId(0),
                    VirtualRegisterId(3),
                ],
            )
            .into(),
            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
            clobbers: (add_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let (mut func, env, keys, gpr64) =
        build_single_block_fn(target, 1, 3, insts, VirtualRegisterId(3));
    let contracts = Arc::make_mut(&mut func.contracts);
    contracts.virtual_registers[0].origin = VirtualRegisterOrigin::AbiTransport {
        instruction: SelectedInstructionId(0),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        byte_offset: 0,
    };
    contracts.virtual_registers[0].entry_fixed_view = Some(register_model::RegisterViewId(8));

    let changed = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);
    assert!(changed);
    // SelectedInstructionId(0) was folded away, so v0 must be re-anchored to a surviving inst.
    assert!(
        !func.blocks[0]
            .instructions
            .iter()
            .any(|inst| inst.id == SelectedInstructionId(0)),
        "expected original MaterializeI64(8) at inst 0 to be folded away"
    );
    selected_instructions::compaction::prune_dead_metadata(&mut func);
    selected_instructions::compaction::renumber_function(&mut func);
    selected_instructions::verify_selected_function_invariants(&func).unwrap();
}

#[test]
fn aegraph_merges_work_provenance_without_duplicate_sites() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::SelectedInstructionProvenanceData;
    use semantic_vocabulary::OperationId;

    let op = OperationId::new(82).unwrap();
    let mut a = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![op],
        values: vec![],
        edges: vec![],
        obligations: vec![],
        work: vec![WorkSettlement {
            site: PsiProvenance::Operation(op),
            units: 1,
        }],
    });
    let b = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![op],
        values: vec![],
        edges: vec![],
        obligations: vec![],
        work: vec![WorkSettlement {
            site: PsiProvenance::Operation(op),
            units: 2,
        }],
    });
    merge_provenance_into(&mut a, &b);
    assert!(a.work_settles_only_claimed_sites());
    assert_eq!(a.as_data().work.len(), 1);
    assert_eq!(a.as_data().work[0].units, 3);
}

#[test]
fn aegraph_treats_edge_transfer_argument_defs_as_barriers() {
    // In an `EdgeTransferContinuation` block, parallel copies are lowered
    // as a round of snapshot copies followed by a round of edge-transfer
    // argument copies:
    //   snap0 = CopyI64(v_new)
    //   snap1 = CopyI64(param0)   // last use of param0
    //   arg0  = CopyI64(snap0)    // edge arg -> param0 (same home!)
    //   arg1  = CopyI64(snap1)    // edge arg -> param1
    // `aegraph` must treat definitions of edge-transfer arguments (`arg0`,
    // `arg1`) as region barriers so it never collapses `snap0`/`snap1` into
    // `arg0 = CopyI64(v_new); arg1 = CopyI64(param0)`, which would make
    // `arg0` and `param0` interfere (`UnsupportedEdgeTransfer`).
    let target = NativeTarget::macos_arm64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let gpr64 = copy_row.operands[0].class;

    let mk_copy = |id: u32, src: u32, dst: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::CopyI64,
        constraint: keys.copy_i64,
        operands: make_operands(copy_row, &[VirtualRegisterId(src), VirtualRegisterId(dst)]).into(),
        implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
        implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
        clobbers: (copy_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    // v0: entry param (v_new)
    // v1: block param0 of block 0
    // v2: block param1 of block 0
    // v3: snap0 = CopyI64(v0)
    // v4: snap1 = CopyI64(v1)
    // v5: arg0  = CopyI64(v3)  -> transfers to v1
    // v6: arg1  = CopyI64(v4)  -> transfers to v2
    let insts = vec![
        mk_copy(0, 0, 3),
        mk_copy(1, 1, 4),
        mk_copy(2, 3, 5),
        mk_copy(3, 4, 6),
    ];
    let (mut func, env, keys, gpr64_actual) =
        build_single_block_fn(target, 3, 4, insts, VirtualRegisterId(6));
    assert_eq!(gpr64_actual, gpr64);

    let contracts = Arc::make_mut(&mut func.contracts);
    contracts.virtual_registers[1].origin = VirtualRegisterOrigin::BlockParameter {
        source_value: ValueId::new(10).unwrap(),
        block: SelectedBlockId(0),
        parameter_index: 0,
    };
    contracts.virtual_registers[2].origin = VirtualRegisterOrigin::BlockParameter {
        source_value: ValueId::new(11).unwrap(),
        block: SelectedBlockId(0),
        parameter_index: 1,
    };
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::Jump,
            constraint: keys.jump,
            operands: Default::default(),
            implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
            implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
            clobbers: (jump_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: selected_instructions::SelectedSuccessor {
            role: selected_instructions::SelectedSuccessorRole::EdgeTransferContinuation,
            psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
            block: SelectedBlockId(0),
            source_target: semantic_vocabulary::BlockId::new(1).unwrap(),
            bindings: vec![
                selected_instructions::SelectedValueBinding {
                    semantic: target_vocabulary::ValueBinding {
                        parameter: ValueId::new(10).unwrap(),
                        argument: ValueId::new(20).unwrap(),
                        scalar_type: ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                        ),
                    },
                    transport: selected_instructions::SelectedValueTransport::Registers {
                        argument: VirtualRegisterId(5),
                        parameter: VirtualRegisterId(1),
                    },
                },
                selected_instructions::SelectedValueBinding {
                    semantic: target_vocabulary::ValueBinding {
                        parameter: ValueId::new(11).unwrap(),
                        argument: ValueId::new(10).unwrap(),
                        scalar_type: ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                        ),
                    },
                    transport: selected_instructions::SelectedValueTransport::Registers {
                        argument: VirtualRegisterId(6),
                        parameter: VirtualRegisterId(2),
                    },
                },
            ],
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };

    let _ = optimize_function_aegraph(&mut func, &env, &keys, gpr64, None);

    // `v5` (edge arg for `v1`) must still be defined strictly AFTER the
    // last use of `v1` so `v1` and `v5` never interfere.
    let last_use_v1 = func.blocks[0]
        .instructions
        .iter()
        .rposition(|inst| {
            inst.operands
                .iter()
                .any(|op| op.virtual_register == VirtualRegisterId(1) && op.access.reads())
        })
        .expect("v1 must still be read");
    let def_v5 = func.blocks[0]
        .instructions
        .iter()
        .position(|inst| {
            inst.operands
                .iter()
                .any(|op| op.virtual_register == VirtualRegisterId(5) && op.access.writes())
        })
        .expect("v5 must still be defined");
    assert!(
        last_use_v1 < def_v5,
        "edge-transfer argument v5 (pos {def_v5}) must not be defined before last use of target parameter v1 (pos {last_use_v1})"
    );
}

#[test]
fn aegraph_region_rewrite_conserves_work_settlements_without_double_counting() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::SelectedInstructionProvenanceData;
    use semantic_vocabulary::{MachineId, ObligationId, OperationId};

    let target = NativeTarget::macos_arm64();
    let env = baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();

    let op_const = OperationId::new(11).unwrap();
    let op_add = OperationId::new(12).unwrap();
    let obl_const = ObligationId::new(21).unwrap();
    let inlined_machine = MachineId::new(3).unwrap();
    let inlined_obl = ObligationId::new(22).unwrap();

    let mut const_prov =
        SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: vec![op_const],
            values: vec![],
            edges: vec![],
            obligations: vec![obl_const],
            work: vec![WorkSettlement {
                site: PsiProvenance::Operation(op_const),
                units: 3,
            }],
        });
    const_prov.push_inlined_obligation(inlined_machine, inlined_obl);

    let add_prov = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![op_add],
        values: vec![],
        edges: vec![],
        obligations: vec![],
        work: vec![WorkSettlement {
            site: PsiProvenance::Operation(op_add),
            units: 5,
        }],
    });

    // `v1 = MaterializeI64(7)` + `v2 = WrappingAddI64(v0, v1)` folds to `AddImm(v0, 7)`.
    // Folded `v1` provenance must survive onto the emitted instruction while
    // `v2`'s own work settlement must NOT be doubled.
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(7),
            },
            constraint: keys.materialize_i64,
            operands: make_operands(mat_row, &[VirtualRegisterId(1)]).into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: const_prov,
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: keys.add_i64,
            operands: make_operands(
                add_row,
                &[
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                ],
            )
            .into(),
            implicit_uses: (add_row.implicit_uses.as_slice()).into(),
            implicit_defs: (add_row.implicit_defs.as_slice()).into(),
            clobbers: (add_row.clobbers.as_slice()).into(),
            provenance: add_prov,
        },
    ];

    let (mut func, env, keys, gpr64) =
        build_single_block_fn(target, 1, 2, insts, VirtualRegisterId(2));
    assert!(
        optimize_function_aegraph(&mut func, &env, &keys, gpr64, None),
        "expected aegraph to fold constant addition into immediate form"
    );
    selected_instructions::verify_selected_function_invariants(&func).unwrap();
    assert_eq!(func.blocks[0].instructions.len(), 1);

    let mut total_const_work = 0u64;
    let mut total_add_work = 0u64;
    let mut has_obl_const = false;
    let mut has_inlined_obl = false;
    for inst in &func.blocks[0].instructions {
        assert!(inst.provenance.work_settles_only_claimed_sites());
        if inst.provenance.obligations.contains(&obl_const) {
            has_obl_const = true;
        }
        if inst
            .provenance
            .inlined_obligations()
            .contains(&(inlined_machine, inlined_obl))
        {
            has_inlined_obl = true;
        }
        for settlement in &inst.provenance.work {
            if settlement.site == PsiProvenance::Operation(op_const) {
                total_const_work += settlement.units;
            } else if settlement.site == PsiProvenance::Operation(op_add) {
                total_add_work += settlement.units;
            }
        }
    }
    assert_eq!(
        total_const_work, 3,
        "folded instruction work must be conserved"
    );
    assert_eq!(total_add_work, 5, "live-out work must not be doubled");
    assert!(has_obl_const, "folded obligation must be preserved");
    assert!(
        has_inlined_obl,
        "folded inlined obligation must be preserved"
    );
}
