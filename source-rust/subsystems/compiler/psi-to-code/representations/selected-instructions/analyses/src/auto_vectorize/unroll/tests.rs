// Unit tests for `unroll`'s register-budget cost model, group-width selection, and AArch64/x86 group-loop emission.

use super::super::tests::{TestLoopKind, build_loop_fixture};
use super::*;
use crate::simd_cost::{OpCost, SimdProfile};
use selected_instructions::{
    SelectedInvariantScratch, verify_selected_function_invariants_with_scratch,
};
use target::NativeTarget;

#[test]
fn compare_equal_work_before_charging_spills_and_breaking_ties() {
    let demand = Demand {
        x86: false,
        wide: false,
        reduction: None,
        profile: &SimdProfile::APPLE_M4,
        half_loads: 0,
        quarter_loads: 0,
        shared_extensions: 0,
        reused_addresses: 0,
        loads: 2,
        arithmetic: 2,
        arithmetic_quarter_cycles: u32::from(
            SimdProfile::APPLE_M4
                .mul_i32
                .cycles_per_issue_quarter_cycles,
        ) + u32::from(
            SimdProfile::APPLE_M4
                .int_alu
                .cycles_per_issue_quarter_cycles,
        ),
        invariant_vectors: 1,
        peak_vectors: 2,
        live_gprs: 6,
        register_cutoff: false,
    };
    for (vectors, paired, quarter_cycles) in [
        (1, false, 4),
        (2, false, 7),
        (2, true, 6),
        (4, false, 12),
        (4, true, 12),
    ] {
        let layout = Layout::unroll(vectors, paired);
        let score = demand.cost(layout);
        eprintln!("{layout:?} -> {score:?}");
        assert_eq!(score.quarter_cycles, quarter_cycles);
    }
    for (pairs, available, peak, expected) in [
        (true, 1, 2, 1),
        (true, 3, 2, 2),
        (true, 64, 2, 4),
        (false, 64, 2, 4),
        (true, 64, 6, 2),
        (true, 64, 12, 1),
    ] {
        let choice = select(
            Demand {
                peak_vectors: peak,
                ..demand
            },
            available,
            pairs,
        );
        assert_eq!(choice, Layout::unroll(expected, pairs && expected > 1));
    }
    let high_gpr_demand = Demand {
        live_gprs: 24,
        ..demand
    };
    assert_eq!(select(high_gpr_demand, 64, true).vectors(), 1);
}

#[test]
fn reductions_price_independent_chains_at_equal_work() {
    for (name, loads, broadcasts, operation, costs) in [
        ("sum", 1, 0, OpCost::M4_VECTOR_ALU, [32, 16, 8]),
        ("dot", 2, 0, OpCost::M4_VECTOR_MLA, [48, 24, 12]),
        ("scaled", 1, 1, OpCost::M4_VECTOR_MLA, [48, 24, 12]),
    ] {
        let demand = Demand {
            x86: false,
            wide: false,
            profile: &SimdProfile::APPLE_M4,
            half_loads: 0,
            quarter_loads: 0,
            shared_extensions: 0,
            reused_addresses: 0,
            loads,
            arithmetic: 1,
            arithmetic_quarter_cycles: u32::from(operation.cycles_per_issue_quarter_cycles),
            reduction: Some(operation),
            invariant_vectors: broadcasts,
            peak_vectors: loads as u16,
            live_gprs: 7,
            register_cutoff: true,
        };
        for (vectors, expected) in [1, 2, 4].into_iter().zip(costs) {
            let choice = select(demand, vectors, true);
            let score = demand.cost(choice);
            let equal_work = score.quarter_cycles * (4 / choice.vectors());
            eprintln!("{name} {choice:?} {score:?}, four vectors = {equal_work} quarter cycles");
            assert_eq!(u64::from(choice.vectors()), vectors);
            assert_eq!(choice.paired_transfers, vectors > 1);
            assert_eq!(equal_work, expected);
        }
        // The extra accumulator per copy pushes the wider schedules
        // over the shared register budget. Singles still compete alone
        // when pairs are unavailable.
        for (peak_vectors, expected) in [(6, 2), (12, 1)] {
            let choice = select(
                Demand {
                    peak_vectors,
                    ..demand
                },
                64,
                false,
            );
            assert_eq!(choice, Layout::unroll(expected, false));
        }
    }
}

#[test]
fn neoverse_dot_products_forward_only_the_accumulator() {
    for (profile, expected) in [
        (&SimdProfile::ARM64_NEOVERSE_V2, [4, 6, 11]),
        (&SimdProfile::ARM64_NEOVERSE_N2, [5, 8, 16]),
    ] {
        let operation = profile.recurrent_mla_i32();
        assert_eq!(operation.latency, 1);
        assert_eq!(profile.mla_i32.latency, 4);
        let demand = Demand {
            profile,
            x86: false,
            wide: false,
            half_loads: 0,
            quarter_loads: 0,
            shared_extensions: 0,
            reused_addresses: 0,
            loads: 2,
            arithmetic: 1,
            arithmetic_quarter_cycles: u32::from(operation.cycles_per_issue_quarter_cycles),
            reduction: Some(operation),
            invariant_vectors: 0,
            peak_vectors: 2,
            live_gprs: 7,
            register_cutoff: true,
        };
        // V2 needs eight Q loads for the four-copy dot product, with no
        // store in the loop. N2 is limited by its single MLA pipeline.
        for (vectors, quarters) in [1, 2, 4].into_iter().zip(expected) {
            let choice = select(demand, vectors, true);
            assert_eq!(u64::from(choice.vectors()), vectors);
            assert_eq!(demand.cost(choice).quarter_cycles, quarters);
        }
    }
}

#[test]
fn selected_group_rewinds_one_full_group_and_keeps_exact_memory_widths() {
    for (load_pair, store_pair) in [(true, true), (false, true), (true, false)] {
        let (mut function, structural, mut constraints, catalog) =
            build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Mul);
        if !load_pair {
            constraints.packed_load128_pair = None;
        }
        if !store_pair {
            constraints.packed_store128_pair = None;
        }
        let scalar = function.blocks[1].clone();
        vectorize_scalar_loops_with_policy(
            &mut function,
            Some(&structural),
            true,
            true,
            true,
            &constraints,
            &catalog,
        )
        .unwrap();
        verify_selected_function_invariants_with_scratch(
            &function,
            &mut SelectedInvariantScratch::new(),
        )
        .unwrap();
        assert_eq!(function.blocks[1], scalar);
        let group = function
            .blocks
            .iter()
            .find(|block| {
                block.instructions.iter().any(|instruction| {
                    matches!(
                        instruction.kind,
                        SelectedInstructionKind::WrappingAddI64Immediate { offset: 64 }
                    )
                })
            })
            .expect("four complete vectors per wide step");
        let SelectedTerminator::ConditionalBranchU64LessThan {
            when_less,
            when_not_less,
            ..
        } = &group.terminator
        else {
            panic!("expected a wide loop backedge")
        };
        assert_eq!(when_less.block, group.id);
        let cleanup = function.block(when_not_less.block).unwrap();
        let SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_less,
            when_not_less,
            ..
        } = &cleanup.terminator
        else {
            panic!("expected cleanup guard")
        };
        let rewind = function.block(when_less.block).unwrap();
        assert!(
            matches!(rewind.instructions.as_slice(), [instruction] if matches!(instruction.kind,
            SelectedInstructionKind::WrappingSubtractI64Immediate { immediate } if immediate.into_integer_value() == IntegerValue::Unsigned(16)))
        );
        assert!(matches!(rewind.terminator, SelectedTerminator::Jump { .. }));
        assert_ne!(when_not_less.block, group.id);
        let paired = load_pair && store_pair;
        let mut reads = 0;
        let mut writes = 0;
        for instruction in &group.instructions {
            // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog in test assertion.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (store, pair, offset) = match instruction.kind {
                SelectedInstructionKind::PackedStore128Pair {
                    byte_offset,
                    streaming: false,
                } => (true, true, byte_offset),
                SelectedInstructionKind::PackedLoad128Pair { byte_offset } => {
                    (false, true, byte_offset)
                }
                SelectedInstructionKind::PackedStore128 { byte_offset } => {
                    (true, false, byte_offset)
                }
                SelectedInstructionKind::PackedLoad128 { byte_offset } => {
                    (false, false, byte_offset)
                }
                _ => continue,
            };
            assert_eq!(pair, paired);
            let access = function
                .memory_accesses
                .iter()
                .find(|access| access.instruction == instruction.id)
                .unwrap();
            assert_eq!(access.byte_count, if paired { 32 } else { 16 });
            assert_eq!(access.byte_offset, offset);
            let transferred = if store { &mut writes } else { &mut reads };
            assert_eq!(offset, *transferred % 64);
            *transferred += access.byte_count;
        }
        assert_eq!((reads, writes), (128, 64));
    }
}

#[test]
fn fixed_group_tests_the_first_invalid_start_in_bytes() {
    for (fixture, end, step, cutoff) in [
        (TestLoopKind::U8Add, 32u64, 32, 1),
        (TestLoopKind::U8Add, 63, 32, 32),
        (TestLoopKind::U8Add, 64, 64, 1),
        (TestLoopKind::U8Add, 256, 64, 193),
        (TestLoopKind::I16Add, 16, 32, 2),
        (TestLoopKind::I16Add, 32, 64, 2),
        (TestLoopKind::I16Add, 256, 64, 450),
        (TestLoopKind::I32Mul, 11, 32, 16),
        (TestLoopKind::I32Mul, 19, 64, 16),
        (TestLoopKind::I32Mul, 256, 64, 964),
        (TestLoopKind::F32Add, 11, 32, 16),
        (TestLoopKind::F32Add, 19, 64, 16),
        (TestLoopKind::F32Add, 256, 64, 964),
    ] {
        let (mut function, structural, constraints, catalog) =
            build_loop_fixture(NativeTarget::macos_arm64(), fixture);
        let compare = &mut function.blocks[0].instructions[0];
        *compare = build_inst(
            compare.id,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::Unsigned(end.into()),
                )
                .expect("selected immediate fits 64 bits"),
            },
            constraints.compare_i64_immediate,
            &[compare.operands[0].virtual_register],
            &catalog,
            compare.provenance.clone(),
        )
        .unwrap();
        vectorize_scalar_loops_with_policy(
            &mut function,
            Some(&structural),
            true,
            true,
            true,
            &constraints,
            &catalog,
        )
        .unwrap();
        verify_selected_function_invariants_with_scratch(
            &function,
            &mut SelectedInvariantScratch::new(),
        )
        .unwrap();
        let wide = function
            .blocks
            .iter()
            .find(|block| {
                block.instructions.iter().any(|instruction| {
                    instruction.kind
                        == SelectedInstructionKind::WrappingAddI64Immediate { offset: step }
                })
            })
            .unwrap();
        let backedge = wide.instructions.last().unwrap();
        assert_eq!(
            backedge.kind,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::Unsigned(cutoff)
                )
                .expect("selected immediate fits 64 bits")
            }
        );
        let entry = function
            .blocks
            .iter()
            .find(|block| {
                matches!(&block.terminator,
            SelectedTerminator::ConditionalBranchU64GreaterOrEqual { when_less, .. }
            if when_less.block == wide.id)
            })
            .unwrap();
        let guard = entry.instructions.last().unwrap();
        assert_eq!(guard.kind, backedge.kind);
        assert_eq!(guard.operands, backedge.operands);
        assert_eq!(
            wide.instructions
                .iter()
                .filter(|instruction| matches!(
                    instruction.kind,
                    SelectedInstructionKind::PackedStore128Pair { .. }
                ))
                .count(),
            (step / 32) as usize
        );
    }
}

#[test]
fn each_profile_backs_off_at_the_first_vector_spill() {
    // Three live results per copy. Each invariant lives across the entire
    // group. The same four-copy cover crosses 14 XMM registers before
    // reaching the 24- or 28-register Arm budgets.
    for (profile, budget, penalty) in [
        (&SimdProfile::X86_64_SKYLAKE, 14, 5),
        (&SimdProfile::X86_64_ALDER_LAKE_P, 14, 5),
        (&SimdProfile::X86_64_ZEN4, 14, 6),
        (&SimdProfile::APPLE_M4, 24, 7),
        (&SimdProfile::ARM64_NEOVERSE_N2, 28, 8),
        (&SimdProfile::ARM64_NEOVERSE_V2, 28, 8),
    ] {
        let demand = Demand {
            profile,
            x86: budget == 14,
            wide: false,
            reduction: None,
            half_loads: 0,
            quarter_loads: 0,
            shared_extensions: 0,
            reused_addresses: 0,
            loads: 1,
            arithmetic: 1,
            arithmetic_quarter_cycles: u32::from(profile.int_alu.cycles_per_issue_quarter_cycles),
            invariant_vectors: budget - 12,
            peak_vectors: 3,
            live_gprs: 5,
            register_cutoff: false,
        };
        let extra = Demand {
            invariant_vectors: demand.invariant_vectors + 1,
            ..demand
        };
        let full = select(demand, 4, false);
        assert_eq!(full.vectors(), 4, "{profile:?}");
        assert_eq!(
            extra.cost(full).quarter_cycles - demand.cost(full).quarter_cycles,
            4 * penalty
        );
        assert_eq!(select(extra, 4, false).vectors(), 2);
        if demand.x86 {
            let wide = Demand {
                wide: true,
                ..extra
            };
            assert_eq!(
                wide.cost(full).quarter_cycles - extra.cost(full).quarter_cycles,
                4
            );
            assert_eq!(select(wide, 4, false).vectors(), 2);
        }
    }
}
