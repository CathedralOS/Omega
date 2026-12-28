//! Drive scalar and SIMD admission and placement with the target's actual constraint rows.

use super::{
    TargetCostModel, VirtualRegisterId, dp_extract, optimize_function_aegraph_with_model,
    tests::build_single_block_fn,
};
use Kind::*;
use register_environment::{
    ValidatedTargetRegisterEnvironment, baseline_target_register_environment,
};
use selected_instruction_analyses::{
    FunctionMachineContext, machine_effects::machine_semantic_kind, rewriting::instruction,
};
use selected_instructions::{
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind as Kind,
    VirtualRegisterOrigin, compaction, verify_selected_function_invariants,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use target::{NativeTarget, TargetCpuFeaturePolicies, X86FeatureSet, X86TargetFeature as Feature};

const LOAD_LEFT: Kind = PackedLoad256 { byte_offset: 0 };
const LOAD_RIGHT: Kind = PackedLoad256 { byte_offset: 32 };
const AVX2: &[Feature] = &[Feature::Avx2];

fn row(
    environment: &ValidatedTargetRegisterEnvironment,
    index: u32,
    kind: Kind,
    inputs: &[u32],
) -> SelectedInstruction {
    let key = environment
        .selected_keys_ref()
        .for_semantic(machine_semantic_kind(kind))
        .unwrap();
    let registers = inputs
        .iter()
        .copied()
        .chain([index + 1])
        .map(VirtualRegisterId)
        .collect::<Vec<_>>();
    let constraint = environment.constraint(key).unwrap();
    assert_eq!(constraint.operands.len(), registers.len());
    instruction(SelectedInstructionId(index), kind, constraint, &registers)
}

// v0 is the input pointer. Each row defines the next register, starting at v1.
// The final movemask keeps the last YMM result live across the region boundary.
fn optimize(features: &[Feature], program: &[(Kind, &[u32])]) -> Vec<SelectedInstruction> {
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let mut instructions = program
        .iter()
        .enumerate()
        .map(|(index, &(kind, inputs))| row(&environment, index as u32, kind, inputs))
        .collect::<Vec<_>>();
    let result = instructions.len() as u32;
    instructions.push(row(&environment, result, PackedMovemaskU8x32Reg, &[result]));
    let (mut function, environment, keys, general) = build_single_block_fn(
        target,
        1,
        result + 1,
        instructions,
        VirtualRegisterId(result + 1),
    );
    let narrow = environment
        .constraint(keys.packed_copy_128_reg.unwrap())
        .unwrap()
        .operands[0]
        .class;
    let wide = environment
        .constraint(keys.packed_copy_256_reg.unwrap())
        .unwrap()
        .operands[0]
        .class;
    let zmm = environment
        .constraint(keys.packed_copy_512_reg.unwrap())
        .unwrap()
        .operands[0]
        .class;
    let vector_type =
        |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
    let registers = &mut std::sync::Arc::make_mut(&mut function.contracts).virtual_registers;
    for instruction in &function.blocks[0].instructions {
        let destination = instruction.operands.last().unwrap();
        let register = &mut registers[destination.virtual_register.0 as usize];
        register.class = destination.class;
        if register.class != general {
            register.scalar_type = vector_type(if register.class == wide {
                256
            } else if register.class == zmm {
                512
            } else {
                128
            });
        }
        register.origin = VirtualRegisterOrigin::InstructionScratch {
            instruction: instruction.id,
            operand: destination.operand,
        };
    }
    let machine = FunctionMachineContext::from_policies(
        &function,
        &environment,
        calling_conventions::CallingPolicy::SystemVAMD64,
        TargetCpuFeaturePolicies::X86_64 {
            guaranteed: X86FeatureSet::from_slice(features).with_implied(),
            disabled: X86FeatureSet::EMPTY,
        },
        X86FeatureSet::EMPTY,
    );
    let model = TargetCostModel::for_target(target);
    optimize_function_aegraph_with_model(
        &mut function,
        &environment,
        &keys,
        general,
        None,
        &model,
        &machine,
    );
    compaction::prune_dead_metadata(&mut function);
    compaction::renumber_function(&mut function);
    verify_selected_function_invariants(&function).unwrap();
    let mut selected = std::mem::take(&mut function.blocks[0].instructions);
    for instruction in &selected {
        assert_eq!(
            Some(instruction.constraint),
            keys.for_semantic(machine_semantic_kind(instruction.kind))
        );
        for operand in &instruction.operands {
            let register = &function.virtual_registers[operand.virtual_register.0 as usize];
            assert_eq!(register.class, operand.class, "{instruction:?}");
            if register.class == wide {
                assert_eq!(register.scalar_type, vector_type(256));
            } else if register.class == zmm {
                assert_eq!(register.scalar_type, vector_type(512));
            } else if register.class == narrow {
                assert_eq!(register.scalar_type, vector_type(128));
            }
            if operand.access.writes() {
                assert_eq!(register.origin.origin_instruction(), Some(instruction.id));
            }
        }
    }
    assert_eq!(selected.pop().unwrap().kind, PackedMovemaskU8x32Reg);
    selected
}

fn kinds(features: &[Feature], program: &[(Kind, &[u32])]) -> Vec<Kind> {
    optimize(features, program)
        .into_iter()
        .map(|instruction| instruction.kind)
        .collect()
}

#[test]
fn avx2_cse_shares_repeated_and_commuted_integer_producers() {
    for operation in [
        PackedAddI16x16Reg,
        PackedAddI32x8Reg,
        PackedMulI16x16Reg,
        PackedXorU8x32Reg,
        PackedAndU8x32Reg,
        PackedOrU8x32Reg,
        PackedMinI16x16Reg,
        PackedMaxU8x32Reg,
    ] {
        for repeated in [[1, 2], [2, 1]] {
            let selected = optimize(
                AVX2,
                &[
                    (LOAD_LEFT, &[0]),
                    (LOAD_RIGHT, &[0]),
                    (operation, &[1, 2]),
                    (operation, &repeated),
                    (PackedCopy256Reg, &[4]),
                    (PackedSubI32x8Reg, &[2, 1]), // dead
                    (PackedUnpackLowWordsI16x16Reg, &[3, 5]),
                ],
            );
            assert_eq!(selected.len(), 4, "{operation:?} {selected:?}");
            assert_eq!(selected[2].kind, operation);
            assert_eq!(selected[3].kind, PackedUnpackLowWordsI16x16Reg);
            let shared = selected[2].operands.last().unwrap().virtual_register;
            assert!(selected[3].vreg_uses().all(|input| input == shared));
        }
    }
}

#[test]
fn commuted_products_keep_the_first_reload_in_the_memory_capable_operand() {
    // The external input precedes the shift result in the graph, so it
    // sorts to the left even though selection put it on the right.
    let selected = optimize(
        AVX2,
        &[
            (LOAD_LEFT, &[0]),
            (PackedSllI16x16Reg { count: 1 }, &[1]),
            (PackedMaddI16x16ToI32x8Reg, &[2, 1]),
            (PackedMaddI16x16ToI32x8Reg, &[1, 2]),
            (PackedUnpackLowWordsI16x16Reg, &[3, 4]),
        ],
    );
    assert_eq!(selected.len(), 4);
    let product = &selected[2];
    assert_eq!(product.kind, PackedMaddI16x16ToI32x8Reg);
    assert_eq!(
        product.operands[1].virtual_register,
        selected[0].operands[1].virtual_register
    );
}

#[test]
fn reversed_operands_remain_distinct_for_ordered_operations() {
    // Equal addresses still represent two reads. In particular the two
    // broadcasts are memory barriers even though GPR broadcasts can share.
    let load = PackedBroadcastLoad64To256 { byte_offset: 0 };
    for operation in [
        PackedAndNotU8x32Reg,
        PackedSubI32x8Reg,
        PackedShuffleBytesU8x32Reg,
        PackedAddF32x8Reg,
        PackedMulF32x8Reg,
    ] {
        let selected = kinds(
            AVX2,
            &[
                (load, &[0]),
                (load, &[0]),
                (operation, &[1, 2]),
                (operation, &[2, 1]),
                (PackedCopy256Reg, &[4]),
                (PackedUnpackLowWordsI16x16Reg, &[3, 5]),
            ],
        );
        assert_eq!(
            selected,
            [
                load,
                load,
                operation,
                operation,
                PackedUnpackLowWordsI16x16Reg
            ]
        );
    }
}

#[test]
fn zero_and_identity_results_keep_their_ymm_width() {
    for (operation, result) in [
        (PackedXorU8x32Reg, PackedMaterializeZero256),
        (PackedAndNotU8x32Reg, PackedMaterializeZero256),
        (PackedOrU8x32Reg, PackedCopy256Reg),
        (PackedAndU8x32Reg, PackedCopy256Reg),
    ] {
        assert_eq!(
            kinds(
                AVX2,
                &[
                    (LOAD_LEFT, &[0]),
                    (operation, &[1, 1]),
                    (PackedCopy256Reg, &[2])
                ]
            ),
            [LOAD_LEFT, result]
        );
    }
    assert_eq!(
        kinds(
            AVX2,
            &[
                (LOAD_LEFT, &[0]),
                (PackedMaterializeZero256, &[]),
                (PackedAndU8x32Reg, &[1, 2])
            ]
        ),
        [LOAD_LEFT, PackedMaterializeZero256]
    );
    for operation in [
        PackedXorU8x32Reg,
        PackedOrU8x32Reg,
        PackedAddU8x32Reg,
        PackedSubI16x16Reg,
    ] {
        let selected = optimize(
            AVX2,
            &[
                (LOAD_LEFT, &[0]),
                (PackedMaterializeZero256, &[]),
                (operation, &[1, 2]),
            ],
        );
        assert_eq!(selected.len(), 2, "{operation:?} {selected:?}");
        assert_eq!(selected[1].kind, PackedCopy256Reg);
        assert_eq!(
            selected[1].operands[0].virtual_register,
            selected[0].operands[1].virtual_register
        );
    }
}

#[test]
fn adjacent_xmm_and_ymm_zeros_never_share_a_definition() {
    let selected = kinds(
        AVX2,
        &[
            (PackedMaterializeZero, &[]),
            (PackedMaterializeZero256, &[]),
            (PackedMaterializeZero256, &[]),
            (PackedUnpackLowWordsI16x16Reg, &[2, 3]),
            (PackedMovemaskU8x16Reg, &[1]),
            (PackedBroadcastGpr256 { lane_bytes: 2 }, &[5]),
            (PackedAddI16x16Reg, &[4, 6]),
        ],
    );
    for zero in [PackedMaterializeZero, PackedMaterializeZero256] {
        assert_eq!(
            selected.iter().filter(|&&kind| kind == zero).count(),
            1,
            "{selected:?}"
        );
    }
}

#[test]
fn broadcast_and_shift_cse_preserve_immediates() {
    let words = PackedBroadcastGpr256 { lane_bytes: 2 };
    let bytes = PackedBroadcastGpr256 { lane_bytes: 1 };
    let first_shift = PackedSraI16x16Reg { count: 1 };
    let second_shift = PackedSraI16x16Reg { count: 2 };
    let selected = kinds(
        AVX2,
        &[
            (words, &[0]),
            (words, &[0]),
            (bytes, &[0]),
            (first_shift, &[1]),
            (first_shift, &[2]),
            (second_shift, &[1]),
            (PackedAddI16x16Reg, &[4, 5]),
            (PackedAddI16x16Reg, &[3, 6]),
            (PackedAddI16x16Reg, &[7, 8]),
        ],
    );
    for operation in [words, bytes, first_shift, second_shift] {
        assert_eq!(
            selected.iter().filter(|&&kind| kind == operation).count(),
            1,
            "{selected:?}"
        );
    }
}

#[test]
fn wide_fma_requires_both_features_and_never_contracts_ieee_mul_and_add() {
    let fused: &[(Kind, &[u32])] = &[
        (LOAD_LEFT, &[0]),
        (LOAD_RIGHT, &[0]),
        (PackedFmaF32x8Reg, &[1, 2, 1]),
        (PackedFmaF32x8Reg, &[1, 2, 1]),
        (PackedAddF32x8Reg, &[3, 4]),
    ];
    for features in [&[][..], &[Feature::Avx], AVX2, &[Feature::Fma3]] {
        assert_eq!(
            kinds(features, fused),
            fused.iter().map(|&(kind, _)| kind).collect::<Vec<_>>()
        );
    }
    let enabled = &[Feature::Avx2, Feature::Fma3];
    assert_eq!(
        kinds(enabled, fused),
        [LOAD_LEFT, LOAD_RIGHT, PackedFmaF32x8Reg, PackedAddF32x8Reg]
    );
    let strict = kinds(
        enabled,
        &[
            (LOAD_LEFT, &[0]),
            (LOAD_RIGHT, &[0]),
            (PackedMulF32x8Reg, &[1, 2]),
            (PackedCopy256Reg, &[3]),
            (PackedAddF32x8Reg, &[4, 2]),
            (PackedMaterializeZero256, &[]),
            (PackedAddF32x8Reg, &[5, 6]),
        ],
    );
    assert_eq!(strict.len(), 6, "{strict:?}");
    assert!(strict.contains(&PackedMulF32x8Reg));
    assert!(strict.contains(&PackedMaterializeZero256));
    assert_eq!(
        strict
            .iter()
            .filter(|&&kind| kind == PackedAddF32x8Reg)
            .count(),
        2
    );
    assert!(!strict.contains(&PackedFmaF32x8Reg));
}

#[test]
fn avx_without_avx2_leaves_integer_rows_untouched() {
    let program: &[(Kind, &[u32])] = &[
        (LOAD_LEFT, &[0]),
        (PackedXorU8x32Reg, &[1, 1]),
        (PackedCopy256Reg, &[2]),
    ];
    for features in [&[][..], &[Feature::Avx], &[Feature::Fma3]] {
        assert_eq!(
            kinds(features, program),
            [LOAD_LEFT, PackedXorU8x32Reg, PackedCopy256Reg]
        );
    }
}

#[test]
fn sharing_a_product_removes_the_fifteenth_live_ymm_value() {
    // The first product stays live while the second still needs both operands.
    // Sharing it lets the first two inputs die before their result is written.
    let inputs: [[u32; 2]; 12] = std::array::from_fn(|index| [17 + index as u32, 3 + index as u32]);
    let mut program: Vec<(Kind, &[u32])> = (0..14)
        .map(|index| {
            (
                PackedLoad256 {
                    byte_offset: 32 * index,
                },
                &[0u32][..],
            )
        })
        .collect();
    program.extend_from_slice(&[
        (PackedMulI16x16Reg, &[1, 2]),
        (PackedMulI16x16Reg, &[2, 1]),
        (PackedAddI16x16Reg, &[15, 16]),
    ]);
    for pair in &inputs {
        program.push((PackedAddI16x16Reg, pair));
    }
    let selected = optimize(AVX2, &program);
    assert_eq!(selected.len(), program.len() - 1);
    let mut live = vec![false; program.len() + 1];
    let mut peak = 0;
    for instruction in selected[14..].iter().rev() {
        for output in instruction.vreg_defs() {
            live[output.0 as usize] = false;
        }
        for input in instruction.vreg_uses() {
            live[input.0 as usize] = true;
        }
        peak = peak.max(live.iter().filter(|&&present| present).count());
    }
    assert_eq!(peak, 14);
}

#[test]
fn xmm_and_ymm_copies_compete_for_the_same_fourteen_homes() {
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let model = TargetCostModel::for_target(target).for_wide_region();
    assert_eq!(model.target_vec_reg_budget, 14);
    // Preserve the first fourteen outputs, then add a fifteenth of the other width.
    let copies = (0..15)
        .map(|index| {
            let kind = if index < 14 {
                PackedCopy256Reg
            } else {
                PackedCopy128Reg
            };
            row(&environment, index, kind, &[index + 16])
        })
        .collect::<Vec<_>>();
    let outputs = (0..15)
        .map(|index| (VirtualRegisterId(index + 1), index as usize))
        .collect::<Vec<_>>();
    let mut tails = [0; 32];
    for (count, excess) in [(14, 0), (15, 1), (14, 0)] {
        let ((spill_count, _), peak) =
            dp_extract::placed_score(&model, &copies[..count], &[], &outputs[..count], &mut tails)
                .unwrap();
        assert_eq!(spill_count, excess);
        assert_eq!(peak, count);
        assert_eq!(tails, [0; 32]);
    }
}

#[test]
fn extract_and_reinsert_share_only_matching_halves() {
    let selected = optimize(
        AVX2,
        &[
            (LOAD_LEFT, &[0]),
            (PackedExtractLow128Of256Reg, &[1]),
            (PackedExtractHigh128Of256Reg, &[1]),
            (PackedExtractLow128Of256Reg, &[1]),
            (PackedExtractHigh128Of256Reg, &[1]),
            (PackedInsertHigh128Of256Reg, &[2, 3]),
            (PackedInsertHigh128Of256Reg, &[5, 4]),
            (PackedAddI16x16Reg, &[6, 7]),
        ],
    );
    assert_eq!(selected.len(), 6, "{selected:?}");
    let half = |kind| {
        selected
            .iter()
            .find(|row| row.kind == kind)
            .unwrap()
            .vreg_defs()
            .next()
            .unwrap()
    };
    let low = half(PackedExtractLow128Of256Reg);
    let high = half(PackedExtractHigh128Of256Reg);
    assert_ne!(low, high);
    for pair in [[low, high], [high, low]] {
        assert!(
            selected
                .iter()
                .any(|row| row.kind == PackedInsertHigh128Of256Reg && row.vreg_uses().eq(pair))
        );
    }
}

#[test]
fn equivalence_merges_reject_scalar_xmm_and_ymm_mismatches() {
    use super::{AeGraph, EClassId, ENode, pure::PureOp};
    let mut graph = AeGraph::with_capacity(3);
    let wide = graph.add(ENode::PureOp(PureOp::ZERO256, [EClassId(0); 3]));
    for node in [ENode::Const(0), ENode::VecZero] {
        let other = graph.add(node);
        assert!(!graph.union_acyclic(wide, other));
        assert!(!graph.add_equivalent(wide, node));
        assert_ne!(graph.find_const(wide), graph.find_const(other));
    }
}

// Keep a live YMM consumer after crossing a ZMM boundary, so the verifier
// checks both the extracted value and every temporary used by the rewrite.
#[test]
fn zmm_cse_folds_only_when_the_selected_lane_feature_dominates() {
    use selected_instructions::instructions::IntegerBinary512;
    let left = PackedLoad512 { byte_offset: 0 };
    let right = PackedLoad512 { byte_offset: 64 };
    let add = PackedIntegerBinary512 {
        operation: IntegerBinary512::AddWord,
    };
    let xor = PackedIntegerBinary512 {
        operation: IntegerBinary512::Xor,
    };
    let extract = PackedExtract256Of512Reg {
        high: true,
        linear_pack: false,
    };
    let program: &[(Kind, &[u32])] = &[
        (left, &[0]),
        (right, &[0]),
        (add, &[1, 2]),
        (add, &[2, 1]),
        (xor, &[3, 4]),
        (extract, &[5]),
    ];
    assert_eq!(
        kinds(&[Feature::Avx512f, Feature::Avx512bw], program),
        [left, right, PackedMaterializeZero512, extract]
    );
    assert_eq!(
        kinds(&[Feature::Avx512f], program),
        [left, right, add, add, xor, extract]
    );
}

#[test]
fn table_folds_associative_idempotence_and_keeps_asymmetric_zero_ordered() {
    let min = PackedMinU16x16Reg;
    let selected = kinds(
        AVX2,
        &[
            (LOAD_LEFT, &[0]),
            (LOAD_RIGHT, &[0]),
            (min, &[1, 2]),
            (min, &[3, 2]),
            (PackedAbsI8x32Reg, &[2]), // unused
            (PackedCopy256Reg, &[4]),
        ],
    );
    assert_eq!(selected, [LOAD_LEFT, LOAD_RIGHT, min]);
    let ordered = kinds(
        AVX2,
        &[
            (LOAD_LEFT, &[0]),
            (PackedMaterializeZero256, &[]),
            (PackedAndNotU8x32Reg, &[1, 2]),
            (PackedCopy256Reg, &[3]),
        ],
    );
    assert_eq!(ordered, [LOAD_LEFT, PackedMaterializeZero256]);
}

#[test]
fn scalar_and_xmm_operations_outside_the_specialized_graph_share_producers() {
    let broadcast = PackedBroadcastGpr256 { lane_bytes: 4 };
    let selected = kinds(
        AVX2,
        &[
            (SwapBytesU64, &[0]),
            (SwapBytesU64, &[0]),
            (BitwiseXorI64, &[1, 2]),
            (broadcast, &[3]),
        ],
    );
    assert!(!selected.contains(&SwapBytesU64), "{selected:?}");
    let load = PackedLoad128 { byte_offset: 0 };
    let add = PackedAddU8x16Reg;
    let selected = kinds(
        AVX2,
        &[
            (load, &[0]),
            (PackedAbsI8x16Reg, &[1]),
            (add, &[1, 2]),
            (add, &[2, 1]),
            (PackedInsertHigh128Of256Reg, &[3, 4]),
        ],
    );
    assert_eq!(
        selected.iter().filter(|&&kind| kind == add).count(),
        1,
        "{selected:?}"
    );
}
