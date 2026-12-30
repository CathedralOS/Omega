// Unit tests for narrow (`u8` / `i16`) elementwise map vectorization, shared
// scalar broadcasts, and runtime byte-loop cutoff lowering.

use super::tests::{
    TestLoopKind, build_loop_fixture, packed_body, set_uniform_operand, stored_operation,
};
use super::*;
use selected_instructions::{
    SelectedInstructionKind as Kind, SelectedInvariantScratch,
    verify_selected_function_invariants_with_scratch,
};
use target::NativeTarget;

#[test]
fn narrow_maps_share_one_broadcast_across_paired_and_indexed_iterations() {
    for (fixture, lane_bytes, add, subtract) in [
        (
            TestLoopKind::U8Add,
            1,
            Kind::PackedAddU8x16Reg,
            Kind::PackedSubU8x16Reg,
        ),
        (
            TestLoopKind::I16Add,
            2,
            Kind::PackedAddI16x8Reg,
            Kind::PackedSubI16x8Reg,
        ),
    ] {
        for (scalar, packed) in [
            (Kind::WrappingAddI64, add),
            (Kind::WrappingSubtractI64, subtract),
            (Kind::WrappingMultiplyI64, Kind::PackedMulI16x8Reg),
            (Kind::BitwiseAndI64, Kind::PackedBitAndU8x16Reg),
            (Kind::BitwiseOrI64, Kind::PackedBitOrU8x16Reg),
            (Kind::BitwiseXorI64, Kind::PackedBitXorU64x2Reg),
        ] {
            for broadcast in [false, true] {
                let (mut function, structural, constraints, catalog) =
                    build_loop_fixture(NativeTarget::macos_arm64(), fixture);
                let operation = if broadcast {
                    set_uniform_operand(&mut function, 0, VirtualRegisterId(3))
                } else {
                    stored_operation(&mut function)
                };
                // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog in test fixture.
                #[allow(clippy::wildcard_enum_match_arm)]
                let key = match scalar {
                    Kind::WrappingAddI64 => constraints.add_i64,
                    Kind::WrappingMultiplyI64 => constraints.multiply_i64,
                    _ => constraints.subtract_i64,
                };
                let [left, right, result] = operation.operands.as_slice() else {
                    panic!("expected a scalar binary operation");
                };
                *operation = build_inst(
                    operation.id,
                    scalar,
                    key,
                    &[
                        left.virtual_register,
                        right.virtual_register,
                        result.virtual_register,
                    ],
                    &catalog,
                    operation.provenance.clone(),
                )
                .unwrap();
                let original = function.clone();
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
                assert_eq!(function.blocks[1], original.blocks[1]);
                verify_selected_function_invariants_with_scratch(
                    &function,
                    &mut SelectedInvariantScratch::new(),
                )
                .unwrap();
                if lane_bytes == 1 && scalar == Kind::WrappingMultiplyI64 {
                    // A halfword multiply would let one byte affect its neighbor.
                    assert_eq!(function, original);
                    continue;
                }
                let count = |kind| {
                    function
                        .instructions()
                        .filter(|instruction| instruction.kind == kind)
                        .count()
                };
                assert_eq!(
                    count(packed),
                    5,
                    "{lane_bytes} bytes, {scalar:?}, broadcast={broadcast}"
                );
                assert_eq!(
                    count(Kind::PackedStore128Indexed {
                        byte_offset: 0,
                        scale: 1
                    }),
                    1
                );
                for byte_offset in [0, 32] {
                    assert_eq!(
                        count(Kind::PackedStore128Pair {
                            byte_offset,
                            streaming: false
                        }),
                        1
                    );
                }
                let duplicate = Kind::PackedBroadcastGpr {
                    lane_bytes,
                    half_width: false,
                };
                assert_eq!(count(duplicate), usize::from(broadcast));
                if broadcast {
                    let splat = function
                        .instructions()
                        .find(|instruction| instruction.kind == duplicate)
                        .unwrap();
                    let coefficient = splat.vreg_defs().next().unwrap();
                    assert!(
                        function
                            .instructions()
                            .filter(|instruction| instruction.kind == packed)
                            .all(|instruction| instruction.operands[0].virtual_register
                                == coefficient)
                    );
                }
            }
        }
    }
}

#[test]
fn runtime_byte_loop_reuses_the_element_index_and_stops_at_the_first_incomplete_vector() {
    let (mut function, structural, constraints, catalog) =
        build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::U8Add);
    let original_compare = &function.blocks[0].instructions[0];
    let index = original_compare.operands[0].virtual_register;
    let end = original_compare.operands[1].virtual_register;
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
    assert!(!function.instructions().any(|instruction| matches!(
        instruction.kind,
        Kind::ShiftLeftI64Immediate { .. } | Kind::ShiftRightU64Immediate { .. }
    )));
    let cutoff = function
        .instructions()
        .find(|instruction| {
            instruction.kind
                == Kind::WrappingSubtractI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(15),
                }
                && instruction.vreg_uses().eq([end])
        })
        .unwrap()
        .vreg_defs()
        .next()
        .unwrap();
    let cleanup = packed_body(&function);
    let backedge = cleanup.instructions.last().unwrap();
    assert_eq!(backedge.kind, Kind::CompareI64);
    assert!(backedge.vreg_uses().eq([index, cutoff]));
    let SelectedTerminator::ConditionalBranchU64LessThan { when_not_less, .. } =
        &cleanup.terminator
    else {
        panic!("expected a one-vector backedge");
    };
    let scalar = function.block(when_not_less.block).unwrap();
    assert!(
        scalar
            .instructions
            .last()
            .unwrap()
            .vreg_uses()
            .eq([index, end])
    );
}
