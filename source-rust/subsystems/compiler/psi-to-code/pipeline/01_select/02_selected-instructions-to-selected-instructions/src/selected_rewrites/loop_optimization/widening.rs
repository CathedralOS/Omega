// Explicit 128-bit -> 256-bit AVX2 lane-equivalence catalog and `Contiguous32`
// widening plan builder.
//
// For any 128-bit instruction `F`, a 256-bit AVX2 replacement `G` is admitted
// if and only if:
//   G(concat(a0, a1), concat(b0, b1)) = concat(F(a0, b0), F(a1, b1))
//
// Any instruction not in the explicit whitelist fails closed (`None`), leaving
// the original 128-bit loop untouched.

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterConstraintKey, RegisterOperandAccess};
use selected_instructions::{
    SelectedConstraintKeys, SelectedFunction, SelectedInstructionKind, VirtualRegisterId,
};

use super::counted_loop::{CountedVectorLoop, block_index};

/// Classification of one whitelisted 128->256 widening instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WidenedOpRole {
    ContiguousLoad,
    ContiguousStore,
    /// 2D strided 16-byte load lowered via two 128-bit loads + `PackedInsertHigh128Of256Reg`.
    StridedLoad,
    /// 2D strided 16-byte store lowered via `PackedExtract{Low,High}128Of256Reg` + two 128-bit stores.
    StridedStore,
    Arithmetic {
        recip_throughput_q4: u16,
        is_shuffle: bool,
    },
    CopyOrZero,
}

/// Concrete 256-bit instruction mapping for a whitelisted 128-bit instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WidenedInstructionSpec {
    pub(crate) kind_256: SelectedInstructionKind,
    pub(crate) constraint_key: RegisterConstraintKey,
    pub(crate) role: WidenedOpRole,
}

/// Validated widening plan for every non-step instruction in a counted 128-bit loop body.
#[derive(Clone, Debug)]
pub(crate) struct WideningPlan {
    pub(crate) body_specs: Vec<(usize, WidenedInstructionSpec)>,
    pub(crate) load_count: u32,
    pub(crate) independent16_loads: u32,
    pub(crate) independent16_stores: u32,
    pub(crate) in_lane_shuffles: u32,
    pub(crate) arithmetic_count: u32,
    pub(crate) arithmetic_q4: u32,
    pub(crate) peak_vectors: u16,
    pub(crate) live_gprs: u16,
}

/// Explicit lane-equivalence whitelist: map a 128-bit `SelectedInstructionKind`
/// to its 256-bit AVX2 counterpart and constraint key, or return `None`
/// (fail-closed) for any non-lane-equivalent or unsupported operation.
pub(crate) fn widen_lane_equivalent_instruction(
    kind: SelectedInstructionKind,
    keys: &SelectedConstraintKeys,
) -> Option<WidenedInstructionSpec> {
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog:
    // fail closed (`None`) on every non-whitelisted variant.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (kind_256, key_opt, role) = match kind {
        SelectedInstructionKind::PackedLoad128Indexed { byte_offset, scale } => (
            SelectedInstructionKind::PackedLoad256Indexed { byte_offset, scale },
            keys.packed_load_256_indexed,
            WidenedOpRole::ContiguousLoad,
        ),
        SelectedInstructionKind::PackedStore128Indexed { byte_offset, scale } => (
            SelectedInstructionKind::PackedStore256Indexed { byte_offset, scale },
            keys.packed_store_256_indexed,
            WidenedOpRole::ContiguousStore,
        ),
        SelectedInstructionKind::PackedCopy128Reg => (
            SelectedInstructionKind::PackedCopy256Reg,
            keys.packed_copy_256_reg,
            WidenedOpRole::CopyOrZero,
        ),
        SelectedInstructionKind::PackedMaterializeZero
        | SelectedInstructionKind::PackedSseMaterializeZero => (
            SelectedInstructionKind::PackedMaterializeZero256,
            keys.packed_materialize_zero_256,
            WidenedOpRole::CopyOrZero,
        ),
        // u8x16 -> u8x32 lane-wise integer, bitwise, min/max, compare, in-lane shuffle.
        SelectedInstructionKind::PackedAddU8x16Reg => (
            SelectedInstructionKind::PackedAddU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedSubU8x16Reg => (
            SelectedInstructionKind::PackedSubU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedBitAndU8x16Reg => (
            SelectedInstructionKind::PackedAndU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedBitOrU8x16Reg => (
            SelectedInstructionKind::PackedOrU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMinU8x16Reg => (
            SelectedInstructionKind::PackedMinU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMaxU8x16Reg => (
            SelectedInstructionKind::PackedMaxU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedCmpEqU8x16Reg => (
            SelectedInstructionKind::PackedEqualU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedTblU8x16Reg => (
            SelectedInstructionKind::PackedShuffleBytesU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: true,
            },
        ),
        // In-lane 128-bit widening, packing, and byte-unpacking (`WidenWithin128Lanes` / `Independent128Lanes`).
        SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg => (
            SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg,
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: true,
            },
        ),
        SelectedInstructionKind::PackedWidenHighU8x16ToI16x8Reg => (
            SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg,
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: true,
            },
        ),
        SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg => (
            SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: true,
            },
        ),
        SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg => (
            SelectedInstructionKind::PackedPackInLanesI32x8ToI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: true,
            },
        ),
        SelectedInstructionKind::PackedUnpackLowBytesU8x16Reg => (
            SelectedInstructionKind::PackedUnpackLowBytesU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: true,
            },
        ),
        SelectedInstructionKind::PackedUnpackHighBytesU8x16Reg => (
            SelectedInstructionKind::PackedUnpackHighBytesU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: true,
            },
        ),
        // i16x8 -> i16x16 lane-wise arithmetic, multiply, min/max, compare, abs, shifts.
        SelectedInstructionKind::PackedAddI16x8Reg => (
            SelectedInstructionKind::PackedAddI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedSubI16x8Reg => (
            SelectedInstructionKind::PackedSubI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMulI16x8Reg => (
            SelectedInstructionKind::PackedMulI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMulHighI16x8Reg => (
            SelectedInstructionKind::PackedMulHighI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg => (
            SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg,
            keys.packed_mul_high_round_scale_i16x16_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg => (
            SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMinI16x8Reg => (
            SelectedInstructionKind::PackedMinI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMaxI16x8Reg => (
            SelectedInstructionKind::PackedMaxI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedCmpGtI16x8Reg => (
            SelectedInstructionKind::PackedCmpGtI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedBitAndI16x8Reg => (
            SelectedInstructionKind::PackedAndU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedBitAndNotI16x8Reg => (
            SelectedInstructionKind::PackedAndNotU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedAbsDiffI16x8Reg => (
            SelectedInstructionKind::PackedAbsDiffI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedAbsI16x8Reg => (
            SelectedInstructionKind::PackedAbsI16x16Reg,
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedShiftLeftI16x8Reg { count } => (
            SelectedInstructionKind::PackedSllI16x16Reg { count },
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count } => (
            SelectedInstructionKind::PackedSraI16x16Reg { count },
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        // i32x4 -> i32x8 lane-wise arithmetic, bitwise, min/max, abs, shifts.
        SelectedInstructionKind::PackedAddU32x4Reg => (
            SelectedInstructionKind::PackedAddI32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedSubI32x4Reg => (
            SelectedInstructionKind::PackedSubI32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMulI32x4Reg => (
            SelectedInstructionKind::PackedMulI32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMinI32x4Reg => (
            SelectedInstructionKind::PackedMinI32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMaxI32x4Reg => (
            SelectedInstructionKind::PackedMaxI32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedAbsI32x4Reg => (
            SelectedInstructionKind::PackedAbsI32x8Reg,
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedBitAndU32x4Reg => (
            SelectedInstructionKind::PackedAndU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedBitAndNotU32x4Reg => (
            SelectedInstructionKind::PackedAndNotU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedBitOrU32x4Reg => (
            SelectedInstructionKind::PackedOrU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedBitXorU32x4Reg => (
            SelectedInstructionKind::PackedXorU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedShiftLeftU32x4Reg { count } => (
            SelectedInstructionKind::PackedSllI32x8Reg { count },
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { count } => (
            SelectedInstructionKind::PackedSrlI32x8Reg { count },
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count } => (
            SelectedInstructionKind::PackedSraI32x8Reg { count },
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        // f32x4 -> f32x8 lane-wise IEEE-754 arithmetic.
        SelectedInstructionKind::PackedAddF32x4Reg => (
            SelectedInstructionKind::PackedAddF32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedSubF32x4Reg => (
            SelectedInstructionKind::PackedSubF32x8Reg,
            keys.packed_sub_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedMulF32x4Reg => (
            SelectedInstructionKind::PackedMulF32x8Reg,
            keys.packed_mul_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedFmaF32x4Reg => (
            SelectedInstructionKind::PackedFmaF32x8Reg,
            keys.packed_fma_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg => (
            SelectedInstructionKind::PackedConvertI32x8ToF32x8Reg,
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
                is_shuffle: false,
            },
        ),
        _ => return None,
    };

    Some(WidenedInstructionSpec {
        kind_256,
        constraint_key: key_opt?,
        role,
    })
}

/// Validate every body instruction against the explicit lane-equivalence catalog
/// (supporting both `Contiguous32` and `Independent16` 2D strided-row memory ops)
/// and verify that every vector operand is produced inside the loop body.
pub(crate) fn build_widening_plan(
    function: &SelectedFunction,
    candidate: &CountedVectorLoop,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> Option<WideningPlan> {
    let body = &function.blocks[block_index(function, candidate.body_block)?];
    let mut body_specs = Vec::with_capacity(body.instructions.len());
    let mut defined_vectors: Vec<VirtualRegisterId> = Vec::new();
    let mut distinct_base_gprs: Vec<VirtualRegisterId> = Vec::new();
    let mut load_count = 0u32;
    let mut independent16_loads = 0u32;
    let mut independent16_stores = 0u32;
    let mut in_lane_shuffles = 0u32;
    let mut arithmetic_count = 0u32;
    let mut arithmetic_q4 = 0u32;

    for (position, instruction) in body.instructions.iter().enumerate() {
        if position == candidate.step_instruction_index {
            continue;
        }
        // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog:
        // strided 128-bit memory ops use `StridedLoad`/`StridedStore`; all other ops
        // delegate to the explicit lane-equivalence whitelist.
        #[allow(clippy::wildcard_enum_match_arm)]
        let spec = match instruction.kind {
            SelectedInstructionKind::PackedLoad128Indexed { scale, .. }
                if u64::from(scale).checked_mul(candidate.step)? > 16 =>
            {
                keys.packed_insert_high_128_of_256_reg?;
                WidenedInstructionSpec {
                    kind_256: instruction.kind,
                    constraint_key: instruction.constraint,
                    role: WidenedOpRole::StridedLoad,
                }
            }
            SelectedInstructionKind::PackedStore128Indexed { scale, .. }
                if u64::from(scale).checked_mul(candidate.step)? > 16 =>
            {
                keys.packed_extract_128_of_256_reg?;
                WidenedInstructionSpec {
                    kind_256: instruction.kind,
                    constraint_key: instruction.constraint,
                    role: WidenedOpRole::StridedStore,
                }
            }
            _ => widen_lane_equivalent_instruction(instruction.kind, keys)?,
        };
        let constraint_row = environment.constraint(spec.constraint_key)?;
        if constraint_row.operands.len() != instruction.operands.len() {
            return None;
        }
        use selected_instructions::VectorMemoryRole;
        let memory_role = instruction.kind.vector_metadata()?.memory_role;
        for (operand, row_operand) in instruction
            .operands
            .iter()
            .zip(constraint_row.operands.iter())
        {
            if operand.access != row_operand.access {
                return None;
            }
            // Only indexed transfers and register operations reach this point.
            let reads_operand = matches!(
                operand.access,
                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
            );
            let reads_vector = match memory_role {
                VectorMemoryRole::Load => false,
                VectorMemoryRole::Store => reads_operand && operand.operand == 2,
                VectorMemoryRole::None => reads_operand,
                VectorMemoryRole::FrameLoad | VectorMemoryRole::FrameStore => return None,
            };
            if reads_vector && !defined_vectors.contains(&operand.virtual_register) {
                return None;
            }
            if matches!(
                spec.role,
                WidenedOpRole::ContiguousLoad
                    | WidenedOpRole::ContiguousStore
                    | WidenedOpRole::StridedLoad
                    | WidenedOpRole::StridedStore
            ) && operand.operand == 0
                && !distinct_base_gprs.contains(&operand.virtual_register)
            {
                distinct_base_gprs.push(operand.virtual_register);
            }
        }
        for operand in &instruction.operands {
            if matches!(
                operand.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                defined_vectors.push(operand.virtual_register);
            }
        }

        match spec.role {
            WidenedOpRole::ContiguousLoad => load_count += 1,
            WidenedOpRole::StridedLoad => {
                load_count += 1;
                independent16_loads += 1;
            }
            WidenedOpRole::StridedStore => {
                independent16_stores += 1;
            }
            WidenedOpRole::ContiguousStore | WidenedOpRole::CopyOrZero => {}
            WidenedOpRole::Arithmetic {
                recip_throughput_q4,
                is_shuffle,
            } => {
                arithmetic_count += 1;
                arithmetic_q4 = arithmetic_q4.saturating_add(u32::from(recip_throughput_q4));
                if is_shuffle {
                    in_lane_shuffles += 1;
                }
            }
        }
        body_specs.push((position, spec));
    }

    let mut peak_vectors = 0u16;
    let mut live_vectors = 0u16;
    for (position, instruction) in body.instructions.iter().enumerate() {
        if position == candidate.step_instruction_index {
            continue;
        }
        for used in instruction.vreg_uses() {
            if defined_vectors.contains(&used) {
                let used_later = body.instructions[position + 1..]
                    .iter()
                    .any(|later| later.vreg_uses().any(|register| register == used));
                if !used_later {
                    live_vectors = live_vectors.saturating_sub(1);
                }
            }
        }
        for defined in instruction.vreg_defs() {
            if defined_vectors.contains(&defined) {
                live_vectors = live_vectors.saturating_add(1);
                peak_vectors = peak_vectors.max(live_vectors);
            }
        }
    }

    let live_gprs = u16::try_from(distinct_base_gprs.len())
        .ok()?
        .saturating_add(2)
        .saturating_add(u16::from(matches!(
            candidate.bound,
            super::counted_loop::LoopBound::Runtime(_)
        )))
        .saturating_add(u16::from(
            independent16_loads > 0 || independent16_stores > 0,
        ));

    Some(WideningPlan {
        body_specs,
        load_count,
        independent16_loads,
        independent16_stores,
        in_lane_shuffles,
        arithmetic_count,
        arithmetic_q4,
        peak_vectors: peak_vectors.max(1),
        live_gprs,
    })
}

/// Only map forms whose semantics are identical in all four 128-bit lanes.
/// Base-only ZMM memory forms also need the indicated address calculation.
pub(super) fn zmm_form(
    kind: SelectedInstructionKind,
    keys: &SelectedConstraintKeys,
) -> Option<(
    SelectedInstructionKind,
    RegisterConstraintKey,
    Option<SelectedInstructionKind>,
)> {
    use selected_instructions::{
        SelectedInstructionKind as Kind, instructions::IntegerBinary512 as Binary,
    };
    let address = |scale: u8| match scale {
        1 => Some(Kind::WrappingAddI64),
        2 | 4 | 8 => Some(Kind::AddShiftedLeftI64 {
            shift: u8::try_from(scale.trailing_zeros()).ok()?,
        }),
        _ => None,
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "Unmapped YMM instructions exclude the ZMM candidate"
    )]
    let operation = match kind {
        Kind::PackedLoad256Indexed { byte_offset, scale } => {
            return Some((
                Kind::PackedLoad512 {
                    byte_offset: u32::try_from(byte_offset).ok()?,
                },
                keys.packed_load_512?,
                Some(address(scale)?),
            ));
        }
        Kind::PackedStore256Indexed { byte_offset, scale } => {
            return Some((
                Kind::PackedStore512 {
                    byte_offset: u32::try_from(byte_offset).ok()?,
                },
                keys.packed_store_512?,
                Some(address(scale)?),
            ));
        }
        Kind::PackedCopy256Reg => {
            return Some((Kind::PackedCopy512Reg, keys.packed_copy_512_reg?, None));
        }
        Kind::PackedAddU8x32Reg => Binary::AddByte,
        Kind::PackedSubU8x32Reg => Binary::SubByte,
        Kind::PackedMinU8x32Reg => Binary::MinUnsignedByte,
        Kind::PackedMaxU8x32Reg => Binary::MaxUnsignedByte,
        Kind::PackedAndU8x32Reg => Binary::And,
        Kind::PackedAndNotU8x32Reg => Binary::AndNot,
        Kind::PackedOrU8x32Reg => Binary::Or,
        Kind::PackedXorU8x32Reg => Binary::Xor,
        Kind::PackedAddI16x16Reg => Binary::AddWord,
        Kind::PackedSubI16x16Reg => Binary::SubWord,
        Kind::PackedMulI16x16Reg => Binary::MulLowWord,
        Kind::PackedMinI16x16Reg => Binary::MinSignedWord,
        Kind::PackedMaxI16x16Reg => Binary::MaxSignedWord,
        Kind::PackedAddI32x8Reg => Binary::AddDword,
        Kind::PackedSubI32x8Reg => Binary::SubDword,
        Kind::PackedMulI32x8Reg => Binary::MulLowDword,
        Kind::PackedMinI32x8Reg => Binary::MinSignedDword,
        Kind::PackedMaxI32x8Reg => Binary::MaxSignedDword,
        _ => return None,
    };
    Some((
        Kind::PackedIntegerBinary512 { operation },
        keys.packed_add_f32x16?,
        None,
    ))
}
