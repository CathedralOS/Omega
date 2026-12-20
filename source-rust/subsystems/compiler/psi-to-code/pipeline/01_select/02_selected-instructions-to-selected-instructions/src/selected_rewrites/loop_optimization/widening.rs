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
    SelectedConstraintKeys, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    VirtualRegisterId,
};

use super::counted_loop::{CountedVectorLoop, block_index};

/// Classification of one whitelisted 128->256 widening instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WidenedOpRole {
    ContiguousLoad,
    ContiguousStore,
    Arithmetic { recip_throughput_q4: u16 },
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
            },
        ),
        SelectedInstructionKind::PackedSubU8x16Reg => (
            SelectedInstructionKind::PackedSubU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedBitAndU8x16Reg => (
            SelectedInstructionKind::PackedAndU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedBitOrU8x16Reg => (
            SelectedInstructionKind::PackedOrU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedMinU8x16Reg => (
            SelectedInstructionKind::PackedMinU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedMaxU8x16Reg => (
            SelectedInstructionKind::PackedMaxU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedCmpEqU8x16Reg => (
            SelectedInstructionKind::PackedEqualU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedTblU8x16Reg => (
            SelectedInstructionKind::PackedShuffleBytesU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        // i16x8 -> i16x16 lane-wise arithmetic, multiply, min/max, compare, abs, shifts.
        SelectedInstructionKind::PackedAddI16x8Reg => (
            SelectedInstructionKind::PackedAddI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedSubI16x8Reg => (
            SelectedInstructionKind::PackedSubI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedMulI16x8Reg => (
            SelectedInstructionKind::PackedMulI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedMulHighI16x8Reg => (
            SelectedInstructionKind::PackedMulHighI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg => (
            SelectedInstructionKind::PackedMulHighRoundScaleI16x16Reg,
            keys.packed_mul_high_round_scale_i16x16_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg => (
            SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedMinI16x8Reg => (
            SelectedInstructionKind::PackedMinI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedMaxI16x8Reg => (
            SelectedInstructionKind::PackedMaxI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedCmpGtI16x8Reg => (
            SelectedInstructionKind::PackedCmpGtI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedBitAndI16x8Reg => (
            SelectedInstructionKind::PackedAndU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedBitAndNotI16x8Reg => (
            SelectedInstructionKind::PackedAndNotU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedAbsDiffI16x8Reg => (
            SelectedInstructionKind::PackedAbsDiffI16x16Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedAbsI16x8Reg => (
            SelectedInstructionKind::PackedAbsI16x16Reg,
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedShiftLeftI16x8Reg { count } => (
            SelectedInstructionKind::PackedSllI16x16Reg { count },
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count } => (
            SelectedInstructionKind::PackedSraI16x16Reg { count },
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        // i32x4 -> i32x8 lane-wise arithmetic, bitwise, min/max, abs, shifts.
        SelectedInstructionKind::PackedAddU32x4Reg => (
            SelectedInstructionKind::PackedAddI32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedSubI32x4Reg => (
            SelectedInstructionKind::PackedSubI32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedMulI32x4Reg => (
            SelectedInstructionKind::PackedMulI32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedMinI32x4Reg => (
            SelectedInstructionKind::PackedMinI32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedMaxI32x4Reg => (
            SelectedInstructionKind::PackedMaxI32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedAbsI32x4Reg => (
            SelectedInstructionKind::PackedAbsI32x8Reg,
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedBitAndU32x4Reg => (
            SelectedInstructionKind::PackedAndU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedBitAndNotU32x4Reg => (
            SelectedInstructionKind::PackedAndNotU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedBitOrU32x4Reg => (
            SelectedInstructionKind::PackedOrU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedBitXorU32x4Reg => (
            SelectedInstructionKind::PackedXorU8x32Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 1,
            },
        ),
        SelectedInstructionKind::PackedShiftLeftU32x4Reg { count } => (
            SelectedInstructionKind::PackedSllI32x8Reg { count },
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { count } => (
            SelectedInstructionKind::PackedSrlI32x8Reg { count },
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count } => (
            SelectedInstructionKind::PackedSraI32x8Reg { count },
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        // f32x4 -> f32x8 lane-wise IEEE-754 arithmetic.
        SelectedInstructionKind::PackedAddF32x4Reg => (
            SelectedInstructionKind::PackedAddF32x8Reg,
            keys.packed_add_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedSubF32x4Reg => (
            SelectedInstructionKind::PackedSubF32x8Reg,
            keys.packed_sub_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedMulF32x4Reg => (
            SelectedInstructionKind::PackedMulF32x8Reg,
            keys.packed_mul_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedFmaF32x4Reg => (
            SelectedInstructionKind::PackedFmaF32x8Reg,
            keys.packed_fma_f32x8_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
            },
        ),
        SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg => (
            SelectedInstructionKind::PackedConvertI32x8ToF32x8Reg,
            keys.packed_copy_256_reg,
            WidenedOpRole::Arithmetic {
                recip_throughput_q4: 2,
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
/// and verify that every vector operand is produced inside the loop body (no
/// un-widened external 128-bit vector inputs).
pub(crate) fn build_contiguous32_widening_plan(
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
    let mut arithmetic_count = 0u32;
    let mut arithmetic_q4 = 0u32;

    for (position, instruction) in body.instructions.iter().enumerate() {
        if position == candidate.step_instruction_index {
            continue;
        }
        let spec = widen_lane_equivalent_instruction(instruction.kind, keys)?;
        let constraint_row = environment.constraint(spec.constraint_key)?;
        if constraint_row.operands.len() != instruction.operands.len() {
            return None;
        }
        // Verify operand access directions match and vector inputs come from
        // earlier instructions in this body.
        for (operand, row_operand) in instruction
            .operands
            .iter()
            .zip(constraint_row.operands.iter())
        {
            if operand.access != row_operand.access {
                return None;
            }
            if is_vector_use(instruction, operand.operand as usize, spec.role)
                && !defined_vectors.contains(&operand.virtual_register)
            {
                // External 128-bit vector inputs require broadcast widening
                // (covered by `Shared16` in PR 4); fail closed in PR 3.
                return None;
            }
            if matches!(
                spec.role,
                WidenedOpRole::ContiguousLoad | WidenedOpRole::ContiguousStore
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
            WidenedOpRole::ContiguousStore | WidenedOpRole::CopyOrZero => {}
            WidenedOpRole::Arithmetic {
                recip_throughput_q4,
            } => {
                arithmetic_count += 1;
                arithmetic_q4 = arithmetic_q4.saturating_add(u32::from(recip_throughput_q4));
            }
        }
        body_specs.push((position, spec));
    }

    // Compute peak live vector temporaries across the body.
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

    // Base pointers + induction variable + optional runtime bound + optional remaining scratch.
    let live_gprs = u16::try_from(distinct_base_gprs.len())
        .ok()?
        .saturating_add(2)
        .saturating_add(u16::from(matches!(
            candidate.bound,
            super::counted_loop::LoopBound::Runtime(_)
        )));

    Some(WideningPlan {
        body_specs,
        load_count,
        arithmetic_count,
        arithmetic_q4,
        peak_vectors: peak_vectors.max(1),
        live_gprs,
    })
}

fn is_vector_use(
    instruction: &SelectedInstruction,
    operand_index: usize,
    role: WidenedOpRole,
) -> bool {
    let operand = &instruction.operands[operand_index];
    if !matches!(
        operand.access,
        RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
    ) {
        return false;
    }
    match role {
        WidenedOpRole::ContiguousLoad => false,
        WidenedOpRole::ContiguousStore => operand_index == 2,
        WidenedOpRole::Arithmetic { .. } | WidenedOpRole::CopyOrZero => true,
    }
}
