// Bitwise packed-vector peephole folding for `vector_promotion`: collapses
// single-use XOR/AND blend trees into `PackedBitSelectI16x8Reg` (`bsl`) and
// inverted-mask ANDs into `PackedBitAndNotI16x8Reg` (`bic`).

use super::cleanup::{make_operands, merge_provenance_into};
use super::*;
use selected_instructions::scratch::StampMap;

#[derive(Clone, Copy)]
struct Binary {
    index: usize,
    left: VirtualRegisterId,
    right: VirtualRegisterId,
}

impl Binary {
    fn other(self, operand: VirtualRegisterId) -> Option<VirtualRegisterId> {
        if operand == self.left {
            Some(self.right)
        } else {
            (operand == self.right).then_some(self.left)
        }
    }
}

fn inst_is_unconstrained(instruction: &SelectedInstruction) -> bool {
    instruction.implicit_uses.is_empty()
        && instruction.implicit_defs.is_empty()
        && instruction.operands.iter().all(|operand| {
            operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
        })
}

fn row_is_clean_packed(row: &RegisterInstructionConstraint, expected_operands: usize) -> bool {
    row.operands.len() == expected_operands
        && expected_operands >= 2
        && row.implicit_uses.is_empty()
        && row.implicit_defs.is_empty()
        && row.operands.iter().all(|operand| {
            operand.fixed_view.is_none() && operand.tied_to.is_none() && !operand.early_clobber
        })
        && row.operands[..expected_operands - 1]
            .iter()
            .all(|operand| operand.access == RegisterOperandAccess::Use)
        && row.operands[expected_operands - 1].access == RegisterOperandAccess::Def
        && row.operands.first().is_some_and(|first| {
            row.operands
                .iter()
                .all(|operand| operand.class == first.class)
        })
}

fn can_transfer_producers(
    instructions: &[SelectedInstruction],
    producers: &[usize],
    consumer_index: usize,
) -> bool {
    if !instructions[consumer_index]
        .provenance
        .work_settles_only_claimed_sites()
    {
        return false;
    }
    for &prod_idx in producers {
        if prod_idx >= consumer_index {
            return false;
        }
        let prod = &instructions[prod_idx];
        if prod.provenance.has_any_obligations()
            || !prod.provenance.edges_slice().is_empty()
            || !prod.provenance.work_settles_only_claimed_sites()
        {
            return false;
        }
        if !prod.provenance.work_slice().is_empty()
            && instructions[prod_idx + 1..consumer_index]
                .iter()
                .any(|mid| {
                    mid.kind.effect().may_trap
                        || mid.kind.is_call_or_barrier()
                        || mid.provenance.has_any_obligations()
                })
        {
            return false;
        }
    }
    true
}

fn transfer_producers(
    instructions: &mut [SelectedInstruction],
    producers: &[usize],
    consumer_index: usize,
) {
    for &prod_idx in producers {
        let prod_prov = std::mem::take(&mut instructions[prod_idx].provenance);
        merge_provenance_into(&mut instructions[consumer_index].provenance, prod_prov);
    }
}

// Packed lane boundaries do not affect XOR, AND, BIC or BSL.
pub(super) fn fold_block(
    block: &mut SelectedBlock,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &PackedRegKeys,
    uses: &StampMap<usize>,
    multi_def: &impl Fn(VirtualRegisterId) -> bool,
    clobbers_safe_at: &impl Fn(&SelectedBlock, usize, &[register_model::RegisterUnitId]) -> bool,
    origin_index: &selected_instructions::compaction::OriginInstructionIndex,
    rehomed_origins: &mut Vec<(VirtualRegisterId, SelectedInstructionId, u16)>,
) -> bool {
    use SelectedInstructionKind as K;
    if block.instructions.len() < 2 {
        return false;
    }
    let bsl_target = keys.bit_select_i16x8_reg.and_then(|key| {
        environment
            .constraint(key)
            .filter(|row| row_is_clean_packed(row, 4))
            .map(|row| (key, row))
    });
    let bic_target = environment
        .constraint(keys.bit_andnot_i16x8_reg)
        .filter(|row| row_is_clean_packed(row, 3))
        .map(|row| (keys.bit_andnot_i16x8_reg, row));
    if bsl_target.is_none() && bic_target.is_none() {
        return false;
    }
    let mut has_xor = false;
    let mut has_and = false;
    let mut has_or = false;
    let mut has_andnot = false;
    for inst in &block.instructions {
        if matches!(inst.kind, K::PackedBitXorU32x4Reg | K::PackedBitXorU64x2Reg) {
            has_xor = true;
        } else if matches!(
            inst.kind,
            K::PackedBitAndI16x8Reg | K::PackedBitAndU32x4Reg | K::PackedBitAndU8x16Reg
        ) {
            has_and = true;
        } else if matches!(inst.kind, K::PackedBitOrU32x4Reg | K::PackedBitOrU8x16Reg) {
            has_or = true;
        } else if matches!(
            inst.kind,
            K::PackedBitAndNotI16x8Reg | K::PackedBitAndNotU32x4Reg
        ) {
            has_andnot = true;
        }
        if has_and && (has_xor || (has_or && has_andnot)) {
            break;
        }
    }
    if !has_and || (!has_xor && !(has_or && has_andnot)) {
        return false;
    }
    let mut xors = StampMap::<Binary>::new();
    let mut ands = StampMap::<Binary>::new();
    let mut andnots = StampMap::<Binary>::new();
    let mut ones = StampMap::<()>::new();
    let mut has_tracked_xor = false;
    let mut has_tracked_and = false;
    let mut has_tracked_andnot = false;
    let mut has_tracked_ones = false;
    let mut changed = false;

    for index in 0..block.instructions.len() {
        let (kind, left, right, destination, op_class, track) = {
            let inst = &block.instructions[index];
            if !inst_is_unconstrained(inst) {
                continue;
            }
            let [lhs, rhs, result] = inst.operands.as_slice() else {
                continue;
            };
            if lhs.access != RegisterOperandAccess::Use
                || rhs.access != RegisterOperandAccess::Use
                || result.access != RegisterOperandAccess::Def
                || lhs.class != rhs.class
                || lhs.class != result.class
            {
                continue;
            }
            let (left, right, destination) = (
                lhs.virtual_register,
                rhs.virtual_register,
                result.virtual_register,
            );
            if multi_def(left) || multi_def(right) || multi_def(destination) {
                continue;
            }
            let track = uses.get(destination.0) == Some(&1)
                && inst.provenance.edges_slice().is_empty()
                && !inst.provenance.has_any_obligations()
                && inst.provenance.work_settles_only_claimed_sites();
            (inst.kind, left, right, destination, lhs.class, track)
        };
        let producer = Binary { index, left, right };
        let orders = [(left, right), (right, left)];
        // Other operations cannot establish these bitwise identities.
        match kind {
            K::PackedBitXorU32x4Reg | K::PackedBitXorU64x2Reg => {
                let blend = if bsl_target.is_some() && has_tracked_and && has_tracked_xor {
                    orders.into_iter().find_map(|(masked, base)| {
                        let and = *ands.get(masked.0)?;
                        [(and.left, and.right), (and.right, and.left)]
                            .into_iter()
                            .find_map(|(diff, mask)| {
                                let xor = *xors.get(diff.0)?;
                                Some((xor.index, and.index, mask, xor.other(base)?, base))
                            })
                    })
                } else {
                    None
                };
                if let Some((xor, and, mask, first_value, second_value)) = blend
                    && let Some((key, row)) = bsl_target
                    && row.operands[0].class == op_class
                    && !origin_index.has_other(block.instructions[index].id, destination)
                    && clobbers_safe_at(block, index, &row.clobbers)
                    && can_transfer_producers(&block.instructions, &[xor, and], index)
                {
                    let inst = &mut block.instructions[index];
                    let instruction_id = inst.id;
                    inst.kind = K::PackedBitSelectI16x8Reg;
                    replace_operands(
                        inst,
                        key,
                        row,
                        &[mask, first_value, second_value, destination],
                    );
                    rehomed_origins.push((destination, instruction_id, 3));
                    transfer_producers(&mut block.instructions, &[xor, and], index);
                    changed = true;
                } else if track {
                    xors.insert(destination.0, producer);
                    has_tracked_xor = true;
                }
            }
            K::PackedBitAndI16x8Reg | K::PackedBitAndU32x4Reg | K::PackedBitAndU8x16Reg => {
                let clear = if bic_target.is_some() && has_tracked_xor && has_tracked_ones {
                    orders.into_iter().find_map(|(inverted, value)| {
                        let xor = *xors.get(inverted.0)?;
                        [xor.left, xor.right].into_iter().find_map(|operand| {
                            ones.get(operand.0)?;
                            Some((xor.index, xor.other(operand)?, value))
                        })
                    })
                } else {
                    None
                };
                if let Some((xor, mask, value)) = clear
                    && let Some((key, row)) = bic_target
                    && row.operands[0].class == op_class
                    && clobbers_safe_at(block, index, &row.clobbers)
                    && can_transfer_producers(&block.instructions, &[xor], index)
                {
                    let inst = &mut block.instructions[index];
                    inst.kind = K::PackedBitAndNotI16x8Reg;
                    replace_operands(inst, key, row, &[mask, value, destination]);
                    transfer_producers(&mut block.instructions, &[xor], index);
                    changed = true;
                    if track
                        && bsl_target.is_some()
                        && !block.instructions[index].provenance.has_any_obligations()
                        && block.instructions[index]
                            .provenance
                            .edges_slice()
                            .is_empty()
                        && block.instructions[index]
                            .provenance
                            .work_settles_only_claimed_sites()
                    {
                        andnots.insert(
                            destination.0,
                            Binary {
                                index,
                                left: mask,
                                right: value,
                            },
                        );
                        has_tracked_andnot = true;
                    }
                } else if track && bsl_target.is_some() {
                    ands.insert(destination.0, producer);
                    has_tracked_and = true;
                }
            }
            K::PackedBitAndNotI16x8Reg | K::PackedBitAndNotU32x4Reg => {
                if track && bsl_target.is_some() {
                    andnots.insert(destination.0, producer);
                    has_tracked_andnot = true;
                }
            }
            K::PackedBitOrU32x4Reg | K::PackedBitOrU8x16Reg => {
                let blend = if bsl_target.is_some() && has_tracked_and && has_tracked_andnot {
                    orders.into_iter().find_map(|(and_v, andnot_v)| {
                        let and = *ands.get(and_v.0)?;
                        let andnot = *andnots.get(andnot_v.0)?;
                        let if_true = and.other(andnot.left)?;
                        Some((and.index, andnot.index, andnot.left, if_true, andnot.right))
                    })
                } else {
                    None
                };
                if let Some((and_idx, andnot_idx, mask, if_true, if_false)) = blend
                    && let Some((key, row)) = bsl_target
                    && row.operands[0].class == op_class
                    && !origin_index.has_other(block.instructions[index].id, destination)
                    && clobbers_safe_at(block, index, &row.clobbers)
                    && can_transfer_producers(&block.instructions, &[and_idx, andnot_idx], index)
                {
                    let inst = &mut block.instructions[index];
                    let instruction_id = inst.id;
                    inst.kind = K::PackedBitSelectI16x8Reg;
                    replace_operands(inst, key, row, &[mask, if_true, if_false, destination]);
                    rehomed_origins.push((destination, instruction_id, 3));
                    transfer_producers(&mut block.instructions, &[and_idx, andnot_idx], index);
                    changed = true;
                }
            }
            K::PackedCmpEqI16x8Reg
            | K::PackedCmpEqU8x16Reg
            | K::PackedCmpEqU32x4Reg
            | K::PackedCmpEqU64x2Reg
                if left == right && bic_target.is_some() =>
            {
                ones.insert(destination.0, ());
                has_tracked_ones = true;
            }
            K::InvokeNoNormal { .. }
            | K::TailCall { .. }
            | K::RegisterAccess { .. }
            | K::InstalledInterruptCpuCheck { .. }
            | K::InstalledInterruptTaskCommit { .. }
            | K::InstalledInterruptTablePublication { .. }
            | K::PortWrite { .. }
            | K::AccessorScalarAccess { .. }
            | K::AtomicFence
            | K::AtomicAccess { .. }
            | K::NearestIeeeFloatArithmetic { .. }
            | K::ScalarFloatBinaryReg { .. }
            | K::ScalarFloatUnaryReg { .. }
            | K::ScalarFloatCompareReg { .. }
            | K::CopyFloat64
            | K::ScalarFloatCompareFlags { .. }
            | K::FloatResultPolicy { .. }
            | K::Crash
            | K::PrivilegedCrash
            | K::PackedLoadI16x4ZeroExtend
            | K::PackedAesEncryptRound
            | K::PackedAesEncryptLastRound
            | K::PackedAesDecryptRound
            | K::PackedAesDecryptLastRound
            | K::PackedSha256Message1
            | K::PackedSha256Message2
            | K::PackedIntegerBinary512 { .. }
            | K::PackedIntegerUnary512 { .. }
            | K::PackedInsertHigh256Of512Reg
            | K::PackedExtract256Of512Reg { .. }
            | K::PackedWidenU8x32ToI16x32Reg
            | K::PackedBroadcastGpr512 { .. }
            | K::PackedAddF32x16
            | K::PackedMulF32x16
            | K::PackedUsdotAddU8I8x64ToI32x16
            | K::Vpternlogd128 { .. }
            | K::Vpternlogd256 { .. }
            | K::Vpternlogd512 { .. }
            | K::PackedFmaF32x16
            | K::PackedSha256Rounds2
            | K::PackedDeinterleave3U8x16
            | K::PackedInterleave3U8x16
            | K::PackedDeinterleave4U8x16
            | K::PackedInterleave4U8x16
            | K::PackedInterleave4U8x8
            | K::PackedCmpEqU8x16
            | K::PackedMovemaskU8x16
            | K::PackedLoad128 { .. }
            | K::PackedStore128 { .. }
            | K::PackedStore128Streaming { .. }
            | K::PackedUsdotAddU8I8x16ToI32x4
            | K::PackedLoad64ZeroExtend { .. }
            | K::PackedStore64 { .. }
            | K::PackedLoad32ZeroExtend { .. }
            | K::PackedStore32 { .. }
            | K::PackedLoad32ZeroExtendIndexed
            | K::PackedLoad32ScaledIndexed { .. }
            | K::PackedStore32Indexed
            | K::PackedLoad64ZeroExtendIndexed { .. }
            | K::PackedLoad128Indexed { .. }
            | K::PackedStore128Indexed { .. }
            | K::PackedLoad256Indexed { .. }
            | K::PackedStore256Indexed { .. }
            | K::PackedStore64Indexed { .. }
            | K::PackedLoad128Pair { .. }
            | K::PackedStore128Pair { .. }
            | K::PackedMaterializeZero
            | K::PackedFromGpr64ZeroExtend
            | K::PackedBroadcastGpr { .. }
            | K::PackedToGpr64
            | K::PackedHighToGpr64
            | K::PackedLaneToGpr { .. }
            | K::PackedMovemaskU8x16Reg
            | K::PackedMovemaskU8x32Reg
            | K::PackedMovemaskU32x4Reg
            | K::PackedMovemaskU64x2Reg
            | K::Float64ToVector128
            | K::Vector128ToFloat64
            | K::MaterializeScalarFloatImmediate { .. }
            | K::PackedFromGpr64Pair
            | K::PackedAddI16x8Reg
            | K::PackedSubI16x8Reg
            | K::PackedShiftRightArithmeticI16x8Reg { .. }
            | K::PackedShuffleI16x8Reg { .. }
            | K::PackedWidenU8x8ToI16x8Reg
            | K::PackedWidenHighU8x16ToI16x8Reg
            | K::PackedNarrowI16x8ToU8x8SaturatingReg
            | K::PackedAddU8x16Reg
            | K::PackedMinI16x8Reg
            | K::PackedCmpGtI16x8Reg
            | K::PackedAddU32x4Reg
            | K::PackedUdotU8x16ToU32x4Reg
            | K::PackedClmulStepU64x2Reg
            | K::PackedClmulProductU64x2Reg { .. }
            | K::PackedUnaryRoundReg { .. }
            | K::PackedBinaryRoundReg { .. }
            | K::PackedTernaryRoundReg { .. }
            | K::PackedClmulXorU64x2Reg
            | K::PackedAddF32x4Reg
            | K::PackedSubF32x4Reg
            | K::PackedMulF32x4Reg
            | K::PackedFmaF32x4Reg
            | K::PackedFmaF64x2Reg
            | K::PackedTableLookup2U8x16Reg
            | K::PackedAbsDiffI16x8Reg
            | K::PackedDifferenceReg { .. }
            | K::PackedBitSelectI16x8Reg
            | K::PackedMulI16x8Reg
            | K::PackedTblU8x16Reg
            | K::PackedSanitizeTblIndicesU8x16Reg
            | K::PackedTblU8x16RawReg
            | K::PackedMulI32x4Reg
            | K::PackedShiftRightArithmeticI32x4Reg { .. }
            | K::PackedWidenI16x4ToI32x4Reg
            | K::PackedNarrowI32x4ToI16x4SaturatingReg
            | K::PackedNarrowI32x4ToI16x4WrappingReg
            | K::PackedSubI32x4Reg
            | K::PackedPackI32x4PairToI16x8SaturatingReg
            | K::PackedNarrowPairI16x8ToU8x16SaturatingReg
            | K::PackedWidenDupU8x4ToI16x8Reg
            | K::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
            | K::PackedWidenLowI16x8ToI32x4Reg
            | K::PackedWidenHighI16x8ToI32x4Reg
            | K::PackedCmpEqU8x16Reg
            | K::PackedCmpGtI8x16Reg
            | K::PackedVexShiftLeftU32x4Reg { .. }
            | K::PackedVexShiftRightArithmeticI32x4Reg { .. }
            | K::PackedShiftLeftU32x4Reg { .. }
            | K::PackedShiftRightLogicalU32x4Reg { .. }
            | K::PackedShiftLeftI16x8Reg { .. }
            | K::PackedShiftRightLogicalI16x8Reg { .. }
            | K::PackedShiftLeftU64x2Reg { .. }
            | K::PackedShiftRightLogicalU64x2Reg { .. }
            | K::PackedShiftLeftBytesU8x16Reg { .. }
            | K::PackedShiftRightBytesU8x16Reg { .. }
            | K::PackedAlignRightBytesU8x16Reg { .. }
            | K::PackedShuffleU32x4Reg { .. }
            | K::PackedSubU8x16Reg
            | K::PackedMinU8x16Reg
            | K::PackedMaxU8x16Reg
            | K::PackedCmpEqU32x4Reg
            | K::PackedCmpGtI32x4Reg
            | K::PackedDivF32x4Reg
            | K::PackedAddF64x2Reg
            | K::PackedSubF64x2Reg
            | K::PackedMulF64x2Reg
            | K::PackedDivF64x2Reg
            | K::PackedMinF32x4Reg
            | K::PackedMaxF32x4Reg
            | K::PackedMinF64x2Reg
            | K::PackedMaxF64x2Reg
            | K::PackedNegF32x4Reg
            | K::PackedBitSelectF32x4Reg
            | K::PackedCmpEqF32x4Reg
            | K::PackedCmpLtF32x4Reg
            | K::PackedCmpLeF32x4Reg
            | K::PackedCmpEqF64x2Reg
            | K::PackedCmpLtF64x2Reg
            | K::PackedCmpLeF64x2Reg
            | K::PackedMulHighI16x8Reg
            | K::PackedMulHighRoundScaleI16x8Reg
            | K::PackedMulHighRoundScaleI16x8RawReg
            | K::PackedAddU64x2Reg
            | K::PackedSubU64x2Reg
            | K::PackedMaxI16x8Reg
            | K::PackedCmpEqI16x8Reg
            | K::PackedSaturatingAddU8x16Reg
            | K::PackedSaturatingSubU8x16Reg
            | K::PackedSaturatingAddI8x16Reg
            | K::PackedSaturatingSubI8x16Reg
            | K::PackedSaturatingAddI16x8Reg
            | K::PackedSaturatingSubI16x8Reg
            | K::PackedSaturatingAddU16x8Reg
            | K::PackedSaturatingSubU16x8Reg
            | K::PackedMinI8x16Reg
            | K::PackedMaxI8x16Reg
            | K::PackedMinU16x8Reg
            | K::PackedMaxU16x8Reg
            | K::PackedMinI32x4Reg
            | K::PackedMaxI32x4Reg
            | K::PackedMinU32x4Reg
            | K::PackedMaxU32x4Reg
            | K::PackedAvgU8x16Reg
            | K::PackedAvgU16x8Reg
            | K::PackedMulHighU16x8Reg
            | K::PackedMulAddWordsToI32x4Reg
            | K::PackedMulAddBytesU8I8SatToI16x8Reg
            | K::PackedCmpEqU64x2Reg
            | K::PackedCmpGtI64x2Reg
            | K::PackedAbsI16x8Reg
            | K::PackedAbsI8x16Reg
            | K::PackedAbsI32x4Reg
            | K::PackedSqrtF32x4Reg
            | K::PackedSqrtF64x2Reg
            | K::PackedConvertI32x4ToF32x4Reg
            | K::PackedConvertF16x4ToF32x4Reg
            | K::PackedConvertF32x4ToF16x4Reg
            | K::PackedConvertF32x4ToI32x4SaturatingReg
            | K::PackedMulAddI32x4Reg
            | K::PackedMulSubI32x4Reg
            | K::PackedMulAddI16x8Reg
            | K::PackedMulSubI16x8Reg
            | K::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
            | K::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
            | K::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { .. }
            | K::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | K::PackedCopy128Reg
            | K::VZeroUpper
            | K::PackedLoadInteger512 { .. }
            | K::PackedStoreInteger512 { .. }
            | K::PackedLoad512 { .. }
            | K::PackedLoad256 { .. }
            | K::PackedStore512 { .. }
            | K::PackedStore256 { .. }
            | K::PackedMaterializeZero256
            | K::PackedMaterializeZero512
            | K::PackedBroadcastGpr256 { .. }
            | K::PackedBroadcastLoad64To256 { .. }
            | K::PackedBroadcastLoad128To256 { .. }
            | K::PackedCopy512Reg
            | K::PackedCopy256Reg
            | K::PackedSplatF32x8Reg
            | K::PackedAddF32x8Reg
            | K::PackedSubF32x8Reg
            | K::PackedMulF32x8Reg
            | K::PackedFmaF32x8Reg
            | K::PackedSdotAddI8x32ToI32x8Reg { .. }
            | K::PackedUsdotAddU8I8x32ToI32x8Reg
            | K::PackedAvxVnniDotAddU8I8x32Reg { .. }
            | K::PackedConvertF16x8ToF32x8Reg
            | K::PackedConvertF32x8ToF16x8Reg
            | K::PackedHsumF32x8ToF32Reg
            | K::PackedAddI16x16Reg
            | K::PackedSubI16x16Reg
            | K::PackedMaddI16x16ToI32x8Reg
            | K::PackedAddI32x8Reg
            | K::PackedSubI32x8Reg
            | K::PackedMulI32x8Reg
            | K::PackedPackI32x8ToI16x16Reg
            | K::PackedNarrowI16x16ToU8x32Reg
            | K::PackedSraI16x16Reg { .. }
            | K::PackedSraI32x8Reg { .. }
            | K::PackedSllI32x8Reg { .. }
            | K::PackedMinI32x8Reg
            | K::PackedMaxI32x8Reg
            | K::PackedSrlI32x8Reg { .. }
            | K::PackedPermuteVarI32x8Reg
            | K::PackedMinI16x16Reg
            | K::PackedMaxI16x16Reg
            | K::PackedSllI16x16Reg { .. }
            | K::PackedSrlI16x16Reg { .. }
            | K::PackedMinF32x8Reg
            | K::PackedMaxF32x8Reg
            | K::PackedConvertF32x8ToI32x8SaturatingReg
            | K::PackedConvertI32x8ToF32x8Reg
            | K::PackedCmpGtI16x16Reg
            | K::PackedCmpF32x8Reg { .. }
            | K::PackedAndNotU8x32Reg
            | K::PackedAbsDiffI16x16Reg
            | K::PackedWidenU8x16ToI16x16Reg
            | K::PackedWidenI16x8ToI32x8Reg
            | K::PackedAddU8x32Reg
            | K::PackedSubU8x32Reg
            | K::PackedSaturatingAddU8x32Reg
            | K::PackedSaturatingSubU8x32Reg
            | K::PackedSaturatingAddI16x16Reg
            | K::PackedSaturatingSubI16x16Reg
            | K::PackedXorU8x32Reg
            | K::PackedAndU8x32Reg
            | K::PackedOrU8x32Reg
            | K::PackedSaturatingAddI8x32Reg
            | K::PackedSaturatingAddU16x16Reg
            | K::PackedSaturatingSubU16x16Reg
            | K::PackedCmpEqI16x16Reg
            | K::PackedAddI64x4Reg
            | K::PackedSubI64x4Reg
            | K::PackedCmpEqI64x4Reg
            | K::PackedCmpGtI64x4Reg
            | K::PackedSaturatingSubI8x32Reg
            | K::PackedMinI8x32Reg
            | K::PackedMaxI8x32Reg
            | K::PackedCmpGtI8x32Reg
            | K::PackedMinU8x32Reg
            | K::PackedShuffleBytesU8x32Reg
            | K::PackedMaxU8x32Reg
            | K::PackedEqualU8x32Reg
            | K::PackedUnpackLowWordsI16x16Reg
            | K::PackedUnpackHighWordsI16x16Reg
            | K::PackedPackInLanesI32x8ToI16x16Reg
            | K::PackedUnpackLowDoublewordsI16x16Reg
            | K::PackedUnpackHighDoublewordsI16x16Reg
            | K::PackedUnpackLowQuadwordsI16x16Reg
            | K::PackedUnpackHighQuadwordsI16x16Reg
            | K::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | K::PackedBlendHalvesI256Reg
            | K::PackedInsertHigh128Of256Reg
            | K::PackedExtractLow128Of256Reg
            | K::PackedExtractHigh128Of256Reg
            | K::PackedWidenLowInLanesU8x32Reg
            | K::PackedWidenHighInLanesU8x32Reg
            | K::PackedMulI16x16Reg
            | K::PackedMulHighI16x16Reg
            | K::PackedMulHighRoundScaleI16x16Reg
            | K::PackedMulHighRoundScaleI16x16RawReg
            | K::PackedMulAddBytesU8I8SatToI16x16Reg
            | K::PackedAlignRightBytesU8x32Reg { .. }
            | K::PackedPermute2x128I16x16Reg { .. }
            | K::PackedWidenU8x8ToI32x8Reg
            | K::PackedUnpackLowBytesU8x32Reg
            | K::PackedUnpackHighBytesU8x32Reg
            | K::PackedUnpackLowBytesU8x16Reg
            | K::PackedUnpackHighBytesU8x16Reg
            | K::PackedConcatU8x8Reg
            | K::PackedWidenAddU8x8ToI16x8Reg
            | K::PackedWidenAddHighU8x16ToI16x8Reg
            | K::PackedWidenMulU8x8ToU16x8Reg
            | K::PackedWidenMulHighU8x16ToU16x8Reg
            | K::PackedWidenMulAddU8x8ToU16x8Reg
            | K::PackedWidenMulAddHighU8x16ToU16x8Reg
            | K::PackedWidenMulI16x4ToI32x4Reg
            | K::PackedWidenMulHighI16x8ToI32x4Reg
            | K::PackedWidenMulAddI16x4ToI32x4Reg
            | K::PackedWidenMulAddHighI16x8ToI32x4Reg
            | K::PackedWidenMulI32x2ToI64x2Reg
            | K::PackedWidenMulHighI32x4ToI64x2Reg
            | K::PackedWidenMulU32x2ToU64x2Reg
            | K::PackedWidenMulHighU32x4ToU64x2Reg
            | K::PackedWidenMulAddI32x2ToI64x2Reg
            | K::PackedWidenMulAddHighI32x4ToI64x2Reg
            | K::PackedWidenMulAddU32x2ToU64x2Reg
            | K::PackedWidenMulAddHighU32x4ToU64x2Reg
            | K::PackedUdotAddU8x16ToU32x4Reg
            | K::PackedSdotAddI8x16ToI32x4Reg
            | K::PackedUsdotAddU8I8x16ToI32x4Reg
            | K::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
            | K::PackedCmpGeU16x8Reg
            | K::PackedCmpGtU16x8Reg
            | K::PackedSubHalvingU16x8Reg
            | K::PackedShiftLanesI16x8Reg
            | K::PackedShiftLanesU16x8Reg
            | K::PackedShiftLeftUniformI16x8Reg
            | K::PackedVexShiftLeftUniformI16x8Reg
            | K::PackedSseBinary128Reg { .. }
            | K::PackedSseUnary128Reg { .. }
            | K::PackedSseMaterializeZero
            | K::PackedSadU8x32Reg
            | K::PackedAbsI8x32Reg
            | K::PackedAbsI16x16Reg
            | K::PackedAbsI32x8Reg
            | K::PackedMinU16x16Reg
            | K::PackedMaxU16x16Reg
            | K::PackedMinU32x8Reg
            | K::PackedMaxU32x8Reg
            | K::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
            | K::PackedAbsF32x4Reg
            | K::PackedAbsF64x2Reg
            | K::PackedNegF64x2Reg
            | K::PackedReduceIntReg { .. }
            | K::PackedReduceFloatReg { .. }
            | K::PackedShuffleGeneralI16x8Reg { .. }
            | K::PackedDeinterleave3U8x16MemToRegs
            | K::PackedInterleave3U8x16RegsToMem
            | K::PackedDeinterleave4U8x16MemToRegs
            | K::PackedInterleave4U8x16RegsToMem
            | K::PackedInterleave4U8x8RegsToMem
            | K::CopyBytes
            | K::VectorCopyBytes
            | K::StreamingCopy
            | K::ZeroBytes
            | K::VectorZeroBytes
            | K::LoadEncodedScalar
            | K::StoreEncodedScalar
            | K::ScanByteSequence { .. }
            | K::CompareByteSequences
            | K::LoadPacked { .. }
            | K::StorePacked { .. }
            | K::HostedExitProcessI32
            | K::HostedWriteByteI32 { .. }
            | K::Store { .. }
            | K::AddressOffset { .. }
            | K::ByteViewAddress
            | K::AddShiftedLeftI64 { .. }
            | K::MultiplyAddI64
            | K::ShiftedAluI64 { .. }
            | K::ShiftedAluI32 { .. }
            | K::Load8Indexed
            | K::Load16Indexed
            | K::Load32Indexed
            | K::Load64Indexed
            | K::LoadIndexed { .. }
            | K::StoreIndexed { .. }
            | K::CompareMemI64 { .. }
            | K::CompareMemI64Immediate { .. }
            | K::AddMemI64 { .. }
            | K::Load64 { .. }
            | K::Load64Pair { .. }
            | K::Store64Pair { .. }
            | K::Load8 { .. }
            | K::Load16 { .. }
            | K::Load32 { .. }
            | K::Store64 { .. }
            | K::Load8Frame { .. }
            | K::Load16Frame { .. }
            | K::Load32Frame { .. }
            | K::Load64Frame { .. }
            | K::Store8Frame { .. }
            | K::Store16Frame { .. }
            | K::Store32Frame { .. }
            | K::PackedLoad256Frame { .. }
            | K::PackedLoad512Frame { .. }
            | K::PackedLoad128Frame { .. }
            | K::PackedStore256Frame { .. }
            | K::PackedStore512Frame { .. }
            | K::PackedStore128Frame { .. }
            | K::PackedLoad128FramePair { .. }
            | K::PackedStore128FramePair { .. }
            | K::LoadFloat64Frame { .. }
            | K::StoreFloat64Frame { .. }
            | K::FrameAddress { .. }
            | K::ImageAddress { .. }
            | K::CallUnit { .. }
            | K::CompareI64Zero
            | K::CompareI64
            | K::CompareShiftedI64 { .. }
            | K::CompareShiftedI32 { .. }
            | K::TestShiftedI64 { .. }
            | K::TestShiftedI32 { .. }
            | K::CompareI64Immediate { .. }
            | K::ConditionalCompareI64 { .. }
            | K::ConditionalCompareI64Immediate { .. }
            | K::MaterializeI64 { .. }
            | K::ExactDivideU64 { .. }
            | K::ExactRemainderU64 { .. }
            | K::WrappingRemainderI64 { .. }
            | K::WrappingDivideI64 { .. }
            | K::ExactDivideI64 { .. }
            | K::ExactRemainderI64 { .. }
            | K::MultiplyHighU64
            | K::MultiplyHighI64
            | K::SaturatingAdd { .. }
            | K::SaturatingSubtract { .. }
            | K::SaturatingDivide { .. }
            | K::SaturatingRemainder { .. }
            | K::SaturatingMultiply { .. }
            | K::TrappingInteger { .. }
            | K::WrappingAddI64
            | K::WrappingSubtractI64
            | K::WrappingMultiplyI64
            | K::CopyI64
            | K::Bmi1AndnI64
            | K::Bmi1BlsrI64
            | K::Bmi2BzhiU64
            | K::BitwiseAndI64
            | K::BitwiseOrI64
            | K::BitwiseXorI64
            | K::BitwiseNotI64
            | K::LzcntU64
            | K::LzcntU32
            | K::LeadingZerosNonZeroU64
            | K::LeadingZerosNonZeroU32
            | K::TrailingZerosNonZeroU64
            | K::TrailingZerosNonZeroU32
            | K::Bmi1TrailingZerosU64
            | K::Bmi1TrailingZerosU32
            | K::TrailingZerosU64
            | K::TrailingZerosU32
            | K::LeadingZerosU64
            | K::LeadingZerosU32
            | K::SwapBytesU64
            | K::SwapBytesU32
            | K::CountOnesU64
            | K::CountOnesU32
            | K::Sse42CountOnesU64
            | K::Sse42CountOnesU32
            | K::WrappingShiftLeftI64
            | K::WrappingShiftRightI64
            | K::WrappingShiftRightU64
            | K::Bmi2WrappingShiftI64 { .. }
            | K::Bmi2ExactShiftI64 { .. }
            | K::ExactShiftLeftI64 { .. }
            | K::ExactShiftRightI64 { .. }
            | K::ExactShiftRightU64 { .. }
            | K::Float32ToBits
            | K::Float64ToBits
            | K::BitsToFloat32
            | K::BitsToFloat64
            | K::ZeroExtendU8
            | K::ZeroExtendU32
            | K::ZeroExtendU16
            | K::ExtendIntegerWord(_)
            | K::SignExtendI8
            | K::SignExtendI16
            | K::SignExtendI32
            | K::ExactAddI64 { .. }
            | K::ExactSubtractI64 { .. }
            | K::ExactMultiplyI64 { .. }
            | K::ExactAddI64Immediate { .. }
            | K::ExactMultiplyI64Immediate { .. }
            | K::WrappingMultiplyI64Immediate { .. }
            | K::ExactSubtractI64Immediate { .. }
            | K::WrappingSubtractI64Immediate { .. }
            | K::ShiftLeftI64Immediate { .. }
            | K::ShiftRightU64Immediate { .. }
            | K::ShiftRightI64Immediate { .. }
            | K::RotateRightI64Immediate { .. }
            | K::RotateRightI32Immediate { .. }
            | K::BitwiseAndI64Mask { .. }
            | K::ExtractBitsU64 { .. }
            | K::WrappingAddI64Immediate { .. }
            | K::BitwiseAndI64Immediate { .. }
            | K::BitwiseOrI64Immediate { .. }
            | K::BitwiseXorI64Immediate { .. }
            | K::ConditionalBranchNonZero
            | K::ConditionalBranchZero
            | K::BranchIfNonZeroI64
            | K::BranchIfZeroI64
            | K::ConditionalBranchU64LessThan
            | K::ConditionalBranchI64LessThan
            | K::ConditionalBranchU64GreaterOrEqual
            | K::ConditionalBranchI64GreaterOrEqual
            | K::ConditionalBranchU64LessOrEqual
            | K::ConditionalBranchU64GreaterThan
            | K::Jump
            | K::ReturnScalar
            | K::ReturnAggregate { .. }
            | K::ReturnUnit
            | K::CallScalar { .. }
            | K::NormalizedForeignCall { .. }
            | K::CallAggregate { .. }
            | K::MaterializeBooleanEqual
            | K::MaterializeBooleanNotEqual
            | K::MaterializeBooleanU64LessThan
            | K::MaterializeBooleanI64LessThan
            | K::MaterializeBooleanU64LessOrEqual
            | K::MaterializeBooleanI64LessOrEqual
            | K::SelectTransformedI64 { .. }
            | K::SelectI64 { .. }
            | K::SaveFloatingControl { .. }
            | K::RestoreFloatingControl { .. } => {}
        }
    }
    changed
}

fn replace_operands(
    instruction: &mut SelectedInstruction,
    key: RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    registers: &[VirtualRegisterId],
) {
    instruction.constraint = key;
    instruction.operands = make_operands(row, registers).into();
    instruction.implicit_uses = (row.implicit_uses).as_slice().into();
    instruction.implicit_defs = (row.implicit_defs).as_slice().into();
    instruction.clobbers = (row.clobbers).as_slice().into();
}
