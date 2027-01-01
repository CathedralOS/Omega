// Propagate proved `ValueRange` intervals across single-def SSA instructions via a bounded CSR worklist and extract static compare-flag outcomes for `SelectI64`.

use super::egraph::{self, VectorLaneWidth};
use super::emit_rows::integer_value_to_u64;
use super::rewrites::KnownFlagOutcome;
use register_model::RegisterOperandAccess;
use selected_instructions::{SelectedFunction, SelectedInstruction, SelectedInstructionKind};

/// Propagates proved `ValueRange` intervals forward across single-def SSA
/// instructions in `function` so multi-region blocks and loop bodies retain
/// proved scalar and 128-bit vector lane intervals across memory/branch barriers.
pub(in crate::aegraph) fn propagate_function_vreg_ranges(
    function: &SelectedFunction,
    def_count: &[u32],
    is_vec128: &[bool],
    ranges: &mut [Option<operation_evidence::value_ranges::ValueRange>],
    range_lanes: &mut [VectorLaneWidth],
) {
    use operation_evidence::value_ranges::ValueRange;
    use std::collections::VecDeque;

    let i16_carrier = ValueRange {
        min: i128::from(i16::MIN),
        max: i128::from(i16::MAX),
    };
    let i32_carrier = ValueRange {
        min: i128::from(i32::MIN),
        max: i128::from(i32::MAX),
    };
    let u64_carrier = ValueRange {
        min: 0,
        max: i128::from(u64::MAX),
    };

    let derive_range = |inst: &SelectedInstruction,
                        ranges: &[Option<ValueRange>],
                        range_lanes: &[VectorLaneWidth]|
     -> Option<(ValueRange, VectorLaneWidth)> {
        let get = |operand_index: usize| -> Option<ValueRange> {
            let register_index = inst.operands.get(operand_index)?.virtual_register.0 as usize;
            ranges.get(register_index).copied().flatten()
        };
        let get_lane = |operand_index: usize, expected: VectorLaneWidth| -> Option<ValueRange> {
            let register_index = inst.operands.get(operand_index)?.virtual_register.0 as usize;
            let lane = range_lanes
                .get(register_index)
                .copied()
                .unwrap_or(VectorLaneWidth::Any);
            if lane.compatible_with(expected) {
                ranges.get(register_index).copied().flatten()
            } else {
                None
            }
        };
        let scalar = |range: Option<ValueRange>| range.map(|value| (value, VectorLaneWidth::Any));
        let lane16 =
            |range: Option<ValueRange>| range.map(|value| (value, VectorLaneWidth::Lane16));
        let lane32 =
            |range: Option<ValueRange>| range.map(|value| (value, VectorLaneWidth::Lane32));
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only pure, side-effect-free single-def scalar/vector ops propagate ranges.
        match inst.kind {
            SelectedInstructionKind::MaterializeI64 { value } => scalar(
                integer_value_to_u64(value.into_integer_value()).and_then(|constant| {
                    ValueRange::new(i128::from(constant), i128::from(constant))
                }),
            ),
            SelectedInstructionKind::CopyI64 => scalar(get(0)),
            SelectedInstructionKind::PackedCopy128Reg => {
                let register_index = inst.operands.first()?.virtual_register.0 as usize;
                let range = ranges.get(register_index).copied().flatten()?;
                let lane = range_lanes
                    .get(register_index)
                    .copied()
                    .unwrap_or(VectorLaneWidth::Any);
                Some((range, lane))
            }
            SelectedInstructionKind::ZeroExtendU8 => scalar(egraph::low_bits_range(get(0), 8)),
            SelectedInstructionKind::ZeroExtendU16 => scalar(egraph::low_bits_range(get(0), 16)),
            SelectedInstructionKind::ZeroExtendU32 => scalar(egraph::low_bits_range(get(0), 32)),
            SelectedInstructionKind::PackedMovemaskU64x2Reg => scalar(ValueRange::new(0, 0x3)),
            SelectedInstructionKind::PackedMovemaskU32x4Reg => scalar(ValueRange::new(0, 0xF)),
            SelectedInstructionKind::PackedMovemaskU8x16Reg => {
                scalar(ValueRange::new(0, i128::from(u16::MAX)))
            }
            SelectedInstructionKind::PackedMovemaskU8x32Reg => {
                scalar(ValueRange::new(0, i128::from(u32::MAX)))
            }
            SelectedInstructionKind::SignExtendI8 => scalar(ValueRange::new(-128, 127)),
            SelectedInstructionKind::SignExtendI16 => scalar(Some(i16_carrier)),
            SelectedInstructionKind::SignExtendI32 => scalar(Some(i32_carrier)),
            SelectedInstructionKind::BitwiseAndI64Mask { width } => {
                scalar(egraph::low_bits_range(get(0), width))
            }
            SelectedInstructionKind::BitwiseAndI64 => scalar(match (get(0), get(1)) {
                (Some(left_range), Some(right_range))
                    if left_range.min >= 0 || right_range.min >= 0 =>
                {
                    Some(left_range.bitwise_and(right_range, u64_carrier))
                }
                (Some(left_range), None)
                    if left_range.min >= 0 && left_range.max <= u64_carrier.max =>
                {
                    ValueRange::new(0, left_range.max)
                }
                (None, Some(right_range))
                    if right_range.min >= 0 && right_range.max <= u64_carrier.max =>
                {
                    ValueRange::new(0, right_range.max)
                }
                _ => None,
            }),
            SelectedInstructionKind::ExtractBitsU64 { shift, width } => {
                scalar(egraph::extracted_range(get(0), shift, width))
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift }
                if (1..=63).contains(&shift) =>
            {
                if let Some(range) = get(0)
                    && range.min >= 0
                    && range.max <= u64_carrier.max
                {
                    scalar(ValueRange::new(range.min >> shift, range.max >> shift))
                } else {
                    scalar(ValueRange::new(0, i128::from(u64::MAX >> shift)))
                }
            }
            SelectedInstructionKind::ShiftRightI64Immediate { shift }
                if (1..=63).contains(&shift) =>
            {
                if let Some(range) = get(0)
                    && range.min >= i128::from(i64::MIN)
                    && range.max <= i128::from(i64::MAX)
                {
                    scalar(ValueRange::new(
                        i128::from((range.min as i64) >> shift),
                        i128::from((range.max as i64) >> shift),
                    ))
                } else {
                    None
                }
            }
            SelectedInstructionKind::PackedMaterializeZero => scalar(ValueRange::new(0, 0)),
            SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg => lane16(ValueRange::new(0, 255)),
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg => lane32(
                get_lane(0, VectorLaneWidth::Lane16)
                    .filter(|range| range.min >= i16_carrier.min && range.max <= i16_carrier.max)
                    .or(Some(i16_carrier)),
            ),
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane32),
                    get_lane(1, VectorLaneWidth::Lane32),
                ) {
                    (Some(low_range), Some(high_range))
                        if low_range.min >= i32_carrier.min
                            && low_range.max <= i32_carrier.max
                            && high_range.min >= i32_carrier.min
                            && high_range.max <= i32_carrier.max =>
                    {
                        let hull = low_range.union(high_range);
                        ValueRange::new(
                            hull.min.clamp(i16_carrier.min, i16_carrier.max),
                            hull.max.clamp(i16_carrier.min, i16_carrier.max),
                        )
                    }
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedAddI16x8Reg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane16),
                    get_lane(1, VectorLaneWidth::Lane16),
                ) {
                    (Some(left_range), Some(right_range)) => {
                        Some(left_range.add_wrapping(right_range, i16_carrier))
                    }
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedSubI16x8Reg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane16),
                    get_lane(1, VectorLaneWidth::Lane16),
                ) {
                    (Some(left_range), Some(right_range)) => {
                        Some(left_range.sub_wrapping(right_range, i16_carrier))
                    }
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedMulI16x8Reg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane16),
                    get_lane(1, VectorLaneWidth::Lane16),
                ) {
                    (Some(left_range), Some(right_range)) => {
                        Some(left_range.mul_wrapping(right_range, i16_carrier))
                    }
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedSaturatingAddI16x8Reg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane16),
                    get_lane(1, VectorLaneWidth::Lane16),
                ) {
                    (Some(left_range), Some(right_range))
                        if left_range.min >= i16_carrier.min
                            && left_range.max <= i16_carrier.max
                            && right_range.min >= i16_carrier.min
                            && right_range.max <= i16_carrier.max =>
                    {
                        Some(left_range.saturating_add(right_range, i16_carrier))
                    }
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedSaturatingSubI16x8Reg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane16),
                    get_lane(1, VectorLaneWidth::Lane16),
                ) {
                    (Some(left_range), Some(right_range))
                        if left_range.min >= i16_carrier.min
                            && left_range.max <= i16_carrier.max
                            && right_range.min >= i16_carrier.min
                            && right_range.max <= i16_carrier.max =>
                    {
                        Some(left_range.saturating_sub(right_range, i16_carrier))
                    }
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count }
                if (1..=16).contains(&count) =>
            {
                if let Some(operand_range) = get_lane(0, VectorLaneWidth::Lane16)
                    && operand_range.min >= i16_carrier.min
                    && operand_range.max <= i16_carrier.max
                {
                    let shift = count.min(15);
                    lane16(ValueRange::new(
                        i128::from((operand_range.min as i16) >> shift),
                        i128::from((operand_range.max as i16) >> shift),
                    ))
                } else {
                    lane16(Some(i16_carrier))
                }
            }
            SelectedInstructionKind::PackedAddU32x4Reg => {
                if let (Some(left_range), Some(right_range)) = (
                    get_lane(0, VectorLaneWidth::Lane32),
                    get_lane(1, VectorLaneWidth::Lane32),
                ) && let (Some(low), Some(high)) = (
                    left_range.min.checked_add(right_range.min),
                    left_range.max.checked_add(right_range.max),
                ) && low >= i32_carrier.min
                    && high <= i32_carrier.max
                {
                    lane32(ValueRange::new(low, high))
                } else {
                    None
                }
            }
            SelectedInstructionKind::PackedSubI32x4Reg => {
                if let (Some(left_range), Some(right_range)) = (
                    get_lane(0, VectorLaneWidth::Lane32),
                    get_lane(1, VectorLaneWidth::Lane32),
                ) && let (Some(low), Some(high)) = (
                    left_range.min.checked_sub(right_range.max),
                    left_range.max.checked_sub(right_range.min),
                ) && low >= i32_carrier.min
                    && high <= i32_carrier.max
                {
                    lane32(ValueRange::new(low, high))
                } else {
                    None
                }
            }
            SelectedInstructionKind::PackedMulI32x4Reg => {
                if let (Some(left_range), Some(right_range)) = (
                    get_lane(0, VectorLaneWidth::Lane32),
                    get_lane(1, VectorLaneWidth::Lane32),
                ) && let (Some(p1), Some(p2), Some(p3), Some(p4)) = (
                    left_range.min.checked_mul(right_range.min),
                    left_range.min.checked_mul(right_range.max),
                    left_range.max.checked_mul(right_range.min),
                    left_range.max.checked_mul(right_range.max),
                ) {
                    let low = p1.min(p2).min(p3).min(p4);
                    let high = p1.max(p2).max(p3).max(p4);
                    if low >= i32_carrier.min && high <= i32_carrier.max {
                        lane32(ValueRange::new(low, high))
                    } else {
                        None
                    }
                } else {
                    None
                }
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count }
                if (1..=31).contains(&count) =>
            {
                if let Some(operand_range) = get_lane(0, VectorLaneWidth::Lane32)
                    && operand_range.min >= i32_carrier.min
                    && operand_range.max <= i32_carrier.max
                {
                    lane32(ValueRange::new(
                        i128::from((operand_range.min as i32) >> count),
                        i128::from((operand_range.max as i32) >> count),
                    ))
                } else {
                    None
                }
            }
            _ => None,
        }
    };

    let input_arity = |kind: &SelectedInstructionKind| -> u8 {
        #[allow(clippy::wildcard_enum_match_arm)]
        match kind {
            SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::BitwiseAndI64Mask { .. }
            | SelectedInstructionKind::ExtractBitsU64 { .. }
            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
            | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
            | SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. }
            | SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { .. } => 1,
            SelectedInstructionKind::BitwiseAndI64
            | SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
            | SelectedInstructionKind::PackedAddI16x8Reg
            | SelectedInstructionKind::PackedSubI16x8Reg
            | SelectedInstructionKind::PackedMulI16x8Reg
            | SelectedInstructionKind::PackedSaturatingAddI16x8Reg
            | SelectedInstructionKind::PackedSaturatingSubI16x8Reg
            | SelectedInstructionKind::PackedAddU32x4Reg
            | SelectedInstructionKind::PackedSubI32x4Reg
            | SelectedInstructionKind::PackedMulI32x4Reg => 2,
            _ => 0,
        }
    };

    // Single linear scan over `function.blocks`: evaluate every single-def
    // range-propagating instruction once and record only input-dependent
    // propagators for O(|changed| + |watched|) CSR worklist refinement.
    const NO_WATCH_VREG: u32 = u32::MAX;
    let vreg_count = ranges.len();
    let mut propagators: Vec<(&SelectedInstruction, u32, u32, u32)> = Vec::new();
    let mut in_worklist = vec![false; vreg_count];
    let mut worklist: VecDeque<u32> = VecDeque::new();

    for block in &function.blocks {
        for inst in &block.instructions {
            let operand_count = inst.operands.len();
            if operand_count == 0 {
                continue;
            }
            let last = &inst.operands[operand_count - 1];
            if last.access != RegisterOperandAccess::Def
                || !inst.operands[..operand_count - 1]
                    .iter()
                    .all(|operand| operand.access == RegisterOperandAccess::Use)
            {
                continue;
            }
            let destination_vreg = last.virtual_register.0;
            let destination_index = destination_vreg as usize;
            if destination_index >= vreg_count || def_count[destination_index] != 1 {
                continue;
            }
            let arity = input_arity(&inst.kind);
            if arity > 0 && operand_count != usize::from(arity) + 1 {
                continue;
            }
            if matches!(
                inst.kind,
                SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::PackedMaterializeZero
            ) && operand_count != 1
            {
                continue;
            }
            if arity > 0 {
                let first_source = inst
                    .operands
                    .first()
                    .map(|operand| operand.virtual_register.0)
                    .filter(|&register_index| {
                        (register_index as usize) < vreg_count && register_index != NO_WATCH_VREG
                    })
                    .unwrap_or(NO_WATCH_VREG);
                let second_source = if arity >= 2 {
                    inst.operands
                        .get(1)
                        .map(|operand| operand.virtual_register.0)
                        .filter(|&register_index| {
                            (register_index as usize) < vreg_count
                                && register_index != NO_WATCH_VREG
                                && register_index != first_source
                        })
                        .unwrap_or(NO_WATCH_VREG)
                } else {
                    NO_WATCH_VREG
                };
                if first_source != NO_WATCH_VREG || second_source != NO_WATCH_VREG {
                    propagators.push((inst, destination_vreg, first_source, second_source));
                }
            }
            if let Some((new_range, new_lane)) = derive_range(inst, ranges, range_lanes) {
                let (updated, updated_lane) =
                    if is_vec128.get(destination_index).copied().unwrap_or(false) {
                        egraph::merge_lane_tagged_range(
                            ranges[destination_index],
                            range_lanes[destination_index],
                            new_range,
                            new_lane,
                            None,
                        )
                    } else {
                        let merged = match ranges[destination_index] {
                            Some(existing) => Some(egraph::refine_word_range(existing, new_range)),
                            None => Some(new_range),
                        };
                        (merged, VectorLaneWidth::Any)
                    };
                if updated != ranges[destination_index]
                    || updated_lane != range_lanes[destination_index]
                {
                    ranges[destination_index] = updated;
                    range_lanes[destination_index] = updated_lane;
                    if !in_worklist[destination_index] {
                        in_worklist[destination_index] = true;
                        worklist.push_back(destination_vreg);
                    }
                }
            }
        }
    }

    if worklist.is_empty() || propagators.is_empty() {
        return;
    }

    let mut watch_counts = vec![0u32; vreg_count];
    let mut total_watches = 0usize;
    for &(_, _, first_source, second_source) in &propagators {
        if first_source != NO_WATCH_VREG {
            watch_counts[first_source as usize] += 1;
            total_watches += 1;
        }
        if second_source != NO_WATCH_VREG {
            watch_counts[second_source as usize] += 1;
            total_watches += 1;
        }
    }
    // Reuse `watch_counts` in place as the CSR write cursor (1 allocation saved).
    let mut watch_offsets = Vec::with_capacity(vreg_count + 1);
    let mut running = 0u32;
    watch_offsets.push(0u32);
    for slot in &mut watch_counts {
        let count = *slot;
        *slot = running;
        running += count;
        watch_offsets.push(running);
    }
    let mut watch_propagators = vec![0u32; total_watches];
    for (prop_index, &(_, _, first_source, second_source)) in propagators.iter().enumerate() {
        let prop_u32 = prop_index as u32;
        if first_source != NO_WATCH_VREG {
            let write_position = watch_counts[first_source as usize] as usize;
            watch_propagators[write_position] = prop_u32;
            watch_counts[first_source as usize] = (write_position + 1) as u32;
        }
        if second_source != NO_WATCH_VREG {
            let write_position = watch_counts[second_source as usize] as usize;
            watch_propagators[write_position] = prop_u32;
            watch_counts[second_source as usize] = (write_position + 1) as u32;
        }
    }

    let mut pop_counts = vec![0u8; vreg_count];
    while let Some(vreg_u32) = worklist.pop_front() {
        let vreg_index = vreg_u32 as usize;
        in_worklist[vreg_index] = false;
        if pop_counts[vreg_index] >= 4 {
            continue;
        }
        pop_counts[vreg_index] += 1;
        let start = watch_offsets[vreg_index] as usize;
        let end = watch_offsets[vreg_index + 1] as usize;
        for &prop_u32 in &watch_propagators[start..end] {
            let (inst, destination_vreg, _, _) = propagators[prop_u32 as usize];
            let destination_index = destination_vreg as usize;
            if let Some((new_range, new_lane)) = derive_range(inst, ranges, range_lanes) {
                let (updated, updated_lane) =
                    if is_vec128.get(destination_index).copied().unwrap_or(false) {
                        egraph::merge_lane_tagged_range(
                            ranges[destination_index],
                            range_lanes[destination_index],
                            new_range,
                            new_lane,
                            None,
                        )
                    } else {
                        let merged = match ranges[destination_index] {
                            Some(existing) => Some(egraph::refine_word_range(existing, new_range)),
                            None => Some(new_range),
                        };
                        (merged, VectorLaneWidth::Any)
                    };
                if updated != ranges[destination_index]
                    || updated_lane != range_lanes[destination_index]
                {
                    ranges[destination_index] = updated;
                    range_lanes[destination_index] = updated_lane;
                    if !in_worklist[destination_index] && pop_counts[destination_index] < 4 {
                        in_worklist[destination_index] = true;
                        worklist.push_back(destination_vreg);
                    }
                }
            }
        }
    }
}

/// Extracts a statically known flag outcome from a compare instruction
/// immediately preceding a pure region (constant operands or self-comparison
/// of a single-def virtual register).
pub(in crate::aegraph) fn known_flag_outcome_from_compare(
    instruction: &SelectedInstruction,
    known_consts: &[Option<u64>],
    def_count: &[u32],
    required_flag_units: &[register_model::RegisterUnitId],
) -> Option<KnownFlagOutcome> {
    if required_flag_units.is_empty()
        || !instruction.implicit_uses.is_empty()
        || !required_flag_units.iter().all(|unit| {
            instruction.implicit_defs.contains(unit) && !instruction.clobbers.contains(unit)
        })
        || !instruction
            .operands
            .iter()
            .all(|operand| operand.access == RegisterOperandAccess::Use)
    {
        return None;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only scalar compare instructions define the architectural flags read by SelectI64.
    match instruction.kind {
        SelectedInstructionKind::CompareI64 if instruction.operands.len() == 2 => {
            let left = instruction.operands[0].virtual_register;
            let right = instruction.operands[1].virtual_register;
            let left_index = left.0 as usize;
            let right_index = right.0 as usize;
            if let (Some(left_const), Some(right_const)) = (
                known_consts.get(left_index).copied().flatten(),
                known_consts.get(right_index).copied().flatten(),
            ) {
                return Some(KnownFlagOutcome {
                    lhs: left_const,
                    rhs: right_const,
                });
            }
            if left == right && def_count.get(left_index).copied() == Some(1) {
                // `cmp x, x` always sets Z=1, C=1, N=0, V=0 (same as `cmp 0, 0`).
                return Some(KnownFlagOutcome { lhs: 0, rhs: 0 });
            }
            None
        }
        SelectedInstructionKind::CompareI64Zero if instruction.operands.len() == 1 => {
            let register_index = instruction.operands[0].virtual_register.0 as usize;
            let constant = known_consts.get(register_index).copied().flatten()?;
            Some(KnownFlagOutcome {
                lhs: constant,
                rhs: 0,
            })
        }
        SelectedInstructionKind::CompareI64Immediate { immediate }
            if instruction.operands.len() == 1 =>
        {
            let register_index = instruction.operands[0].virtual_register.0 as usize;
            let constant = known_consts.get(register_index).copied().flatten()?;
            let immediate_value = integer_value_to_u64(immediate.into_integer_value())?;
            Some(KnownFlagOutcome {
                lhs: constant,
                rhs: immediate_value,
            })
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aegraph::tests::build_single_block_fn;
    use operation_evidence::value_ranges::ValueRange;
    use register_model::{RegisterClassId, RegisterConstraintKey};
    use selected_instructions::{
        SelectedInstructionId, SelectedInstructionProvenance, SelectedOperand, VirtualRegisterId,
    };
    use target::NativeTarget;

    fn make_vec_inst(
        id: u32,
        kind: SelectedInstructionKind,
        uses: &[u32],
        def: u32,
        vec_class: RegisterClassId,
    ) -> SelectedInstruction {
        let mut operands: Vec<SelectedOperand> = uses
            .iter()
            .enumerate()
            .map(|(index, &register)| SelectedOperand {
                operand: index as u16,
                virtual_register: VirtualRegisterId(register),
                class: vec_class,
                access: RegisterOperandAccess::Use,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            })
            .collect();
        operands.push(SelectedOperand {
            operand: uses.len() as u16,
            virtual_register: VirtualRegisterId(def),
            class: vec_class,
            access: RegisterOperandAccess::Def,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        });
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn vreg_range_propagation_tracks_vector_lane_width_across_copies() {
        let target = NativeTarget::linux_arm64();
        let vec_class = RegisterClassId(1);
        let instructions = vec![
            // v1 = widen u8x8 -> i16x8: Lane16 `[0, 255]`
            make_vec_inst(
                0,
                SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                &[0],
                1,
                vec_class,
            ),
            // v2 = copy v1: preserves Lane16 `[0, 255]`
            make_vec_inst(
                1,
                SelectedInstructionKind::PackedCopy128Reg,
                &[1],
                2,
                vec_class,
            ),
            // v3 = pack_sat i32x4(v2, v2) -> i16x8: cross-width, MUST widen to full i16
            make_vec_inst(
                2,
                SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                &[2, 2],
                3,
                vec_class,
            ),
            // v4 = widen_low i16x8(v2) -> i32x4: matching Lane16 -> Lane32 `[0, 255]`
            make_vec_inst(
                3,
                SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                &[2],
                4,
                vec_class,
            ),
            // v5 = pack_sat i32x4(v4, v4) -> i16x8: matching Lane32 -> Lane16 `[0, 255]`
            make_vec_inst(
                4,
                SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                &[4, 4],
                5,
                vec_class,
            ),
        ];
        let (function, _, _, _) =
            build_single_block_fn(target, 1, 5, instructions, VirtualRegisterId(5));
        let def_count = [0u32, 1, 1, 1, 1, 1];
        let is_vec128 = [true; 6];
        let mut ranges = vec![None; 6];
        let mut range_lanes = vec![VectorLaneWidth::Any; 6];

        propagate_function_vreg_ranges(
            &function,
            &def_count,
            &is_vec128,
            &mut ranges,
            &mut range_lanes,
        );

        let i16_full = ValueRange::new(i128::from(i16::MIN), i128::from(i16::MAX)).unwrap();
        assert_eq!(ranges[1], ValueRange::new(0, 255));
        assert_eq!(range_lanes[1], VectorLaneWidth::Lane16);
        assert_eq!(ranges[2], ValueRange::new(0, 255));
        assert_eq!(range_lanes[2], VectorLaneWidth::Lane16);
        assert_eq!(ranges[3], Some(i16_full));
        assert_eq!(range_lanes[3], VectorLaneWidth::Lane16);
        assert_eq!(ranges[4], ValueRange::new(0, 255));
        assert_eq!(range_lanes[4], VectorLaneWidth::Lane32);
        assert_eq!(ranges[5], ValueRange::new(0, 255));
        assert_eq!(range_lanes[5], VectorLaneWidth::Lane16);
    }

    #[test]
    fn known_flag_outcome_from_compare_requires_flag_defs_and_use_operands() {
        let flag_unit = register_model::RegisterUnitId(99);
        let gpr = RegisterClassId(0);
        let make_cmp = |access0: RegisterOperandAccess,
                        implicit_uses: Vec<register_model::RegisterUnitId>,
                        implicit_defs: Vec<register_model::RegisterUnitId>,
                        clobbers: Vec<register_model::RegisterUnitId>| {
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::CompareI64,
                constraint: RegisterConstraintKey::instruction(0),
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        class: gpr,
                        access: access0,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: VirtualRegisterId(1),
                        class: gpr,
                        access: RegisterOperandAccess::Use,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ]
                .into(),
                implicit_uses: implicit_uses.into(),
                implicit_defs: implicit_defs.into(),
                clobbers: clobbers.into(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        let consts = [Some(10), Some(20)];
        let defs = [1u32, 1];

        let valid = make_cmp(
            RegisterOperandAccess::Use,
            Vec::new(),
            vec![flag_unit],
            Vec::new(),
        );
        assert_eq!(
            known_flag_outcome_from_compare(&valid, &consts, &defs, &[flag_unit]),
            Some(KnownFlagOutcome { lhs: 10, rhs: 20 })
        );

        let missing_flag_def = make_cmp(
            RegisterOperandAccess::Use,
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        assert_eq!(
            known_flag_outcome_from_compare(&missing_flag_def, &consts, &defs, &[flag_unit]),
            None
        );

        let clobbers_flag = make_cmp(
            RegisterOperandAccess::Use,
            Vec::new(),
            vec![flag_unit],
            vec![flag_unit],
        );
        assert_eq!(
            known_flag_outcome_from_compare(&clobbers_flag, &consts, &defs, &[flag_unit]),
            None
        );

        let non_empty_implicit_uses = make_cmp(
            RegisterOperandAccess::Use,
            vec![flag_unit],
            vec![flag_unit],
            Vec::new(),
        );
        assert_eq!(
            known_flag_outcome_from_compare(&non_empty_implicit_uses, &consts, &defs, &[flag_unit]),
            None
        );

        let def_operand = make_cmp(
            RegisterOperandAccess::Def,
            Vec::new(),
            vec![flag_unit],
            Vec::new(),
        );
        assert_eq!(
            known_flag_outcome_from_compare(&def_operand, &consts, &defs, &[flag_unit]),
            None
        );
    }
}
