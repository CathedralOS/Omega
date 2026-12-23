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
        let get = |op_idx: usize| -> Option<ValueRange> {
            let idx = inst.operands.get(op_idx)?.virtual_register.0 as usize;
            ranges.get(idx).copied().flatten()
        };
        let get_lane = |op_idx: usize, expected: VectorLaneWidth| -> Option<ValueRange> {
            let idx = inst.operands.get(op_idx)?.virtual_register.0 as usize;
            let lane = range_lanes
                .get(idx)
                .copied()
                .unwrap_or(VectorLaneWidth::Any);
            if lane.compatible_with(expected) {
                ranges.get(idx).copied().flatten()
            } else {
                None
            }
        };
        let scalar = |range: Option<ValueRange>| range.map(|r| (r, VectorLaneWidth::Any));
        let lane16 = |range: Option<ValueRange>| range.map(|r| (r, VectorLaneWidth::Lane16));
        let lane32 = |range: Option<ValueRange>| range.map(|r| (r, VectorLaneWidth::Lane32));
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only pure, side-effect-free single-def scalar/vector ops propagate ranges.
        match inst.kind {
            SelectedInstructionKind::MaterializeI64 { value } => scalar(
                integer_value_to_u64(value)
                    .and_then(|c| ValueRange::new(i128::from(c), i128::from(c))),
            ),
            SelectedInstructionKind::CopyI64 => scalar(get(0)),
            SelectedInstructionKind::PackedCopy128Reg => {
                let idx = inst.operands.first()?.virtual_register.0 as usize;
                let range = ranges.get(idx).copied().flatten()?;
                let lane = range_lanes
                    .get(idx)
                    .copied()
                    .unwrap_or(VectorLaneWidth::Any);
                Some((range, lane))
            }
            SelectedInstructionKind::ZeroExtendU8 => scalar(egraph::low_bits_range(get(0), 8)),
            SelectedInstructionKind::ZeroExtendU16 => scalar(egraph::low_bits_range(get(0), 16)),
            SelectedInstructionKind::ZeroExtendU32 => scalar(egraph::low_bits_range(get(0), 32)),
            SelectedInstructionKind::SignExtendI8 => scalar(ValueRange::new(-128, 127)),
            SelectedInstructionKind::SignExtendI16 => scalar(Some(i16_carrier)),
            SelectedInstructionKind::SignExtendI32 => scalar(Some(i32_carrier)),
            SelectedInstructionKind::BitwiseAndI64Mask { width } => {
                scalar(egraph::low_bits_range(get(0), width))
            }
            SelectedInstructionKind::BitwiseAndI64 => scalar(match (get(0), get(1)) {
                (Some(ra), Some(rb)) if ra.min >= 0 || rb.min >= 0 => {
                    Some(ra.bitwise_and(rb, u64_carrier))
                }
                (Some(ra), None) if ra.min >= 0 && ra.max <= u64_carrier.max => {
                    ValueRange::new(0, ra.max)
                }
                (None, Some(rb)) if rb.min >= 0 && rb.max <= u64_carrier.max => {
                    ValueRange::new(0, rb.max)
                }
                _ => None,
            }),
            SelectedInstructionKind::ExtractBitsU64 { shift, width } => {
                scalar(egraph::extracted_range(get(0), shift, width))
            }
            SelectedInstructionKind::ShiftRightU64Immediate { shift }
                if (1..=63).contains(&shift) =>
            {
                if let Some(r) = get(0)
                    && r.min >= 0
                    && r.max <= u64_carrier.max
                {
                    scalar(ValueRange::new(r.min >> shift, r.max >> shift))
                } else {
                    scalar(ValueRange::new(0, i128::from(u64::MAX >> shift)))
                }
            }
            SelectedInstructionKind::ShiftRightI64Immediate { shift }
                if (1..=63).contains(&shift) =>
            {
                if let Some(r) = get(0)
                    && r.min >= i128::from(i64::MIN)
                    && r.max <= i128::from(i64::MAX)
                {
                    scalar(ValueRange::new(
                        i128::from((r.min as i64) >> shift),
                        i128::from((r.max as i64) >> shift),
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
                    .filter(|r| r.min >= i16_carrier.min && r.max <= i16_carrier.max)
                    .or(Some(i16_carrier)),
            ),
            SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane32),
                    get_lane(1, VectorLaneWidth::Lane32),
                ) {
                    (Some(rl), Some(rh))
                        if rl.min >= i32_carrier.min
                            && rl.max <= i32_carrier.max
                            && rh.min >= i32_carrier.min
                            && rh.max <= i32_carrier.max =>
                    {
                        let hull = rl.union(rh);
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
                    (Some(ra), Some(rb)) => Some(ra.add_wrapping(rb, i16_carrier)),
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedSubI16x8Reg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane16),
                    get_lane(1, VectorLaneWidth::Lane16),
                ) {
                    (Some(ra), Some(rb)) => Some(ra.sub_wrapping(rb, i16_carrier)),
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedMulI16x8Reg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane16),
                    get_lane(1, VectorLaneWidth::Lane16),
                ) {
                    (Some(ra), Some(rb)) => Some(ra.mul_wrapping(rb, i16_carrier)),
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedSaturatingAddI16x8Reg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane16),
                    get_lane(1, VectorLaneWidth::Lane16),
                ) {
                    (Some(ra), Some(rb))
                        if ra.min >= i16_carrier.min
                            && ra.max <= i16_carrier.max
                            && rb.min >= i16_carrier.min
                            && rb.max <= i16_carrier.max =>
                    {
                        Some(ra.saturating_add(rb, i16_carrier))
                    }
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedSaturatingSubI16x8Reg => lane16(
                match (
                    get_lane(0, VectorLaneWidth::Lane16),
                    get_lane(1, VectorLaneWidth::Lane16),
                ) {
                    (Some(ra), Some(rb))
                        if ra.min >= i16_carrier.min
                            && ra.max <= i16_carrier.max
                            && rb.min >= i16_carrier.min
                            && rb.max <= i16_carrier.max =>
                    {
                        Some(ra.saturating_sub(rb, i16_carrier))
                    }
                    _ => Some(i16_carrier),
                },
            ),
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count }
                if (1..=16).contains(&count) =>
            {
                if let Some(ra) = get_lane(0, VectorLaneWidth::Lane16)
                    && ra.min >= i16_carrier.min
                    && ra.max <= i16_carrier.max
                {
                    let shift = count.min(15);
                    lane16(ValueRange::new(
                        i128::from((ra.min as i16) >> shift),
                        i128::from((ra.max as i16) >> shift),
                    ))
                } else {
                    lane16(Some(i16_carrier))
                }
            }
            SelectedInstructionKind::PackedAddU32x4Reg => {
                if let (Some(ra), Some(rb)) = (
                    get_lane(0, VectorLaneWidth::Lane32),
                    get_lane(1, VectorLaneWidth::Lane32),
                ) && let (Some(lo), Some(hi)) =
                    (ra.min.checked_add(rb.min), ra.max.checked_add(rb.max))
                    && lo >= i32_carrier.min
                    && hi <= i32_carrier.max
                {
                    lane32(ValueRange::new(lo, hi))
                } else {
                    None
                }
            }
            SelectedInstructionKind::PackedSubI32x4Reg => {
                if let (Some(ra), Some(rb)) = (
                    get_lane(0, VectorLaneWidth::Lane32),
                    get_lane(1, VectorLaneWidth::Lane32),
                ) && let (Some(lo), Some(hi)) =
                    (ra.min.checked_sub(rb.max), ra.max.checked_sub(rb.min))
                    && lo >= i32_carrier.min
                    && hi <= i32_carrier.max
                {
                    lane32(ValueRange::new(lo, hi))
                } else {
                    None
                }
            }
            SelectedInstructionKind::PackedMulI32x4Reg => {
                if let (Some(ra), Some(rb)) = (
                    get_lane(0, VectorLaneWidth::Lane32),
                    get_lane(1, VectorLaneWidth::Lane32),
                ) && let (Some(p1), Some(p2), Some(p3), Some(p4)) = (
                    ra.min.checked_mul(rb.min),
                    ra.min.checked_mul(rb.max),
                    ra.max.checked_mul(rb.min),
                    ra.max.checked_mul(rb.max),
                ) {
                    let lo = p1.min(p2).min(p3).min(p4);
                    let hi = p1.max(p2).max(p3).max(p4);
                    if lo >= i32_carrier.min && hi <= i32_carrier.max {
                        lane32(ValueRange::new(lo, hi))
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
                if let Some(ra) = get_lane(0, VectorLaneWidth::Lane32)
                    && ra.min >= i32_carrier.min
                    && ra.max <= i32_carrier.max
                {
                    lane32(ValueRange::new(
                        i128::from((ra.min as i32) >> count),
                        i128::from((ra.max as i32) >> count),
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
            let n_ops = inst.operands.len();
            if n_ops == 0 {
                continue;
            }
            let last = &inst.operands[n_ops - 1];
            if last.access != RegisterOperandAccess::Def
                || !inst.operands[..n_ops - 1]
                    .iter()
                    .all(|op| op.access == RegisterOperandAccess::Use)
            {
                continue;
            }
            let dst_u32 = last.virtual_register.0;
            let dst_idx = dst_u32 as usize;
            if dst_idx >= vreg_count || def_count[dst_idx] != 1 {
                continue;
            }
            let arity = input_arity(&inst.kind);
            if arity > 0 && n_ops != usize::from(arity) + 1 {
                continue;
            }
            if matches!(
                inst.kind,
                SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::PackedMaterializeZero
            ) && n_ops != 1
            {
                continue;
            }
            if arity > 0 {
                let src0 = inst
                    .operands
                    .first()
                    .map(|op| op.virtual_register.0)
                    .filter(|&idx| (idx as usize) < vreg_count && idx != NO_WATCH_VREG)
                    .unwrap_or(NO_WATCH_VREG);
                let src1 = if arity >= 2 {
                    inst.operands
                        .get(1)
                        .map(|op| op.virtual_register.0)
                        .filter(|&idx| {
                            (idx as usize) < vreg_count && idx != NO_WATCH_VREG && idx != src0
                        })
                        .unwrap_or(NO_WATCH_VREG)
                } else {
                    NO_WATCH_VREG
                };
                if src0 != NO_WATCH_VREG || src1 != NO_WATCH_VREG {
                    propagators.push((inst, dst_u32, src0, src1));
                }
            }
            if let Some((new_r, new_lane)) = derive_range(inst, ranges, range_lanes) {
                let (updated, updated_lane) = if is_vec128.get(dst_idx).copied().unwrap_or(false) {
                    egraph::merge_lane_tagged_range(
                        ranges[dst_idx],
                        range_lanes[dst_idx],
                        new_r,
                        new_lane,
                        None,
                    )
                } else {
                    let merged = match ranges[dst_idx] {
                        Some(existing) => Some(egraph::refine_word_range(existing, new_r)),
                        None => Some(new_r),
                    };
                    (merged, VectorLaneWidth::Any)
                };
                if updated != ranges[dst_idx] || updated_lane != range_lanes[dst_idx] {
                    ranges[dst_idx] = updated;
                    range_lanes[dst_idx] = updated_lane;
                    if !in_worklist[dst_idx] {
                        in_worklist[dst_idx] = true;
                        worklist.push_back(dst_u32);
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
    for &(_, _, src0, src1) in &propagators {
        if src0 != NO_WATCH_VREG {
            watch_counts[src0 as usize] += 1;
            total_watches += 1;
        }
        if src1 != NO_WATCH_VREG {
            watch_counts[src1 as usize] += 1;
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
    for (prop_index, &(_, _, src0, src1)) in propagators.iter().enumerate() {
        let prop_u32 = prop_index as u32;
        if src0 != NO_WATCH_VREG {
            let write_pos = watch_counts[src0 as usize] as usize;
            watch_propagators[write_pos] = prop_u32;
            watch_counts[src0 as usize] = (write_pos + 1) as u32;
        }
        if src1 != NO_WATCH_VREG {
            let write_pos = watch_counts[src1 as usize] as usize;
            watch_propagators[write_pos] = prop_u32;
            watch_counts[src1 as usize] = (write_pos + 1) as u32;
        }
    }

    let mut pop_counts = vec![0u8; vreg_count];
    while let Some(vreg_u32) = worklist.pop_front() {
        let vreg_idx = vreg_u32 as usize;
        in_worklist[vreg_idx] = false;
        if pop_counts[vreg_idx] >= 4 {
            continue;
        }
        pop_counts[vreg_idx] += 1;
        let start = watch_offsets[vreg_idx] as usize;
        let end = watch_offsets[vreg_idx + 1] as usize;
        for &prop_u32 in &watch_propagators[start..end] {
            let (inst, dst_u32, _, _) = propagators[prop_u32 as usize];
            let dst_idx = dst_u32 as usize;
            if let Some((new_r, new_lane)) = derive_range(inst, ranges, range_lanes) {
                let (updated, updated_lane) = if is_vec128.get(dst_idx).copied().unwrap_or(false) {
                    egraph::merge_lane_tagged_range(
                        ranges[dst_idx],
                        range_lanes[dst_idx],
                        new_r,
                        new_lane,
                        None,
                    )
                } else {
                    let merged = match ranges[dst_idx] {
                        Some(existing) => Some(egraph::refine_word_range(existing, new_r)),
                        None => Some(new_r),
                    };
                    (merged, VectorLaneWidth::Any)
                };
                if updated != ranges[dst_idx] || updated_lane != range_lanes[dst_idx] {
                    ranges[dst_idx] = updated;
                    range_lanes[dst_idx] = updated_lane;
                    if !in_worklist[dst_idx] && pop_counts[dst_idx] < 4 {
                        in_worklist[dst_idx] = true;
                        worklist.push_back(dst_u32);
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
    inst: &SelectedInstruction,
    known_consts: &[Option<u64>],
    def_count: &[u32],
    required_flag_units: &[register_model::RegisterUnitId],
) -> Option<KnownFlagOutcome> {
    if required_flag_units.is_empty()
        || !inst.implicit_uses.is_empty()
        || !required_flag_units
            .iter()
            .all(|unit| inst.implicit_defs.contains(unit) && !inst.clobbers.contains(unit))
        || !inst
            .operands
            .iter()
            .all(|op| op.access == RegisterOperandAccess::Use)
    {
        return None;
    }
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only scalar compare instructions define the architectural flags read by SelectI64.
    match inst.kind {
        SelectedInstructionKind::CompareI64 if inst.operands.len() == 2 => {
            let l = inst.operands[0].virtual_register;
            let r = inst.operands[1].virtual_register;
            let l_idx = l.0 as usize;
            let r_idx = r.0 as usize;
            if let (Some(cl), Some(cr)) = (
                known_consts.get(l_idx).copied().flatten(),
                known_consts.get(r_idx).copied().flatten(),
            ) {
                return Some(KnownFlagOutcome { lhs: cl, rhs: cr });
            }
            if l == r && def_count.get(l_idx).copied() == Some(1) {
                // `cmp x, x` always sets Z=1, C=1, N=0, V=0 (same as `cmp 0, 0`).
                return Some(KnownFlagOutcome { lhs: 0, rhs: 0 });
            }
            None
        }
        SelectedInstructionKind::CompareI64Zero if inst.operands.len() == 1 => {
            let idx = inst.operands[0].virtual_register.0 as usize;
            let c = known_consts.get(idx).copied().flatten()?;
            Some(KnownFlagOutcome { lhs: c, rhs: 0 })
        }
        SelectedInstructionKind::CompareI64Immediate { immediate } if inst.operands.len() == 1 => {
            let idx = inst.operands[0].virtual_register.0 as usize;
            let c = known_consts.get(idx).copied().flatten()?;
            let imm = integer_value_to_u64(immediate)?;
            Some(KnownFlagOutcome { lhs: c, rhs: imm })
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
            .map(|(index, &v)| SelectedOperand {
                operand: index as u16,
                virtual_register: VirtualRegisterId(v),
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
