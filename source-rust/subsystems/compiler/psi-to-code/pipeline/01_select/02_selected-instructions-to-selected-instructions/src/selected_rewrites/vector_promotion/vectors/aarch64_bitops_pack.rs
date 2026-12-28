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
            || !prod.provenance.edges.is_empty()
            || !prod.provenance.work_settles_only_claimed_sites()
        {
            return false;
        }
        if !prod.provenance.work.is_empty()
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
                && inst.provenance.edges.is_empty()
                && !inst.provenance.has_any_obligations()
                && inst.provenance.work_settles_only_claimed_sites();
            (inst.kind, left, right, destination, lhs.class, track)
        };
        let producer = Binary { index, left, right };
        let orders = [(left, right), (right, left)];
        #[allow(clippy::wildcard_enum_match_arm)]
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
                        && block.instructions[index].provenance.edges.is_empty()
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
            _ => {}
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
