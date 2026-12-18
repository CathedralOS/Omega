// 32-bit shifted-ALU, test, and compare recognizer for `strength_reduce`,
// collapsing explicit 64-bit carrier normalizations (`ZeroExtendU32` /
// `SignExtendI32`) into AArch64 W-register shifted forms when the high bits are dead.

use super::*;

pub(super) struct WordFolder<'a> {
    pub instructions: &'a [SelectedInstruction],
    pub deleted: &'a [bool],
    pub defs: &'a [u32],
    pub uses: &'a [u32],
    pub pinned: &'a [bool],
    pub memory: &'a [SelectedInstructionId],
    pub class: RegisterClassId,
}
pub(super) struct WordFold {
    pub kind: SelectedInstructionKind,
    pub lhs: VirtualRegisterId,
    pub rhs: VirtualRegisterId,
    pub removed: [Option<usize>; 3], // block indices of intermediate ALU/shift/normalization instructions subsumed by this fold
}
impl WordFold {
    pub fn first(&self) -> usize {
        self.removed.iter().flatten().copied().min().unwrap()
    }
}
impl WordFolder<'_> {
    fn definition(&self, reg: VirtualRegisterId, before: usize) -> Option<usize> {
        (0..before).rev().find(|&i| {
            !self.deleted[i]
                && self.instructions[i]
                    .operands
                    .iter()
                    .any(|op| op.virtual_register == reg && op.access != RegisterOperandAccess::Use)
        })
    }
    fn row(&self, i: usize, arity: usize) -> bool {
        let inst = &self.instructions[i];
        inst.operands.len() == arity
            && inst.operands.iter().enumerate().all(|(n, op)| {
                op.class == self.class
                    && op.fixed_view.is_none()
                    && op.tied_to.is_none()
                    && !op.early_clobber
                    && op.access
                        == if n + 1 == arity {
                            RegisterOperandAccess::Def
                        } else {
                            RegisterOperandAccess::Use
                        }
            })
            && inst.implicit_uses.is_empty()
            && inst.implicit_defs.is_empty()
            && inst.clobbers.is_empty()
            && inst.provenance.edges.is_empty()
            && (self.memory.is_empty() || self.memory.binary_search(&inst.id).is_err())
    }
    fn single(&self, r: VirtualRegisterId) -> bool {
        let i = r.0 as usize;
        self.uses.get(i) == Some(&1) && self.defs[i] == 1 && !self.pinned[i]
    }
    fn stable(&self, r: VirtualRegisterId, start: usize, end: usize) -> bool {
        self.definition(r, end).is_none_or(|def| def < start)
    }
    fn shift_source(
        &self,
        reg: VirtualRegisterId,
        before: usize,
    ) -> Option<(VirtualRegisterId, ShiftDirection, u8, usize, Option<usize>)> {
        if !self.single(reg) {
            return None;
        }
        let mut pos = self.definition(reg, before)?;
        if !self.row(pos, 2) {
            return None;
        }
        let mut normalization = None;
        if matches!(
            self.instructions[pos].kind,
            SelectedInstructionKind::ZeroExtendU32 | SelectedInstructionKind::SignExtendI32
        ) {
            normalization = Some(pos);
            let raw = self.instructions[pos].operands[0].virtual_register;
            if !self.single(raw) {
                return None;
            }
            pos = self.definition(raw, pos)?;
            if !self.row(pos, 2) {
                return None;
            }
        }
        let (direction, shift) =
            if let SelectedInstructionKind::ExtractBitsU64 { shift, width: 32 } =
                self.instructions[pos].kind
            {
                (ShiftDirection::RightUnsigned, shift)
            } else {
                immediate_shift_kind(self.instructions[pos].kind)?
            };
        Some((
            self.instructions[pos].operands[0].virtual_register,
            direction,
            shift,
            pos,
            normalization,
        ))
    }
    fn word_direction(
        &self,
        reg: VirtualRegisterId,
        direction: ShiftDirection,
        shift: u8,
        before: usize,
    ) -> Option<ShiftDirection> {
        use SelectedInstructionKind as K;
        if shift >= 32 {
            return None;
        }
        if shift == 0 || direction == ShiftDirection::Left {
            return Some(direction);
        }
        // Bits entering the low word come from the high half of the carrier.
        // A zero-extended source supplies zeros; a sign-extended one supplies
        // bit 31. This holds for either 64-bit right shift when shift < 32.
        let kind = self.instructions[self.definition(reg, before)?].kind;
        if matches!(
            kind,
            K::ZeroExtendU32
                | K::ZeroExtendU16
                | K::ZeroExtendU8
                | K::ShiftedAluI32 { .. }
                | K::RotateRightI32Immediate { .. }
        ) {
            Some(ShiftDirection::RightUnsigned)
        } else if matches!(kind, K::SignExtendI32 | K::SignExtendI16 | K::SignExtendI8) {
            Some(ShiftDirection::RightSigned)
        } else {
            None
        }
    }
    pub fn can_move(&self, fold: &WordFold, end: usize) -> bool {
        fold.removed.iter().flatten().all(|&p| {
            let prov = &self.instructions[p].provenance;
            (prov.work.is_empty() && prov.obligations.is_empty())
                || !self.instructions[p + 1..end].iter().any(|i| {
                    i.kind.is_call_or_barrier() || matches!(i.kind, SelectedInstructionKind::Crash)
                })
        })
    }
    pub fn test(&self, end: usize) -> Option<(WordFold, bool)> {
        use SelectedInstructionKind as K;
        let cmp = &self.instructions[end];
        let [tested] = cmp.operands.as_slice() else {
            return None;
        };
        if tested.access != RegisterOperandAccess::Use
            || tested.class != self.class
            || !self.single(tested.virtual_register)
            || (!self.memory.is_empty() && self.memory.binary_search(&cmp.id).is_ok())
        {
            return None;
        }
        let p = self.definition(tested.virtual_register, end)?;
        if !self.row(p, 3) {
            return None;
        }
        let producer = &self.instructions[p];
        let (shift_kind, shift, narrow) = shifted_and(producer.kind)?;
        let lhs = producer.operands[0].virtual_register;
        let rhs = producer.operands[1].virtual_register;
        if !self.stable(lhs, p, end) || !self.stable(rhs, p, end) {
            return None;
        }
        let kind = if narrow {
            K::TestShiftedI32 { shift_kind, shift }
        } else {
            K::TestShiftedI64 { shift_kind, shift }
        };
        Some((
            WordFold {
                kind,
                lhs,
                rhs,
                removed: [Some(p), None, None],
            },
            narrow,
        ))
    }

    pub fn compare(&self, end: usize) -> Option<(WordFold, bool)> {
        use SelectedInstructionKind as K;
        let cmp = &self.instructions[end];
        let [lhs, rhs] = cmp.operands.as_slice() else {
            return None;
        };
        if (!self.memory.is_empty() && self.memory.binary_search(&cmp.id).is_ok())
            || cmp.operands.iter().any(|op| {
                op.class != self.class
                    || op.access != RegisterOperandAccess::Use
                    || op.fixed_view.is_some()
                    || op.tied_to.is_some()
            })
        {
            return None;
        }
        let (raw, dir, shift, producer, normalization) =
            self.shift_source(rhs.virtual_register, end)?;

        let lhs_def = self.definition(lhs.virtual_register, end)?;
        let norm = if let Some(pos) = normalization {
            self.instructions[pos].kind
        } else if matches!(
            self.instructions[producer].kind,
            K::ExtractBitsU64 { width: 32, .. }
        ) {
            K::ZeroExtendU32
        } else {
            return None;
        };
        let dir = self.word_direction(raw, dir, shift, producer)?;
        if self.instructions[lhs_def].kind != norm || !self.stable(raw, producer, end) {
            return None;
        }
        Some((
            WordFold {
                kind: K::CompareShiftedI32 {
                    shift_kind: dir,
                    shift,
                },
                lhs: lhs.virtual_register,
                rhs: raw,
                removed: [Some(producer), normalization, None],
            },
            norm == K::SignExtendI32,
        ))
    }
    pub fn fold(&self, end: usize) -> Option<WordFold> {
        use SelectedInstructionKind as K;
        if !self.row(end, 2) {
            return None;
        }
        let temp = self.instructions[end].operands[0].virtual_register;
        if !self.single(temp) {
            return None;
        }
        let alu = self.definition(temp, end)?;
        if !self.row(alu, 3) {
            return None;
        }
        let inst = &self.instructions[alu];
        let a = inst.operands[0].virtual_register;
        let b = inst.operands[1].virtual_register;
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only low-word ring operations distribute over truncation.
        let op = match inst.kind {
            K::WrappingAddI64 | K::ExactAddI64 { .. } | K::AddShiftedLeftI64 { .. } => {
                ShiftedAluOp::Add
            }
            K::WrappingSubtractI64 | K::ExactSubtractI64 { .. } => ShiftedAluOp::Subtract,
            K::BitwiseAndI64 => ShiftedAluOp::BitwiseAnd,
            K::BitwiseOrI64 => ShiftedAluOp::BitwiseOr,
            K::BitwiseXorI64 => ShiftedAluOp::BitwiseXor,
            K::ShiftedAluI64 { op, .. } => op,
            _ => return None,
        };
        let fused = if let K::ShiftedAluI64 {
            shift_kind, shift, ..
        } = inst.kind
        {
            Some((shift_kind, shift))
        } else if let K::AddShiftedLeftI64 { shift } = inst.kind {
            Some((ShiftDirection::Left, shift))
        } else {
            None
        };
        for (lhs, other) in [(a, b), (b, a)] {
            if lhs == b && a != b && (fused.is_some() || op == ShiftedAluOp::Subtract) {
                break;
            }
            let (rhs, dir, shift, pos, extras) = if let Some((dir, shift)) = fused {
                (other, dir, shift, alu, [None, None])
            } else if let Some((rhs, dir, shift, pos, norm)) = self.shift_source(other, alu) {
                (rhs, dir, shift, pos, [Some(pos), norm])
            } else {
                continue;
            };
            if let Some(dir) = self.word_direction(rhs, dir, shift, pos)
                && self.stable(rhs, pos, end)
                && self.stable(lhs, alu, end)
            {
                let removed = [Some(alu), extras[0], extras[1]];
                return Some(WordFold {
                    kind: K::ShiftedAluI32 {
                        op,
                        shift_kind: dir,
                        shift,
                    },
                    lhs,
                    rhs,
                    removed,
                });
            }
        }
        None
    }
}
