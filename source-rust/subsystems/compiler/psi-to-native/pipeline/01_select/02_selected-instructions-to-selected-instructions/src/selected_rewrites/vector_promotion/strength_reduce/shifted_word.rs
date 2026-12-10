//! Recognize the explicit normalizations around a 32-bit operation in a
//! 64-bit carrier. The final UXTW is the proof that the high result is dead.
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
    pub removed: [Option<usize>; 3],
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
            && self.memory.binary_search(&inst.id).is_err()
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
        let (direction, shift) = immediate_shift_kind(self.instructions[pos].kind)?;
        Some((
            self.instructions[pos].operands[0].virtual_register,
            direction,
            shift,
            pos,
            normalization,
        ))
    }
    fn low_shift_agrees(
        &self,
        reg: VirtualRegisterId,
        dir: ShiftDirection,
        shift: u8,
        before: usize,
    ) -> bool {
        if shift >= 32 {
            return false;
        }
        if shift == 0 || dir == ShiftDirection::Left {
            return true;
        }
        let Some(pos) = self.definition(reg, before) else {
            return false;
        };
        let k = self.instructions[pos].kind;
        // A GPR type alone says nothing about bits 32..63 of an intermediate.
        match dir {
            ShiftDirection::RightUnsigned => matches!(
                k,
                SelectedInstructionKind::ZeroExtendU32
                    | SelectedInstructionKind::ShiftedAluI32 { .. }
                    | SelectedInstructionKind::ZeroExtendU16
                    | SelectedInstructionKind::ZeroExtendU8
            ),
            ShiftDirection::RightSigned => matches!(
                k,
                SelectedInstructionKind::SignExtendI32
                    | SelectedInstructionKind::SignExtendI16
                    | SelectedInstructionKind::SignExtendI8
            ),
            ShiftDirection::Left => true,
        }
    }
    pub fn compare(&self, end: usize) -> Option<(WordFold, bool)> {
        use SelectedInstructionKind as K;
        let cmp = &self.instructions[end];
        let [lhs, rhs] = cmp.operands.as_slice() else {
            return None;
        };
        if self.memory.binary_search(&cmp.id).is_ok()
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
        let normalization = normalization?;
        let lhs_def = self.definition(lhs.virtual_register, end)?;
        let norm = self.instructions[normalization].kind;
        if self.instructions[lhs_def].kind != norm
            || !self.low_shift_agrees(raw, dir, shift, producer)
            || !self.stable(raw, producer, end)
        {
            return None;
        }
        for p in [normalization, producer] {
            if (!self.instructions[p].provenance.work.is_empty()
                || !self.instructions[p].provenance.obligations.is_empty())
                && self.instructions[p + 1..end]
                    .iter()
                    .any(|i| i.kind.is_call_or_barrier() || matches!(i.kind, K::Crash))
            {
                return None;
            }
        }
        Some((
            WordFold {
                kind: K::CompareShiftedI32 {
                    shift_kind: dir,
                    shift,
                },
                lhs: lhs.virtual_register,
                rhs: raw,
                removed: [Some(producer), Some(normalization), None],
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
            if self.low_shift_agrees(rhs, dir, shift, pos)
                && self.stable(rhs, pos, end)
                && self.stable(lhs, alu, end)
            {
                let removed = [Some(alu), extras[0], extras[1]];
                if removed.iter().flatten().any(|&p| {
                    (!self.instructions[p].provenance.work.is_empty()
                        || !self.instructions[p].provenance.obligations.is_empty())
                        && self.instructions[p + 1..end]
                            .iter()
                            .any(|i| i.kind.is_call_or_barrier() || matches!(i.kind, K::Crash))
                }) {
                    continue;
                }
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
