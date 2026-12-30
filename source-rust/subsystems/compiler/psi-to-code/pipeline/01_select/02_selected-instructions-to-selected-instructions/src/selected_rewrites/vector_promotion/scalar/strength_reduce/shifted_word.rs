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
    fn definition(&self, virtual_register_id: VirtualRegisterId, before: usize) -> Option<usize> {
        (0..before).rev().find(|&instruction_index| {
            !self.deleted[instruction_index]
                && self.instructions[instruction_index]
                    .operands
                    .iter()
                    .any(|operand| {
                        operand.virtual_register == virtual_register_id
                            && operand.access != RegisterOperandAccess::Use
                    })
        })
    }
    fn row(&self, instruction_index: usize, arity: usize) -> bool {
        let instruction = &self.instructions[instruction_index];
        instruction.operands.len() == arity
            && instruction
                .operands
                .iter()
                .enumerate()
                .all(|(operand_index, operand)| {
                    operand.class == self.class
                        && operand.fixed_view.is_none()
                        && operand.tied_to.is_none()
                        && !operand.early_clobber
                        && operand.access
                            == if operand_index + 1 == arity {
                                RegisterOperandAccess::Def
                            } else {
                                RegisterOperandAccess::Use
                            }
                })
            && instruction.implicit_uses.is_empty()
            && instruction.implicit_defs.is_empty()
            && instruction.clobbers.is_empty()
            && instruction.provenance.edges_slice().is_empty()
            && (self.memory.is_empty() || self.memory.binary_search(&instruction.id).is_err())
    }
    fn single(&self, register: VirtualRegisterId) -> bool {
        let register_index = register.0 as usize;
        self.uses.get(register_index) == Some(&1)
            && self.defs[register_index] == 1
            && !self.pinned[register_index]
    }
    fn stable(&self, register: VirtualRegisterId, start: usize, end: usize) -> bool {
        self.definition(register, end).is_none_or(|def| def < start)
    }
    fn shift_source(
        &self,
        virtual_register_id: VirtualRegisterId,
        before: usize,
    ) -> Option<(VirtualRegisterId, ShiftDirection, u8, usize, Option<usize>)> {
        if !self.single(virtual_register_id) {
            return None;
        }
        let mut position = self.definition(virtual_register_id, before)?;
        if !self.row(position, 2) {
            return None;
        }
        let mut normalization = None;
        if matches!(
            self.instructions[position].kind,
            SelectedInstructionKind::ZeroExtendU32 | SelectedInstructionKind::SignExtendI32
        ) {
            normalization = Some(position);
            let raw = self.instructions[position].operands[0].virtual_register;
            if !self.single(raw) {
                return None;
            }
            position = self.definition(raw, position)?;
            if !self.row(position, 2) {
                return None;
            }
        }
        let (direction, shift) =
            if let SelectedInstructionKind::ExtractBitsU64 { shift, width: 32 } =
                self.instructions[position].kind
            {
                (ShiftDirection::RightUnsigned, shift)
            } else {
                immediate_shift_kind(self.instructions[position].kind)?
            };
        Some((
            self.instructions[position].operands[0].virtual_register,
            direction,
            shift,
            position,
            normalization,
        ))
    }
    fn word_direction(
        &self,
        virtual_register_id: VirtualRegisterId,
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
        let kind = self.instructions[self.definition(virtual_register_id, before)?].kind;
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
        let mut merged = self.instructions[end].provenance.clone();
        for &removed_index in fold.removed.iter().flatten() {
            let prov = &self.instructions[removed_index].provenance;
            let has_work = !prov.work_slice().is_empty();
            let has_obl = prov.has_any_obligations();
            if has_work || has_obl {
                let blocked = (removed_index + 1..end).any(|between_index| {
                    if self.deleted[between_index] || fold.removed.contains(&Some(between_index)) {
                        return false;
                    }
                    let mid = &self.instructions[between_index];
                    mid.kind.is_call_or_barrier()
                        || mid.kind.effect().may_trap
                        || mid.provenance.has_any_obligations()
                        || (has_obl && !mid.provenance.work_slice().is_empty())
                });
                if blocked {
                    return false;
                }
            }
            merge_provenance_into(&mut merged, prov.clone());
        }
        merged.work_settles_only_claimed_sites()
    }
    pub fn test(&self, end: usize) -> Option<(WordFold, bool)> {
        use SelectedInstructionKind as K;
        let cmp = &self.instructions[end];
        let [tested] = cmp.operands.as_slice() else {
            return None;
        };
        if tested.access != RegisterOperandAccess::Use
            || tested.class != self.class
            || tested.fixed_view.is_some()
            || tested.tied_to.is_some()
            || tested.early_clobber
            || !cmp.implicit_uses.is_empty()
            || !self.single(tested.virtual_register)
            || (!self.memory.is_empty() && self.memory.binary_search(&cmp.id).is_ok())
        {
            return None;
        }
        let def_index = self.definition(tested.virtual_register, end)?;
        if !self.row(def_index, 3) {
            return None;
        }
        let producer = &self.instructions[def_index];
        let (shift_kind, shift, narrow) = shifted_and(producer.kind)?;
        let lhs = producer.operands[0].virtual_register;
        let rhs = producer.operands[1].virtual_register;
        if !self.stable(lhs, def_index, end) || !self.stable(rhs, def_index, end) {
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
                removed: [Some(def_index), None, None],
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
            || !cmp.implicit_uses.is_empty()
            || cmp.operands.iter().any(|operand| {
                operand.class != self.class
                    || operand.access != RegisterOperandAccess::Use
                    || operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || operand.early_clobber
            })
        {
            return None;
        }
        let (raw, dir, shift, producer, normalization) =
            self.shift_source(rhs.virtual_register, end)?;

        let left_def = self.definition(lhs.virtual_register, end)?;
        let norm = if let Some(norm_index) = normalization {
            self.instructions[norm_index].kind
        } else if matches!(
            self.instructions[producer].kind,
            K::ExtractBitsU64 { width: 32, .. }
        ) {
            K::ZeroExtendU32
        } else {
            return None;
        };
        let dir = self.word_direction(raw, dir, shift, producer)?;
        if self.instructions[left_def].kind != norm || !self.stable(raw, producer, end) {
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
        let instruction = &self.instructions[alu];
        let first_operand = instruction.operands[0].virtual_register;
        let second_operand = instruction.operands[1].virtual_register;
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only low-word ring operations distribute over truncation.
        let operation = match instruction.kind {
            K::WrappingAddI64 | K::ExactAddI64 { .. } | K::AddShiftedLeftI64 { .. } => {
                ShiftedAluOp::Add
            }
            K::WrappingSubtractI64 | K::ExactSubtractI64 { .. } => ShiftedAluOp::Subtract,
            K::BitwiseAndI64 => ShiftedAluOp::BitwiseAnd,
            K::BitwiseOrI64 => ShiftedAluOp::BitwiseOr,
            K::BitwiseXorI64 => ShiftedAluOp::BitwiseXor,
            K::ShiftedAluI64 { op: shifted_op, .. } => shifted_op,
            _ => return None,
        };
        let fused = if let K::ShiftedAluI64 {
            shift_kind, shift, ..
        } = instruction.kind
        {
            Some((shift_kind, shift))
        } else if let K::AddShiftedLeftI64 { shift } = instruction.kind {
            Some((ShiftDirection::Left, shift))
        } else {
            None
        };
        for (lhs, other) in [
            (first_operand, second_operand),
            (second_operand, first_operand),
        ] {
            if lhs == second_operand
                && first_operand != second_operand
                && (fused.is_some() || operation == ShiftedAluOp::Subtract)
            {
                break;
            }
            let (rhs, dir, shift, source_position, extras) = if let Some((dir, shift)) = fused {
                (other, dir, shift, alu, [None, None])
            } else if let Some((rhs, dir, shift, shift_position, norm)) =
                self.shift_source(other, alu)
            {
                (
                    rhs,
                    dir,
                    shift,
                    shift_position,
                    [Some(shift_position), norm],
                )
            } else {
                continue;
            };
            if let Some(dir) = self.word_direction(rhs, dir, shift, source_position)
                && self.stable(rhs, source_position, end)
                && self.stable(lhs, alu, end)
            {
                let removed = [Some(alu), extras[0], extras[1]];
                return Some(WordFold {
                    kind: K::ShiftedAluI32 {
                        op: operation,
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

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use register_model::{RegisterClassId, RegisterConstraintKey};
    use selected_instructions::{SelectedInstructionProvenance, SelectedOperand};
    use semantic_vocabulary::{MachineId, ObligationId, OperationId};

    #[test]
    fn word_folder_guards_inlined_obligations_traps_unclaimed_work_and_fixed_test() {
        let mut facts = selected_instructions::SelectedPayloads::default();
        let gpr = RegisterClassId(0);
        let key = RegisterConstraintKey::instruction(1);
        let mk_op = |operand, reg, access, fixed_view| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: gpr,
            fixed_view,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id, kind, operands, provenance| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance,
        };
        let op_id = OperationId::new(1).unwrap();
        let mut work_prov = SelectedInstructionProvenance::default();
        work_prov.extend_operations([op_id]);
        work_prov.push_work(WorkSettlement {
            site: PsiProvenance::Operation(op_id),
            units: 1,
        });
        let mut inlined_obl_prov = SelectedInstructionProvenance::default();
        inlined_obl_prov
            .push_inlined_obligation(MachineId::new(2).unwrap(), ObligationId::new(1).unwrap());

        let build_insts = |mid_prov: SelectedInstructionProvenance,
                           mid_kind: SelectedInstructionKind,
                           prod_prov: SelectedInstructionProvenance,
                           fixed_test: bool| {
            vec![
                mk_inst(
                    1,
                    SelectedInstructionKind::ShiftedAluI64 {
                        op: ShiftedAluOp::BitwiseAnd,
                        shift_kind: ShiftDirection::Left,
                        shift: 1,
                    },
                    vec![
                        mk_op(0, 0, RegisterOperandAccess::Use, None),
                        mk_op(1, 1, RegisterOperandAccess::Use, None),
                        mk_op(2, 2, RegisterOperandAccess::Def, None),
                    ]
                    .into(),
                    prod_prov,
                ),
                mk_inst(2, mid_kind, Default::default(), mid_prov),
                mk_inst(
                    3,
                    SelectedInstructionKind::CompareI64Zero,
                    vec![mk_op(
                        0,
                        2,
                        RegisterOperandAccess::Use,
                        fixed_test.then_some(register_model::RegisterViewId(0)),
                    )]
                    .into(),
                    SelectedInstructionProvenance::default(),
                ),
            ]
        };

        let check = |insts: &[SelectedInstruction]| {
            let deleted = vec![false; insts.len()];
            let defs = vec![1u32; 4];
            let uses = vec![1u32; 4];
            let pinned = vec![false; 4];
            let folder = WordFolder {
                instructions: insts,
                deleted: &deleted,
                defs: &defs,
                uses: &uses,
                pinned: &pinned,
                memory: &[],
                class: gpr,
            };
            folder.test(2).is_some_and(|(f, _)| folder.can_move(&f, 2))
        };

        // Positive twin: clean CopyI64 between producer and test allows folding.
        let pos = build_insts(
            SelectedInstructionProvenance::default(),
            SelectedInstructionKind::CopyI64,
            work_prov.clone(),
            false,
        );
        assert!(check(&pos), "clean shifted-word test fold should succeed");

        // Negative twin 1: moving work across an intervening inlined_obligations barrier.
        let neg_obl_barrier = build_insts(
            inlined_obl_prov.clone(),
            SelectedInstructionKind::CopyI64,
            work_prov.clone(),
            false,
        );
        assert!(
            !check(&neg_obl_barrier),
            "must not move producer work across an intervening inlined_obligations barrier"
        );

        // Negative twin 2: moving inlined_obligations across a may-trap instruction (ExactRemainderI64).
        let neg_trap = build_insts(
            SelectedInstructionProvenance::default(),
            SelectedInstructionKind::ExactRemainderI64 {
                obligation: ObligationId::new(1).unwrap(),
                accepted_fact: facts
                    .exact_facts
                    .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32])),
            },
            inlined_obl_prov,
            false,
        );
        assert!(
            !check(&neg_trap),
            "must not move producer inlined_obligations across a trapping ExactRemainderI64"
        );

        // Negative twin 3: unclaimed work settlement site on producer.
        let mut unclaimed_work = SelectedInstructionProvenance::default();
        unclaimed_work.push_work(WorkSettlement {
            site: PsiProvenance::Operation(op_id),
            units: 1,
        });
        let neg_unclaimed = build_insts(
            SelectedInstructionProvenance::default(),
            SelectedInstructionKind::CopyI64,
            unclaimed_work,
            false,
        );
        assert!(
            !check(&neg_unclaimed),
            "must not merge producer with unclaimed work settlement site"
        );

        // Negative twin 4: CompareI64Zero with fixed_view operand must not fold in test().
        let neg_fixed = build_insts(
            SelectedInstructionProvenance::default(),
            SelectedInstructionKind::CopyI64,
            SelectedInstructionProvenance::default(),
            true,
        );
        assert!(
            !check(&neg_fixed),
            "CompareI64Zero with fixed_view operand must not fold in WordFolder::test"
        );

        // Negative twin 5: CompareI64Zero with early_clobber operand must not fold in test().
        let mut neg_early_clobber = build_insts(
            SelectedInstructionProvenance::default(),
            SelectedInstructionKind::CopyI64,
            SelectedInstructionProvenance::default(),
            false,
        );
        neg_early_clobber[2].operands[0].early_clobber = true;
        assert!(
            !check(&neg_early_clobber),
            "CompareI64Zero with early_clobber operand must not fold in WordFolder::test"
        );
    }
}
