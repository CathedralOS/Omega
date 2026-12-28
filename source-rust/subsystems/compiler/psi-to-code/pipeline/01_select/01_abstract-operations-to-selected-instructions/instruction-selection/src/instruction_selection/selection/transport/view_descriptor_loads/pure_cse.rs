// Pure SSA expression CSE, scoped expression map, and exact-arithmetic provenance
// preservation for `view_descriptor_loads`. Mirrors Omega `view_descriptor_loads/hoist/hoist_and_pure_cse.omg`.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum PureExpr {
    // Dominator-tree pure integer/address expressions (cleared at calls/clobbers):
    AddI64(VirtualRegisterId, VirtualRegisterId),
    AddShiftedLeftI64(VirtualRegisterId, VirtualRegisterId, u8),
    ShiftedAluI64(
        selected_instructions::ShiftedAluOp,
        selected_instructions::ShiftDirection,
        VirtualRegisterId,
        VirtualRegisterId,
        u8,
    ),
    MultiplyAddI64(VirtualRegisterId, VirtualRegisterId, VirtualRegisterId),
    AddI64Imm(VirtualRegisterId, u64),
    SubI64(VirtualRegisterId, VirtualRegisterId),
    SubI64Imm(VirtualRegisterId, u64),
    MulI64(VirtualRegisterId, VirtualRegisterId),
    ShlImm(VirtualRegisterId, u8),
    ShrUImm(VirtualRegisterId, u8),
    ShrIImm(VirtualRegisterId, u8),
    RorImm(VirtualRegisterId, u8),
    BitAnd(VirtualRegisterId, VirtualRegisterId),
    BitOr(VirtualRegisterId, VirtualRegisterId),
    BitXor(VirtualRegisterId, VirtualRegisterId),
    BitAndMask(VirtualRegisterId, u8),
    BitAndImm(VirtualRegisterId, u64),
    BitOrImm(VirtualRegisterId, u64),
    BitXorImm(VirtualRegisterId, u64),
    ZeroExtendU8(VirtualRegisterId),
    ZeroExtendU16(VirtualRegisterId),
    ZeroExtendU32(VirtualRegisterId),
    SignExtendI8(VirtualRegisterId),
    SignExtendI16(VirtualRegisterId),
    SignExtendI32(VirtualRegisterId),
    // Same-block-only pure expressions (never extend constant live ranges across blocks):
    MaterializeI64(u64),
    PackedFromGpr64ZeroExtend(VirtualRegisterId),
    BitsToFloat64(VirtualRegisterId),
    BitsToFloat32(VirtualRegisterId),
    MaterializeScalarFloatImm(u8, u64),
}

impl PureExpr {
    fn is_same_block_only(self) -> bool {
        matches!(
            self,
            Self::MaterializeI64(_)
                | Self::PackedFromGpr64ZeroExtend(_)
                | Self::BitsToFloat64(_)
                | Self::BitsToFloat32(_)
                | Self::MaterializeScalarFloatImm(_, _)
        )
    }
}

#[inline]
fn hash_pure_expr(expression: PureExpr) -> usize {
    let (tag, word_a, word_b): (u64, u64, u64) = match expression {
        PureExpr::AddI64(lhs, rhs) => (1, u64::from(lhs.0), u64::from(rhs.0)),
        PureExpr::AddShiftedLeftI64(base, index, shift) => (
            2,
            u64::from(base.0) | (u64::from(index.0) << 32),
            u64::from(shift),
        ),
        PureExpr::ShiftedAluI64(op, direction, lhs, rhs, shift) => {
            let op_code: u64 = match op {
                selected_instructions::ShiftedAluOp::Add => 0,
                selected_instructions::ShiftedAluOp::Subtract => 1,
                selected_instructions::ShiftedAluOp::BitwiseAnd => 2,
                selected_instructions::ShiftedAluOp::BitwiseOr => 3,
                selected_instructions::ShiftedAluOp::BitwiseXor => 4,
            };
            let dir_code: u64 = match direction {
                selected_instructions::ShiftDirection::Left => 0,
                selected_instructions::ShiftDirection::RightUnsigned => 1,
                selected_instructions::ShiftDirection::RightSigned => 2,
            };
            (
                3 | (op_code << 8) | (dir_code << 16) | (u64::from(shift) << 24),
                u64::from(lhs.0),
                u64::from(rhs.0),
            )
        }
        PureExpr::MultiplyAddI64(lhs, rhs, addend) => (
            4,
            u64::from(lhs.0) | (u64::from(rhs.0) << 32),
            u64::from(addend.0),
        ),
        PureExpr::AddI64Imm(source, immediate) => (5, u64::from(source.0), immediate),
        PureExpr::SubI64(lhs, rhs) => (6, u64::from(lhs.0), u64::from(rhs.0)),
        PureExpr::SubI64Imm(source, immediate) => (7, u64::from(source.0), immediate),
        PureExpr::MulI64(lhs, rhs) => (8, u64::from(lhs.0), u64::from(rhs.0)),
        PureExpr::ShlImm(source, shift) => (9, u64::from(source.0), u64::from(shift)),
        PureExpr::ShrUImm(source, shift) => (10, u64::from(source.0), u64::from(shift)),
        PureExpr::ShrIImm(source, shift) => (11, u64::from(source.0), u64::from(shift)),
        PureExpr::RorImm(source, shift) => (12, u64::from(source.0), u64::from(shift)),
        PureExpr::BitAnd(lhs, rhs) => (13, u64::from(lhs.0), u64::from(rhs.0)),
        PureExpr::BitOr(lhs, rhs) => (14, u64::from(lhs.0), u64::from(rhs.0)),
        PureExpr::BitXor(lhs, rhs) => (15, u64::from(lhs.0), u64::from(rhs.0)),
        PureExpr::BitAndMask(source, width) => (16, u64::from(source.0), u64::from(width)),
        PureExpr::BitAndImm(source, immediate) => (17, u64::from(source.0), immediate),
        PureExpr::BitOrImm(source, immediate) => (18, u64::from(source.0), immediate),
        PureExpr::BitXorImm(source, immediate) => (19, u64::from(source.0), immediate),
        PureExpr::ZeroExtendU8(source) => (20, u64::from(source.0), 0),
        PureExpr::ZeroExtendU16(source) => (21, u64::from(source.0), 0),
        PureExpr::ZeroExtendU32(source) => (22, u64::from(source.0), 0),
        PureExpr::SignExtendI8(source) => (23, u64::from(source.0), 0),
        PureExpr::SignExtendI16(source) => (24, u64::from(source.0), 0),
        PureExpr::SignExtendI32(source) => (25, u64::from(source.0), 0),
        PureExpr::MaterializeI64(immediate) => (26, immediate, 0),
        PureExpr::PackedFromGpr64ZeroExtend(source) => (27, u64::from(source.0), 0),
        PureExpr::BitsToFloat64(source) => (28, u64::from(source.0), 0),
        PureExpr::BitsToFloat32(source) => (29, u64::from(source.0), 0),
        PureExpr::MaterializeScalarFloatImm(format_tag, bits) => (30, u64::from(format_tag), bits),
    };
    let mut hash = tag.wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ word_a.wrapping_mul(0xbf58_476d_1ce4_e5b9)
        ^ word_b.wrapping_mul(0x94d0_49bb_1331_11eb);
    hash ^= hash >> 30;
    hash = hash.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    (hash ^ (hash >> 31)) as usize
}

impl ScopedPureExprMap {
    const INLINE_LIMIT: usize = 16;

    pub(super) fn is_empty(&self) -> bool {
        self.entries.len() == self.active_start
    }

    pub(super) fn checkpoint(&self) -> (usize, usize) {
        (self.entries.len(), self.active_start)
    }

    pub(super) fn clear_scope(&mut self) {
        self.active_start = self.entries.len();
        self.slots.clear();
        self.active_unique_count = 0;
    }

    fn clear_all(&mut self) {
        self.entries.clear();
        self.active_start = 0;
        self.slots.clear();
        self.active_unique_count = 0;
    }

    fn rebuild_slots(&mut self) {
        let active_len = self.entries.len() - self.active_start;
        let capacity = (active_len * 2).next_power_of_two().max(32);
        self.slots.clear();
        self.slots.resize(capacity, u32::MAX);
        self.active_unique_count = 0;
        let mask = capacity - 1;
        for entry_index in self.active_start..self.entries.len() {
            let expr = self.entries[entry_index].0;
            let mut pos = hash_pure_expr(expr) & mask;
            loop {
                let existing = self.slots[pos];
                if existing == u32::MAX {
                    self.slots[pos] = entry_index as u32;
                    self.active_unique_count += 1;
                    break;
                }
                if self.entries[existing as usize].0 == expr {
                    break;
                }
                pos = (pos + 1) & mask;
            }
        }
    }

    pub(super) fn find(&mut self, expression: PureExpr) -> Option<VirtualRegisterId> {
        let active_len = self.entries.len() - self.active_start;
        if active_len == 0 {
            return None;
        }
        if self.slots.is_empty() {
            if active_len <= Self::INLINE_LIMIT {
                return self.entries[self.active_start..]
                    .iter()
                    .find(|&&(key, _)| key == expression)
                    .map(|&(_, reg)| reg);
            }
            self.rebuild_slots();
        }
        let mask = self.slots.len() - 1;
        let mut pos = hash_pure_expr(expression) & mask;
        while self.slots[pos] != u32::MAX {
            let entry_index = self.slots[pos] as usize;
            if self.entries[entry_index].0 == expression {
                return Some(self.entries[entry_index].1);
            }
            pos = (pos + 1) & mask;
        }
        None
    }

    pub(super) fn push(&mut self, expression: PureExpr, virtual_register_id: VirtualRegisterId) {
        let entry_index = self.entries.len();
        self.entries.push((expression, virtual_register_id));
        if self.slots.is_empty() {
            if self.entries.len() - self.active_start > Self::INLINE_LIMIT {
                self.rebuild_slots();
            }
            return;
        }
        if (self.active_unique_count + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots();
            return;
        }
        let mask = self.slots.len() - 1;
        let mut pos = hash_pure_expr(expression) & mask;
        loop {
            let existing = self.slots[pos];
            if existing == u32::MAX {
                self.slots[pos] = entry_index as u32;
                self.active_unique_count += 1;
                return;
            }
            if self.entries[existing as usize].0 == expression {
                return;
            }
            pos = (pos + 1) & mask;
        }
    }

    fn remove_slot_if_matching(&mut self, expression: PureExpr, target_index: u32) {
        let mask = self.slots.len() - 1;
        let mut pos = hash_pure_expr(expression) & mask;
        while self.slots[pos] != u32::MAX {
            if self.slots[pos] == target_index {
                self.active_unique_count -= 1;
                let mut hole = pos;
                let mut next = (hole + 1) & mask;
                while self.slots[next] != u32::MAX {
                    let moved_index = self.slots[next];
                    let ideal = hash_pure_expr(self.entries[moved_index as usize].0) & mask;
                    let should_move = if hole < next {
                        ideal <= hole || ideal > next
                    } else {
                        ideal <= hole && ideal > next
                    };
                    if should_move {
                        self.slots[hole] = moved_index;
                        hole = next;
                    }
                    next = (next + 1) & mask;
                }
                self.slots[hole] = u32::MAX;
                return;
            }
            if self.entries[self.slots[pos] as usize].0 == expression {
                return;
            }
            pos = (pos + 1) & mask;
        }
    }

    pub(super) fn restore_scope(&mut self, saved: (usize, usize)) {
        let (saved_len, saved_active_start) = saved;
        if self.active_start == saved_active_start {
            if self.slots.is_empty() {
                self.entries.truncate(saved_len);
            } else {
                while self.entries.len() > saved_len {
                    let popped_index = (self.entries.len() - 1) as u32;
                    let (expression, _) = self.entries.pop().expect("active entry");
                    self.remove_slot_if_matching(expression, popped_index);
                }
            }
        } else {
            self.entries.truncate(saved_len);
            self.active_start = saved_active_start;
            self.slots.clear();
            self.active_unique_count = 0;
        }
    }
}

pub(super) fn integer_value_u64_bits(value: semantic_vocabulary::IntegerValue) -> Option<u64> {
    match value {
        semantic_vocabulary::IntegerValue::Unsigned(v) => u64::try_from(v).ok(),
        semantic_vocabulary::IntegerValue::Signed(v) => i64::try_from(v).ok().map(|s| s as u64),
    }
}

fn pure_expr_of(
    instruction: &SelectedInstruction,
    usage: &RegisterUsage,
    virtual_registers: &[PureCseVregSlot],
) -> Option<(PureExpr, VirtualRegisterId)> {
    if !instruction.implicit_defs.is_empty() || !instruction.implicit_uses.is_empty() {
        return None;
    }
    let ordered =
        |a: VirtualRegisterId, b: VirtualRegisterId| -> (VirtualRegisterId, VirtualRegisterId) {
            if a <= b { (a, b) } else { (b, a) }
        };
    let resolve = |op: &SelectedOperand| -> Option<VirtualRegisterId> {
        if op.access == RegisterOperandAccess::Use
            && op.fixed_view.is_none()
            && op.tied_to.is_none()
            && !op.early_clobber
        {
            let reg = resolve_vreg_substitution(op.virtual_register, virtual_registers);
            if usage.is_ssa_value(reg) || usage.is_edge_only_parameter(reg) {
                Some(reg)
            } else {
                None
            }
        } else {
            None
        }
    };
    let def = |op: &SelectedOperand| -> Option<VirtualRegisterId> {
        if op.access == RegisterOperandAccess::Def
            && op.fixed_view.is_none()
            && op.tied_to.is_none()
            && !op.early_clobber
        {
            Some(op.virtual_register)
        } else {
            None
        }
    };

    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match instruction.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            if instruction.operands.len() != 1 {
                return None;
            }
            let destination = def(&instruction.operands[0])?;
            let bits = integer_value_u64_bits(value)?;
            Some((PureExpr::MaterializeI64(bits), destination))
        }
        SelectedInstructionKind::MaterializeScalarFloatImmediate { format, bits } => {
            if instruction.operands.len() != 1 {
                return None;
            }
            let destination = def(&instruction.operands[0])?;
            let fmt_tag = match format {
                semantic_vocabulary::IeeeFloatFormat::Binary32 => 0,
                semantic_vocabulary::IeeeFloatFormat::Binary64 => 1,
            };
            Some((
                PureExpr::MaterializeScalarFloatImm(fmt_tag, bits),
                destination,
            ))
        }
        SelectedInstructionKind::PackedFromGpr64ZeroExtend => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::PackedFromGpr64ZeroExtend(source), destination))
        }
        SelectedInstructionKind::BitsToFloat64 => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::BitsToFloat64(source), destination))
        }
        SelectedInstructionKind::BitsToFloat32 => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::BitsToFloat32(source), destination))
        }
        SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::ByteViewAddress => {
            if instruction.operands.len() != 3 {
                return None;
            }
            let a = resolve(&instruction.operands[0])?;
            let b = resolve(&instruction.operands[1])?;
            let destination = def(&instruction.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::AddI64(lo, hi), destination))
        }
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            let bits = integer_value_u64_bits(immediate)?;
            Some((PureExpr::AddI64Imm(source, bits), destination))
        }
        SelectedInstructionKind::AddressOffset { byte_offset } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((
                PureExpr::AddI64Imm(source, u64::from(byte_offset)),
                destination,
            ))
        }
        SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::WrappingSubtractI64 => {
            if instruction.operands.len() != 3 {
                return None;
            }
            let a = resolve(&instruction.operands[0])?;
            let b = resolve(&instruction.operands[1])?;
            let destination = def(&instruction.operands[2])?;
            Some((PureExpr::SubI64(a, b), destination))
        }
        SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
        | SelectedInstructionKind::WrappingSubtractI64Immediate { immediate } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            let bits = integer_value_u64_bits(immediate)?;
            Some((PureExpr::SubI64Imm(source, bits), destination))
        }
        SelectedInstructionKind::ExactMultiplyI64 { .. }
        | SelectedInstructionKind::WrappingMultiplyI64 => {
            if instruction.operands.len() != 3 {
                return None;
            }
            let a = resolve(&instruction.operands[0])?;
            let b = resolve(&instruction.operands[1])?;
            let destination = def(&instruction.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::MulI64(lo, hi), destination))
        }
        SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::ShlImm(source, shift), destination))
        }
        SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
            if instruction.operands.len() != 3 {
                return None;
            }
            let base = resolve(&instruction.operands[0])?;
            let index = resolve(&instruction.operands[1])?;
            let destination = def(&instruction.operands[2])?;
            Some((PureExpr::AddShiftedLeftI64(base, index, shift), destination))
        }
        SelectedInstructionKind::ShiftedAluI64 {
            op,
            shift_kind,
            shift,
        } => {
            if instruction.operands.len() != 3 {
                return None;
            }
            let left_operand = resolve(&instruction.operands[0])?;
            let right_operand = resolve(&instruction.operands[1])?;
            let destination = def(&instruction.operands[2])?;
            Some((
                PureExpr::ShiftedAluI64(op, shift_kind, left_operand, right_operand, shift),
                destination,
            ))
        }
        SelectedInstructionKind::MultiplyAddI64 => {
            if instruction.operands.len() != 4 {
                return None;
            }
            let left_operand = resolve(&instruction.operands[0])?;
            let right_operand = resolve(&instruction.operands[1])?;
            let addend = resolve(&instruction.operands[2])?;
            let destination = def(&instruction.operands[3])?;
            let (lo, hi) = ordered(left_operand, right_operand);
            Some((PureExpr::MultiplyAddI64(lo, hi, addend), destination))
        }
        SelectedInstructionKind::ShiftRightU64Immediate { shift } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::ShrUImm(source, shift), destination))
        }
        SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::ShrIImm(source, shift), destination))
        }
        SelectedInstructionKind::RotateRightI64Immediate { shift } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::RorImm(source, shift), destination))
        }
        SelectedInstructionKind::BitwiseAndI64 => {
            if instruction.operands.len() != 3 {
                return None;
            }
            let a = resolve(&instruction.operands[0])?;
            let b = resolve(&instruction.operands[1])?;
            let destination = def(&instruction.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitAnd(lo, hi), destination))
        }
        SelectedInstructionKind::BitwiseOrI64 => {
            if instruction.operands.len() != 3 {
                return None;
            }
            let a = resolve(&instruction.operands[0])?;
            let b = resolve(&instruction.operands[1])?;
            let destination = def(&instruction.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitOr(lo, hi), destination))
        }
        SelectedInstructionKind::BitwiseXorI64 => {
            if instruction.operands.len() != 3 {
                return None;
            }
            let a = resolve(&instruction.operands[0])?;
            let b = resolve(&instruction.operands[1])?;
            let destination = def(&instruction.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitXor(lo, hi), destination))
        }
        SelectedInstructionKind::BitwiseAndI64Mask { width } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::BitAndMask(source, width), destination))
        }
        SelectedInstructionKind::BitwiseAndI64Immediate { mask } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::BitAndImm(source, mask), destination))
        }
        SelectedInstructionKind::BitwiseOrI64Immediate { mask } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::BitOrImm(source, mask), destination))
        }
        SelectedInstructionKind::BitwiseXorI64Immediate { mask } => {
            if instruction.operands.len() != 2 {
                return None;
            }
            let source = resolve(&instruction.operands[0])?;
            let destination = def(&instruction.operands[1])?;
            Some((PureExpr::BitXorImm(source, mask), destination))
        }
        SelectedInstructionKind::ZeroExtendU8 => {
            if instruction.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU8(resolve(&instruction.operands[0])?),
                def(&instruction.operands[1])?,
            ))
        }
        SelectedInstructionKind::ZeroExtendU16 => {
            if instruction.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU16(resolve(&instruction.operands[0])?),
                def(&instruction.operands[1])?,
            ))
        }
        SelectedInstructionKind::ZeroExtendU32 => {
            if instruction.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU32(resolve(&instruction.operands[0])?),
                def(&instruction.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI8 => {
            if instruction.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI8(resolve(&instruction.operands[0])?),
                def(&instruction.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI16 => {
            if instruction.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI16(resolve(&instruction.operands[0])?),
                def(&instruction.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI32 => {
            if instruction.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI32(resolve(&instruction.operands[0])?),
                def(&instruction.operands[1])?,
            ))
        }
        _ => None,
    }
}

pub(super) fn is_cse_call_barrier(instruction: &SelectedInstruction) -> bool {
    instruction.kind.call_target().is_some()
        || matches!(
            instruction.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
                | SelectedInstructionKind::HostedWriteByteI32 { .. }
                | SelectedInstructionKind::HostedExitProcessI32
        )
        || instruction.clobbers.len() > 2
}

fn is_pure_expr_candidate_kind(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
            | SelectedInstructionKind::PackedFromGpr64ZeroExtend
            | SelectedInstructionKind::BitsToFloat64
            | SelectedInstructionKind::BitsToFloat32
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::ByteViewAddress
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::AddressOffset { .. }
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            | SelectedInstructionKind::WrappingSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
            | SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
            | SelectedInstructionKind::AddShiftedLeftI64 { .. }
            | SelectedInstructionKind::ShiftedAluI64 { .. }
            | SelectedInstructionKind::MultiplyAddI64
            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | SelectedInstructionKind::RotateRightI64Immediate { .. }
            | SelectedInstructionKind::BitwiseAndI64
            | SelectedInstructionKind::BitwiseOrI64
            | SelectedInstructionKind::BitwiseXorI64
            | SelectedInstructionKind::BitwiseAndI64Mask { .. }
            | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
            | SelectedInstructionKind::BitwiseOrI64Immediate { .. }
            | SelectedInstructionKind::BitwiseXorI64Immediate { .. }
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::SignExtendI8
            | SelectedInstructionKind::SignExtendI16
            | SelectedInstructionKind::SignExtendI32
    )
}

const CSE_BLOCK_HAS_CALL: u8 = 1 << 0;
const CSE_BLOCK_VISITED: u8 = 1 << 1;

pub(super) struct PureCseCfg<'a> {
    pub(super) shared_cfg: &'a mut Option<CfgDominators>,
    pub(super) reusable_cfg: &'a mut Option<CfgDominators>,
    pub(super) cfg_scratch: &'a mut CfgDomScratch,
}

/// Reuse identical pure SSA expressions across call-free regions in the
/// dominator tree (for arithmetic/addressing), within each call-free block
/// segment (for constants and scalar-float conversions), and—when the target
/// provides callee-saved FP registers—for repeated scalar-float constants
/// across ordinary calls within the same block.
#[cfg(test)]
pub(super) fn reuse_pure_expressions(
    function: &mut SelectedFunction,
    callee_saved_fp_regs: usize,
    shared_cfg: &mut Option<CfgDominators>,
    index_pool: &mut CleanupIndexPool,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
) -> bool {
    let mut reusable_cfg = None;
    let mut cfg_scratch = CfgDomScratch::default();
    PureCseScratch::default().reuse_pure_expressions(
        function,
        callee_saved_fp_regs,
        PureCseCfg {
            shared_cfg,
            reusable_cfg: &mut reusable_cfg,
            cfg_scratch: &mut cfg_scratch,
        },
        index_pool,
        foreign_call_ops,
    )
}

impl PureCseScratch {
    pub(super) fn reuse_pure_expressions(
        &mut self,
        function: &mut SelectedFunction,
        callee_saved_fp_regs: usize,
        cfg_state: PureCseCfg<'_>,
        index_pool: &mut CleanupIndexPool,
        foreign_call_ops: &[semantic_vocabulary::OperationId],
    ) -> bool {
        let scratch = self;
        let PureCseCfg {
            shared_cfg,
            reusable_cfg,
            cfg_scratch,
        } = cfg_state;
        let vreg_count = function.virtual_registers.len();
        if vreg_count == 0 || function.blocks.is_empty() {
            return false;
        }

        let mut pure_expr_candidates = 0u8;
        'count_pure: for block in &function.blocks {
            for inst in &block.instructions {
                if is_pure_expr_candidate_kind(inst.kind) {
                    pure_expr_candidates += 1;
                    if pure_expr_candidates >= 2 {
                        break 'count_pure;
                    }
                }
            }
        }
        if pure_expr_candidates < 2 {
            return false;
        }

        let mut indexes = index_pool.take_or_rebuild(function);
        let _ = indexes.origin_index(function);
        let cfg = shared_cfg.get_or_insert_with(|| {
            CfgDominators::compute_with_scratch(function, reusable_cfg.take(), cfg_scratch)
        });

        let block_count = function.blocks.len();
        let blocks = &mut scratch.work.blocks;
        blocks.clear();
        blocks.reserve(block_count);
        let mut any_block_has_call = false;
        for block in &function.blocks {
            let has_call = block.instructions.iter().any(is_cse_call_barrier);
            any_block_has_call |= has_call;
            blocks.push(PureCseBlockSlot {
                flags: if has_call { CSE_BLOCK_HAS_CALL } else { 0 },
                reach_mark: 0,
                reach_stack_entry: 0,
                merged_term_prov: None,
            });
        }
        scratch.work.reach_epoch = 0;

        scratch.work.vregs.clear();
        scratch.work.deleted.clear();
        let mut any_reused = false;
        let max_cross_call_fp_consts = if callee_saved_fp_regs >= 10 {
            3
        } else if callee_saved_fp_regs > 0 {
            2
        } else {
            0
        };

        fn is_call_free_from_idom(parent: usize, child: usize, ctx: &mut CseContext<'_>) -> bool {
            if !ctx.any_block_has_call {
                return true;
            }
            let child_preds = ctx.cfg.preds(child);
            if child_preds.len() == 1 && child_preds[0] as usize == parent {
                return true;
            }
            // Walk backwards from `child`'s predecessors to `parent`; if any
            // intermediate block on any path from `parent` to `child` (including
            // loop backedges into `child`) contains a call, do not keep expressions
            // from `parent` live across that call into `child`.
            ctx.work.reach_epoch = ctx.work.reach_epoch.wrapping_add(1);
            if ctx.work.reach_epoch == 0 {
                for slot in &mut ctx.work.blocks {
                    slot.reach_mark = 0;
                }
                ctx.work.reach_epoch = 1;
            }
            let epoch = ctx.work.reach_epoch;
            ctx.work.blocks[parent].reach_mark = epoch;
            let mut reach_stack_len = 0usize;
            for &p_u32 in child_preds {
                let p = p_u32 as usize;
                if ctx.work.blocks[p].reach_mark != epoch {
                    ctx.work.blocks[p].reach_mark = epoch;
                    ctx.work.blocks[reach_stack_len].reach_stack_entry = p_u32;
                    reach_stack_len += 1;
                }
            }
            while reach_stack_len > 0 {
                reach_stack_len -= 1;
                let b = ctx.work.blocks[reach_stack_len].reach_stack_entry as usize;
                if ctx.work.blocks[b].flags & CSE_BLOCK_HAS_CALL != 0 {
                    return false;
                }
                for &p_u32 in ctx.cfg.preds(b) {
                    let p = p_u32 as usize;
                    if ctx.work.blocks[p].reach_mark != epoch {
                        ctx.work.blocks[p].reach_mark = epoch;
                        ctx.work.blocks[reach_stack_len].reach_stack_entry = p_u32;
                        reach_stack_len += 1;
                    }
                }
            }
            true
        }

        fn scan_block(
            block_idx: usize,
            ctx: &mut CseContext<'_>,
            dom_exprs: &mut ScopedPureExprMap,
        ) {
            ctx.work.local_exprs.clear_all();
            if ctx.max_cross_call_fp_consts > 0 {
                ctx.work.imm64_epoch = ctx.work.imm64_epoch.wrapping_add(1);
                if ctx.work.imm64_epoch == 0 {
                    for entry in &mut ctx.work.vregs {
                        entry.imm64_stamp = 0;
                    }
                    ctx.work.imm64_epoch = 1;
                }
            }
            let mut cross_call_fp_consts: Vec<((u8, u64), VirtualRegisterId, usize)> = Vec::new();
            ctx.work.extended_fp_consts_len = 0;
            let mut call_epoch = 0usize;
            let block = &ctx.function.blocks[block_idx];
            let block_may_call = ctx.work.blocks[block_idx].flags & CSE_BLOCK_HAS_CALL != 0;
            let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
            let mut provenance_prefix = ProvenanceBarrierPrefix::default();

            for (pos, inst) in block.instructions.iter().enumerate() {
                if block_may_call && is_cse_call_barrier(inst) {
                    dom_exprs.clear_scope();
                    ctx.work.local_exprs.clear_all();
                    if ctx.max_cross_call_fp_consts > 0 && inst.kind.call_target().is_some() {
                        call_epoch += 1;
                    } else {
                        cross_call_fp_consts.clear();
                    }
                    continue;
                }

                if ctx.inst_accesses.of(inst.id).is_empty()
                    && let Some((expr, dst)) = pure_expr_of(inst, ctx.usage, &ctx.work.vregs)
                    && !inst_in_sorted_foreign_call_ops(ctx.foreign_call_ops, inst)
                    && ctx.usage.is_ssa_value(dst)
                    && !is_entry_fixed(ctx.function, dst)
                    && !ctx.usage.has_tied_use(dst)
                    && !ctx.usage.has_fixed_operand(dst)
                {
                    if ctx.max_cross_call_fp_consts > 0
                        && let PureExpr::MaterializeI64(bits) = expr
                    {
                        let dst_idx = dst.0 as usize;
                        if dst_idx >= ctx.work.vregs.len() {
                            let new_len = ctx.function.virtual_registers.len().max(dst_idx + 1);
                            ctx.work.vregs.resize(new_len, PureCseVregSlot::default());
                        }
                        ctx.work.vregs[dst_idx].imm64_stamp = ctx.work.imm64_epoch;
                        ctx.work.vregs[dst_idx].imm64_bits = bits;
                    }
                    let fp_const_key = if ctx.max_cross_call_fp_consts > 0 {
                        match expr {
                            PureExpr::MaterializeScalarFloatImm(fmt, bits) => Some((fmt, bits)),
                            PureExpr::BitsToFloat64(src) => ctx
                                .work
                                .vregs
                                .get(src.0 as usize)
                                .filter(|slot| slot.imm64_stamp == ctx.work.imm64_epoch)
                                .map(|slot| (1u8, slot.imm64_bits)),
                            PureExpr::BitsToFloat32(src) => ctx
                                .work
                                .vregs
                                .get(src.0 as usize)
                                .filter(|slot| slot.imm64_stamp == ctx.work.imm64_epoch)
                                .map(|slot| (0u8, slot.imm64_bits)),
                            PureExpr::AddI64(..)
                            | PureExpr::AddShiftedLeftI64(..)
                            | PureExpr::ShiftedAluI64(..)
                            | PureExpr::MultiplyAddI64(..)
                            | PureExpr::AddI64Imm(..)
                            | PureExpr::SubI64(..)
                            | PureExpr::SubI64Imm(..)
                            | PureExpr::MulI64(..)
                            | PureExpr::ShlImm(..)
                            | PureExpr::ShrUImm(..)
                            | PureExpr::ShrIImm(..)
                            | PureExpr::RorImm(..)
                            | PureExpr::BitAnd(..)
                            | PureExpr::BitOr(..)
                            | PureExpr::BitXor(..)
                            | PureExpr::BitAndMask(..)
                            | PureExpr::BitAndImm(..)
                            | PureExpr::BitOrImm(..)
                            | PureExpr::BitXorImm(..)
                            | PureExpr::ZeroExtendU8(_)
                            | PureExpr::ZeroExtendU16(_)
                            | PureExpr::ZeroExtendU32(_)
                            | PureExpr::SignExtendI8(_)
                            | PureExpr::SignExtendI16(_)
                            | PureExpr::SignExtendI32(_)
                            | PureExpr::MaterializeI64(_)
                            | PureExpr::PackedFromGpr64ZeroExtend(_) => None,
                        }
                    } else {
                        None
                    };

                    let existing = if expr.is_same_block_only() {
                        ctx.work.local_exprs.find(expr)
                    } else {
                        dom_exprs.find(expr)
                    };

                    let (existing, crossed_call_reg) = if let Some(prev) = existing {
                        (Some(prev), None)
                    } else if let Some(fp_key) = fp_const_key {
                        let found = cross_call_fp_consts.iter().find_map(|&(k, r, epoch)| {
                            (k == fp_key && same_register_class_and_type(ctx.function, r, dst))
                                .then_some((r, epoch))
                        });
                        if let Some((prev, epoch)) = found {
                            let crosses = epoch < call_epoch;
                            let ext_len = ctx.work.extended_fp_consts_len as usize;
                            let allowed = !crosses
                                || ctx.work.extended_fp_consts[..ext_len].contains(&prev)
                                || ext_len < ctx.max_cross_call_fp_consts;
                            if allowed {
                                (Some(prev), crosses.then_some(prev))
                            } else {
                                (None, None)
                            }
                        } else {
                            (None, None)
                        }
                    } else {
                        (None, None)
                    };

                    let inst_has_work = !inst.provenance.work.is_empty();
                    let inst_has_obl = inst.provenance.has_any_obligations();
                    if let Some(prev_reg) = existing
                        && ctx.usage.is_not_edge_transported(dst)
                        && !ctx.origin_index.has_other(inst.id, dst)
                        && same_register_class_and_type(ctx.function, prev_reg, dst)
                        && preserves_exact_arithmetic_provenance(
                            ctx.function,
                            ctx.usage,
                            dst,
                            prev_reg,
                        )
                        && inst.provenance.edges.is_empty()
                        && (term_accepts_prov
                            || (inst.provenance.operations.is_empty()
                                && inst.provenance.values.is_empty()
                                && !inst_has_work
                                && !inst_has_obl))
                        && provenance_prefix.can_move_between(
                            block,
                            &ctx.function.boundary_settlements,
                            pos,
                            block.instructions.len(),
                            inst_has_work,
                            inst_has_obl,
                        )
                    {
                        if ctx.work.deleted.is_empty() {
                            if ctx.work.vregs.len() < ctx.function.virtual_registers.len() {
                                ctx.work.vregs.resize(
                                    ctx.function.virtual_registers.len(),
                                    PureCseVregSlot::default(),
                                );
                            }
                            let max_inst_id = ctx
                                .function
                                .blocks
                                .iter()
                                .flat_map(|b| b.instructions.iter())
                                .map(|i| i.id.0 as usize + 1)
                                .max()
                                .unwrap_or(0);
                            ctx.work.deleted.resize(max_inst_id, false);
                        }
                        if term_accepts_prov
                            && !try_stage_merged_provenance(
                                &mut ctx.work.blocks[block_idx].merged_term_prov,
                                &terminator_instruction(&block.terminator).provenance,
                                inst,
                            )
                        {
                            continue;
                        }
                        if let Some(ext_reg) = crossed_call_reg {
                            let ext_len = ctx.work.extended_fp_consts_len as usize;
                            if !ctx.work.extended_fp_consts[..ext_len].contains(&ext_reg) {
                                ctx.work.extended_fp_consts[ext_len] = ext_reg;
                                ctx.work.extended_fp_consts_len = (ext_len + 1) as u8;
                            }
                        }
                        ctx.work.vregs[dst.0 as usize].substitution = Some(prev_reg);
                        ctx.work.deleted[inst.id.0 as usize] = true;
                        *ctx.any_reused = true;
                        continue;
                    }

                    if ctx.usage.is_not_edge_transported(dst) {
                        if let Some(fp_key) = fp_const_key
                            && !cross_call_fp_consts.iter().any(|&(k, r, _)| {
                                k == fp_key && same_register_class_and_type(ctx.function, r, dst)
                            })
                        {
                            cross_call_fp_consts.push((fp_key, dst, call_epoch));
                        }

                        if expr.is_same_block_only() {
                            ctx.work.local_exprs.push(expr, dst);
                        } else {
                            dom_exprs.push(expr, dst);
                        }
                    }
                }
            }
        }

        fn walk_dom_tree(
            block_idx: usize,
            ctx: &mut CseContext<'_>,
            dom_exprs: &mut ScopedPureExprMap,
        ) {
            ctx.work.blocks[block_idx].flags |= CSE_BLOCK_VISITED;
            let saved = dom_exprs.checkpoint();
            scan_block(block_idx, ctx, dom_exprs);
            for &child_u32 in ctx.cfg.dom_children(block_idx) {
                let child = child_u32 as usize;
                if dom_exprs.is_empty() || is_call_free_from_idom(block_idx, child, ctx) {
                    walk_dom_tree(child, ctx, dom_exprs);
                } else {
                    let child_saved = dom_exprs.checkpoint();
                    dom_exprs.clear_scope();
                    walk_dom_tree(child, ctx, dom_exprs);
                    dom_exprs.restore_scope(child_saved);
                }
            }
            dom_exprs.restore_scope(saved);
        }

        scratch.work.local_exprs.clear_all();
        scratch.dom_exprs.clear_all();
        scratch.work.extended_fp_consts_len = 0;
        let mut ctx = CseContext {
            function,
            foreign_call_ops,
            inst_accesses: &indexes.inst_accesses,
            usage: &indexes.usage,
            origin_index: indexes
                .origin_index
                .as_ref()
                .expect("origin index initialized above"),
            cfg,
            any_block_has_call,
            max_cross_call_fp_consts,
            any_reused: &mut any_reused,
            work: &mut scratch.work,
        };

        if let Some(entry_idx) = cfg.entry_idx {
            walk_dom_tree(entry_idx, &mut ctx, &mut scratch.dom_exprs);
        }
        for block_idx in 0..block_count {
            if ctx.work.blocks[block_idx].flags & CSE_BLOCK_VISITED == 0 {
                scratch.dom_exprs.clear_all();
                scan_block(block_idx, &mut ctx, &mut scratch.dom_exprs);
            }
        }

        if !any_reused {
            index_pool.store_valid(indexes);
            return false;
        }

        for i in 0..vreg_count {
            if let Some(target) = scratch.work.vregs[i].substitution {
                scratch.work.vregs[i].substitution =
                    Some(resolve_vreg_substitution(target, &scratch.work.vregs));
            }
        }
        apply_vreg_slot_substitutions(function, &scratch.work.vregs);
        flush_merged_terminator_provenance_slots(function, &mut scratch.work.blocks);
        remove_deleted_instructions(function, &scratch.work.deleted);

        // Clean up any pure `MaterializeI64` instructions that became dead after
        // reusing downstream `BitsToFloat32`/`BitsToFloat64` constants.
        delete_dead_pure_materializations(function, foreign_call_ops);
        index_pool.store_reusable(indexes);
        true
    }
}

fn resolve_vreg_substitution(
    mut virtual_register_id: VirtualRegisterId,
    virtual_registers: &[PureCseVregSlot],
) -> VirtualRegisterId {
    let mut hops = 0usize;
    while let Some(next) = virtual_registers
        .get(virtual_register_id.0 as usize)
        .and_then(|slot| slot.substitution)
    {
        if next == virtual_register_id || hops >= virtual_registers.len() {
            break;
        }
        virtual_register_id = next;
        hops += 1;
    }
    virtual_register_id
}

pub(super) fn resolve_substitution(
    mut virtual_register_id: VirtualRegisterId,
    substitutions: &[Option<VirtualRegisterId>],
) -> VirtualRegisterId {
    let mut hops = 0usize;
    while let Some(next) = substitutions
        .get(virtual_register_id.0 as usize)
        .copied()
        .flatten()
    {
        if next == virtual_register_id || hops >= substitutions.len() {
            break;
        }
        virtual_register_id = next;
        hops += 1;
    }
    virtual_register_id
}

pub(super) fn is_exact_arithmetic_instruction(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactMultiplyI64Immediate { .. }
            | SelectedInstructionKind::ExactDivideU64 { .. }
            | SelectedInstructionKind::ExactDivideI64 { .. }
            | SelectedInstructionKind::ExactRemainderU64 { .. }
            | SelectedInstructionKind::ExactRemainderI64 { .. }
            | SelectedInstructionKind::ExactShiftLeftI64 { .. }
            | SelectedInstructionKind::ExactShiftRightI64 { .. }
            | SelectedInstructionKind::ExactShiftRightU64 { .. }
    )
}

fn virtual_register_source_value(
    function: &SelectedFunction,
    register: VirtualRegisterId,
) -> Option<semantic_vocabulary::ValueId> {
    match function.virtual_registers.get(register.0 as usize)?.origin {
        VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | VirtualRegisterOrigin::BlockParameter { source_value, .. }
        | VirtualRegisterOrigin::InstructionResult { source_value, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => Some(source_value),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => None,
    }
}

pub(super) fn preserves_exact_arithmetic_provenance(
    function: &SelectedFunction,
    usage: &RegisterUsage,
    replaced: VirtualRegisterId,
    replacement: VirtualRegisterId,
) -> bool {
    if !usage.is_exact_arithmetic_operand(replaced) {
        return true;
    }
    let Some(replaced_source) = virtual_register_source_value(function, replaced) else {
        return true;
    };
    virtual_register_source_value(function, replacement) == Some(replaced_source)
}

pub(super) fn same_register_class_and_type(
    function: &SelectedFunction,
    a: VirtualRegisterId,
    b: VirtualRegisterId,
) -> bool {
    let Some(va) = function.virtual_registers.get(a.0 as usize) else {
        return false;
    };
    let Some(vb) = function.virtual_registers.get(b.0 as usize) else {
        return false;
    };
    va.class == vb.class && va.scalar_type == vb.scalar_type
}
