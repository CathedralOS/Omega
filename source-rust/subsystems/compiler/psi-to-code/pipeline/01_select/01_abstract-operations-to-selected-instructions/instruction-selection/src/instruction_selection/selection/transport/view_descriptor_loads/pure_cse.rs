// Pure SSA expression CSE, scoped expression map, and exact-arithmetic provenance
// preservation for `view_descriptor_loads`. Mirrors Omega `view_descriptor_loads/hoist/hoist_and_pure_cse.omg`.

use super::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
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

#[derive(Default)]
struct FnvExprHasher(u64);

impl std::hash::Hasher for FnvExprHasher {
    fn finish(&self) -> u64 {
        let mut mixed = self.0;
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed ^= mixed >> 27;
        mixed = mixed.wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn write(&mut self, bytes: &[u8]) {
        let mut hash = if self.0 == 0 {
            0xcbf2_9ce4_8422_2325
        } else {
            self.0
        };
        for &byte in bytes {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        self.0 = hash;
    }
}

fn hash_pure_expr(expr: PureExpr) -> usize {
    use std::hash::{Hash, Hasher};
    let mut hasher = FnvExprHasher::default();
    expr.hash(&mut hasher);
    hasher.finish() as usize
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

    pub(super) fn find(&mut self, expr: PureExpr) -> Option<VirtualRegisterId> {
        let active_len = self.entries.len() - self.active_start;
        if active_len == 0 {
            return None;
        }
        if self.slots.is_empty() {
            if active_len <= Self::INLINE_LIMIT {
                return self.entries[self.active_start..]
                    .iter()
                    .find(|&&(key, _)| key == expr)
                    .map(|&(_, reg)| reg);
            }
            self.rebuild_slots();
        }
        let mask = self.slots.len() - 1;
        let mut pos = hash_pure_expr(expr) & mask;
        while self.slots[pos] != u32::MAX {
            let entry_index = self.slots[pos] as usize;
            if self.entries[entry_index].0 == expr {
                return Some(self.entries[entry_index].1);
            }
            pos = (pos + 1) & mask;
        }
        None
    }

    pub(super) fn push(&mut self, expr: PureExpr, reg: VirtualRegisterId) {
        let entry_index = self.entries.len();
        self.entries.push((expr, reg));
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
        let mut pos = hash_pure_expr(expr) & mask;
        loop {
            let existing = self.slots[pos];
            if existing == u32::MAX {
                self.slots[pos] = entry_index as u32;
                self.active_unique_count += 1;
                return;
            }
            if self.entries[existing as usize].0 == expr {
                return;
            }
            pos = (pos + 1) & mask;
        }
    }

    fn remove_slot_if_matching(&mut self, expr: PureExpr, target_index: u32) {
        let mask = self.slots.len() - 1;
        let mut pos = hash_pure_expr(expr) & mask;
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
            if self.entries[self.slots[pos] as usize].0 == expr {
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
                    let (expr, _) = self.entries.pop().expect("active entry");
                    self.remove_slot_if_matching(expr, popped_index);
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
    inst: &SelectedInstruction,
    usage: &RegisterUsage,
    substitutions: &[Option<VirtualRegisterId>],
) -> Option<(PureExpr, VirtualRegisterId)> {
    if !inst.implicit_defs.is_empty() || !inst.implicit_uses.is_empty() {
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
            let reg = resolve_substitution(op.virtual_register, substitutions);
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
    match inst.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            if inst.operands.len() != 1 {
                return None;
            }
            let dst = def(&inst.operands[0])?;
            let bits = integer_value_u64_bits(value)?;
            Some((PureExpr::MaterializeI64(bits), dst))
        }
        SelectedInstructionKind::MaterializeScalarFloatImmediate { format, bits } => {
            if inst.operands.len() != 1 {
                return None;
            }
            let dst = def(&inst.operands[0])?;
            let fmt_tag = match format {
                semantic_vocabulary::IeeeFloatFormat::Binary32 => 0,
                semantic_vocabulary::IeeeFloatFormat::Binary64 => 1,
            };
            Some((PureExpr::MaterializeScalarFloatImm(fmt_tag, bits), dst))
        }
        SelectedInstructionKind::PackedFromGpr64ZeroExtend => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::PackedFromGpr64ZeroExtend(src), dst))
        }
        SelectedInstructionKind::BitsToFloat64 => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitsToFloat64(src), dst))
        }
        SelectedInstructionKind::BitsToFloat32 => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitsToFloat32(src), dst))
        }
        SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::ByteViewAddress => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::AddI64(lo, hi), dst))
        }
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            let bits = integer_value_u64_bits(immediate)?;
            Some((PureExpr::AddI64Imm(src, bits), dst))
        }
        SelectedInstructionKind::AddressOffset { byte_offset } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::AddI64Imm(src, u64::from(byte_offset)), dst))
        }
        SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::WrappingSubtractI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            Some((PureExpr::SubI64(a, b), dst))
        }
        SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. }
        | SelectedInstructionKind::WrappingSubtractI64Immediate { immediate } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            let bits = integer_value_u64_bits(immediate)?;
            Some((PureExpr::SubI64Imm(src, bits), dst))
        }
        SelectedInstructionKind::ExactMultiplyI64 { .. }
        | SelectedInstructionKind::WrappingMultiplyI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::MulI64(lo, hi), dst))
        }
        SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::ShlImm(src, shift), dst))
        }
        SelectedInstructionKind::AddShiftedLeftI64 { shift } => {
            if inst.operands.len() != 3 {
                return None;
            }
            let base = resolve(&inst.operands[0])?;
            let index = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            Some((PureExpr::AddShiftedLeftI64(base, index, shift), dst))
        }
        SelectedInstructionKind::ShiftedAluI64 {
            op,
            shift_kind,
            shift,
        } => {
            if inst.operands.len() != 3 {
                return None;
            }
            let lhs = resolve(&inst.operands[0])?;
            let rhs = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            Some((
                PureExpr::ShiftedAluI64(op, shift_kind, lhs, rhs, shift),
                dst,
            ))
        }
        SelectedInstructionKind::MultiplyAddI64 => {
            if inst.operands.len() != 4 {
                return None;
            }
            let lhs = resolve(&inst.operands[0])?;
            let rhs = resolve(&inst.operands[1])?;
            let addend = resolve(&inst.operands[2])?;
            let dst = def(&inst.operands[3])?;
            let (lo, hi) = ordered(lhs, rhs);
            Some((PureExpr::MultiplyAddI64(lo, hi, addend), dst))
        }
        SelectedInstructionKind::ShiftRightU64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::ShrUImm(src, shift), dst))
        }
        SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::ShrIImm(src, shift), dst))
        }
        SelectedInstructionKind::RotateRightI64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::RorImm(src, shift), dst))
        }
        SelectedInstructionKind::BitwiseAndI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitAnd(lo, hi), dst))
        }
        SelectedInstructionKind::BitwiseOrI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitOr(lo, hi), dst))
        }
        SelectedInstructionKind::BitwiseXorI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitXor(lo, hi), dst))
        }
        SelectedInstructionKind::BitwiseAndI64Mask { width } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitAndMask(src, width), dst))
        }
        SelectedInstructionKind::BitwiseAndI64Immediate { mask } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitAndImm(src, mask), dst))
        }
        SelectedInstructionKind::BitwiseOrI64Immediate { mask } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitOrImm(src, mask), dst))
        }
        SelectedInstructionKind::BitwiseXorI64Immediate { mask } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitXorImm(src, mask), dst))
        }
        SelectedInstructionKind::ZeroExtendU8 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU8(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::ZeroExtendU16 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU16(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::ZeroExtendU32 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU32(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI8 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI8(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI16 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI16(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI32 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI32(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        _ => None,
    }
}

pub(super) fn is_cse_call_barrier(inst: &SelectedInstruction) -> bool {
    inst.kind.call_target().is_some()
        || matches!(
            inst.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
                | SelectedInstructionKind::HostedWriteByteI32 { .. }
                | SelectedInstructionKind::HostedExitProcessI32
        )
        || inst.clobbers.len() > 2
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

#[derive(Default)]
pub(super) struct PureCseScratch {
    block_has_call: Vec<bool>,
    visited: Vec<bool>,
    substitutions: Vec<Option<VirtualRegisterId>>,
    deleted: Vec<bool>,
    merged_term_prov: Vec<Option<SelectedInstructionProvenance>>,
    reach_marks: Vec<u32>,
    reach_epoch: u32,
    reach_stack: Vec<u32>,
    local_exprs: ScopedPureExprMap,
    dom_exprs: ScopedPureExprMap,
    imm64_stamp: Vec<u32>,
    imm64_val: Vec<u64>,
    imm64_epoch: u32,
    cross_call_fp_consts: Vec<((u8, u64), VirtualRegisterId, usize)>,
    extended_fp_consts: Vec<VirtualRegisterId>,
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
    let mut cfg_scratch = dominators_and_mutability::CfgDomScratch::default();
    let mut scratch = PureCseScratch::default();
    reuse_pure_expressions_with_scratch(
        function,
        callee_saved_fp_regs,
        shared_cfg,
        &mut reusable_cfg,
        &mut cfg_scratch,
        index_pool,
        foreign_call_ops,
        &mut scratch,
    )
}

pub(super) fn reuse_pure_expressions_with_scratch(
    function: &mut SelectedFunction,
    callee_saved_fp_regs: usize,
    shared_cfg: &mut Option<CfgDominators>,
    reusable_cfg: &mut Option<CfgDominators>,
    cfg_scratch: &mut dominators_and_mutability::CfgDomScratch,
    index_pool: &mut CleanupIndexPool,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
    scratch: &mut PureCseScratch,
) -> bool {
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
    let _ = indexes.edge_transported(function);
    let _ = indexes.exact_arithmetic_operands(function);
    let _ = indexes.origin_index(function);
    let cfg = shared_cfg.get_or_insert_with(|| {
        CfgDominators::compute_with_scratch(function, reusable_cfg.take(), cfg_scratch)
    });

    let block_count = function.blocks.len();
    let block_has_call = &mut scratch.block_has_call;
    block_has_call.clear();
    block_has_call.reserve(block_count);
    let mut any_block_has_call = false;
    for block in &function.blocks {
        let has_call = block.instructions.iter().any(is_cse_call_barrier);
        any_block_has_call |= has_call;
        block_has_call.push(has_call);
    }

    scratch.substitutions.clear();
    scratch.deleted.clear();
    scratch.merged_term_prov.clear();
    let mut any_reused = false;
    let visited = &mut scratch.visited;
    visited.clear();
    visited.resize(block_count, false);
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
        if ctx.reach_marks.len() < ctx.cfg.block_count() {
            ctx.reach_marks.resize(ctx.cfg.block_count(), 0);
        }
        *ctx.reach_epoch = ctx.reach_epoch.wrapping_add(1);
        if *ctx.reach_epoch == 0 {
            ctx.reach_marks.fill(0);
            *ctx.reach_epoch = 1;
        }
        let epoch = *ctx.reach_epoch;
        ctx.reach_marks[parent] = epoch;
        ctx.reach_stack.clear();
        for &p_u32 in child_preds {
            let p = p_u32 as usize;
            if ctx.reach_marks[p] != epoch {
                ctx.reach_marks[p] = epoch;
                ctx.reach_stack.push(p_u32);
            }
        }
        while let Some(b_u32) = ctx.reach_stack.pop() {
            let b = b_u32 as usize;
            if ctx.block_has_call[b] {
                return false;
            }
            for &p_u32 in ctx.cfg.preds(b) {
                let p = p_u32 as usize;
                if ctx.reach_marks[p] != epoch {
                    ctx.reach_marks[p] = epoch;
                    ctx.reach_stack.push(p_u32);
                }
            }
        }
        true
    }

    fn scan_block(block_idx: usize, ctx: &mut CseContext<'_>, dom_exprs: &mut ScopedPureExprMap) {
        ctx.local_exprs.clear_all();
        if ctx.max_cross_call_fp_consts > 0 {
            *ctx.imm64_epoch = ctx.imm64_epoch.wrapping_add(1);
            if *ctx.imm64_epoch == 0 {
                ctx.imm64_stamp.fill(0);
                *ctx.imm64_epoch = 1;
            }
        }
        ctx.cross_call_fp_consts.clear();
        ctx.extended_fp_consts.clear();
        let mut call_epoch = 0usize;
        let block = &ctx.function.blocks[block_idx];
        let block_may_call = ctx.block_has_call[block_idx];
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);

        for (pos, inst) in block.instructions.iter().enumerate() {
            if block_may_call && is_cse_call_barrier(inst) {
                dom_exprs.clear_scope();
                ctx.local_exprs.clear_all();
                if ctx.max_cross_call_fp_consts > 0 && inst.kind.call_target().is_some() {
                    call_epoch += 1;
                } else {
                    ctx.cross_call_fp_consts.clear();
                }
                continue;
            }

            if ctx.inst_accesses.of(inst.id).is_empty()
                && let Some((expr, dst)) = pure_expr_of(inst, ctx.usage, ctx.substitutions)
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
                    if dst_idx >= ctx.imm64_stamp.len() {
                        let new_len = ctx.function.virtual_registers.len().max(dst_idx + 1);
                        ctx.imm64_stamp.resize(new_len, 0);
                        ctx.imm64_val.resize(new_len, 0);
                    }
                    ctx.imm64_stamp[dst_idx] = *ctx.imm64_epoch;
                    ctx.imm64_val[dst_idx] = bits;
                }
                let fp_const_key = if ctx.max_cross_call_fp_consts > 0 {
                    match expr {
                        PureExpr::MaterializeScalarFloatImm(fmt, bits) => Some((fmt, bits)),
                        PureExpr::BitsToFloat64(src) => {
                            let src_idx = src.0 as usize;
                            (ctx.imm64_stamp.get(src_idx).copied() == Some(*ctx.imm64_epoch))
                                .then(|| (1u8, ctx.imm64_val[src_idx]))
                        }
                        PureExpr::BitsToFloat32(src) => {
                            let src_idx = src.0 as usize;
                            (ctx.imm64_stamp.get(src_idx).copied() == Some(*ctx.imm64_epoch))
                                .then(|| (0u8, ctx.imm64_val[src_idx]))
                        }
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
                    ctx.local_exprs.find(expr)
                } else {
                    dom_exprs.find(expr)
                };

                let (existing, crossed_call_reg) = if let Some(prev) = existing {
                    (Some(prev), None)
                } else if let Some(fp_key) = fp_const_key {
                    let found = ctx.cross_call_fp_consts.iter().find_map(|&(k, r, epoch)| {
                        (k == fp_key && same_register_class_and_type(ctx.function, r, dst))
                            .then_some((r, epoch))
                    });
                    if let Some((prev, epoch)) = found {
                        let crosses = epoch < call_epoch;
                        let allowed = !crosses
                            || ctx.extended_fp_consts.contains(&prev)
                            || ctx.extended_fp_consts.len() < ctx.max_cross_call_fp_consts;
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
                    && ctx.edge_transported.get(dst.0 as usize) == Some(&false)
                    && !ctx.origin_index.has_other(inst.id, dst)
                    && same_register_class_and_type(ctx.function, prev_reg, dst)
                    && preserves_exact_arithmetic_provenance(
                        ctx.function,
                        ctx.exact_arithmetic_operands,
                        dst,
                        prev_reg,
                    )
                    && inst.provenance.edges.is_empty()
                    && (term_accepts_prov
                        || (inst.provenance.operations.is_empty()
                            && inst.provenance.values.is_empty()
                            && !inst_has_work
                            && !inst_has_obl))
                    && can_move_provenance_between(
                        block,
                        &ctx.function.boundary_settlements,
                        pos,
                        block.instructions.len(),
                        inst_has_work,
                        inst_has_obl,
                    )
                {
                    if ctx.substitutions.is_empty() {
                        ctx.substitutions
                            .resize(ctx.function.virtual_registers.len(), None);
                        let max_inst_id = ctx
                            .function
                            .blocks
                            .iter()
                            .flat_map(|b| b.instructions.iter())
                            .map(|i| i.id.0 as usize + 1)
                            .max()
                            .unwrap_or(0);
                        ctx.deleted.resize(max_inst_id, false);
                        ctx.merged_term_prov.resize(ctx.function.blocks.len(), None);
                    }
                    if term_accepts_prov
                        && !try_stage_merged_provenance(
                            &mut ctx.merged_term_prov[block_idx],
                            &terminator_instruction(&block.terminator).provenance,
                            inst,
                        )
                    {
                        continue;
                    }
                    if let Some(ext_reg) = crossed_call_reg
                        && !ctx.extended_fp_consts.contains(&ext_reg)
                    {
                        ctx.extended_fp_consts.push(ext_reg);
                    }
                    ctx.substitutions[dst.0 as usize] = Some(prev_reg);
                    ctx.deleted[inst.id.0 as usize] = true;
                    *ctx.any_reused = true;
                    continue;
                }

                if ctx.edge_transported.get(dst.0 as usize) == Some(&false) {
                    if let Some(fp_key) = fp_const_key
                        && !ctx.cross_call_fp_consts.iter().any(|&(k, r, _)| {
                            k == fp_key && same_register_class_and_type(ctx.function, r, dst)
                        })
                    {
                        ctx.cross_call_fp_consts.push((fp_key, dst, call_epoch));
                    }

                    if expr.is_same_block_only() {
                        ctx.local_exprs.push(expr, dst);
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
        visited: &mut [bool],
    ) {
        visited[block_idx] = true;
        let saved = dom_exprs.checkpoint();
        scan_block(block_idx, ctx, dom_exprs);
        for &child_u32 in ctx.cfg.dom_children(block_idx) {
            let child = child_u32 as usize;
            if dom_exprs.is_empty() || is_call_free_from_idom(block_idx, child, ctx) {
                walk_dom_tree(child, ctx, dom_exprs, visited);
            } else {
                let child_saved = dom_exprs.checkpoint();
                dom_exprs.clear_scope();
                walk_dom_tree(child, ctx, dom_exprs, visited);
                dom_exprs.restore_scope(child_saved);
            }
        }
        dom_exprs.restore_scope(saved);
    }

    scratch.local_exprs.clear_all();
    scratch.dom_exprs.clear_all();
    scratch.cross_call_fp_consts.clear();
    scratch.extended_fp_consts.clear();
    scratch.reach_stack.clear();
    let mut ctx = CseContext {
        function,
        foreign_call_ops,
        inst_accesses: &indexes.inst_accesses,
        usage: &indexes.usage,
        edge_transported: indexes.edge_transported_slice(),
        exact_arithmetic_operands: indexes.exact_arithmetic_operands_slice(),
        origin_index: indexes
            .origin_index
            .as_ref()
            .expect("origin index initialized above"),
        cfg,
        block_has_call: block_has_call.as_slice(),
        any_block_has_call,
        max_cross_call_fp_consts,
        substitutions: &mut scratch.substitutions,
        deleted: &mut scratch.deleted,
        merged_term_prov: &mut scratch.merged_term_prov,
        any_reused: &mut any_reused,
        reach_marks: &mut scratch.reach_marks,
        reach_epoch: &mut scratch.reach_epoch,
        reach_stack: &mut scratch.reach_stack,
        local_exprs: &mut scratch.local_exprs,
        imm64_stamp: &mut scratch.imm64_stamp,
        imm64_val: &mut scratch.imm64_val,
        imm64_epoch: &mut scratch.imm64_epoch,
        cross_call_fp_consts: &mut scratch.cross_call_fp_consts,
        extended_fp_consts: &mut scratch.extended_fp_consts,
    };

    if let Some(entry_idx) = cfg.entry_idx {
        walk_dom_tree(entry_idx, &mut ctx, &mut scratch.dom_exprs, visited);
    }
    for (block_idx, &was_visited) in visited.iter().enumerate() {
        if !was_visited {
            scratch.dom_exprs.clear_all();
            scan_block(block_idx, &mut ctx, &mut scratch.dom_exprs);
        }
    }

    if !any_reused {
        index_pool.store_valid(indexes);
        return false;
    }

    for i in 0..vreg_count {
        if let Some(target) = scratch.substitutions[i] {
            scratch.substitutions[i] = Some(resolve_substitution(target, &scratch.substitutions));
        }
    }
    apply_substitutions(function, &scratch.substitutions);
    flush_merged_terminator_provenance(function, &mut scratch.merged_term_prov);
    remove_deleted_instructions(function, &scratch.deleted);

    // Clean up any pure `MaterializeI64` instructions that became dead after
    // reusing downstream `BitsToFloat32`/`BitsToFloat64` constants.
    delete_dead_pure_materializations(function, foreign_call_ops);
    index_pool.store_reusable(indexes);
    true
}

pub(super) fn resolve_substitution(
    mut reg: VirtualRegisterId,
    substitutions: &[Option<VirtualRegisterId>],
) -> VirtualRegisterId {
    let mut hops = 0usize;
    while let Some(next) = substitutions.get(reg.0 as usize).copied().flatten() {
        if next == reg || hops >= substitutions.len() {
            break;
        }
        reg = next;
        hops += 1;
    }
    reg
}

fn is_exact_arithmetic_instruction(kind: &SelectedInstructionKind) -> bool {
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

pub(super) fn fill_exact_arithmetic_operand_registers(
    function: &SelectedFunction,
    used: &mut Vec<bool>,
) {
    used.clear();
    used.resize(function.virtual_registers.len(), false);
    for block in &function.blocks {
        for inst in &block.instructions {
            if !is_exact_arithmetic_instruction(&inst.kind) {
                continue;
            }
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(slot) = used.get_mut(op.virtual_register.0 as usize)
                {
                    *slot = true;
                }
            }
        }
    }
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
    exact_arithmetic_operands: &[bool],
    replaced: VirtualRegisterId,
    replacement: VirtualRegisterId,
) -> bool {
    if !exact_arithmetic_operands
        .get(replaced.0 as usize)
        .copied()
        .unwrap_or(false)
    {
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

pub(super) fn collect_edge_transported_registers(function: &SelectedFunction) -> Vec<bool> {
    let mut transported = Vec::new();
    fill_edge_transported_registers(function, &mut transported);
    transported
}

pub(super) fn fill_edge_transported_registers(
    function: &SelectedFunction,
    transported: &mut Vec<bool>,
) {
    let n = function.virtual_registers.len();
    transported.clear();
    transported.resize(n, false);
    let mut mark = |reg: VirtualRegisterId| {
        if let Some(slot) = transported.get_mut(reg.0 as usize) {
            *slot = true;
        }
    };
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            mark(register);
            mark(vreg.id);
        }
    }
    for block in &function.blocks {
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    mark(argument);
                    mark(parameter);
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::WholeValue { argument, .. } => mark(argument),
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    } => mark(reg),
                    SelectedStructuralTransport::Unused
                    | SelectedStructuralTransport::ScalarReference { .. }
                    | SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    mark(pointer);
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers {
                        argument,
                        parameter,
                    } = payload.transport
                    {
                        mark(argument);
                        mark(parameter);
                    }
                }
            }
        }
    }
}
