// Walks each basic block's instructions to promote local-slot packed operations into
// 128-bit vector registers, forward symbolic bytes across scalar/packed loads and stores,
// and coalesce external memory transfers.

use super::*;
use selected_instructions::scratch::StampMap;

/// Instructions that cannot write external memory or trap, so `ext_load8_origin`
/// and `ext_load4_origin` remain valid across them. Delegates to the exhaustive
/// `SelectedInstructionKind::preserves_external_loads`.
fn inst_preserves_ext_loads(kind: &SelectedInstructionKind) -> bool {
    kind.preserves_external_loads()
}

pub(super) fn is_call_like_inst(kind: &SelectedInstructionKind) -> bool {
    kind.is_call_or_barrier()
}

struct TrackedVregs {
    inline: [VirtualRegisterId; 8],
    inline_len: usize,
    overflow: Vec<VirtualRegisterId>,
}

impl TrackedVregs {
    fn new(initial: VirtualRegisterId) -> Self {
        let mut inline = [VirtualRegisterId(0); 8];
        inline[0] = initial;
        Self {
            inline,
            inline_len: 1,
            overflow: Vec::new(),
        }
    }

    fn contains(&self, vreg: VirtualRegisterId) -> bool {
        self.inline[..self.inline_len].contains(&vreg) || self.overflow.contains(&vreg)
    }

    fn push_unique(&mut self, vreg: VirtualRegisterId) {
        if self.contains(vreg) {
            return;
        }
        if self.inline_len < self.inline.len() {
            self.inline[self.inline_len] = vreg;
            self.inline_len += 1;
        } else {
            self.overflow.push(vreg);
        }
    }
}

impl<'a> BlockCtx<'a> {
    fn slot_read_raw_later(
        &self,
        later: &[SelectedInstruction],
        block_local_ptrs: &StampMap<PtrOrigin>,
        slot: LocalStorageSlotId,
    ) -> bool {
        if self
            .structural_edge_read_slots
            .get(&self.current_block_idx)
            .is_some_and(|set| set.contains(&slot))
        {
            return true;
        }
        if self
            .raw_read_blocks
            .get(&slot)
            .is_some_and(|blocks| blocks.iter().any(|&b| b != self.current_block_idx))
        {
            return true;
        }
        later.iter().any(|inst| {
            if is_call_like_inst(&inst.kind) {
                return true;
            }
            if let Some((FrameStorageSlotId::Local(s), false, ..)) = direct_frame_access(&inst.kind)
            {
                return s == slot;
            }
            if let Some(spec) = packed_op_spec(&inst.kind) {
                // Any packed input reading `slot` may fall back to a raw memory load
                // in `resolve_packed_local_slice` when the slot's bytes are partial,
                // mixed, or unknown; only the output pointer (`pos == spec.in_count`)
                // is purely a write.
                return inst.operands.iter().enumerate().any(|(pos, op)| {
                    if matches!(op.access, RegisterOperandAccess::Def) || pos == spec.in_count {
                        return false;
                    }
                    matches!(
                        block_local_ptrs.get(op.virtual_register.0),
                        Some(PtrOrigin::Local { slot: s, .. }) if *s == slot
                    )
                });
            }
            inst.operands.iter().enumerate().any(|(pos, op)| {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    return false;
                }
                let Some(&PtrOrigin::Local { slot: s, .. }) =
                    block_local_ptrs.get(op.virtual_register.0)
                else {
                    return false;
                };
                if s != slot {
                    return false;
                }
                let writes_through =
                    pos == 0 && pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes);
                let derives = pos == 0
                    && matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::AddressOffset { .. }
                    );
                !(writes_through || derives)
            })
        })
    }

    pub(super) fn promote_block_body(
        &mut self,
        block: &SelectedBlock,
        flags_live_at_term: bool,
        x86_features: target::X86FeatureSet,
    ) -> Result<Vec<SelectedInstruction>, StructuralRewriteError> {
        let orig_insts = &block.instructions;
        if orig_insts.is_empty() {
            return Ok(Vec::new());
        }
        let mut flags_live_before = vec![false; orig_insts.len() + 1];
        if !self.flag_units.is_empty()
            && (self.frame_address_clobbers_flags || self.alu_clobbers_flags)
        {
            let touches_flags = |units: &[register_model::RegisterUnitId]| {
                units.iter().any(|u| self.flag_units.contains(u))
            };
            let mut live = flags_live_at_term;
            flags_live_before[orig_insts.len()] = live;
            for idx in (0..orig_insts.len()).rev() {
                let inst = &orig_insts[idx];
                if touches_flags(&inst.implicit_defs) || touches_flags(&inst.clobbers) {
                    live = false;
                }
                if touches_flags(&inst.implicit_uses) {
                    live = true;
                }
                flags_live_before[idx] = live;
            }
        }
        let arch = self.environment.physical().model().architecture;
        // Both x86 extracts encode as VEX instructions (VMOVQ and VPEXTRQ).
        // Without AVX, keep the load and let pending stores flush normally.
        let can_extract = arch != target::Architecture::X86_64
            || x86_features.contains(target::X86TargetFeature::Avx);
        let bsl_target = self
            .packed_keys
            .bit_select_i16x8_reg
            .and_then(|key| self.environment.constraint(key).map(|row| (key, row)));
        let mut block_local_ptrs = collect_block_local_ptrs(
            orig_insts,
            |s| self.local_slots.contains(&s),
            |v| self.multi_def_vregs.contains(&v),
        );
        for (vreg, &orig) in self.ptr_origin.iter() {
            block_local_ptrs.get_or_insert_with(vreg.0, || orig);
        }
        let mut out: Vec<SelectedInstruction> = Vec::with_capacity(orig_insts.len());

        for idx in 0..orig_insts.len() {
            self.current_flags_live = flags_live_before[idx];
            let inst = &orig_insts[idx];
            #[allow(clippy::wildcard_enum_match_arm)]
            // Block promotion handles recognized ops explicitly and routes unmatched ops to the conservative flush+invalidate fallback arm.
            match &inst.kind {
                SelectedInstructionKind::MaterializeI64 { value } => {
                    if let Some(dst) = inst.operands.first().map(|o| o.virtual_register)
                        && !self.multi_def_vregs.contains(&dst)
                        && let Some(c) = integer_value_to_u64(*value)
                    {
                        self.gpr_const.insert(dst, c);
                        self.gpr_bytes.insert(dst, const_bytes_u64(c));
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } => {
                    if self.local_slots.contains(slot)
                        && let Some(dst) = inst.operands.first().map(|o| o.virtual_register)
                        && !self.multi_def_vregs.contains(&dst)
                    {
                        self.ptr_origin.insert(
                            dst,
                            PtrOrigin::Local {
                                slot: *slot,
                                offset: *byte_offset,
                            },
                        );
                        // Do not cache original `FrameAddress` vregs in
                        // `materialized_local_addr`: they may carry
                        // `AbiTransport` / `AddressLocal` memory-access rows
                        // that prevent runtime rematerialization and spill
                        // recovery from shortening their live range.
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::CopyI64 => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            if let Some(orig) = self.resolve_ptr(src) {
                                self.ptr_origin.insert(dst, orig);
                            }
                            if let Some(&c) = self.gpr_const.get(&src) {
                                self.gpr_const.insert(dst, c);
                            }
                            if let Some(&b) = self.gpr_bytes.get(&src) {
                                self.gpr_bytes.insert(dst, b);
                            } else {
                                self.gpr_bytes.insert(dst, self.gpr_bytes_or_symbolic(src));
                            }
                            if let Some(&lin) = self.gpr_linear_offset.get(&src) {
                                self.gpr_linear_offset.insert(dst, lin);
                            }
                            if let Some(&sc) = self.gpr_scaled.get(&src) {
                                self.gpr_scaled.insert(dst, sc);
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ExactAddI64 { .. }
                | SelectedInstructionKind::WrappingAddI64 => {
                    if inst.operands.len() == 3 {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            let matched = if let Some(&k) = self.gpr_const.get(&rhs) {
                                (!self.multi_def_vregs.contains(&lhs)).then_some((lhs, k))
                            } else if let Some(&k) = self.gpr_const.get(&lhs) {
                                (!self.multi_def_vregs.contains(&rhs)).then_some((rhs, k))
                            } else {
                                None
                            };
                            if let Some((var, k)) = matched {
                                let (root, prev_k) = self
                                    .gpr_linear_offset
                                    .get(&var)
                                    .copied()
                                    .unwrap_or((var, 0));
                                self.gpr_linear_offset
                                    .insert(dst, (root, prev_k.wrapping_add(k)));
                            }
                            if let (Some(max_l), Some(max_r)) =
                                (self.max_u32_value(lhs), self.max_u32_value(rhs))
                            {
                                self.record_upper32_zero_if_u32_sum(dst, max_l, u64::from(max_r));
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
                    if inst.operands.len() == 2 {
                        let var = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst)
                            && !self.multi_def_vregs.contains(&var)
                            && let Some(k) = integer_value_to_u64(*immediate)
                        {
                            let (root, prev_k) = self
                                .gpr_linear_offset
                                .get(&var)
                                .copied()
                                .unwrap_or((var, 0));
                            self.gpr_linear_offset
                                .insert(dst, (root, prev_k.wrapping_add(k)));
                            if let Some(max_v) = self.max_u32_value(var) {
                                self.record_upper32_zero_if_u32_sum(dst, max_v, k);
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::WrappingAddI64Immediate { offset } => {
                    if inst.operands.len() == 2 && *offset >= 0 {
                        let var = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let k = *offset as u64;
                        if !self.multi_def_vregs.contains(&dst)
                            && !self.multi_def_vregs.contains(&var)
                        {
                            let (root, prev_k) = self
                                .gpr_linear_offset
                                .get(&var)
                                .copied()
                                .unwrap_or((var, 0));
                            self.gpr_linear_offset
                                .insert(dst, (root, prev_k.wrapping_add(k)));
                            if let Some(max_v) = self.max_u32_value(var) {
                                self.record_upper32_zero_if_u32_sum(dst, max_v, k);
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
                    if inst.operands.len() == 2 && *shift < 64 {
                        let idx = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        self.record_shift_left_const(idx, *shift, dst);
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ZeroExtendU8
                | SelectedInstructionKind::ZeroExtendU16
                | SelectedInstructionKind::ZeroExtendU32
                | SelectedInstructionKind::SignExtendI8
                | SelectedInstructionKind::SignExtendI16
                | SelectedInstructionKind::SignExtendI32 => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            #[allow(clippy::wildcard_enum_match_arm)]
                            // Outer arm restricts `inst.kind` to the 6 integer extend variants.
                            let (keep_bytes, is_signed) = match inst.kind {
                                SelectedInstructionKind::ZeroExtendU8 => (1usize, false),
                                SelectedInstructionKind::ZeroExtendU16 => (2, false),
                                SelectedInstructionKind::ZeroExtendU32 => (4, false),
                                SelectedInstructionKind::SignExtendI8 => (1, true),
                                SelectedInstructionKind::SignExtendI16 => (2, true),
                                SelectedInstructionKind::SignExtendI32 => (4, true),
                                _ => unreachable!(),
                            };
                            let src_bytes = self.gpr_bytes_or_symbolic(src);
                            let fill = if is_signed {
                                match src_bytes[keep_bytes - 1] {
                                    SymByte::Const(b) if (b & 0x80) != 0 => SymByte::Const(0xff),
                                    SymByte::Const(_) => SymByte::Const(0),
                                    SymByte::VecLaneByte { .. }
                                    | SymByte::GprByte { .. }
                                    | SymByte::FprByte { .. }
                                    | SymByte::Unknown => SymByte::Unknown,
                                }
                            } else {
                                SymByte::Const(0)
                            };
                            let mut bytes = [fill; 8];
                            bytes[..keep_bytes].copy_from_slice(&src_bytes[..keep_bytes]);
                            self.gpr_bytes.insert(dst, bytes);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ShiftRightU64Immediate { shift } => {
                    if inst.operands.len() == 2 && *shift < 64 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst)
                            && let Some(bytes) = shift_bytes_const(
                                self.gpr_bytes_or_symbolic(src),
                                selected_instructions::ShiftDirection::RightUnsigned,
                                *shift,
                            )
                        {
                            self.gpr_bytes.insert(dst, bytes);
                            if let Some((c, _)) = extract_const_pair(&bytes) {
                                self.gpr_const.insert(dst, c);
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::WrappingShiftLeftI64
                | SelectedInstructionKind::ExactShiftLeftI64 { .. } => {
                    if inst.operands.len() == 3 {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some(&shift) = self.gpr_const.get(&rhs)
                            && shift < 64
                        {
                            self.record_shift_left_const(lhs, shift as u8, dst);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::BitwiseAndI64Immediate { mask } => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        self.record_bitwise_and_mask(src, dst, *mask);
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::BitwiseOrI64Immediate { mask } => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            let src_bytes = self.gpr_bytes_or_symbolic(src);
                            let mask_bytes = mask.to_le_bytes().map(SymByte::Const);
                            self.record_bitwise_or_bytes(src_bytes, mask_bytes, dst);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::BitwiseAndI64 => {
                    if inst.operands.len() == 3 {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            if let Some(&m) = self.gpr_const.get(&rhs) {
                                self.record_bitwise_and_mask(lhs, dst, m);
                            } else if let Some(&m) = self.gpr_const.get(&lhs) {
                                self.record_bitwise_and_mask(rhs, dst, m);
                            } else {
                                let lhs_bytes = self.gpr_bytes_or_symbolic(lhs);
                                let rhs_bytes = self.gpr_bytes_or_symbolic(rhs);
                                self.record_bitwise_and_bytes(lhs_bytes, rhs_bytes, dst);
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::BitwiseOrI64 => {
                    if inst.operands.len() == 3 {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            let lhs_bytes = self.gpr_bytes_or_symbolic(lhs);
                            let rhs_bytes = self.gpr_bytes_or_symbolic(rhs);
                            self.record_bitwise_or_bytes(lhs_bytes, rhs_bytes, dst);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ShiftedAluI64 {
                    op,
                    shift_kind,
                    shift,
                } => {
                    if inst.operands.len() == 3 && *shift < 64 {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst)
                            && let Some(shifted_rhs) = shift_bytes_const(
                                self.gpr_bytes_or_symbolic(rhs),
                                *shift_kind,
                                *shift,
                            )
                        {
                            let lhs_bytes = self.gpr_bytes_or_symbolic(lhs);
                            match op {
                                selected_instructions::ShiftedAluOp::BitwiseOr => {
                                    self.record_bitwise_or_bytes(lhs_bytes, shifted_rhs, dst);
                                }
                                selected_instructions::ShiftedAluOp::BitwiseAnd => {
                                    self.record_bitwise_and_bytes(lhs_bytes, shifted_rhs, dst);
                                }
                                selected_instructions::ShiftedAluOp::BitwiseXor => {
                                    let mut bytes = [SymByte::Unknown; 8];
                                    for (i, slot) in bytes.iter_mut().enumerate() {
                                        *slot = match (lhs_bytes[i], shifted_rhs[i]) {
                                            (SymByte::Const(0), other)
                                            | (other, SymByte::Const(0)) => other,
                                            (SymByte::Const(a), SymByte::Const(b)) => {
                                                SymByte::Const(a ^ b)
                                            }
                                            (a, b) if !matches!(a, SymByte::Unknown) && a == b => {
                                                SymByte::Const(0)
                                            }
                                            _ => SymByte::GprByte {
                                                vreg: dst,
                                                byte_index: i as u8,
                                            },
                                        };
                                    }
                                    self.gpr_bytes.insert(dst, bytes);
                                    if let Some((c, _)) = extract_const_pair(&bytes) {
                                        self.gpr_const.insert(dst, c);
                                    }
                                }
                                selected_instructions::ShiftedAluOp::Add
                                | selected_instructions::ShiftedAluOp::Subtract => {}
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::WrappingMultiplyI64 => {
                    if inst.operands.len() == 3 {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            let matched = if let Some(&stride) = self.gpr_const.get(&rhs) {
                                (!self.multi_def_vregs.contains(&lhs)).then_some((lhs, stride))
                            } else if let Some(&stride) = self.gpr_const.get(&lhs) {
                                (!self.multi_def_vregs.contains(&rhs)).then_some((rhs, stride))
                            } else {
                                None
                            };
                            if let Some((idx, stride)) = matched {
                                let (root_idx, k) = self
                                    .gpr_linear_offset
                                    .get(&idx)
                                    .copied()
                                    .unwrap_or((idx, 0));
                                let extra = k.wrapping_mul(stride);
                                self.gpr_scaled.insert(dst, (root_idx, stride, extra));
                                if k == 0 {
                                    self.materialized_scaled_mul
                                        .entry((root_idx, stride))
                                        .or_insert(dst);
                                }
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ByteViewAddress => {
                    out.push(inst.clone());
                    if inst.operands.len() == 3 {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            let matched = [(lhs, rhs), (rhs, lhs)].into_iter().find_map(
                                |(ptr_op, idx_op)| {
                                    let Some(PtrOrigin::External {
                                        base,
                                        offset: off_l,
                                    }) = self.resolve_ptr(ptr_op)
                                    else {
                                        return None;
                                    };
                                    if self.multi_def_vregs.contains(&base) {
                                        return None;
                                    }
                                    let (root_idx, stride, extra_off) =
                                        if let Some(&sc) = self.gpr_scaled.get(&idx_op) {
                                            sc
                                        } else if let Some(&(root, off)) =
                                            self.gpr_linear_offset.get(&idx_op)
                                        {
                                            if self.multi_def_vregs.contains(&root) {
                                                return None;
                                            }
                                            (root, 1, off)
                                        } else if !self.multi_def_vregs.contains(&idx_op) {
                                            (idx_op, 1, 0)
                                        } else {
                                            return None;
                                        };
                                    let total_u64 = u64::from(off_l).checked_add(extra_off)?;
                                    if !external_offset_supported(arch, total_u64) {
                                        return None;
                                    }
                                    Some((
                                        base,
                                        off_l,
                                        root_idx,
                                        stride,
                                        extra_off,
                                        total_u64 as u32,
                                    ))
                                },
                            );
                            if let Some((base, off_l, root_idx, stride, extra_off, total_off)) =
                                matched
                                && !(self.current_flags_live
                                    && self.alu_clobbers_flags
                                    && stride != 1
                                    && !self
                                        .materialized_scaled_mul
                                        .contains_key(&(root_idx, stride)))
                            {
                                let scaled_vreg = if stride == 1 {
                                    root_idx
                                } else if let Some(&m) =
                                    self.materialized_scaled_mul.get(&(root_idx, stride))
                                {
                                    m
                                } else {
                                    let c_stride =
                                        self.get_or_materialize_gpr_const(&mut out, stride)?;
                                    let (_, m) = self.emit_def_inst(
                                        &mut out,
                                        SelectedInstructionKind::WrappingMultiplyI64,
                                        self.keys.multiply_i64,
                                        &[c_stride, root_idx],
                                        false,
                                        SelectedInstructionProvenance::default(),
                                    )?;
                                    self.materialized_scaled_mul.insert((root_idx, stride), m);
                                    m
                                };
                                let indexed_base = if let Some(&b) =
                                    self.materialized_indexed_base.get(&(base, scaled_vreg))
                                {
                                    b
                                } else if off_l == 0 && extra_off == 0 {
                                    self.materialized_indexed_base
                                        .insert((base, scaled_vreg), dst);
                                    dst
                                } else {
                                    let (_, b) = self.emit_def_inst(
                                        &mut out,
                                        SelectedInstructionKind::ByteViewAddress,
                                        inst.constraint,
                                        &[base, scaled_vreg],
                                        false,
                                        SelectedInstructionProvenance::default(),
                                    )?;
                                    self.materialized_indexed_base
                                        .insert((base, scaled_vreg), b);
                                    b
                                };
                                self.ptr_origin.insert(
                                    dst,
                                    PtrOrigin::External {
                                        base: indexed_base,
                                        offset: total_off,
                                    },
                                );
                            }
                        }
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset } => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst)
                            && let Some(orig) = self.resolve_ptr(src)
                        {
                            match orig {
                                PtrOrigin::Local { slot, offset } => {
                                    if let Some(sum) = offset.checked_add(*byte_offset) {
                                        self.ptr_origin
                                            .insert(dst, PtrOrigin::Local { slot, offset: sum });
                                    }
                                }
                                PtrOrigin::External { base, offset } => {
                                    if let Some(sum) = offset.checked_add(*byte_offset)
                                        && external_offset_supported(arch, u64::from(sum))
                                    {
                                        self.ptr_origin
                                            .insert(dst, PtrOrigin::External { base, offset: sum });
                                    }
                                }
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::Load8 { byte_offset }
                | SelectedInstructionKind::Load16 { byte_offset }
                | SelectedInstructionKind::Load32 { byte_offset }
                | SelectedInstructionKind::Load64 { byte_offset } => {
                    let width = inst
                        .kind
                        .pointer_access()
                        .expect("outer arm matches Load8/16/32/64")
                        .2 as u32;
                    if inst.operands.len() == 2
                        && let Some(PtrOrigin::Local { slot, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                    {
                        let dst = inst.operands[1].virtual_register;
                        let Some(total_off) = offset.checked_add(*byte_offset) else {
                            if let Some(len) = self.slot_bytes.get(&slot).map(|b| b.len() as u32) {
                                self.flush_pending_overlap(&mut out, slot, 0, len, false)?;
                            }
                            out.push(inst.clone());
                            continue;
                        };
                        let Some(end_off) = (total_off as usize).checked_add(width as usize) else {
                            if let Some(len) = self.slot_bytes.get(&slot).map(|b| b.len() as u32) {
                                self.flush_pending_overlap(&mut out, slot, 0, len, false)?;
                            }
                            out.push(inst.clone());
                            continue;
                        };
                        if end_off > self.slot_bytes[&slot].len() {
                            let len = self.slot_bytes[&slot].len() as u32;
                            self.flush_pending_overlap(&mut out, slot, 0, len, false)?;
                            out.push(inst.clone());
                            continue;
                        }
                        let mut bytes = [SymByte::Const(0); 8];
                        let src_slice = &self.slot_bytes[&slot][(total_off as usize)..end_off];
                        bytes[..(width as usize)].copy_from_slice(src_slice);
                        let can_forward_base = (width == 8 || width == 4)
                            && !self.multi_def_vregs.contains(&dst)
                            && !inst.provenance.has_any_obligations()
                            && !self.obligation_read_insts.contains(&inst.id)
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && inst
                                .operands
                                .iter()
                                .all(|o| o.fixed_view.is_none() && o.tied_to.is_none());
                        let forward_gpr = can_forward_base
                            .then(|| {
                                if width == 8 {
                                    match_gpr_bytes(&bytes)
                                } else {
                                    match_gpr32_zero_ext_bytes(&bytes, &self.gpr_bytes)
                                }
                            })
                            .flatten()
                            .filter(|src_vreg| !self.multi_def_vregs.contains(src_vreg));
                        let forward_vec_half = if forward_gpr.is_none()
                            && width == 8
                            && can_forward_base
                            && can_extract
                            && let Some((src_vec, is_high)) = match_vec_half_bytes(&bytes)
                            && !self.multi_def_vregs.contains(&src_vec)
                        {
                            let key = if is_high {
                                self.keys.packed_high_to_gpr64
                            } else {
                                self.keys.packed_to_gpr64
                            };
                            key.map(|k| (src_vec, is_high, k))
                        } else {
                            None
                        };
                        let forward_gpr_splat8 = if forward_gpr.is_none()
                            && forward_vec_half.is_none()
                            && width == 8
                            && can_forward_base
                            && can_extract
                            && let Some(broadcast_key) = self.packed_keys.broadcast_gpr
                            && let Some(extract_key) = self.keys.packed_to_gpr64
                            && let Some((g, lane_bytes)) = self.match_gpr_splat_bytes(&bytes)
                            && lane_bytes < 8
                            && !self.multi_def_vregs.contains(&g)
                            && {
                                // Leave 16-byte splat halves to external store coalescing so a pair
                                // of 8-byte stores merges into a single 16-byte broadcast + store128.
                                let peer_off = (total_off as usize) ^ 8;
                                let slot_len = self.slot_bytes[&slot].len();
                                !(total_off.is_multiple_of(8)
                                    && peer_off + 8 <= slot_len
                                    && self.match_gpr_splat_bytes(
                                        &self.slot_bytes[&slot][peer_off..peer_off + 8],
                                    ) == Some((g, lane_bytes)))
                            } {
                            Some((g, lane_bytes, broadcast_key, extract_key))
                        } else {
                            None
                        };
                        let can_elide_flush = forward_gpr.is_some()
                            || forward_vec_half.is_some()
                            || forward_gpr_splat8.is_some()
                            || (self.load_overlaps_pending(slot, total_off, width)
                                && self.dst_consumed_only_symbolically(
                                    &orig_insts[(idx + 1)..],
                                    block,
                                    &block_local_ptrs,
                                    dst,
                                    src_slice,
                                ));
                        if !can_elide_flush {
                            self.flush_pending_overlap(&mut out, slot, total_off, width, false)?;
                        }
                        if !self.multi_def_vregs.contains(&dst) {
                            self.gpr_bytes.insert(dst, bytes);
                            if let Some((c, _)) = extract_const_pair(&bytes) {
                                self.gpr_const.insert(dst, c);
                            }
                            if let Some(src_vreg) = forward_gpr {
                                if let Some(orig) = self.resolve_ptr(src_vreg) {
                                    self.ptr_origin.insert(dst, orig);
                                }
                                let copy_row =
                                    constraint_row(self.environment, self.keys.copy_i64)?;
                                out.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::CopyI64,
                                    constraint: self.keys.copy_i64,
                                    operands: make_operands(copy_row, &[src_vreg, dst]),
                                    implicit_uses: copy_row.implicit_uses.clone(),
                                    implicit_defs: copy_row.implicit_defs.clone(),
                                    clobbers: copy_row.clobbers.clone(),
                                    provenance: inst.provenance.clone(),
                                });
                                self.mem_delete.insert(inst.id);
                                continue;
                            }
                            if let Some((src_vec, is_high, extract_key)) = forward_vec_half {
                                let extract_row = constraint_row(self.environment, extract_key)?;
                                let kind = if is_high {
                                    SelectedInstructionKind::PackedHighToGpr64
                                } else {
                                    SelectedInstructionKind::PackedToGpr64
                                };
                                out.push(SelectedInstruction {
                                    id: inst.id,
                                    kind,
                                    constraint: extract_key,
                                    operands: make_operands(extract_row, &[src_vec, dst]),
                                    implicit_uses: extract_row.implicit_uses.clone(),
                                    implicit_defs: extract_row.implicit_defs.clone(),
                                    clobbers: extract_row.clobbers.clone(),
                                    provenance: inst.provenance.clone(),
                                });
                                self.mem_delete.insert(inst.id);
                                continue;
                            }
                            if let Some((g, lane_bytes, broadcast_key, extract_key)) =
                                forward_gpr_splat8
                            {
                                let (_, splat_vec) = self.emit_def_inst(
                                    &mut out,
                                    SelectedInstructionKind::PackedBroadcastGpr {
                                        lane_bytes,
                                        half_width: true,
                                    },
                                    broadcast_key,
                                    &[g],
                                    true,
                                    SelectedInstructionProvenance::default(),
                                )?;
                                self.vec_high8_zero.insert(
                                    splat_vec,
                                    matches!(arch, target::Architecture::Aarch64),
                                );
                                let extract_row = constraint_row(self.environment, extract_key)?;
                                out.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::PackedToGpr64,
                                    constraint: extract_key,
                                    operands: make_operands(extract_row, &[splat_vec, dst]),
                                    implicit_uses: extract_row.implicit_uses.clone(),
                                    implicit_defs: extract_row.implicit_defs.clone(),
                                    clobbers: extract_row.clobbers.clone(),
                                    provenance: inst.provenance.clone(),
                                });
                                let vec_bytes = std::array::from_fn(|i| SymByte::VecLaneByte {
                                    vreg: splat_vec,
                                    byte_index: i as u8,
                                });
                                self.gpr_bytes.insert(dst, vec_bytes);
                                self.mem_delete.insert(inst.id);
                                continue;
                            }
                        }
                    } else if matches!(
                        inst.kind,
                        SelectedInstructionKind::Load64 { .. }
                            | SelectedInstructionKind::Load32 { .. }
                            | SelectedInstructionKind::Load16 { .. }
                    ) && inst.operands.len() == 2
                        && is_pure_provenance(&inst.provenance)
                        && !self.obligation_read_insts.contains(&inst.id)
                        && let Some(PtrOrigin::External { base, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                    {
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&base)
                            && !self.multi_def_vregs.contains(&dst)
                            && let Some(eff_off) = offset.checked_add(*byte_offset)
                            && external_offset_supported(arch, u64::from(eff_off))
                        {
                            let orig = ExtLoad8Origin {
                                base,
                                offset: eff_off,
                                inst_id: inst.id,
                            };
                            if matches!(inst.kind, SelectedInstructionKind::Load64 { .. }) {
                                self.ext_load8_origin.insert(dst, orig);
                            } else if matches!(inst.kind, SelectedInstructionKind::Load32 { .. }) {
                                self.ext_load4_origin.insert(dst, orig);
                            } else {
                                self.ext_load2_origin.insert(dst, orig);
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedReduceIntReg { .. }
                | SelectedInstructionKind::PackedMovemaskU8x16Reg
                | SelectedInstructionKind::PackedMovemaskU8x32Reg
                | SelectedInstructionKind::PackedMovemaskU32x4Reg
                | SelectedInstructionKind::PackedMovemaskU64x2Reg => {
                    if inst.operands.len() == 2 {
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            let mut bytes = [SymByte::Const(0); 8];
                            for (i, slot_byte) in bytes.iter_mut().enumerate().take(4) {
                                *slot_byte = SymByte::GprByte {
                                    vreg: dst,
                                    byte_index: i as u8,
                                };
                            }
                            self.gpr_bytes.insert(dst, bytes);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedToGpr64 => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&src)
                            && !self.multi_def_vregs.contains(&dst)
                        {
                            let bytes = std::array::from_fn(|i| SymByte::VecLaneByte {
                                vreg: src,
                                byte_index: i as u8,
                            });
                            self.gpr_bytes.insert(dst, bytes);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedHighToGpr64 => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&src)
                            && !self.multi_def_vregs.contains(&dst)
                        {
                            let bytes = std::array::from_fn(|i| SymByte::VecLaneByte {
                                vreg: src,
                                byte_index: (i + 8) as u8,
                            });
                            self.gpr_bytes.insert(dst, bytes);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedFromGpr64Pair => {
                    if inst.operands.len() == 3
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst
                            .operands
                            .iter()
                            .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                        && !inst.provenance.has_any_obligations()
                        && inst.provenance.edges.is_empty()
                    {
                        let lo = inst.operands[0].virtual_register;
                        let hi = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        let lo_bytes = self.gpr_bytes_or_symbolic(lo);
                        let hi_bytes = self.gpr_bytes_or_symbolic(hi);
                        if let Some(copy_key) = self.packed_keys.copy_128_reg
                            && let Some(v) = match_vec_lanes(&lo_bytes, 0)
                            && match_vec_lanes(&hi_bytes, 8) == Some(v)
                            && !self.multi_def_vregs.contains(&v)
                        {
                            let copy_row = constraint_row(self.environment, copy_key)?;
                            out.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::PackedCopy128Reg,
                                constraint: copy_key,
                                operands: make_operands(copy_row, &[v, dst]),
                                implicit_uses: copy_row.implicit_uses.clone(),
                                implicit_defs: copy_row.implicit_defs.clone(),
                                clobbers: copy_row.clobbers.clone(),
                                provenance: inst.provenance.clone(),
                            });
                            continue;
                        }
                        if let (Some(g_lo), Some(g_hi)) =
                            (match_gpr_bytes(&lo_bytes), match_gpr_bytes(&hi_bytes))
                            && let (Some(&orig_lo), Some(&orig_hi)) = (
                                self.ext_load8_origin.get(&g_lo),
                                self.ext_load8_origin.get(&g_hi),
                            )
                            && orig_lo.base == orig_hi.base
                            && orig_lo.offset.checked_add(8) == Some(orig_hi.offset)
                            && packed_mem_offset_supported(arch, orig_lo.offset, 16)
                        {
                            let load_row =
                                constraint_row(self.environment, self.packed_keys.load_128)?;
                            out.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::PackedLoad128 {
                                    byte_offset: orig_lo.offset,
                                },
                                constraint: self.packed_keys.load_128,
                                operands: make_operands(load_row, &[orig_lo.base, dst]),
                                implicit_uses: load_row.implicit_uses.clone(),
                                implicit_defs: load_row.implicit_defs.clone(),
                                clobbers: load_row.clobbers.clone(),
                                provenance: inst.provenance.clone(),
                            });
                            if !self.multi_def_vregs.contains(&dst) {
                                self.vec_high8_zero.insert(dst, false);
                            }
                            self.folded_ext_load_groups
                                .push(FoldedExtLoadGroup::from_pair(
                                    orig_lo.inst_id,
                                    Some(orig_hi.inst_id),
                                    inst.id,
                                ));
                            continue;
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedLoad128 { byte_offset }
                | SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset }
                | SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset } => {
                    let width = inst
                        .kind
                        .pointer_access()
                        .expect("outer arm matches PackedLoad128/64/32")
                        .2 as u32;
                    if inst.operands.len() == 2
                        && let Some(PtrOrigin::Local { slot, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                    {
                        let dst = inst.operands[1].virtual_register;
                        let total_off_opt = offset.checked_add(*byte_offset);
                        let in_bounds = total_off_opt.is_some_and(|total_off| {
                            (total_off as usize)
                                .checked_add(width as usize)
                                .is_some_and(|end| end <= self.slot_bytes[&slot].len())
                        });
                        let all_known = in_bounds
                            && total_off_opt.is_some_and(|total_off| {
                                !self.slot_bytes[&slot]
                                    [(total_off as usize)..(total_off as usize + width as usize)]
                                    .iter()
                                    .any(|b| matches!(b, SymByte::Unknown))
                            });
                        if let Some(total_off) = total_off_opt
                            && all_known
                            && inst.implicit_uses.is_empty()
                            && inst.implicit_defs.is_empty()
                            && inst
                                .operands
                                .iter()
                                .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                            && !inst.provenance.has_any_obligations()
                            && !self.obligation_read_insts.contains(&inst.id)
                            && let Some(copy_key) = self.packed_keys.copy_128_reg
                        {
                            let need_zero_ext_to_16 =
                                width <= 8 && !(width == 8 && self.low8_only_vregs.contains(&dst));
                            let (_, resolved_v) = self.resolve_packed_local_slice(
                                &mut out,
                                slot,
                                total_off,
                                width,
                                need_zero_ext_to_16,
                                None,
                            )?;
                            if !self.multi_def_vregs.contains(&dst) {
                                if width <= 8 && need_zero_ext_to_16 {
                                    self.vec_high8_zero.insert(dst, true);
                                } else if width == 8 {
                                    let high_zero = self
                                        .vec_high8_zero
                                        .get(&resolved_v)
                                        .copied()
                                        .unwrap_or(false);
                                    self.vec_high8_zero.insert(dst, high_zero);
                                }
                            }
                            let copy_row = constraint_row(self.environment, copy_key)?;
                            out.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::PackedCopy128Reg,
                                constraint: copy_key,
                                operands: make_operands(copy_row, &[resolved_v, dst]),
                                implicit_uses: copy_row.implicit_uses.clone(),
                                implicit_defs: copy_row.implicit_defs.clone(),
                                clobbers: copy_row.clobbers.clone(),
                                provenance: inst.provenance.clone(),
                            });
                            self.mem_delete.insert(inst.id);
                            continue;
                        }
                        if let Some(total_off) = total_off_opt {
                            self.flush_pending_overlap(&mut out, slot, total_off, width, false)?;
                        } else if let Some(len) = self.slot_bytes.get(&slot).map(|b| b.len() as u32)
                        {
                            self.flush_pending_overlap(&mut out, slot, 0, len, false)?;
                        }
                    } else if inst.operands.len() == 2
                        && width == 16
                        && let Some(PtrOrigin::External { base, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                        && let Some(total_off) = offset.checked_add(*byte_offset)
                        && let Some(&stored_vec) = self.ext_vec_store_origin.get(&(base, total_off))
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst
                            .operands
                            .iter()
                            .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                        && !inst.provenance.has_any_obligations()
                        && !self.obligation_read_insts.contains(&inst.id)
                        && let Some(copy_key) = self.packed_keys.copy_128_reg
                    {
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            let high_zero = self
                                .vec_high8_zero
                                .get(&stored_vec)
                                .copied()
                                .unwrap_or(false);
                            self.vec_high8_zero.insert(dst, high_zero);
                        }
                        let copy_row = constraint_row(self.environment, copy_key)?;
                        out.push(SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::PackedCopy128Reg,
                            constraint: copy_key,
                            operands: make_operands(copy_row, &[stored_vec, dst]),
                            implicit_uses: copy_row.implicit_uses.clone(),
                            implicit_defs: copy_row.implicit_defs.clone(),
                            clobbers: copy_row.clobbers.clone(),
                            provenance: inst.provenance.clone(),
                        });
                        self.mem_delete.insert(inst.id);
                        continue;
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedStore128 { byte_offset }
                | SelectedInstructionKind::PackedStore64 { byte_offset }
                | SelectedInstructionKind::PackedStore32 { byte_offset } => {
                    let width = inst
                        .kind
                        .pointer_access()
                        .expect("outer arm matches PackedStore128/64/32")
                        .2 as u32;
                    if inst.operands.len() == 2
                        && let Some(PtrOrigin::Local { slot, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                    {
                        let src_v = inst.operands[1].virtual_register;
                        let is_multi_def = self.multi_def_vregs.contains(&src_v);
                        if let Some(total_off) = offset.checked_add(*byte_offset)
                            && let Some(end_off) = total_off.checked_add(width)
                            && self
                                .slot_bytes
                                .get(&slot)
                                .is_some_and(|b| (end_off as usize) <= b.len())
                        {
                            if is_pure_provenance(&inst.provenance) && !is_multi_def {
                                self.record_local_vec_write(
                                    &mut out, slot, total_off, width, src_v,
                                )?;
                                self.mem_delete.insert(inst.id);
                                continue;
                            }
                            self.flush_pending_overlap(&mut out, slot, total_off, width, true)?;
                            if let Some(target) = self.slot_bytes.get_mut(&slot) {
                                let is_zero = self.materialized_zero_xmm == Some(src_v);
                                if is_zero {
                                    target[(total_off as usize)..(end_off as usize)]
                                        .fill(SymByte::Const(0));
                                    self.maybe_complete_local_vec_chunk(slot, total_off, width);
                                } else if !is_multi_def {
                                    for i in 0..(width as usize) {
                                        target[(total_off as usize) + i] = SymByte::VecLaneByte {
                                            vreg: src_v,
                                            byte_index: i as u8,
                                        };
                                    }
                                    self.maybe_complete_local_vec_chunk(slot, total_off, width);
                                } else {
                                    target[(total_off as usize)..(end_off as usize)]
                                        .fill(SymByte::Unknown);
                                }
                            }
                        } else if let Some(len) = self.slot_bytes.get(&slot).map(|b| b.len() as u32)
                        {
                            self.flush_pending_overlap(&mut out, slot, 0, len, true)?;
                            if let Some(target) = self.slot_bytes.get_mut(&slot) {
                                target.fill(SymByte::Unknown);
                            }
                        }
                    } else {
                        self.invalidate_ext_loads_only();
                        if inst.operands.len() == 2
                            && let Some(PtrOrigin::External { base, offset }) =
                                self.resolve_ptr(inst.operands[0].virtual_register)
                            && let Some(total_off) = offset.checked_add(*byte_offset)
                        {
                            self.invalidate_ext_vec_stores_for_write(base, total_off, width);
                            let source_vec = inst.operands[1].virtual_register;
                            if width == 16
                                && !self.multi_def_vregs.contains(&base)
                                && !self.multi_def_vregs.contains(&source_vec)
                            {
                                self.ext_vec_store_origin
                                    .insert((base, total_off), source_vec);
                            }
                        } else {
                            self.ext_vec_store_origin.clear();
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::CopyFloat64 => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst)
                            && !self.multi_def_vregs.contains(&src)
                        {
                            let root = self.fpr_copy_origin.get(&src).copied().unwrap_or(src);
                            self.fpr_copy_origin.insert(dst, root);
                            if let Some(&g) = self.bits_to_f32_origin.get(&src) {
                                self.bits_to_f32_origin.insert(dst, g);
                            }
                            if let Some(&g) = self.bits_to_f64_origin.get(&src) {
                                self.bits_to_f64_origin.insert(dst, g);
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::BitsToFloat32 => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&src)
                            && !self.multi_def_vregs.contains(&dst)
                        {
                            self.bits_to_f32_origin.insert(dst, src);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::BitsToFloat64 => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&src)
                            && !self.multi_def_vregs.contains(&dst)
                        {
                            self.bits_to_f64_origin.insert(dst, src);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::Float32ToBits => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            if let Some(&g_raw) = self.bits_to_f32_origin.get(&src)
                                && !self.multi_def_vregs.contains(&g_raw)
                            {
                                let mut bytes = self.gpr_bytes_or_symbolic(g_raw);
                                bytes[4..8].fill(SymByte::Const(0));
                                self.gpr_bytes.insert(dst, bytes);
                                if let Some(&orig) = self.ext_load4_origin.get(&g_raw) {
                                    self.ext_load4_origin.insert(dst, orig);
                                }
                            } else if !self.multi_def_vregs.contains(&src) {
                                let root_fpr =
                                    self.fpr_copy_origin.get(&src).copied().unwrap_or(src);
                                // Unify repeated Float32ToBits of the same f32 vreg so `[x, x, x, x]`
                                // splat patterns see identical GPR bytes across all 4 lanes.
                                let canon = self.bits_to_f32_origin.get_or_insert(root_fpr, dst);
                                if canon != dst {
                                    let bytes = self.gpr_bytes_or_symbolic(canon);
                                    self.gpr_bytes.insert(dst, bytes);
                                }
                                self.gpr_to_fpr_origin.insert(canon, (root_fpr, false));
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::Float64ToBits => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            if let Some(&g_raw) = self.bits_to_f64_origin.get(&src)
                                && !self.multi_def_vregs.contains(&g_raw)
                            {
                                let bytes = self.gpr_bytes_or_symbolic(g_raw);
                                self.gpr_bytes.insert(dst, bytes);
                                if let Some(&orig) = self.ext_load8_origin.get(&g_raw) {
                                    self.ext_load8_origin.insert(dst, orig);
                                }
                            } else if !self.multi_def_vregs.contains(&src) {
                                let root_fpr =
                                    self.fpr_copy_origin.get(&src).copied().unwrap_or(src);
                                // Unify repeated Float64ToBits of the same f64 vreg so `[x, x]`
                                // splat patterns see identical GPR bytes across both lanes.
                                let canon = self.bits_to_f64_origin.get_or_insert(root_fpr, dst);
                                if canon != dst {
                                    let bytes = self.gpr_bytes_or_symbolic(canon);
                                    self.gpr_bytes.insert(dst, bytes);
                                }
                                self.gpr_to_fpr_origin.insert(canon, (root_fpr, true));
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedBitAndI16x8Reg
                | SelectedInstructionKind::PackedBitAndU32x4Reg
                | SelectedInstructionKind::PackedBitAndU8x16Reg => {
                    if inst.operands.len() == 3 {
                        let a = inst.operands[0].virtual_register;
                        let b = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst)
                            && !self.multi_def_vregs.contains(&a)
                            && !self.multi_def_vregs.contains(&b)
                        {
                            self.bit_and_origin.insert(dst, (a, b));
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedBitAndNotI16x8Reg
                | SelectedInstructionKind::PackedBitAndNotU32x4Reg => {
                    if inst.operands.len() == 3 {
                        let mask = inst.operands[0].virtual_register;
                        let val = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst)
                            && !self.multi_def_vregs.contains(&mask)
                            && !self.multi_def_vregs.contains(&val)
                        {
                            self.bit_andnot_origin.insert(dst, (mask, val));
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedBitOrU32x4Reg
                | SelectedInstructionKind::PackedBitOrU8x16Reg => {
                    if inst.operands.len() == 3
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst
                            .operands
                            .iter()
                            .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                        && let Some((bsl_key, bsl_row)) = bsl_target
                        && bsl_row.operands.len() == 4
                        && bsl_row.implicit_uses.is_empty()
                        && bsl_row.implicit_defs.is_empty()
                        && bsl_row
                            .clobbers
                            .iter()
                            .all(|u| inst.clobbers.contains(u) || !self.flag_units.contains(u))
                    {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        let match_pair = |and_v: VirtualRegisterId, andn_v: VirtualRegisterId| {
                            let &(a, b) = self.bit_and_origin.get(&and_v)?;
                            let &(mask, if_false) = self.bit_andnot_origin.get(&andn_v)?;
                            if a == mask {
                                Some((mask, b, if_false))
                            } else if b == mask {
                                Some((mask, a, if_false))
                            } else {
                                None
                            }
                        };
                        if let Some((mask, if_true, if_false)) =
                            match_pair(lhs, rhs).or_else(|| match_pair(rhs, lhs))
                            && !self.multi_def_vregs.contains(&mask)
                            && !self.multi_def_vregs.contains(&if_true)
                            && !self.multi_def_vregs.contains(&if_false)
                        {
                            out.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::PackedBitSelectI16x8Reg,
                                constraint: bsl_key,
                                operands: make_operands(bsl_row, &[mask, if_true, if_false, dst]),
                                implicit_uses: bsl_row.implicit_uses.clone(),
                                implicit_defs: bsl_row.implicit_defs.clone(),
                                clobbers: bsl_row.clobbers.clone(),
                                provenance: inst.provenance.clone(),
                            });
                            continue;
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::StoreFloat64Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if self.local_slots.contains(slot) => {
                    let val = inst.operands[0].virtual_register;
                    if let Some(end) = (*byte_offset as usize).checked_add(8)
                        && self.slot_bytes.get(slot).is_some_and(|b| end <= b.len())
                    {
                        self.flush_pending_overlap(&mut out, *slot, *byte_offset, 8, true)?;
                        let target = self.slot_bytes.get_mut(slot).unwrap();
                        let root_fpr = self.fpr_copy_origin.get(&val).copied().unwrap_or(val);
                        if !self.multi_def_vregs.contains(&root_fpr) {
                            for i in 0..8usize {
                                target[(*byte_offset as usize) + i] = SymByte::FprByte {
                                    vreg: root_fpr,
                                    byte_index: i as u8,
                                };
                            }
                        } else {
                            target[(*byte_offset as usize)..end].fill(SymByte::Unknown);
                        }
                    } else if let Some(len) = self.slot_bytes.get(slot).map(|b| b.len() as u32) {
                        self.flush_pending_overlap(&mut out, *slot, 0, len, false)?;
                        if let Some(target) = self.slot_bytes.get_mut(slot) {
                            target.fill(SymByte::Unknown);
                        }
                    }
                    out.push(inst.clone());
                }
                _ if matches!(
                    inst.kind.direct_frame_access(),
                    Some((FrameStorageSlotId::Local(slot), true, _, width))
                        if width <= 8 && self.local_slots.contains(&slot)
                ) =>
                {
                    let Some((FrameStorageSlotId::Local(slot), true, byte_offset, width)) =
                        inst.kind.direct_frame_access()
                    else {
                        unreachable!()
                    };
                    let width = width as u32;
                    let val = inst.operands[0].virtual_register;
                    if let Some(end) = (byte_offset as usize).checked_add(width as usize)
                        && self.slot_bytes.get(&slot).is_some_and(|b| end <= b.len())
                    {
                        self.flush_pending_overlap(&mut out, slot, byte_offset, width, true)?;
                        let bytes = self.gpr_bytes_or_symbolic(val);
                        let target = self.slot_bytes.get_mut(&slot).unwrap();
                        target[(byte_offset as usize)..end]
                            .copy_from_slice(&bytes[..(width as usize)]);
                        self.maybe_complete_local_vec_chunk(slot, byte_offset, width);
                    } else if let Some(len) = self.slot_bytes.get(&slot).map(|b| b.len() as u32) {
                        self.flush_pending_overlap(&mut out, slot, 0, len, false)?;
                        if let Some(target) = self.slot_bytes.get_mut(&slot) {
                            target.fill(SymByte::Unknown);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedStore128Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if self.local_slots.contains(slot) => {
                    let src_v = inst.operands[0].virtual_register;
                    if let Some(end) = (*byte_offset as usize).checked_add(16)
                        && self.slot_bytes.get(slot).is_some_and(|b| end <= b.len())
                    {
                        self.flush_pending_overlap(&mut out, *slot, *byte_offset, 16, true)?;
                        let target = self.slot_bytes.get_mut(slot).unwrap();
                        let is_zero = self.materialized_zero_xmm == Some(src_v);
                        if is_zero {
                            target[(*byte_offset as usize)..end].fill(SymByte::Const(0));
                            self.maybe_complete_local_vec_chunk(*slot, *byte_offset, 16);
                        } else if !self.multi_def_vregs.contains(&src_v) {
                            for i in 0..16 {
                                target[(*byte_offset as usize) + i] = SymByte::VecLaneByte {
                                    vreg: src_v,
                                    byte_index: i as u8,
                                };
                            }
                            self.maybe_complete_local_vec_chunk(*slot, *byte_offset, 16);
                        } else {
                            target[(*byte_offset as usize)..end].fill(SymByte::Unknown);
                        }
                    } else if let Some(len) = self.slot_bytes.get(slot).map(|b| b.len() as u32) {
                        self.flush_pending_overlap(&mut out, *slot, 0, len, false)?;
                        if let Some(target) = self.slot_bytes.get_mut(slot) {
                            target.fill(SymByte::Unknown);
                        }
                    }
                    out.push(inst.clone());
                }
                _ if matches!(
                    inst.kind.direct_frame_access(),
                    Some((FrameStorageSlotId::Local(slot), false, ..)) if self.local_slots.contains(&slot)
                ) =>
                {
                    let Some((FrameStorageSlotId::Local(slot), false, byte_offset, width)) =
                        inst.kind.direct_frame_access()
                    else {
                        unreachable!()
                    };
                    self.flush_pending_overlap(&mut out, slot, byte_offset, width as u32, false)?;
                    out.push(inst.clone());
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } => {
                    let ptr = inst.operands[0].virtual_register;
                    let val = inst.operands[1].virtual_register;
                    match self.resolve_ptr(ptr) {
                        Some(PtrOrigin::Local { slot, offset }) => {
                            let sz = *byte_size as u32;
                            if let Some(off) = offset.checked_add(*byte_offset)
                                && let Some(end) = (off as usize).checked_add(sz as usize)
                                && self.slot_bytes.get(&slot).is_some_and(|b| end <= b.len())
                            {
                                self.flush_pending_overlap(&mut out, slot, off, sz, true)?;
                                let src_bytes = self.gpr_bytes_or_symbolic(val);
                                let target = self.slot_bytes.get_mut(&slot).unwrap();
                                target[(off as usize)..end]
                                    .copy_from_slice(&src_bytes[..(sz as usize)]);
                                self.maybe_complete_local_vec_chunk(slot, off, sz);
                            } else if let Some(len) =
                                self.slot_bytes.get(&slot).map(|b| b.len() as u32)
                            {
                                self.flush_pending_overlap(&mut out, slot, 0, len, false)?;
                                if let Some(target) = self.slot_bytes.get_mut(&slot) {
                                    target.fill(SymByte::Unknown);
                                }
                            }
                            out.push(inst.clone());
                        }
                        Some(PtrOrigin::External { base, offset })
                            if offset
                                .checked_add(*byte_offset)
                                .is_some_and(|s| external_offset_supported(arch, u64::from(s))) =>
                        {
                            let eff_off = offset + *byte_offset;
                            self.emit_external_store(
                                &mut out, inst, base, eff_off, *byte_size, val,
                            )?;
                            self.invalidate_ext_loads();
                        }
                        _ => {
                            self.invalidate_ext_loads();
                            out.push(inst.clone());
                        }
                    }
                }
                _ => {
                    if matches!(inst.kind, SelectedInstructionKind::PackedMaterializeZero)
                        && inst.operands.len() == 1
                    {
                        let dst = inst.operands[0].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            self.vec_high8_zero.insert(dst, true);
                            if self.materialized_zero_xmm.is_none() {
                                self.materialized_zero_xmm = Some(dst);
                            }
                        }
                        out.push(inst.clone());
                    } else if matches!(inst.kind, SelectedInstructionKind::ZeroBytes)
                        && inst.operands.len() == 3
                        && let Some(PtrOrigin::Local { slot, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                        && let Some(&len) = self.gpr_const.get(&inst.operands[1].virtual_register)
                        && let Ok(len_u32) = u32::try_from(len)
                        && let Some(end) = offset.checked_add(len_u32)
                        && self
                            .slot_bytes
                            .get(&slot)
                            .is_some_and(|b| (end as usize) <= b.len())
                    {
                        self.flush_pending_overlap(&mut out, slot, offset, len_u32, true)?;
                        if let Some(target) = self.slot_bytes.get_mut(&slot) {
                            target[(offset as usize)..(end as usize)].fill(SymByte::Const(0));
                        }
                        out.push(inst.clone());
                    } else if is_call_like_inst(&inst.kind) {
                        self.flush_all_pending(&mut out)?;
                        self.clear_call_clobbered_state();
                        out.push(inst.clone());
                    } else if let Some(spec) = packed_op_spec(&inst.kind) {
                        if let Some(promotion) = self.packed_promotion(inst, spec) {
                            self.promote_packed_inst(&mut out, inst, spec, promotion)?;
                        } else {
                            for i in 0..spec.in_count {
                                if let Some(PtrOrigin::Local { slot, offset }) =
                                    self.resolve_ptr(inst.operands[i].virtual_register)
                                {
                                    self.flush_pending_overlap(
                                        &mut out,
                                        slot,
                                        offset,
                                        spec.in_widths[i],
                                        false,
                                    )?;
                                }
                            }
                            if let Some(PtrOrigin::Local { slot, offset }) =
                                self.resolve_ptr(inst.operands[spec.in_count].virtual_register)
                            {
                                if let Some(end) =
                                    (offset as usize).checked_add(spec.out_bytes as usize)
                                    && self.slot_bytes.get(&slot).is_some_and(|b| end <= b.len())
                                {
                                    self.flush_pending_overlap(
                                        &mut out,
                                        slot,
                                        offset,
                                        spec.out_bytes,
                                        true,
                                    )?;
                                    if let Some(bytes) = self.slot_bytes.get_mut(&slot) {
                                        bytes[(offset as usize)..end].fill(SymByte::Unknown);
                                    }
                                } else if let Some(len) =
                                    self.slot_bytes.get(&slot).map(|b| b.len() as u32)
                                {
                                    self.flush_pending_overlap(&mut out, slot, 0, len, false)?;
                                    if let Some(bytes) = self.slot_bytes.get_mut(&slot) {
                                        bytes.fill(SymByte::Unknown);
                                    }
                                }
                            } else {
                                self.invalidate_ext_loads();
                            }
                            out.push(inst.clone());
                        }
                    } else if matches!(inst.kind, SelectedInstructionKind::StoreEncodedScalar)
                        && inst.operands.len() == 6
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && !inst
                            .operands
                            .iter()
                            .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                        && let Some(&codec) = self.gpr_const.get(&inst.operands[1].virtual_register)
                        && matches!(codec & 0xff, 1 | 2 | 4 | 8)
                        && let Some(store_key) = self.keys.store
                        && let Some(store_row) = self.environment.constraint(store_key)
                        && store_row.operands.len() == 2
                        && store_row.implicit_uses.is_empty()
                        && store_row.implicit_defs.is_empty()
                        && store_row
                            .operands
                            .iter()
                            .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                    {
                        let byte_size = (codec & 0xff) as u8;
                        let ptr = inst.operands[0].virtual_register;
                        let val = inst.operands[2].virtual_register;
                        let store_inst = SelectedInstruction {
                            id: inst.id,
                            kind: SelectedInstructionKind::Store {
                                byte_offset: 0,
                                byte_size,
                            },
                            constraint: store_key,
                            operands: make_operands(store_row, &[ptr, val]),
                            implicit_uses: store_row.implicit_uses.clone(),
                            implicit_defs: store_row.implicit_defs.clone(),
                            clobbers: store_row.clobbers.clone(),
                            provenance: inst.provenance.clone(),
                        };
                        match self.resolve_ptr(ptr) {
                            Some(PtrOrigin::Local { slot, offset }) => {
                                let sz = u32::from(byte_size);
                                if let Some(end) = (offset as usize).checked_add(sz as usize)
                                    && self.slot_bytes.get(&slot).is_some_and(|b| end <= b.len())
                                {
                                    self.flush_pending_overlap(&mut out, slot, offset, sz, true)?;
                                    let src_bytes = self.gpr_bytes_or_symbolic(val);
                                    let target = self.slot_bytes.get_mut(&slot).unwrap();
                                    target[(offset as usize)..end]
                                        .copy_from_slice(&src_bytes[..(sz as usize)]);
                                    self.maybe_complete_local_vec_chunk(slot, offset, sz);
                                } else if let Some(len) =
                                    self.slot_bytes.get(&slot).map(|b| b.len() as u32)
                                {
                                    self.flush_pending_overlap(&mut out, slot, 0, len, false)?;
                                    if let Some(target) = self.slot_bytes.get_mut(&slot) {
                                        target.fill(SymByte::Unknown);
                                    }
                                }
                                out.push(store_inst);
                            }
                            Some(PtrOrigin::External { base, offset })
                                if external_offset_supported(arch, u64::from(offset)) =>
                            {
                                self.emit_external_store(
                                    &mut out,
                                    &store_inst,
                                    base,
                                    offset,
                                    byte_size,
                                    val,
                                )?;
                                self.invalidate_ext_loads();
                            }
                            _ => {
                                self.invalidate_ext_loads();
                                out.push(store_inst);
                            }
                        }
                    } else if matches!(inst.kind, SelectedInstructionKind::LoadEncodedScalar)
                        && inst.operands.len() == 6
                        && inst.implicit_uses.is_empty()
                        && inst.implicit_defs.is_empty()
                        && !inst
                            .operands
                            .iter()
                            .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                        && let Some(&codec) = self.gpr_const.get(&inst.operands[1].virtual_register)
                        && matches!(codec & 0xff, 1 | 2 | 4 | 8)
                        && let Some((load_kind, load_key)) =
                            match (codec & 0xff) as u8 {
                                1 => self.keys.load8.map(|k| {
                                    (SelectedInstructionKind::Load8 { byte_offset: 0 }, k)
                                }),
                                2 => self.keys.load16.map(|k| {
                                    (SelectedInstructionKind::Load16 { byte_offset: 0 }, k)
                                }),
                                4 => self.keys.load32.map(|k| {
                                    (SelectedInstructionKind::Load32 { byte_offset: 0 }, k)
                                }),
                                8 => self.keys.load64.map(|k| {
                                    (SelectedInstructionKind::Load64 { byte_offset: 0 }, k)
                                }),
                                _ => None,
                            }
                        && let Some(load_row) = self.environment.constraint(load_key)
                        && load_row.operands.len() == 2
                        && load_row
                            .operands
                            .iter()
                            .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                        && let Some(copy_row) = self.environment.constraint(self.keys.copy_i64)
                        && copy_row.operands.len() == 2
                        && copy_row
                            .operands
                            .iter()
                            .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
                    {
                        let byte_size = (codec & 0xff) as u8;
                        let is_signed = (codec & 0x100) != 0 && byte_size < 8;
                        let ptr = inst.operands[0].virtual_register;
                        let dst = inst.operands[5].virtual_register;
                        let loaded_slice = if !self.multi_def_vregs.contains(&dst)
                            && !inst.provenance.has_any_obligations()
                            && !self.obligation_read_insts.contains(&inst.id)
                            && let Some(PtrOrigin::Local { slot, offset }) = self.resolve_ptr(ptr)
                        {
                            let start = offset as usize;
                            start.checked_add(usize::from(byte_size)).and_then(|end| {
                                self.slot_bytes
                                    .get(&slot)
                                    .filter(|bytes| end <= bytes.len())
                                    .map(|bytes| &bytes[start..end])
                            })
                        } else {
                            None
                        };
                        let loaded_gpr_bytes = loaded_slice.map(|slice| {
                            let fill = if is_signed {
                                match slice[usize::from(byte_size) - 1] {
                                    SymByte::Const(b) if (b & 0x80) != 0 => SymByte::Const(0xff),
                                    SymByte::Const(_) => SymByte::Const(0),
                                    SymByte::VecLaneByte { .. }
                                    | SymByte::GprByte { .. }
                                    | SymByte::FprByte { .. }
                                    | SymByte::Unknown => SymByte::Unknown,
                                }
                            } else {
                                SymByte::Const(0)
                            };
                            let mut bytes = [fill; 8];
                            bytes[..usize::from(byte_size)].copy_from_slice(slice);
                            bytes
                        });
                        let forwarded_gpr = loaded_slice
                            .and_then(match_gpr_bytes)
                            .filter(|src_vreg| !self.multi_def_vregs.contains(src_vreg));
                        if let Some(src_vreg) = forwarded_gpr {
                            let ext_kind = match (is_signed, byte_size) {
                                (true, 1) => SelectedInstructionKind::SignExtendI8,
                                (true, 2) => SelectedInstructionKind::SignExtendI16,
                                (true, 4) => SelectedInstructionKind::SignExtendI32,
                                (false, 1) => SelectedInstructionKind::ZeroExtendU8,
                                (false, 2) => SelectedInstructionKind::ZeroExtendU16,
                                (false, 4) => SelectedInstructionKind::ZeroExtendU32,
                                (_, 8) => SelectedInstructionKind::CopyI64,
                                _ => unreachable!(),
                            };
                            if let Some(bytes) = loaded_gpr_bytes {
                                self.gpr_bytes.insert(dst, bytes);
                            }
                            out.push(SelectedInstruction {
                                id: inst.id,
                                kind: ext_kind,
                                constraint: self.keys.copy_i64,
                                operands: make_operands(copy_row, &[src_vreg, dst]),
                                implicit_uses: copy_row.implicit_uses.clone(),
                                implicit_defs: copy_row.implicit_defs.clone(),
                                clobbers: copy_row.clobbers.clone(),
                                provenance: inst.provenance.clone(),
                            });
                            self.mem_delete.insert(inst.id);
                        } else {
                            if let Some(PtrOrigin::Local { slot, offset }) = self.resolve_ptr(ptr) {
                                self.flush_pending_overlap(
                                    &mut out,
                                    slot,
                                    offset,
                                    u32::from(byte_size),
                                    false,
                                )?;
                            }
                            if let Some(bytes) = loaded_gpr_bytes {
                                self.gpr_bytes.insert(dst, bytes);
                            }
                            if is_signed {
                                let raw = self.alloc_gpr_vreg(inst.id, 1);
                                out.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: load_kind,
                                    constraint: load_key,
                                    operands: make_operands(load_row, &[ptr, raw]),
                                    implicit_uses: load_row.implicit_uses.clone(),
                                    implicit_defs: load_row.implicit_defs.clone(),
                                    clobbers: load_row.clobbers.clone(),
                                    provenance: inst.provenance.clone(),
                                });
                                let sign_ext_kind = match byte_size {
                                    1 => SelectedInstructionKind::SignExtendI8,
                                    2 => SelectedInstructionKind::SignExtendI16,
                                    4 => SelectedInstructionKind::SignExtendI32,
                                    _ => unreachable!(),
                                };
                                let ext_inst = self.make_inst(
                                    sign_ext_kind,
                                    self.keys.copy_i64,
                                    &[raw, dst],
                                    SelectedInstructionProvenance::default(),
                                )?;
                                // `inst.id` now defines `raw` (keeping memory-access provenance
                                // on the load), while `ext_inst.id` defines `dst`. Rehome `dst`'s
                                // origin so downstream spill derivation locates `dst`'s true def.
                                self.rehomed_origins.push((dst, inst.id, ext_inst.id, 1));
                                out.push(ext_inst);
                            } else {
                                out.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: load_kind,
                                    constraint: load_key,
                                    operands: make_operands(load_row, &[ptr, dst]),
                                    implicit_uses: load_row.implicit_uses.clone(),
                                    implicit_defs: load_row.implicit_defs.clone(),
                                    clobbers: load_row.clobbers.clone(),
                                    provenance: inst.provenance.clone(),
                                });
                            }
                        }
                    } else {
                        // Any unhandled instruction that references a promoted local
                        // slot pointer (such as scalar float loads/stores or
                        // non-constant encoded scalar ops) must observe flushed
                        // pending vector writes and invalidate stale symbolic bytes.
                        if !self.slot_bytes.is_empty() {
                            if let Some(access) = inst.kind.frame_slot_access()
                                && let FrameStorageSlotId::Local(slot) = access.slot
                                && let Some(len) =
                                    self.slot_bytes.get(&slot).map(|b| b.len() as u32)
                            {
                                self.flush_pending_overlap(&mut out, slot, 0, len, false)?;
                                if let Some(bytes) = self.slot_bytes.get_mut(&slot) {
                                    bytes.fill(SymByte::Unknown);
                                }
                            }
                            for op in &inst.operands {
                                if let Some(PtrOrigin::Local { slot, .. }) =
                                    self.resolve_ptr(op.virtual_register)
                                    && let Some(len) =
                                        self.slot_bytes.get(&slot).map(|b| b.len() as u32)
                                {
                                    self.flush_pending_overlap(&mut out, slot, 0, len, false)?;
                                    if let Some(bytes) = self.slot_bytes.get_mut(&slot) {
                                        bytes.fill(SymByte::Unknown);
                                    }
                                }
                            }
                        }
                        if !inst_preserves_ext_loads(&inst.kind) {
                            self.invalidate_ext_loads();
                        }
                        out.push(inst.clone());
                    }
                }
            }
        }

        self.current_flags_live = false;
        Ok(out)
    }

    pub(super) fn load_overlaps_pending(
        &self,
        slot: LocalStorageSlotId,
        off: u32,
        len: u32,
    ) -> bool {
        let Some(entries) = self.pending_vec_writes.get(&slot) else {
            return false;
        };
        let end = off.saturating_add(len);
        entries
            .iter()
            .any(|e| e.offset < end && off < e.offset.saturating_add(e.len))
    }

    fn vreg_escapes_current_block(&self, block: &SelectedBlock, vreg: VirtualRegisterId) -> bool {
        if self
            .vreg_use_blocks
            .get(vreg.0)
            .is_some_and(|&use_block| use_block != self.current_block_idx)
        {
            return true;
        }
        let term = terminator_instruction(&block.terminator);
        if term.operands.iter().any(|op| op.virtual_register == vreg) {
            return true;
        }
        for succ in terminator_successors(&block.terminator) {
            let mut escapes = false;
            successor_registers(succ, |role, reg| {
                if reg == vreg
                    && matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                    )
                {
                    escapes = true;
                }
            });
            if escapes {
                return true;
            }
        }
        false
    }

    /// Conservatively check whether every downstream use of `loaded_vreg` (within this block)
    /// consumes `loaded_slice` purely through dead Local stores or promotable External stores,
    /// meaning the memory load can avoid flushing.
    pub(super) fn dst_consumed_only_symbolically(
        &self,
        rest: &[SelectedInstruction],
        block: &SelectedBlock,
        block_local_ptrs: &StampMap<PtrOrigin>,
        loaded_vreg: VirtualRegisterId,
        loaded_slice: &[SymByte],
    ) -> bool {
        if self.multi_def_vregs.contains(&loaded_vreg)
            || self.vreg_escapes_current_block(block, loaded_vreg)
        {
            return false;
        }

        // Only permit CopyI64, dead Store64(Local)/Store(Local), or Store(External) matching a
        // promotable pattern; no chained external reads or arithmetic.
        let mut tracked = TrackedVregs::new(loaded_vreg);
        let arch = self.environment.physical().model().architecture;
        let is_low_vec = (loaded_slice.len() == 4 || loaded_slice.len() == 8)
            && match_vec_lanes(loaded_slice, 0).is_some();

        for (at, inst) in rest.iter().enumerate() {
            if is_call_like_inst(&inst.kind) {
                // A call consumes any tracked operand passed into it and clobbers
                // vector-lane `gpr_bytes` for every later instruction in the block.
                return !rest[at..].iter().any(|later| {
                    later
                        .operands
                        .iter()
                        .any(|op| tracked.contains(op.virtual_register))
                });
            }
            #[allow(clippy::wildcard_enum_match_arm)]
            // Only CopyI64 and specific local/external stores may consume a symbolically tracked register; all other ops fail closed (`false`).
            match &inst.kind {
                SelectedInstructionKind::CopyI64
                    if inst.operands.len() == 2
                        && tracked.contains(inst.operands[0].virtual_register) =>
                {
                    let dst = inst.operands[1].virtual_register;
                    if self.multi_def_vregs.contains(&dst)
                        || self.vreg_escapes_current_block(block, dst)
                    {
                        return false;
                    }
                    tracked.push_unique(dst);
                }
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    ..
                } if self.local_slots.contains(s) => {
                    if tracked.contains(inst.operands[0].virtual_register)
                        && self.slot_read_raw_later(&rest[(at + 1)..], block_local_ptrs, *s)
                    {
                        return false;
                    }
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } => {
                    if tracked.contains(inst.operands[0].virtual_register) {
                        return false;
                    }
                    if tracked.contains(inst.operands[1].virtual_register) {
                        let ptr = inst.operands[0].virtual_register;
                        match block_local_ptrs
                            .get(ptr.0)
                            .copied()
                            .or_else(|| self.resolve_ptr(ptr))
                        {
                            Some(PtrOrigin::Local { slot, .. }) => {
                                if self.slot_read_raw_later(
                                    &rest[(at + 1)..],
                                    block_local_ptrs,
                                    slot,
                                ) {
                                    return false;
                                }
                            }
                            Some(PtrOrigin::External { offset, .. }) => {
                                let eff_ok = offset.checked_add(*byte_offset).is_some_and(|eff| {
                                    external_offset_supported(arch, u64::from(eff))
                                        && packed_mem_offset_supported(
                                            arch,
                                            eff,
                                            u32::from(*byte_size),
                                        )
                                });
                                if !(eff_ok
                                    && ((*byte_size == 4 && loaded_slice.len() == 4 && is_low_vec)
                                        || (*byte_size == 8
                                            && loaded_slice.len() == 8
                                            && is_low_vec)))
                                {
                                    return false;
                                }
                            }
                            None => return false,
                        }
                    }
                }
                _ => {
                    if inst
                        .operands
                        .iter()
                        .any(|op| tracked.contains(op.virtual_register))
                    {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn record_shift_left_const(
        &mut self,
        idx: VirtualRegisterId,
        shift: u8,
        dst: VirtualRegisterId,
    ) {
        if self.multi_def_vregs.contains(&dst) {
            return;
        }
        if let Some(bytes) = shift_bytes_const(
            self.gpr_bytes_or_symbolic(idx),
            selected_instructions::ShiftDirection::Left,
            shift,
        ) {
            self.gpr_bytes.insert(dst, bytes);
            if let Some((c, _)) = extract_const_pair(&bytes) {
                self.gpr_const.insert(dst, c);
            }
        }
        if !self.multi_def_vregs.contains(&idx) {
            let stride = 1u64 << shift;
            let (root_idx, k) = self
                .gpr_linear_offset
                .get(&idx)
                .copied()
                .unwrap_or((idx, 0));
            let extra = k.wrapping_mul(stride);
            self.gpr_scaled.insert(dst, (root_idx, stride, extra));
            if k == 0 {
                self.materialized_scaled_mul
                    .entry((root_idx, stride))
                    .or_insert(dst);
            }
        }
    }

    fn record_bitwise_and_mask(
        &mut self,
        src: VirtualRegisterId,
        dst: VirtualRegisterId,
        mask: u64,
    ) {
        if self.multi_def_vregs.contains(&dst) {
            return;
        }
        let src_bytes = self.gpr_bytes_or_symbolic(src);
        let mut bytes = [SymByte::Unknown; 8];
        for (i, slot) in bytes.iter_mut().enumerate() {
            let bm = ((mask >> (i * 8)) & 0xff) as u8;
            *slot = match bm {
                0xff => src_bytes[i],
                0 => SymByte::Const(0),
                _ => match src_bytes[i] {
                    SymByte::Const(c) => SymByte::Const(c & bm),
                    SymByte::VecLaneByte { .. }
                    | SymByte::GprByte { .. }
                    | SymByte::FprByte { .. }
                    | SymByte::Unknown => SymByte::GprByte {
                        vreg: dst,
                        byte_index: i as u8,
                    },
                },
            };
        }
        self.gpr_bytes.insert(dst, bytes);
        if let Some((c, _)) = extract_const_pair(&bytes) {
            self.gpr_const.insert(dst, c);
        }
    }

    fn record_bitwise_or_bytes(
        &mut self,
        lhs_bytes: [SymByte; 8],
        rhs_bytes: [SymByte; 8],
        dst: VirtualRegisterId,
    ) {
        let mut bytes = [SymByte::Unknown; 8];
        for (i, slot) in bytes.iter_mut().enumerate() {
            *slot = match (lhs_bytes[i], rhs_bytes[i]) {
                (SymByte::Const(0), other) | (other, SymByte::Const(0)) => other,
                (SymByte::Const(a), SymByte::Const(b)) => SymByte::Const(a | b),
                (a, b) if !matches!(a, SymByte::Unknown) && a == b => a,
                _ => SymByte::GprByte {
                    vreg: dst,
                    byte_index: i as u8,
                },
            };
        }
        self.gpr_bytes.insert(dst, bytes);
        if let Some((c, _)) = extract_const_pair(&bytes) {
            self.gpr_const.insert(dst, c);
        }
    }

    fn record_bitwise_and_bytes(
        &mut self,
        lhs_bytes: [SymByte; 8],
        rhs_bytes: [SymByte; 8],
        dst: VirtualRegisterId,
    ) {
        let mut bytes = [SymByte::Unknown; 8];
        for (i, slot) in bytes.iter_mut().enumerate() {
            *slot = match (lhs_bytes[i], rhs_bytes[i]) {
                (SymByte::Const(0), _) | (_, SymByte::Const(0)) => SymByte::Const(0),
                (SymByte::Const(a), SymByte::Const(b)) => SymByte::Const(a & b),
                (a, b) if !matches!(a, SymByte::Unknown) && a == b => a,
                _ => SymByte::GprByte {
                    vreg: dst,
                    byte_index: i as u8,
                },
            };
        }
        self.gpr_bytes.insert(dst, bytes);
        if let Some((c, _)) = extract_const_pair(&bytes) {
            self.gpr_const.insert(dst, c);
        }
    }

    fn emit_external_store(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        inst: &SelectedInstruction,
        base: VirtualRegisterId,
        eff_off: u32,
        byte_size: u8,
        val: VirtualRegisterId,
    ) -> Result<(), StructuralRewriteError> {
        let arch = self.environment.physical().model().architecture;
        let inst_rewritable = inst.implicit_uses.is_empty()
            && inst.implicit_defs.is_empty()
            && inst
                .operands
                .iter()
                .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
            && !self.multi_def_vregs.contains(&base);
        let src_bytes = self.gpr_bytes_or_symbolic(val);
        if inst_rewritable
            && byte_size == 4
            && packed_mem_offset_supported(arch, eff_off, 4)
            && let Some(v) = match_vec_lanes(&src_bytes[0..4], 0)
            && !self.multi_def_vregs.contains(&v)
        {
            let store_inst = self.make_inst(
                SelectedInstructionKind::PackedStore32 {
                    byte_offset: eff_off,
                },
                self.packed_keys.store_32,
                &[base, v],
                inst.provenance.clone(),
            )?;
            self.ext_store_info.insert(
                store_inst.id,
                ExtStoreInfo {
                    width: 4,
                    base,
                    offset: eff_off,
                    source: ExtStoreSource::VecSlice(v, 0),
                },
            );
            self.mem_remap
                .entry(inst.id)
                .or_default()
                .push((false, store_inst.id));
            out.push(store_inst);
            return Ok(());
        }
        if inst_rewritable
            && byte_size == 8
            && packed_mem_offset_supported(arch, eff_off, 8)
            && let Some(v) = match_vec_lanes(&src_bytes[0..8], 0)
            && !self.multi_def_vregs.contains(&v)
        {
            let store_inst = self.make_inst(
                SelectedInstructionKind::PackedStore64 {
                    byte_offset: eff_off,
                },
                self.packed_keys.store_64,
                &[base, v],
                inst.provenance.clone(),
            )?;
            self.ext_store_info.insert(
                store_inst.id,
                ExtStoreInfo {
                    width: 8,
                    base,
                    offset: eff_off,
                    source: ExtStoreSource::VecSlice(v, 0),
                },
            );
            self.mem_remap
                .entry(inst.id)
                .or_default()
                .push((false, store_inst.id));
            out.push(store_inst);
            return Ok(());
        }
        if byte_size == 4 {
            if let Some((v, vec_off)) = [0u8, 4, 8, 12]
                .into_iter()
                .find_map(|off| match_vec_lanes(&src_bytes[0..4], off).map(|v| (v, off)))
            {
                self.ext_store_info.insert(
                    inst.id,
                    ExtStoreInfo {
                        width: 4,
                        base,
                        offset: eff_off,
                        source: ExtStoreSource::VecSlice(v, vec_off),
                    },
                );
            } else if src_bytes[0..4]
                .iter()
                .all(|b| matches!(b, SymByte::Const(0)))
            {
                self.ext_store_info.insert(
                    inst.id,
                    ExtStoreInfo {
                        width: 4,
                        base,
                        offset: eff_off,
                        source: ExtStoreSource::Zero,
                    },
                );
            } else if self.packed_keys.broadcast_gpr.is_some()
                && let Some((g, lane_bytes)) = self.match_gpr_splat_bytes(&src_bytes[0..4])
                && !self.multi_def_vregs.contains(&g)
            {
                self.ext_store_info.insert(
                    inst.id,
                    ExtStoreInfo {
                        width: 4,
                        base,
                        offset: eff_off,
                        source: ExtStoreSource::GprSplat(g, lane_bytes),
                    },
                );
            }
        } else if byte_size == 8 {
            if src_bytes.iter().all(|b| matches!(b, SymByte::Const(0))) {
                self.ext_store_info.insert(
                    inst.id,
                    ExtStoreInfo {
                        width: 8,
                        base,
                        offset: eff_off,
                        source: ExtStoreSource::Zero,
                    },
                );
            } else if let Some(v) = match_vec_lanes(&src_bytes[0..8], 8) {
                self.ext_store_info.insert(
                    inst.id,
                    ExtStoreInfo {
                        width: 8,
                        base,
                        offset: eff_off,
                        source: ExtStoreSource::VecSlice(v, 8),
                    },
                );
            } else if self.packed_keys.broadcast_gpr.is_some()
                && let Some((g, lane_bytes)) = self.match_gpr_splat_bytes(&src_bytes[0..8])
                && !self.multi_def_vregs.contains(&g)
            {
                self.ext_store_info.insert(
                    inst.id,
                    ExtStoreInfo {
                        width: 8,
                        base,
                        offset: eff_off,
                        source: ExtStoreSource::GprSplat(g, lane_bytes),
                    },
                );
            }
        }
        out.push(inst.clone());
        Ok(())
    }
}

fn shift_bytes_const(
    src_bytes: [SymByte; 8],
    shift_kind: selected_instructions::ShiftDirection,
    shift: u8,
) -> Option<[SymByte; 8]> {
    if shift >= 64 || !shift.is_multiple_of(8) {
        return None;
    }
    let byte_shift = (shift / 8) as usize;
    let mut bytes = [SymByte::Const(0); 8];
    match shift_kind {
        selected_instructions::ShiftDirection::Left => {
            bytes[byte_shift..8].copy_from_slice(&src_bytes[..(8 - byte_shift)]);
        }
        selected_instructions::ShiftDirection::RightUnsigned => {
            bytes[..(8 - byte_shift)].copy_from_slice(&src_bytes[byte_shift..8]);
        }
        selected_instructions::ShiftDirection::RightSigned => {
            let fill = match src_bytes[7] {
                SymByte::Const(b) if (b & 0x80) != 0 => SymByte::Const(0xff),
                SymByte::Const(_) => SymByte::Const(0),
                SymByte::VecLaneByte { .. }
                | SymByte::GprByte { .. }
                | SymByte::FprByte { .. }
                | SymByte::Unknown => SymByte::Unknown,
            };
            bytes.fill(fill);
            bytes[..(8 - byte_shift)].copy_from_slice(&src_bytes[byte_shift..8]);
        }
    }
    Some(bytes)
}
