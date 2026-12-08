use super::*;

/// Instructions that cannot write external memory, so `ext_load8_origin` and
/// `ext_load4_origin` remain valid across them. Any store, call, trap, atomic,
/// or unrecognized instruction returns `false` so external-load tracking stays
/// conservative.
fn inst_preserves_ext_loads(kind: &SelectedInstructionKind) -> bool {
    register_op_purity(kind).is_some()
        || pointer_access(kind).is_some_and(|(writes, ..)| !writes)
        || matches!(
            kind,
            SelectedInstructionKind::Load8Frame { .. }
                | SelectedInstructionKind::Load16Frame { .. }
                | SelectedInstructionKind::Load32Frame { .. }
                | SelectedInstructionKind::Load64Frame { .. }
                | SelectedInstructionKind::PackedLoad128Frame { .. }
                | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
                | SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareI64
                | SelectedInstructionKind::CompareI64Immediate { .. }
                | SelectedInstructionKind::CompareMemI64 { .. }
                | SelectedInstructionKind::CompareMemI64Immediate { .. }
                | SelectedInstructionKind::ScalarFloatCompareFlags { .. }
                | SelectedInstructionKind::BitwiseAndI64
                | SelectedInstructionKind::BitwiseOrI64
                | SelectedInstructionKind::BitwiseXorI64
                | SelectedInstructionKind::BitwiseNotI64
                | SelectedInstructionKind::WrappingShiftLeftI64
                | SelectedInstructionKind::WrappingShiftRightI64
                | SelectedInstructionKind::WrappingShiftRightU64
                | SelectedInstructionKind::ExactShiftLeftI64 { .. }
                | SelectedInstructionKind::ExactShiftRightI64 { .. }
                | SelectedInstructionKind::ExactShiftRightU64 { .. }
                | SelectedInstructionKind::ZeroExtendU8
                | SelectedInstructionKind::ZeroExtendU16
                | SelectedInstructionKind::ZeroExtendU32
                | SelectedInstructionKind::ExtendIntegerWord(_)
                | SelectedInstructionKind::SignExtendI8
                | SelectedInstructionKind::SignExtendI16
                | SelectedInstructionKind::SignExtendI32
        )
}

pub(super) fn is_call_like_inst(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CallUnit { .. }
            | SelectedInstructionKind::CallScalar { .. }
            | SelectedInstructionKind::CallAggregate { .. }
            | SelectedInstructionKind::InvokeNoNormal { .. }
            | SelectedInstructionKind::HostedReadByte { .. }
            | SelectedInstructionKind::HostedWriteByteI32 { .. }
            | SelectedInstructionKind::SaveFloatingControl { .. }
            | SelectedInstructionKind::RestoreFloatingControl { .. }
    )
}

impl<'a> BlockCtx<'a> {
    fn slot_read_raw_later(
        &self,
        later: &[SelectedInstruction],
        block_local_ptrs: &HashMap<VirtualRegisterId, PtrOrigin>,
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
                // Promoted Packed* ops read symbolic `slot_bytes` rather than raw stack memory.
                // Unpromoted forms and memory-reading deinterleave forms still read raw memory.
                return inst.operands.iter().enumerate().any(|(pos, op)| {
                    if matches!(op.access, RegisterOperandAccess::Def) {
                        return false;
                    }
                    let Some(&PtrOrigin::Local { slot: s, .. }) =
                        block_local_ptrs.get(&op.virtual_register)
                    else {
                        return false;
                    };
                    if s != slot {
                        return false;
                    }
                    if pos == spec.in_count {
                        return false;
                    }
                    !can_promote_packed_keys(self.packed_keys, &inst.kind)
                        || matches!(
                            inst.kind,
                            SelectedInstructionKind::PackedDeinterleave3U8x16
                                | SelectedInstructionKind::PackedDeinterleave4U8x16
                        )
                });
            }
            inst.operands.iter().enumerate().any(|(pos, op)| {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    return false;
                }
                let Some(&PtrOrigin::Local { slot: s, .. }) =
                    block_local_ptrs.get(&op.virtual_register)
                else {
                    return false;
                };
                if s != slot {
                    return false;
                }
                let writes_through =
                    pos == 0 && pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes);
                let promoted_packed_load = pos == 0
                    && self.packed_keys.copy_128_reg.is_some()
                    && matches!(
                        inst.kind,
                        SelectedInstructionKind::PackedLoad128 { .. }
                            | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                            | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
                    );
                let derives = pos == 0
                    && matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::AddressOffset { .. }
                    );
                !(writes_through || promoted_packed_load || derives)
            })
        })
    }

    pub(super) fn promote_block_body(
        &mut self,
        block: &SelectedBlock,
    ) -> Result<Vec<SelectedInstruction>, StructuralRewriteError> {
        let orig_insts = &block.instructions;
        let mut block_local_ptrs =
            collect_block_local_ptrs(orig_insts, self.local_slots, self.multi_def_vregs);
        for (&vreg, &orig) in &self.ptr_origin {
            block_local_ptrs.entry(vreg).or_insert(orig);
        }
        let mut out: Vec<SelectedInstruction> = Vec::with_capacity(orig_insts.len());

        for idx in 0..orig_insts.len() {
            let inst = &orig_insts[idx];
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
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
                    if inst.operands.len() == 2 && *shift < 64 {
                        let idx = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst)
                            && !self.multi_def_vregs.contains(&idx)
                        {
                            let stride = 1u64 << *shift;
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
                                    if !external_offset_supported(
                                        self.environment.physical().model().architecture,
                                        total_u64,
                                    ) {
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
                                        && external_offset_supported(
                                            self.environment.physical().model().architecture,
                                            u64::from(sum),
                                        )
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
                    let width: u32 = match inst.kind {
                        SelectedInstructionKind::Load8 { .. } => 1,
                        SelectedInstructionKind::Load16 { .. } => 2,
                        SelectedInstructionKind::Load32 { .. } => 4,
                        SelectedInstructionKind::Load64 { .. } => 8,
                        _ => unreachable!(),
                    };
                    if inst.operands.len() == 2
                        && let Some(PtrOrigin::Local { slot, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                    {
                        let dst = inst.operands[1].virtual_register;
                        let total_off = offset + *byte_offset;
                        let mut bytes = [SymByte::Const(0); 8];
                        let src_slice = &self.slot_bytes[&slot]
                            [(total_off as usize)..(total_off as usize + width as usize)];
                        bytes[..(width as usize)].copy_from_slice(src_slice);
                        let can_forward_base = (width == 8 || width == 4)
                            && !self.multi_def_vregs.contains(&dst)
                            && inst.provenance.obligations.is_empty()
                            && inst.operands[1].fixed_view.is_none();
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
                        let can_elide_flush = forward_gpr.is_some()
                            || forward_vec_half.is_some()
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
                        }
                    } else if matches!(
                        inst.kind,
                        SelectedInstructionKind::Load64 { .. }
                            | SelectedInstructionKind::Load32 { .. }
                    ) && inst.operands.len() == 2
                        && is_pure_provenance(&inst.provenance)
                        && let Some(PtrOrigin::External { base, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                    {
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&base)
                            && !self.multi_def_vregs.contains(&dst)
                            && let Some(eff_off) = offset.checked_add(*byte_offset)
                            && external_offset_supported(
                                self.environment.physical().model().architecture,
                                u64::from(eff_off),
                            )
                        {
                            let orig = ExtLoad8Origin {
                                base,
                                offset: eff_off,
                                inst_id: inst.id,
                            };
                            if matches!(inst.kind, SelectedInstructionKind::Load64 { .. }) {
                                self.ext_load8_origin.insert(dst, orig);
                            } else {
                                self.ext_load4_origin.insert(dst, orig);
                            }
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
                        && inst.operands[2].fixed_view.is_none()
                        && inst.operands[2].tied_to.is_none()
                        && inst.provenance.obligations.is_empty()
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
                            && packed_mem_offset_supported(
                                self.environment.physical().model().architecture,
                                orig_lo.offset,
                                16,
                            )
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
                            self.vec_high8_zero.insert(dst, false);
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
                    let width: u32 = match inst.kind {
                        SelectedInstructionKind::PackedLoad128 { .. } => 16,
                        SelectedInstructionKind::PackedLoad64ZeroExtend { .. } => 8,
                        SelectedInstructionKind::PackedLoad32ZeroExtend { .. } => 4,
                        _ => unreachable!(),
                    };
                    if inst.operands.len() == 2
                        && let Some(PtrOrigin::Local { slot, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                    {
                        let dst = inst.operands[1].virtual_register;
                        let total_off = offset + *byte_offset;
                        let in_bounds =
                            (total_off as usize) + (width as usize) <= self.slot_bytes[&slot].len();
                        let all_known = in_bounds
                            && !self.slot_bytes[&slot]
                                [(total_off as usize)..(total_off as usize + width as usize)]
                                .iter()
                                .any(|b| matches!(b, SymByte::Unknown));
                        if all_known
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none()
                            && inst.provenance.obligations.is_empty()
                            && inst.provenance.edges.is_empty()
                            && let Some(copy_key) = self.packed_keys.copy_128_reg
                        {
                            let (_, resolved_v) = self.resolve_packed_local_slice(
                                &mut out, slot, total_off, width, false, None,
                            )?;
                            if width <= 8 {
                                self.vec_high8_zero.insert(dst, true);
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
                        self.flush_pending_overlap(&mut out, slot, total_off, width, false)?;
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedStore128 { byte_offset }
                | SelectedInstructionKind::PackedStore64 { byte_offset }
                | SelectedInstructionKind::PackedStore32 { byte_offset } => {
                    let width: u32 = match inst.kind {
                        SelectedInstructionKind::PackedStore128 { .. } => 16,
                        SelectedInstructionKind::PackedStore64 { .. } => 8,
                        SelectedInstructionKind::PackedStore32 { .. } => 4,
                        _ => unreachable!(),
                    };
                    if inst.operands.len() == 2
                        && let Some(PtrOrigin::Local { slot, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                    {
                        let src_v = inst.operands[1].virtual_register;
                        let total_off = offset + *byte_offset;
                        if is_pure_provenance(&inst.provenance) {
                            self.record_local_vec_write(&mut out, slot, total_off, width, src_v)?;
                            self.mem_delete.insert(inst.id);
                            continue;
                        }
                        self.flush_pending_overlap(&mut out, slot, total_off, width, true)?;
                        if let Some(target) = self.slot_bytes.get_mut(&slot)
                            && (total_off as usize) + (width as usize) <= target.len()
                        {
                            for i in 0..(width as usize) {
                                target[(total_off as usize) + i] = SymByte::VecLaneByte {
                                    vreg: src_v,
                                    byte_index: i as u8,
                                };
                            }
                            self.maybe_complete_local_vec_chunk(slot, total_off, width);
                        }
                    } else {
                        self.invalidate_ext_loads();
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
                SelectedInstructionKind::Float32ToBits => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            if let Some(&g_raw) = self.bits_to_f32_origin.get(&src)
                                && !self.multi_def_vregs.contains(&g_raw)
                            {
                                let bytes = self.gpr_bytes_or_symbolic(g_raw);
                                self.gpr_bytes.insert(dst, bytes);
                                if let Some(&orig) = self.ext_load4_origin.get(&g_raw) {
                                    self.ext_load4_origin.insert(dst, orig);
                                }
                            } else if !self.multi_def_vregs.contains(&src) {
                                // Unify repeated Float32ToBits of the same f32 vreg so `[x, x, x, x]`
                                // splat patterns see identical GPR bytes across all 4 lanes.
                                let canon = *self.bits_to_f32_origin.entry(src).or_insert(dst);
                                if canon != dst {
                                    let bytes = self.gpr_bytes_or_symbolic(canon);
                                    self.gpr_bytes.insert(dst, bytes);
                                }
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::Store8Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                }
                | SelectedInstructionKind::Store16Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                }
                | SelectedInstructionKind::Store32Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                }
                | SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if self.local_slots.contains(slot) => {
                    let width: u32 = match inst.kind {
                        SelectedInstructionKind::Store8Frame { .. } => 1,
                        SelectedInstructionKind::Store16Frame { .. } => 2,
                        SelectedInstructionKind::Store32Frame { .. } => 4,
                        SelectedInstructionKind::Store64 { .. } => 8,
                        _ => unreachable!(),
                    };
                    let val = inst.operands[0].virtual_register;
                    self.flush_pending_overlap(&mut out, *slot, *byte_offset, width, true)?;
                    let bytes = self.gpr_bytes_or_symbolic(val);
                    let target = self.slot_bytes.get_mut(slot).unwrap();
                    target[(*byte_offset as usize)..(*byte_offset as usize + width as usize)]
                        .copy_from_slice(&bytes[..(width as usize)]);
                    self.maybe_complete_local_vec_chunk(*slot, *byte_offset, width);
                    out.push(inst.clone());
                }
                SelectedInstructionKind::PackedStore128Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if self.local_slots.contains(slot) => {
                    let src_v = inst.operands[0].virtual_register;
                    self.flush_pending_overlap(&mut out, *slot, *byte_offset, 16, true)?;
                    if let Some(target) = self.slot_bytes.get_mut(slot)
                        && (*byte_offset as usize) + 16 <= target.len()
                    {
                        for i in 0..16 {
                            target[(*byte_offset as usize) + i] = SymByte::VecLaneByte {
                                vreg: src_v,
                                byte_index: i as u8,
                            };
                        }
                        self.maybe_complete_local_vec_chunk(*slot, *byte_offset, 16);
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::Load8Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                }
                | SelectedInstructionKind::Load16Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                }
                | SelectedInstructionKind::Load32Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                }
                | SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                }
                | SelectedInstructionKind::PackedLoad128Frame {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if self.local_slots.contains(slot) => {
                    let width: u32 = match inst.kind {
                        SelectedInstructionKind::Load8Frame { .. } => 1,
                        SelectedInstructionKind::Load16Frame { .. } => 2,
                        SelectedInstructionKind::Load32Frame { .. } => 4,
                        SelectedInstructionKind::Load64Frame { .. } => 8,
                        SelectedInstructionKind::PackedLoad128Frame { .. } => 16,
                        _ => unreachable!(),
                    };
                    self.flush_pending_overlap(&mut out, *slot, *byte_offset, width, false)?;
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
                            let off = offset + *byte_offset;
                            let sz = *byte_size as u32;
                            self.flush_pending_overlap(&mut out, slot, off, sz, true)?;
                            let src_bytes = self.gpr_bytes_or_symbolic(val);
                            let target = self.slot_bytes.get_mut(&slot).unwrap();
                            target[(off as usize)..(off as usize + sz as usize)]
                                .copy_from_slice(&src_bytes[..(sz as usize)]);
                            self.maybe_complete_local_vec_chunk(slot, off, sz);
                            out.push(inst.clone());
                        }
                        Some(PtrOrigin::External { base, offset })
                            if offset.checked_add(*byte_offset).is_some_and(|s| {
                                external_offset_supported(
                                    self.environment.physical().model().architecture,
                                    u64::from(s),
                                )
                            }) =>
                        {
                            let eff_off = offset + *byte_offset;
                            let arch = self.environment.physical().model().architecture;
                            let src_bytes = self.gpr_bytes_or_symbolic(val);
                            if *byte_size == 4
                                && packed_mem_offset_supported(arch, eff_off, 4)
                                && let Some(v) = match_vec_lanes(&src_bytes[0..4], 0)
                            {
                                let store_inst = self.make_inst(
                                    SelectedInstructionKind::PackedStore32 {
                                        byte_offset: eff_off,
                                    },
                                    self.packed_keys.store_32,
                                    &[base, v],
                                    inst.provenance.clone(),
                                )?;
                                self.mem_remap
                                    .entry(inst.id)
                                    .or_default()
                                    .push((false, store_inst.id));
                                out.push(store_inst);
                            } else if *byte_size == 8
                                && packed_mem_offset_supported(arch, eff_off, 8)
                                && let Some(v) = match_vec_lanes(&src_bytes[0..8], 0)
                            {
                                let store_inst = self.make_inst(
                                    SelectedInstructionKind::PackedStore64 {
                                        byte_offset: eff_off,
                                    },
                                    self.packed_keys.store_64,
                                    &[base, v],
                                    inst.provenance.clone(),
                                )?;
                                self.ext_store8_info.insert(
                                    store_inst.id,
                                    ExtStore8Info {
                                        base,
                                        offset: eff_off,
                                        source: ExtStore8Source::VecLow8(v),
                                    },
                                );
                                self.mem_remap
                                    .entry(inst.id)
                                    .or_default()
                                    .push((false, store_inst.id));
                                out.push(store_inst);
                            } else {
                                if *byte_size == 8 {
                                    if src_bytes.iter().all(|b| matches!(b, SymByte::Const(0))) {
                                        self.ext_store8_info.insert(
                                            inst.id,
                                            ExtStore8Info {
                                                base,
                                                offset: eff_off,
                                                source: ExtStore8Source::Zero,
                                            },
                                        );
                                    } else if let Some(v) = match_vec_lanes(&src_bytes[0..8], 8) {
                                        self.ext_store8_info.insert(
                                            inst.id,
                                            ExtStore8Info {
                                                base,
                                                offset: eff_off,
                                                source: ExtStore8Source::VecHigh8(v),
                                            },
                                        );
                                    } else if self.packed_keys.broadcast_gpr.is_some()
                                        && let Some((g, lane_bytes)) =
                                            block_state::match_gpr_splat_half(&src_bytes[0..8])
                                        && !self.multi_def_vregs.contains(&g)
                                    {
                                        self.ext_store8_info.insert(
                                            inst.id,
                                            ExtStore8Info {
                                                base,
                                                offset: eff_off,
                                                source: ExtStore8Source::GprSplat(g, lane_bytes),
                                            },
                                        );
                                    }
                                }
                                out.push(inst.clone());
                            }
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
                        self.vec_high8_zero
                            .insert(inst.operands[0].virtual_register, true);
                        out.push(inst.clone());
                    } else if is_call_like_inst(&inst.kind)
                        || matches!(
                            inst.kind,
                            SelectedInstructionKind::NormalizedForeignCall { .. }
                        )
                    {
                        self.flush_all_pending(&mut out)?;
                        self.clear_call_clobbered_state();
                        out.push(inst.clone());
                    } else if let Some(spec) = packed_op_spec(&inst.kind) {
                        if self.can_promote_packed_op(inst, spec) {
                            self.promote_packed_inst(&mut out, inst, spec)?;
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
                                self.flush_pending_overlap(
                                    &mut out,
                                    slot,
                                    offset,
                                    spec.out_bytes,
                                    true,
                                )?;
                                if let Some(bytes) = self.slot_bytes.get_mut(&slot) {
                                    bytes[(offset as usize)
                                        ..(offset as usize + spec.out_bytes as usize)]
                                        .fill(SymByte::Unknown);
                                }
                            } else {
                                self.invalidate_ext_loads();
                            }
                            out.push(inst.clone());
                        }
                    } else if matches!(inst.kind, SelectedInstructionKind::StoreEncodedScalar)
                        && inst.operands.len() == 6
                        && !inst
                            .operands
                            .iter()
                            .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                        && let Some(&codec) = self.gpr_const.get(&inst.operands[1].virtual_register)
                        && matches!(codec & 0xff, 1 | 2 | 4 | 8)
                        && let Some(store_key) = self.keys.store
                        && let Some(store_row) = self.environment.constraint(store_key)
                        && store_row.operands.len() == 2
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
                                self.flush_pending_overlap(&mut out, slot, offset, sz, true)?;
                                let src_bytes = self.gpr_bytes_or_symbolic(val);
                                let target = self.slot_bytes.get_mut(&slot).unwrap();
                                target[(offset as usize)..(offset as usize + sz as usize)]
                                    .copy_from_slice(&src_bytes[..(sz as usize)]);
                                self.maybe_complete_local_vec_chunk(slot, offset, sz);
                            }
                            _ => {
                                self.invalidate_ext_loads();
                            }
                        }
                        out.push(store_inst);
                    } else if matches!(inst.kind, SelectedInstructionKind::LoadEncodedScalar)
                        && inst.operands.len() == 6
                        && !inst
                            .operands
                            .iter()
                            .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
                        && let Some(&codec) = self.gpr_const.get(&inst.operands[1].virtual_register)
                        && ((codec & 0xff) == 8
                            || (matches!(codec & 0xff, 1 | 2 | 4) && (codec & 0x100) == 0))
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
                    {
                        let byte_size = (codec & 0xff) as u8;
                        let ptr = inst.operands[0].virtual_register;
                        let dst = inst.operands[5].virtual_register;
                        if let Some(PtrOrigin::Local { slot, offset }) = self.resolve_ptr(ptr) {
                            self.flush_pending_overlap(
                                &mut out,
                                slot,
                                offset,
                                u32::from(byte_size),
                                false,
                            )?;
                        }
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
                    } else {
                        // Any unhandled instruction that references a promoted local
                        // slot pointer (such as scalar float loads/stores or
                        // non-constant encoded scalar ops) must observe flushed
                        // pending vector writes and invalidate stale symbolic bytes.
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
                        if !inst_preserves_ext_loads(&inst.kind) {
                            self.invalidate_ext_loads();
                        }
                        out.push(inst.clone());
                    }
                }
            }
        }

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

    /// Conservatively check whether every downstream use of `loaded_vreg` (within this block)
    /// consumes `loaded_slice` purely through Local copies or promotable External stores (including
    /// high-8-byte partner stores on the same base), meaning the memory load can avoid flushing.
    pub(super) fn dst_consumed_only_symbolically(
        &self,
        rest: &[SelectedInstruction],
        block: &SelectedBlock,
        block_local_ptrs: &HashMap<VirtualRegisterId, PtrOrigin>,
        loaded_vreg: VirtualRegisterId,
        loaded_slice: &[SymByte],
    ) -> bool {
        if self.multi_def_vregs.contains(&loaded_vreg) {
            return false;
        }
        if self
            .vreg_use_blocks
            .get(&loaded_vreg)
            .is_some_and(|blocks| blocks.iter().any(|&b| b != self.current_block_idx))
        {
            return false;
        }
        let term = terminator_instruction(&block.terminator);
        if term
            .operands
            .iter()
            .any(|op| op.virtual_register == loaded_vreg)
        {
            return false;
        }
        for succ in terminator_successors(&block.terminator) {
            if succ.bindings.iter().any(|b| {
                matches!(
                    b.transport,
                    selected_instructions::SelectedValueTransport::Registers { argument, .. }
                        if argument == loaded_vreg
                )
            }) {
                return false;
            }
            for sb in &succ.structural_bindings {
                let uses_vreg = match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(r),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(r),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument: r,
                        ..
                    } => r == loaded_vreg,
                    _ => false,
                };
                if uses_vreg {
                    return false;
                }
            }
        }

        // Only permit CopyI64, Store64(Local), Store(Local), or Store(External) matching a
        // promotable pattern; no chained external reads or arithmetic.
        let mut tracked: HashSet<VirtualRegisterId> = HashSet::new();
        tracked.insert(loaded_vreg);
        let is_low_vec = (loaded_slice.len() == 4 || loaded_slice.len() == 8)
            && match_vec_lanes(loaded_slice, 0).is_some();
        let is_high_vec = loaded_slice.len() == 8 && match_vec_lanes(loaded_slice, 8).is_some();
        let is_const = extract_const_pair(loaded_slice).is_some();

        // Check in forward order while also tracking CopyI64 derivatives ONLY if transitive
        // CopyI64 chains don't leak to terminator (check conservatively: disallow CopyI64 unless
        // single-use? Actually check every instruction against tracked!).
        let mut copy_origin_local = HashMap::new();
        for (at, inst) in rest.iter().enumerate() {
            match &inst.kind {
                SelectedInstructionKind::CopyI64
                    if inst.operands.len() == 2
                        && tracked.contains(&inst.operands[0].virtual_register) =>
                {
                    let dst = inst.operands[1].virtual_register;
                    if self.multi_def_vregs.contains(&dst) {
                        return false;
                    }
                    if !self.dst_only_local_or_promotable_store(
                        rest,
                        block,
                        block_local_ptrs,
                        dst,
                        loaded_slice.len(),
                        is_low_vec,
                        is_high_vec,
                        is_const,
                    ) {
                        return false;
                    }
                    tracked.insert(dst);
                    copy_origin_local.insert(dst, true);
                }
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    ..
                } if self.local_slots.contains(s) => {
                    if tracked.contains(&inst.operands[0].virtual_register)
                        && self.slot_read_raw_later(&rest[(at + 1)..], block_local_ptrs, *s)
                    {
                        return false;
                    }
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } => {
                    if inst.operands[0].virtual_register != loaded_vreg
                        && tracked.contains(&inst.operands[0].virtual_register)
                    {
                        return false;
                    }
                    if tracked.contains(&inst.operands[1].virtual_register) {
                        let ptr = inst.operands[0].virtual_register;
                        match block_local_ptrs
                            .get(&ptr)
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
                                let arch = self.environment.physical().model().architecture;
                                let eff_ok = offset.checked_add(*byte_offset).is_some_and(|eff| {
                                    external_offset_supported(arch, u64::from(eff))
                                        && packed_mem_offset_supported(
                                            arch,
                                            eff,
                                            u32::from(*byte_size),
                                        )
                                });
                                if eff_ok
                                    && ((*byte_size == 4 && loaded_slice.len() == 4 && is_low_vec)
                                        || (*byte_size == 8
                                            && loaded_slice.len() == 8
                                            && is_low_vec))
                                {
                                    // Will emit PackedStore32 / PackedStore64 directly.
                                } else if *byte_size == 8 && is_const {
                                    // Wait: external Store(Const) still uses loaded_vreg unless
                                    // coalesced with zero partner! Conservatively flush if Const.
                                    return false;
                                } else if *byte_size == 8 && is_high_vec {
                                    // High half cannot be emitted without partner coalescing ->
                                    // conservatively require flush unless coalesced cleanly.
                                    return false;
                                } else {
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
                        .any(|op| tracked.contains(&op.virtual_register))
                    {
                        return false;
                    }
                }
            }
        }
        let _ = copy_origin_local;
        true
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn dst_only_local_or_promotable_store(
        &self,
        rest: &[SelectedInstruction],
        block: &SelectedBlock,
        block_local_ptrs: &HashMap<VirtualRegisterId, PtrOrigin>,
        vreg: VirtualRegisterId,
        loaded_width: usize,
        is_low_vec: bool,
        is_high_vec: bool,
        is_const: bool,
    ) -> bool {
        if self
            .vreg_use_blocks
            .get(&vreg)
            .is_some_and(|blocks| blocks.iter().any(|&b| b != self.current_block_idx))
        {
            return false;
        }
        let term = terminator_instruction(&block.terminator);
        if term.operands.iter().any(|op| op.virtual_register == vreg) {
            return false;
        }
        for succ in terminator_successors(&block.terminator) {
            if succ.bindings.iter().any(|b| {
                matches!(
                    b.transport,
                    selected_instructions::SelectedValueTransport::Registers { argument, .. }
                        if argument == vreg
                )
            }) {
                return false;
            }
        }
        for (at, inst) in rest.iter().enumerate() {
            for (pos, op) in inst.operands.iter().enumerate() {
                if op.virtual_register != vreg || matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                match &inst.kind {
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(s),
                        ..
                    } if self.local_slots.contains(s) && pos == 0 => {
                        if self.slot_read_raw_later(&rest[(at + 1)..], block_local_ptrs, *s) {
                            return false;
                        }
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size,
                    } if pos == 1 => {
                        let ptr = inst.operands[0].virtual_register;
                        match block_local_ptrs
                            .get(&ptr)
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
                                let arch = self.environment.physical().model().architecture;
                                let eff_ok = offset.checked_add(*byte_offset).is_some_and(|eff| {
                                    external_offset_supported(arch, u64::from(eff))
                                        && packed_mem_offset_supported(
                                            arch,
                                            eff,
                                            u32::from(*byte_size),
                                        )
                                });
                                let ok = eff_ok
                                    && ((*byte_size == 4 && loaded_width == 4)
                                        || (*byte_size == 8 && loaded_width == 8))
                                    && is_low_vec;
                                let _ = (is_high_vec, is_const);
                                if !ok {
                                    return false;
                                }
                            }
                            None => return false,
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    pub(super) fn can_promote_packed_op(
        &self,
        inst: &SelectedInstruction,
        spec: PackedOpSpec,
    ) -> bool {
        let addr_ok = |ptr: VirtualRegisterId| -> bool {
            match self.resolve_ptr(ptr) {
                Some(PtrOrigin::Local { offset, .. } | PtrOrigin::External { offset, .. }) => {
                    offset == 0 || self.keys.address_offset.is_some()
                }
                None => false,
            }
        };
        match &inst.kind {
            SelectedInstructionKind::PackedConcatU8x8 => self.packed_keys.concat_u8x8_reg.is_some(),
            SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. } => {
                self.packed_keys.shuffle_general_i16x8_reg.is_some()
            }
            SelectedInstructionKind::PackedDeinterleave3U8x16 => {
                self.packed_keys.deinterleave3_u8x16_mem_to_regs.is_some()
                    && addr_ok(inst.operands[0].virtual_register)
                    && matches!(
                        self.resolve_ptr(inst.operands[spec.in_count].virtual_register),
                        Some(PtrOrigin::Local { .. })
                    )
            }
            SelectedInstructionKind::PackedDeinterleave4U8x16 => {
                self.packed_keys.deinterleave4_u8x16_mem_to_regs.is_some()
                    && addr_ok(inst.operands[0].virtual_register)
                    && matches!(
                        self.resolve_ptr(inst.operands[spec.in_count].virtual_register),
                        Some(PtrOrigin::Local { .. })
                    )
            }
            SelectedInstructionKind::PackedInterleave3U8x16 => {
                self.packed_keys.interleave3_u8x16_regs_to_mem.is_some()
                    && matches!(
                        self.resolve_ptr(inst.operands[0].virtual_register),
                        Some(PtrOrigin::Local { .. })
                    )
                    && addr_ok(inst.operands[spec.in_count].virtual_register)
            }
            SelectedInstructionKind::PackedInterleave4U8x16 => {
                self.packed_keys.interleave4_u8x16_regs_to_mem.is_some()
                    && matches!(
                        self.resolve_ptr(inst.operands[0].virtual_register),
                        Some(PtrOrigin::Local { .. })
                    )
                    && addr_ok(inst.operands[spec.in_count].virtual_register)
            }
            SelectedInstructionKind::PackedInterleave4U8x8 => {
                self.packed_keys.interleave4_u8x8_regs_to_mem.is_some()
                    && matches!(
                        self.resolve_ptr(inst.operands[0].virtual_register),
                        Some(PtrOrigin::Local { .. })
                    )
                    && addr_ok(inst.operands[spec.in_count].virtual_register)
            }
            SelectedInstructionKind::PackedMovemaskU8x16 => {
                self.packed_keys.movemask_u8x16_reg.is_some()
                    && self.keys.store.is_some()
                    && inst.operands.len() >= 2
                    && addr_ok(inst.operands[0].virtual_register)
                    && addr_ok(inst.operands[1].virtual_register)
            }
            _ => true,
        }
    }

    pub(super) fn promote_packed_inst(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        inst: &SelectedInstruction,
        spec: PackedOpSpec,
    ) -> Result<(), StructuralRewriteError> {
        // AoS <-> SoA multi-register NEON forms (`ld3`/`ld4`/`st3`/`st4`) map directly between
        // contiguous memory and 3 or 4 `VECTOR128` registers.
        match inst.kind {
            SelectedInstructionKind::PackedDeinterleave3U8x16
            | SelectedInstructionKind::PackedDeinterleave4U8x16 => {
                let (count, reg_kind, reg_key) = match inst.kind {
                    SelectedInstructionKind::PackedDeinterleave3U8x16 => (
                        3usize,
                        SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs,
                        self.packed_keys
                            .deinterleave3_u8x16_mem_to_regs
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    _ => (
                        4usize,
                        SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs,
                        self.packed_keys
                            .deinterleave4_u8x16_mem_to_regs
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                };
                let (src_addr, is_ext_read) = match self
                    .resolve_ptr(inst.operands[0].virtual_register)
                {
                    Some(PtrOrigin::External { base, offset }) => {
                        (self.ext_addr_at_offset(out, base, offset)?, true)
                    }
                    Some(PtrOrigin::Local { slot, offset }) => {
                        self.flush_pending_overlap(out, slot, offset, (count * 16) as u32, false)?;
                        (self.local_addr_at_offset(out, slot, offset)?, false)
                    }
                    None => return Err(StructuralRewriteError::custody()),
                };
                let Some(PtrOrigin::Local {
                    slot: dst_slot,
                    offset: dst_off,
                }) = self.resolve_ptr(inst.operands[1].virtual_register)
                else {
                    return Err(StructuralRewriteError::custody());
                };
                let (ld_id, defs) = self.emit_multi_def_inst(
                    out,
                    reg_kind,
                    reg_key,
                    &[src_addr],
                    count,
                    inst.provenance.clone(),
                )?;
                for (i, &d_vreg) in defs.iter().enumerate() {
                    self.vec_high8_zero.insert(d_vreg, false);
                    self.record_local_vec_write(
                        out,
                        dst_slot,
                        dst_off + (i as u32) * 16,
                        16,
                        d_vreg,
                    )?;
                }
                if is_ext_read {
                    self.mem_remap
                        .entry(inst.id)
                        .or_default()
                        .push((true, ld_id));
                } else {
                    self.mem_delete.insert(inst.id);
                }
                return Ok(());
            }
            SelectedInstructionKind::PackedInterleave3U8x16
            | SelectedInstructionKind::PackedInterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x8 => {
                let (count, chunk_bytes, reg_kind, reg_key) = match inst.kind {
                    SelectedInstructionKind::PackedInterleave3U8x16 => (
                        3usize,
                        16u32,
                        SelectedInstructionKind::PackedInterleave3U8x16RegsToMem,
                        self.packed_keys
                            .interleave3_u8x16_regs_to_mem
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedInterleave4U8x16 => (
                        4usize,
                        16u32,
                        SelectedInstructionKind::PackedInterleave4U8x16RegsToMem,
                        self.packed_keys
                            .interleave4_u8x16_regs_to_mem
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    _ => (
                        4usize,
                        8u32,
                        SelectedInstructionKind::PackedInterleave4U8x8RegsToMem,
                        self.packed_keys
                            .interleave4_u8x8_regs_to_mem
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                };
                let Some(PtrOrigin::Local {
                    slot: src_slot,
                    offset: src_off,
                }) = self.resolve_ptr(inst.operands[0].virtual_register)
                else {
                    return Err(StructuralRewriteError::custody());
                };
                let mut remapped_reads = Vec::new();
                let mut vec_inputs = Vec::with_capacity(count);
                for i in 0..count {
                    let (read_id, v) = self.resolve_packed_local_slice(
                        out,
                        src_slot,
                        src_off + (i as u32) * chunk_bytes,
                        chunk_bytes,
                        false,
                        None,
                    )?;
                    if let Some(id) = read_id {
                        remapped_reads.push(id);
                    }
                    vec_inputs.push(v);
                }
                let (dst_addr, is_ext_write) =
                    match self.resolve_ptr(inst.operands[1].virtual_register) {
                        Some(PtrOrigin::External { base, offset }) => {
                            (self.ext_addr_at_offset(out, base, offset)?, true)
                        }
                        Some(PtrOrigin::Local { slot, offset }) => {
                            let total = (count as u32) * chunk_bytes;
                            self.flush_pending_overlap(out, slot, offset, total, true)?;
                            if let Some(bytes) = self.slot_bytes.get_mut(&slot) {
                                bytes[(offset as usize)..(offset as usize + total as usize)]
                                    .fill(SymByte::Unknown);
                            }
                            (self.local_addr_at_offset(out, slot, offset)?, false)
                        }
                        None => return Err(StructuralRewriteError::custody()),
                    };
                let mut ops = Vec::with_capacity(1 + count);
                ops.push(dst_addr);
                ops.extend_from_slice(&vec_inputs);
                let s_inst = self.make_inst(reg_kind, reg_key, &ops, inst.provenance.clone())?;
                let s_id = s_inst.id;
                out.push(s_inst);
                if is_ext_write {
                    self.invalidate_ext_loads();
                }
                if remapped_reads.is_empty() && !is_ext_write {
                    self.mem_delete.insert(inst.id);
                } else {
                    let entry = self.mem_remap.entry(inst.id).or_default();
                    for r in remapped_reads {
                        entry.push((true, r));
                    }
                    if is_ext_write {
                        entry.push((false, s_id));
                    }
                }
                return Ok(());
            }
            SelectedInstructionKind::PackedMovemaskU8x16 => {
                let movemask_key = self
                    .packed_keys
                    .movemask_u8x16_reg
                    .ok_or_else(StructuralRewriteError::custody)?;
                let (read_id, v_in) = self.resolve_packed_input(
                    out,
                    inst.operands[0].virtual_register,
                    16,
                    false,
                    None,
                )?;
                let (_mm_id, gpr_dst) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedMovemaskU8x16Reg,
                    movemask_key,
                    &[v_in],
                    false,
                    inst.provenance.clone(),
                )?;
                let mut dst_bytes = [SymByte::Const(0); 8];
                for (i, slot_byte) in dst_bytes.iter_mut().enumerate().take(4) {
                    *slot_byte = SymByte::GprByte {
                        vreg: gpr_dst,
                        byte_index: i as u8,
                    };
                }
                self.gpr_bytes.insert(gpr_dst, dst_bytes);
                let dst_ptr_vreg = inst.operands[1].virtual_register;
                match self.resolve_ptr(dst_ptr_vreg) {
                    Some(PtrOrigin::Local { slot, offset }) => {
                        self.record_local_gpr32_write(out, slot, offset, gpr_dst)?;
                        if let Some(r) = read_id {
                            self.mem_remap.entry(inst.id).or_default().push((true, r));
                        } else {
                            self.mem_delete.insert(inst.id);
                        }
                    }
                    Some(PtrOrigin::External { base, offset }) => {
                        let store_key = self
                            .keys
                            .store
                            .ok_or_else(StructuralRewriteError::custody)?;
                        let (store_addr, store_off) =
                            self.prepare_packed_mem_addr(out, base, offset, 4)?;
                        let s_inst = self.make_inst(
                            SelectedInstructionKind::Store {
                                byte_offset: store_off,
                                byte_size: 4,
                            },
                            store_key,
                            &[store_addr, gpr_dst],
                            SelectedInstructionProvenance::default(),
                        )?;
                        let s_id = s_inst.id;
                        out.push(s_inst);
                        self.invalidate_ext_loads();
                        let entry = self.mem_remap.entry(inst.id).or_default();
                        if let Some(r) = read_id {
                            entry.push((true, r));
                        }
                        entry.push((false, s_id));
                    }
                    None => return Err(StructuralRewriteError::custody()),
                }
                return Ok(());
            }
            _ => {}
        }

        let mut remapped_reads: Vec<SelectedInstructionId> = Vec::new();
        let mut inputs = Vec::with_capacity(spec.in_count);

        // For single-instruction LoadI16x4ZeroExtend, pass provenance directly to input resolve if
        // we can produce the zero-extended vector in one instruction.
        let is_zero_ext_load = matches!(
            inst.kind,
            SelectedInstructionKind::PackedLoadI16x4ZeroExtend
        );
        for i in 0..spec.in_count {
            let need_zext = is_zero_ext_load
                || matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedWidenU8x4ToI16x8
                        | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8
                );
            let prov_for_only = if is_zero_ext_load {
                Some(inst.provenance.clone())
            } else {
                None
            };
            let (read_id, v) = self.resolve_packed_input(
                out,
                inst.operands[i].virtual_register,
                spec.in_widths[i],
                need_zext,
                prov_for_only,
            )?;
            if let Some(id) = read_id {
                remapped_reads.push(id);
            }
            inputs.push(v);
        }

        let (main_id_opt, v_out) = match &inst.kind {
            SelectedInstructionKind::PackedAddI16x8 => {
                // Fuse `(m & x) + ((!m) & y)` -> `PackedBitSelectI16x8Reg(m, x, y)` (bsl/bit/bif).
                let fused_bsl = self.packed_keys.bit_select_i16x8_reg.and_then(|bsl_key| {
                    let match_pair = |and_v: VirtualRegisterId, andn_v: VirtualRegisterId| {
                        let &(a, b) = self.bit_and_origin.get(&and_v)?;
                        let &(mask, if_false) = self.bit_andnot_origin.get(&andn_v)?;
                        if a == mask {
                            Some((bsl_key, mask, b, if_false))
                        } else if b == mask {
                            Some((bsl_key, mask, a, if_false))
                        } else {
                            None
                        }
                    };
                    match_pair(inputs[0], inputs[1]).or_else(|| match_pair(inputs[1], inputs[0]))
                });
                let (id, v) = if let Some((bsl_key, mask, if_true, if_false)) = fused_bsl {
                    self.emit_def_inst(
                        out,
                        SelectedInstructionKind::PackedBitSelectI16x8Reg,
                        bsl_key,
                        &[mask, if_true, if_false],
                        true,
                        inst.provenance.clone(),
                    )?
                } else {
                    self.emit_def_inst(
                        out,
                        SelectedInstructionKind::PackedAddI16x8Reg,
                        self.packed_keys.add_reg,
                        &[inputs[0], inputs[1]],
                        true,
                        inst.provenance.clone(),
                    )?
                };
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedSubI16x8 => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedSubI16x8Reg,
                    self.packed_keys.sub_reg,
                    &[inputs[0], inputs[1]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShuffleI16x8 { lanes } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShuffleI16x8Reg { lanes: *lanes },
                    self.packed_keys.shuffle_reg,
                    &[inputs[0], inputs[1]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShuffleGeneralI16x8 { lanes } => {
                let key = self
                    .packed_keys
                    .shuffle_general_i16x8_reg
                    .ok_or_else(StructuralRewriteError::custody)?;
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShuffleGeneralI16x8Reg { lanes: *lanes },
                    key,
                    &[inputs[0], inputs[1]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedConcatU8x8 => {
                let key = self
                    .packed_keys
                    .concat_u8x8_reg
                    .ok_or_else(StructuralRewriteError::custody)?;
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedConcatU8x8Reg,
                    key,
                    &[inputs[0], inputs[1]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count: *count },
                    self.packed_keys.shift_right_reg,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { count: *count },
                    self.packed_keys
                        .shift_right_i32x4_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftLeftU32x4 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftLeftU32x4Reg { count: *count },
                    self.packed_keys
                        .shift_left_u32x4_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftRightLogicalU32x4 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { count: *count },
                    self.packed_keys
                        .shift_right_logical_u32x4_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftLeftI16x8 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftLeftI16x8Reg { count: *count },
                    self.packed_keys
                        .shift_left_i16x8_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftRightLogicalI16x8 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftRightLogicalI16x8Reg { count: *count },
                    self.packed_keys
                        .shift_right_logical_i16x8_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftLeftU64x2 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftLeftU64x2Reg { count: *count },
                    self.packed_keys
                        .shift_left_u64x2_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftRightLogicalU64x2 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftRightLogicalU64x2Reg { count: *count },
                    self.packed_keys
                        .shift_right_logical_u64x2_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftLeftBytesU8x16 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftLeftBytesU8x16Reg { count: *count },
                    self.packed_keys
                        .shift_left_bytes_u8x16_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftRightBytesU8x16 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftRightBytesU8x16Reg { count: *count },
                    self.packed_keys
                        .shift_right_bytes_u8x16_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShuffleU32x4 { control } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShuffleU32x4Reg { control: *control },
                    self.packed_keys
                        .shuffle_u32x4_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg {
                        count: *count,
                    },
                    self.packed_keys
                        .rounding_shift_right_i32x4_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedWidenDupU8x4ToI16x8 => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedWidenDupU8x4ToI16x8Reg,
                    self.packed_keys
                        .widen_dup_u8x4_to_i16x8_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedWidenI16x4ToI32x4 => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg,
                    self.packed_keys
                        .widen_i16x4_to_i32x4_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedWidenLowI16x8ToI32x4 => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg,
                    self.packed_keys
                        .widen_low_i16x8_to_i32x4_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedWidenHighI16x8ToI32x4 => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg,
                    self.packed_keys
                        .widen_high_i16x8_to_i32x4_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg,
                    self.packed_keys
                        .narrow_i32x4_to_i16x4_reg
                        .ok_or_else(StructuralRewriteError::custody)?,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedWidenU8x8ToI16x8
            | SelectedInstructionKind::PackedWidenU8x4ToI16x8 => {
                let hz = matches!(inst.kind, SelectedInstructionKind::PackedWidenU8x4ToI16x8);
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                    self.packed_keys.widen_u8x8_reg,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, hz);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
            | SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg,
                    self.packed_keys.narrow_u8x8_reg,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedAddU8x16
            | SelectedInstructionKind::PackedMinI16x8
            | SelectedInstructionKind::PackedCmpGtI16x8
            | SelectedInstructionKind::PackedBitAndI16x8
            | SelectedInstructionKind::PackedBitAndNotI16x8
            | SelectedInstructionKind::PackedAddU32x4
            | SelectedInstructionKind::PackedUdotU8x16ToU32x4
            | SelectedInstructionKind::PackedBitXorU64x2
            | SelectedInstructionKind::PackedClmulStepU64x2
            | SelectedInstructionKind::PackedAddF32x4
            | SelectedInstructionKind::PackedSubF32x4
            | SelectedInstructionKind::PackedMulF32x4
            | SelectedInstructionKind::PackedAbsDiffI16x8
            | SelectedInstructionKind::PackedMulI16x8
            | SelectedInstructionKind::PackedTblU8x16
            | SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. }
            | SelectedInstructionKind::PackedBitOrU8x16
            | SelectedInstructionKind::PackedCmpEqU8x16
            | SelectedInstructionKind::PackedCmpGtI8x16
            | SelectedInstructionKind::PackedBitAndU8x16
            | SelectedInstructionKind::PackedBitAndU32x4
            | SelectedInstructionKind::PackedBitAndNotU32x4
            | SelectedInstructionKind::PackedBitXorU32x4
            | SelectedInstructionKind::PackedBitOrU32x4
            | SelectedInstructionKind::PackedSubU8x16
            | SelectedInstructionKind::PackedMinU8x16
            | SelectedInstructionKind::PackedMaxU8x16
            | SelectedInstructionKind::PackedCmpEqU32x4
            | SelectedInstructionKind::PackedCmpGtI32x4
            | SelectedInstructionKind::PackedDivF32x4
            | SelectedInstructionKind::PackedAddF64x2
            | SelectedInstructionKind::PackedSubF64x2
            | SelectedInstructionKind::PackedMulF64x2
            | SelectedInstructionKind::PackedDivF64x2
            | SelectedInstructionKind::PackedMinF32x4
            | SelectedInstructionKind::PackedMaxF32x4
            | SelectedInstructionKind::PackedMinF64x2
            | SelectedInstructionKind::PackedMaxF64x2
            | SelectedInstructionKind::PackedCmpEqF32x4
            | SelectedInstructionKind::PackedCmpLtF32x4
            | SelectedInstructionKind::PackedCmpLeF32x4
            | SelectedInstructionKind::PackedCmpEqF64x2
            | SelectedInstructionKind::PackedCmpLtF64x2
            | SelectedInstructionKind::PackedCmpLeF64x2
            | SelectedInstructionKind::PackedMulHighI16x8
            | SelectedInstructionKind::PackedMulHighRoundScaleI16x8
            | SelectedInstructionKind::PackedAddU64x2
            | SelectedInstructionKind::PackedSubU64x2
            | SelectedInstructionKind::PackedMaxI16x8
            | SelectedInstructionKind::PackedCmpEqI16x8
            | SelectedInstructionKind::PackedSaturatingAddU8x16
            | SelectedInstructionKind::PackedSaturatingSubU8x16
            | SelectedInstructionKind::PackedSaturatingAddI8x16
            | SelectedInstructionKind::PackedSaturatingSubI8x16
            | SelectedInstructionKind::PackedSaturatingAddI16x8
            | SelectedInstructionKind::PackedSaturatingSubI16x8
            | SelectedInstructionKind::PackedSaturatingAddU16x8
            | SelectedInstructionKind::PackedSaturatingSubU16x8
            | SelectedInstructionKind::PackedMinI8x16
            | SelectedInstructionKind::PackedMaxI8x16
            | SelectedInstructionKind::PackedMinU16x8
            | SelectedInstructionKind::PackedMaxU16x8
            | SelectedInstructionKind::PackedMinI32x4
            | SelectedInstructionKind::PackedMaxI32x4
            | SelectedInstructionKind::PackedMinU32x4
            | SelectedInstructionKind::PackedMaxU32x4
            | SelectedInstructionKind::PackedAvgU8x16
            | SelectedInstructionKind::PackedAvgU16x8
            | SelectedInstructionKind::PackedMulHighU16x8
            | SelectedInstructionKind::PackedMulAddWordsToI32x4
            | SelectedInstructionKind::PackedCmpEqU64x2
            | SelectedInstructionKind::PackedCmpGtI64x2
            | SelectedInstructionKind::PackedMulI32x4
            | SelectedInstructionKind::PackedSubI32x4
            | SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
            | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating => {
                let (reg_kind, reg_key) = match inst.kind {
                    SelectedInstructionKind::PackedAddU8x16 => (
                        SelectedInstructionKind::PackedAddU8x16Reg,
                        self.packed_keys.add_u8x16_reg,
                    ),
                    SelectedInstructionKind::PackedMinI16x8 => (
                        SelectedInstructionKind::PackedMinI16x8Reg,
                        self.packed_keys.min_i16x8_reg,
                    ),
                    SelectedInstructionKind::PackedCmpGtI16x8 => (
                        SelectedInstructionKind::PackedCmpGtI16x8Reg,
                        self.packed_keys.cmpgt_i16x8_reg,
                    ),
                    SelectedInstructionKind::PackedBitAndI16x8 => (
                        SelectedInstructionKind::PackedBitAndI16x8Reg,
                        self.packed_keys.bit_and_i16x8_reg,
                    ),
                    SelectedInstructionKind::PackedBitAndNotI16x8 => (
                        SelectedInstructionKind::PackedBitAndNotI16x8Reg,
                        self.packed_keys.bit_andnot_i16x8_reg,
                    ),
                    SelectedInstructionKind::PackedAddU32x4 => (
                        SelectedInstructionKind::PackedAddU32x4Reg,
                        self.packed_keys
                            .add_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedUdotU8x16ToU32x4 => (
                        SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg,
                        self.packed_keys
                            .udot_u8x16_to_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedBitXorU64x2 => (
                        SelectedInstructionKind::PackedBitXorU64x2Reg,
                        self.packed_keys
                            .bit_xor_u64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedClmulStepU64x2 => (
                        SelectedInstructionKind::PackedClmulStepU64x2Reg,
                        self.packed_keys
                            .clmul_step_u64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedAddF32x4 => (
                        SelectedInstructionKind::PackedAddF32x4Reg,
                        self.packed_keys
                            .add_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSubF32x4 => (
                        SelectedInstructionKind::PackedSubF32x4Reg,
                        self.packed_keys
                            .sub_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMulF32x4 => (
                        SelectedInstructionKind::PackedMulF32x4Reg,
                        self.packed_keys
                            .mul_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedAbsDiffI16x8 => (
                        SelectedInstructionKind::PackedAbsDiffI16x8Reg,
                        self.packed_keys
                            .abs_diff_i16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMulI16x8 => (
                        SelectedInstructionKind::PackedMulI16x8Reg,
                        self.packed_keys
                            .mul_i16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedTblU8x16 => (
                        SelectedInstructionKind::PackedTblU8x16Reg,
                        self.packed_keys
                            .tbl_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedAlignRightBytesU8x16 { count } => (
                        SelectedInstructionKind::PackedAlignRightBytesU8x16Reg { count },
                        self.packed_keys
                            .align_right_bytes_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedBitOrU8x16 => (
                        SelectedInstructionKind::PackedBitOrU8x16Reg,
                        self.packed_keys
                            .bit_or_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpEqU8x16 => (
                        SelectedInstructionKind::PackedCmpEqU8x16Reg,
                        self.packed_keys
                            .cmpeq_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpGtI8x16 => (
                        SelectedInstructionKind::PackedCmpGtI8x16Reg,
                        self.packed_keys
                            .cmpgt_i8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedBitAndU8x16 => (
                        SelectedInstructionKind::PackedBitAndU8x16Reg,
                        self.packed_keys
                            .bit_and_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedBitAndU32x4 => (
                        SelectedInstructionKind::PackedBitAndU32x4Reg,
                        self.packed_keys
                            .bit_and_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedBitAndNotU32x4 => (
                        SelectedInstructionKind::PackedBitAndNotU32x4Reg,
                        self.packed_keys
                            .bit_andnot_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedBitXorU32x4 => (
                        SelectedInstructionKind::PackedBitXorU32x4Reg,
                        self.packed_keys
                            .bit_xor_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedBitOrU32x4 => (
                        SelectedInstructionKind::PackedBitOrU32x4Reg,
                        self.packed_keys
                            .bit_or_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSubU8x16 => (
                        SelectedInstructionKind::PackedSubU8x16Reg,
                        self.packed_keys
                            .sub_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMinU8x16 => (
                        SelectedInstructionKind::PackedMinU8x16Reg,
                        self.packed_keys
                            .min_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMaxU8x16 => (
                        SelectedInstructionKind::PackedMaxU8x16Reg,
                        self.packed_keys
                            .max_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpEqU32x4 => (
                        SelectedInstructionKind::PackedCmpEqU32x4Reg,
                        self.packed_keys
                            .cmpeq_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpGtI32x4 => (
                        SelectedInstructionKind::PackedCmpGtI32x4Reg,
                        self.packed_keys
                            .cmpgt_i32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedDivF32x4 => (
                        SelectedInstructionKind::PackedDivF32x4Reg,
                        self.packed_keys
                            .div_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedAddF64x2 => (
                        SelectedInstructionKind::PackedAddF64x2Reg,
                        self.packed_keys
                            .add_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSubF64x2 => (
                        SelectedInstructionKind::PackedSubF64x2Reg,
                        self.packed_keys
                            .sub_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMulF64x2 => (
                        SelectedInstructionKind::PackedMulF64x2Reg,
                        self.packed_keys
                            .mul_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedDivF64x2 => (
                        SelectedInstructionKind::PackedDivF64x2Reg,
                        self.packed_keys
                            .div_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMinF32x4 => (
                        SelectedInstructionKind::PackedMinF32x4Reg,
                        self.packed_keys
                            .min_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMaxF32x4 => (
                        SelectedInstructionKind::PackedMaxF32x4Reg,
                        self.packed_keys
                            .max_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMinF64x2 => (
                        SelectedInstructionKind::PackedMinF64x2Reg,
                        self.packed_keys
                            .min_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMaxF64x2 => (
                        SelectedInstructionKind::PackedMaxF64x2Reg,
                        self.packed_keys
                            .max_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpEqF32x4 => (
                        SelectedInstructionKind::PackedCmpEqF32x4Reg,
                        self.packed_keys
                            .cmpeq_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpLtF32x4 => (
                        SelectedInstructionKind::PackedCmpLtF32x4Reg,
                        self.packed_keys
                            .cmplt_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpLeF32x4 => (
                        SelectedInstructionKind::PackedCmpLeF32x4Reg,
                        self.packed_keys
                            .cmple_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpEqF64x2 => (
                        SelectedInstructionKind::PackedCmpEqF64x2Reg,
                        self.packed_keys
                            .cmpeq_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpLtF64x2 => (
                        SelectedInstructionKind::PackedCmpLtF64x2Reg,
                        self.packed_keys
                            .cmplt_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpLeF64x2 => (
                        SelectedInstructionKind::PackedCmpLeF64x2Reg,
                        self.packed_keys
                            .cmple_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMulHighI16x8 => (
                        SelectedInstructionKind::PackedMulHighI16x8Reg,
                        self.packed_keys
                            .mul_high_i16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMulHighRoundScaleI16x8 => (
                        SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg,
                        self.packed_keys
                            .mul_high_round_scale_i16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedAddU64x2 => (
                        SelectedInstructionKind::PackedAddU64x2Reg,
                        self.packed_keys
                            .add_u64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSubU64x2 => (
                        SelectedInstructionKind::PackedSubU64x2Reg,
                        self.packed_keys
                            .sub_u64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMaxI16x8 => (
                        SelectedInstructionKind::PackedMaxI16x8Reg,
                        self.packed_keys
                            .max_i16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpEqI16x8 => (
                        SelectedInstructionKind::PackedCmpEqI16x8Reg,
                        self.packed_keys
                            .cmpeq_i16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSaturatingAddU8x16 => (
                        SelectedInstructionKind::PackedSaturatingAddU8x16Reg,
                        self.packed_keys
                            .saturating_add_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSaturatingSubU8x16 => (
                        SelectedInstructionKind::PackedSaturatingSubU8x16Reg,
                        self.packed_keys
                            .saturating_sub_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSaturatingAddI8x16 => (
                        SelectedInstructionKind::PackedSaturatingAddI8x16Reg,
                        self.packed_keys
                            .saturating_add_i8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSaturatingSubI8x16 => (
                        SelectedInstructionKind::PackedSaturatingSubI8x16Reg,
                        self.packed_keys
                            .saturating_sub_i8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSaturatingAddI16x8 => (
                        SelectedInstructionKind::PackedSaturatingAddI16x8Reg,
                        self.packed_keys
                            .saturating_add_i16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSaturatingSubI16x8 => (
                        SelectedInstructionKind::PackedSaturatingSubI16x8Reg,
                        self.packed_keys
                            .saturating_sub_i16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSaturatingAddU16x8 => (
                        SelectedInstructionKind::PackedSaturatingAddU16x8Reg,
                        self.packed_keys
                            .saturating_add_u16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSaturatingSubU16x8 => (
                        SelectedInstructionKind::PackedSaturatingSubU16x8Reg,
                        self.packed_keys
                            .saturating_sub_u16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMinI8x16 => (
                        SelectedInstructionKind::PackedMinI8x16Reg,
                        self.packed_keys
                            .min_i8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMaxI8x16 => (
                        SelectedInstructionKind::PackedMaxI8x16Reg,
                        self.packed_keys
                            .max_i8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMinU16x8 => (
                        SelectedInstructionKind::PackedMinU16x8Reg,
                        self.packed_keys
                            .min_u16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMaxU16x8 => (
                        SelectedInstructionKind::PackedMaxU16x8Reg,
                        self.packed_keys
                            .max_u16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMinI32x4 => (
                        SelectedInstructionKind::PackedMinI32x4Reg,
                        self.packed_keys
                            .min_i32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMaxI32x4 => (
                        SelectedInstructionKind::PackedMaxI32x4Reg,
                        self.packed_keys
                            .max_i32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMinU32x4 => (
                        SelectedInstructionKind::PackedMinU32x4Reg,
                        self.packed_keys
                            .min_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMaxU32x4 => (
                        SelectedInstructionKind::PackedMaxU32x4Reg,
                        self.packed_keys
                            .max_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedAvgU8x16 => (
                        SelectedInstructionKind::PackedAvgU8x16Reg,
                        self.packed_keys
                            .avg_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedAvgU16x8 => (
                        SelectedInstructionKind::PackedAvgU16x8Reg,
                        self.packed_keys
                            .avg_u16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMulHighU16x8 => (
                        SelectedInstructionKind::PackedMulHighU16x8Reg,
                        self.packed_keys
                            .mul_high_u16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMulAddWordsToI32x4 => (
                        SelectedInstructionKind::PackedMulAddWordsToI32x4Reg,
                        self.packed_keys
                            .mul_add_words_to_i32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpEqU64x2 => (
                        SelectedInstructionKind::PackedCmpEqU64x2Reg,
                        self.packed_keys
                            .cmpeq_u64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedCmpGtI64x2 => (
                        SelectedInstructionKind::PackedCmpGtI64x2Reg,
                        self.packed_keys
                            .cmpgt_i64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedMulI32x4 => (
                        SelectedInstructionKind::PackedMulI32x4Reg,
                        self.packed_keys
                            .mul_i32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSubI32x4 => (
                        SelectedInstructionKind::PackedSubI32x4Reg,
                        self.packed_keys
                            .sub_i32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating => (
                        SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg,
                        self.packed_keys
                            .pack_i32x4_pair_to_i16x8_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating => (
                        SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
                        self.packed_keys
                            .narrow_pair_i16x8_to_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    _ => unreachable!(),
                };
                let (id, v) = if matches!(inst.kind, SelectedInstructionKind::PackedBitXorU64x2)
                    && let Some(xor_key) = self.packed_keys.clmul_xor_u64x2_reg
                    && let Some((ca, cb, xm)) = self
                        .clmul_origin
                        .get(&inputs[0])
                        .map(|&(a, b)| (a, b, inputs[1]))
                        .or_else(|| {
                            self.clmul_origin
                                .get(&inputs[1])
                                .map(|&(a, b)| (a, b, inputs[0]))
                        }) {
                    self.emit_def_inst(
                        out,
                        SelectedInstructionKind::PackedClmulXorU64x2Reg,
                        xor_key,
                        &[ca, cb, xm],
                        true,
                        inst.provenance.clone(),
                    )?
                } else {
                    let (id, v) = self.emit_def_inst(
                        out,
                        reg_kind,
                        reg_key,
                        &[inputs[0], inputs[1]],
                        true,
                        inst.provenance.clone(),
                    )?;
                    if matches!(inst.kind, SelectedInstructionKind::PackedClmulStepU64x2) {
                        self.clmul_origin.insert(v, (inputs[0], inputs[1]));
                    } else if matches!(inst.kind, SelectedInstructionKind::PackedBitAndI16x8) {
                        self.bit_and_origin.insert(v, (inputs[0], inputs[1]));
                    } else if matches!(inst.kind, SelectedInstructionKind::PackedBitAndNotI16x8) {
                        self.bit_andnot_origin.insert(v, (inputs[0], inputs[1]));
                    }
                    (id, v)
                };
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedFmaF32x4
            | SelectedInstructionKind::PackedFmaF64x2
            | SelectedInstructionKind::PackedBitSelectF32x4
            | SelectedInstructionKind::PackedTableLookup2U8x16 => {
                let (reg_kind, reg_key) = match inst.kind {
                    SelectedInstructionKind::PackedFmaF32x4 => (
                        SelectedInstructionKind::PackedFmaF32x4Reg,
                        self.packed_keys
                            .fma_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedFmaF64x2 => (
                        SelectedInstructionKind::PackedFmaF64x2Reg,
                        self.packed_keys
                            .fma_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedBitSelectF32x4 => (
                        SelectedInstructionKind::PackedBitSelectF32x4Reg,
                        self.packed_keys
                            .bit_select_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedTableLookup2U8x16 => (
                        SelectedInstructionKind::PackedTableLookup2U8x16Reg,
                        self.packed_keys
                            .table_lookup_2_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    _ => unreachable!(),
                };
                let (id, v) = self.emit_def_inst(
                    out,
                    reg_kind,
                    reg_key,
                    &[inputs[0], inputs[1], inputs[2]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedAbsI16x8
            | SelectedInstructionKind::PackedAbsI8x16
            | SelectedInstructionKind::PackedAbsI32x4 => {
                let (reg_kind, reg_key) = match inst.kind {
                    SelectedInstructionKind::PackedAbsI16x8 => (
                        SelectedInstructionKind::PackedAbsI16x8Reg,
                        self.packed_keys.abs_i16x8_reg,
                    ),
                    SelectedInstructionKind::PackedAbsI8x16 => (
                        SelectedInstructionKind::PackedAbsI8x16Reg,
                        self.packed_keys
                            .abs_i8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedAbsI32x4 => (
                        SelectedInstructionKind::PackedAbsI32x4Reg,
                        self.packed_keys
                            .abs_i32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    _ => unreachable!(),
                };
                let (id, v) = self.emit_def_inst(
                    out,
                    reg_kind,
                    reg_key,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedSqrtF32x4
            | SelectedInstructionKind::PackedNegF32x4
            | SelectedInstructionKind::PackedSqrtF64x2
            | SelectedInstructionKind::PackedConvertI32x4ToF32x4
            | SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating => {
                let (reg_kind, reg_key) = match inst.kind {
                    SelectedInstructionKind::PackedSqrtF32x4 => (
                        SelectedInstructionKind::PackedSqrtF32x4Reg,
                        self.packed_keys
                            .sqrt_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedNegF32x4 => (
                        SelectedInstructionKind::PackedNegF32x4Reg,
                        self.packed_keys
                            .neg_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedSqrtF64x2 => (
                        SelectedInstructionKind::PackedSqrtF64x2Reg,
                        self.packed_keys
                            .sqrt_f64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedConvertI32x4ToF32x4 => (
                        SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg,
                        self.packed_keys
                            .convert_i32x4_to_f32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating => (
                        SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg,
                        self.packed_keys
                            .convert_f32x4_to_i32x4_saturating_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    _ => unreachable!(),
                };
                let (id, v) = self.emit_def_inst(
                    out,
                    reg_kind,
                    reg_key,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedLoadI16x4ZeroExtend => {
                // resolve_packed_input already got prov_for_only and returned zero-extended v.
                if remapped_reads.is_empty() && !is_pure_provenance(&inst.provenance) {
                    // Rare case: input resolved via reused register/materialized const while provenance
                    // had non-empty work/obligations/edges; force an explicit instruction to carry it.
                    let (id, v) = if let Some(&v_in) = inputs.first() {
                        let ptr_origin = self.resolve_ptr(inst.operands[0].virtual_register);
                        let _ = v_in;
                        if let Some(PtrOrigin::Local { slot, offset }) = ptr_origin {
                            self.flush_pending_overlap(out, slot, offset, 8, false)?;
                            let base = self.local_addr_vreg(out, slot)?;
                            let (addr, load_off) =
                                self.prepare_packed_mem_addr(out, base, offset, 8)?;
                            self.emit_def_inst(
                                out,
                                SelectedInstructionKind::PackedLoad64ZeroExtend {
                                    byte_offset: load_off,
                                },
                                self.packed_keys.load_64,
                                &[addr],
                                true,
                                inst.provenance.clone(),
                            )?
                        } else {
                            return Err(StructuralRewriteError::custody());
                        }
                    } else {
                        return Err(StructuralRewriteError::custody());
                    };
                    self.vec_high8_zero.insert(v, true);
                    remapped_reads.push(id);
                    (None, v)
                } else {
                    (None, inputs[0])
                }
            }
            _ => unreachable!(),
        };

        let dst_ptr = inst.operands[spec.in_count].virtual_register;
        let mut store_id_opt = None;
        match self.resolve_ptr(dst_ptr) {
            Some(PtrOrigin::Local { slot, offset }) => {
                self.record_local_vec_write(out, slot, offset, spec.out_bytes, v_out)?;
            }
            Some(PtrOrigin::External { base, offset }) => {
                let (addr, store_off) =
                    self.prepare_packed_mem_addr(out, base, offset, spec.out_bytes)?;
                let (kind, key) = match spec.out_bytes {
                    16 => (
                        SelectedInstructionKind::PackedStore128 {
                            byte_offset: store_off,
                        },
                        self.packed_keys.store_128,
                    ),
                    8 => (
                        SelectedInstructionKind::PackedStore64 {
                            byte_offset: store_off,
                        },
                        self.packed_keys.store_64,
                    ),
                    4 => (
                        SelectedInstructionKind::PackedStore32 {
                            byte_offset: store_off,
                        },
                        self.packed_keys.store_32,
                    ),
                    _ => return Err(StructuralRewriteError::custody()),
                };
                let s_inst = self.make_inst(
                    kind,
                    key,
                    &[addr, v_out],
                    if main_id_opt.is_none() && remapped_reads.is_empty() {
                        inst.provenance.clone()
                    } else {
                        SelectedInstructionProvenance::default()
                    },
                )?;
                store_id_opt = Some(s_inst.id);
                out.push(s_inst);
                self.invalidate_ext_loads();
            }
            None => return Err(StructuralRewriteError::custody()),
        }

        // Update memory_accesses mapping for `inst.id`.
        if remapped_reads.is_empty() && store_id_opt.is_none() {
            self.mem_delete.insert(inst.id);
        } else {
            let entry = self.mem_remap.entry(inst.id).or_default();
            for r in remapped_reads {
                entry.push((true, r));
            }
            if let Some(s) = store_id_opt {
                entry.push((false, s));
            }
        }
        Ok(())
    }
}
