// Per-instruction 128-bit packed-SIMD promotion for `vector_promotion`: checks
// target key/address preconditions and lowers memory-based `Packed*` forms
// (including NEON deinterleave/interleave, movemask, and `bsl`/`clmul_xor`
// fusions) into `VECTOR128` register instructions.

use super::*;

pub(super) fn can_promote_packed_keys(
    packed_keys: &PackedRegKeys,
    kind: &SelectedInstructionKind,
) -> bool {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Only packed ops requiring extra target keys are gated here; all other packed ops use baseline keys already checked.
    match kind {
        SelectedInstructionKind::PackedConcatU8x8 => packed_keys.concat_u8x8_reg.is_some(),
        SelectedInstructionKind::PackedWidenAddU8x8ToI16x8
        | SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
        | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8 => {
            packed_keys.abs_diff_i16x8_reg.is_some()
        }
        SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. } => {
            packed_keys.shuffle_general_i16x8_reg.is_some()
        }
        SelectedInstructionKind::PackedDeinterleave3U8x16 => {
            packed_keys.deinterleave3_u8x16_mem_to_regs.is_some()
        }
        SelectedInstructionKind::PackedDeinterleave4U8x16 => {
            packed_keys.deinterleave4_u8x16_mem_to_regs.is_some()
        }
        SelectedInstructionKind::PackedInterleave3U8x16 => {
            packed_keys.interleave3_u8x16_regs_to_mem.is_some()
        }
        SelectedInstructionKind::PackedInterleave4U8x16 => {
            packed_keys.interleave4_u8x16_regs_to_mem.is_some()
        }
        SelectedInstructionKind::PackedInterleave4U8x8 => {
            packed_keys.interleave4_u8x8_regs_to_mem.is_some()
        }
        SelectedInstructionKind::PackedMovemaskU8x16 => packed_keys.movemask_u8x16_reg.is_some(),
        SelectedInstructionKind::PackedMovemaskU32x4 => packed_keys.movemask_u32x4_reg.is_some(),
        SelectedInstructionKind::PackedMovemaskU64x2 => packed_keys.movemask_u64x2_reg.is_some(),
        _ => true,
    }
}

impl<'a> BlockCtx<'a> {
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
        #[allow(clippy::wildcard_enum_match_arm)]
        // Only deinterleave/interleave ops need extra address/key preconditions; other packed ops pass directly to lowering.
        match &inst.kind {
            SelectedInstructionKind::PackedConcatU8x8 => self.packed_keys.concat_u8x8_reg.is_some(),
            SelectedInstructionKind::PackedWidenAddU8x8ToI16x8
            | SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
            | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8 => {
                self.packed_keys.abs_diff_i16x8_reg.is_some()
            }
            SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. } => {
                self.packed_keys.shuffle_general_i16x8_reg.is_some()
            }
            SelectedInstructionKind::PackedDeinterleave3U8x16 => {
                let arch = self.environment.physical().model().architecture;
                let dst_ok = match self.resolve_ptr(inst.operands[spec.in_count].virtual_register) {
                    Some(PtrOrigin::Local { .. }) => true,
                    Some(PtrOrigin::External { offset, .. }) => (0u32..3).all(|lane_index| {
                        offset.checked_add(lane_index * 16).is_some_and(|lane_off| {
                            packed_mem_offset_supported(arch, lane_off, 16)
                                || self.keys.address_offset.is_some()
                        })
                    }),
                    None => false,
                };
                self.packed_keys.deinterleave3_u8x16_mem_to_regs.is_some()
                    && addr_ok(inst.operands[0].virtual_register)
                    && dst_ok
            }
            SelectedInstructionKind::PackedDeinterleave4U8x16 => {
                let arch = self.environment.physical().model().architecture;
                let dst_ok = match self.resolve_ptr(inst.operands[spec.in_count].virtual_register) {
                    Some(PtrOrigin::Local { .. }) => true,
                    Some(PtrOrigin::External { offset, .. }) => (0u32..4).all(|lane_index| {
                        offset.checked_add(lane_index * 16).is_some_and(|lane_off| {
                            packed_mem_offset_supported(arch, lane_off, 16)
                                || self.keys.address_offset.is_some()
                        })
                    }),
                    None => false,
                };
                self.packed_keys.deinterleave4_u8x16_mem_to_regs.is_some()
                    && addr_ok(inst.operands[0].virtual_register)
                    && dst_ok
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
            SelectedInstructionKind::PackedMovemaskU32x4 => {
                self.packed_keys.movemask_u32x4_reg.is_some()
                    && self.keys.store.is_some()
                    && inst.operands.len() >= 2
                    && addr_ok(inst.operands[0].virtual_register)
                    && addr_ok(inst.operands[1].virtual_register)
            }
            SelectedInstructionKind::PackedMovemaskU64x2 => {
                self.packed_keys.movemask_u64x2_reg.is_some()
                    && self.keys.store.is_some()
                    && inst.operands.len() >= 2
                    && addr_ok(inst.operands[0].virtual_register)
                    && addr_ok(inst.operands[1].virtual_register)
            }
            _ => true,
        }
    }

    fn match_bsl_fusion(
        &self,
        first_vreg: VirtualRegisterId,
        second_vreg: VirtualRegisterId,
    ) -> Option<(
        RegisterConstraintKey,
        VirtualRegisterId,
        VirtualRegisterId,
        VirtualRegisterId,
    )> {
        let bsl_key = self.packed_keys.bit_select_i16x8_reg?;
        let match_pair = |and_v: VirtualRegisterId, andn_v: VirtualRegisterId| {
            let &(a, b) = self.bit_and_origin.get(&and_v)?;
            let &(mask, if_false) = self.bit_andnot_origin.get(&andn_v)?;
            if self.multi_def_vregs.contains(&mask) || self.multi_def_vregs.contains(&if_false) {
                return None;
            }
            if a == mask && !self.multi_def_vregs.contains(&b) {
                Some((bsl_key, mask, b, if_false))
            } else if b == mask && !self.multi_def_vregs.contains(&a) {
                Some((bsl_key, mask, a, if_false))
            } else {
                None
            }
        };
        match_pair(first_vreg, second_vreg).or_else(|| match_pair(second_vreg, first_vreg))
    }

    pub(super) fn promote_packed_inst(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        inst: &SelectedInstruction,
        spec: PackedOpSpec,
    ) -> Result<(), StructuralRewriteError> {
        // AoS <-> SoA multi-register NEON forms (`ld3`/`ld4`/`st3`/`st4`) map directly between
        // contiguous memory and 3 or 4 `VECTOR128` registers.
        #[allow(clippy::wildcard_enum_match_arm)]
        // Specialized fast-path ops return early; remaining packed ops proceed to the general dispatch below.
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
                let dst_origin = self
                    .resolve_ptr(inst.operands[1].virtual_register)
                    .ok_or_else(StructuralRewriteError::custody)?;
                let (ld_id, defs) = self.emit_multi_def_inst(
                    out,
                    reg_kind,
                    reg_key,
                    &[src_addr],
                    count,
                    inst.provenance.clone(),
                )?;
                let mut first_ext_store_id: Option<SelectedInstructionId> = None;
                match dst_origin {
                    PtrOrigin::Local {
                        slot: dst_slot,
                        offset: dst_off,
                    } => {
                        for (lane_index, &def_vreg) in defs.iter().enumerate() {
                            self.vec_high8_zero.insert(def_vreg, false);
                            self.record_local_vec_write(
                                out,
                                dst_slot,
                                dst_off + (lane_index as u32) * 16,
                                16,
                                def_vreg,
                            )?;
                        }
                    }
                    PtrOrigin::External {
                        base: dst_base,
                        offset: dst_off,
                    } => {
                        let total_bytes = (count as u32) * 16;
                        self.invalidate_ext_loads_only();
                        self.invalidate_ext_vec_stores_for_write(dst_base, dst_off, total_bytes);
                        for (lane_index, &def_vreg) in defs.iter().enumerate() {
                            self.vec_high8_zero.insert(def_vreg, false);
                            let lane_offset = dst_off + (lane_index as u32) * 16;
                            let (store_addr, store_offset) =
                                self.prepare_packed_mem_addr(out, dst_base, lane_offset, 16)?;
                            let store_inst = self.make_inst(
                                SelectedInstructionKind::PackedStore128 {
                                    byte_offset: store_offset,
                                },
                                self.packed_keys.store_128,
                                &[store_addr, def_vreg],
                                SelectedInstructionProvenance::default(),
                            )?;
                            if first_ext_store_id.is_none() {
                                first_ext_store_id = Some(store_inst.id);
                            }
                            out.push(store_inst);
                            if !self.multi_def_vregs.contains(&dst_base) {
                                self.ext_vec_store_origin
                                    .insert((dst_base, lane_offset), def_vreg);
                            }
                        }
                    }
                }
                if is_ext_read || first_ext_store_id.is_some() {
                    let remap_entry = self.mem_remap.entry(inst.id).or_default();
                    if is_ext_read {
                        remap_entry.push((true, ld_id));
                    }
                    if let Some(store_id) = first_ext_store_id {
                        remap_entry.push((false, store_id));
                    }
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
                let mut remapped_reads = [SelectedInstructionId(0); 4];
                let mut remapped_read_count = 0usize;
                let mut ops = [VirtualRegisterId(0); 5];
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
                        remapped_reads[remapped_read_count] = id;
                        remapped_read_count += 1;
                    }
                    ops[1 + i] = v;
                }
                let (dst_addr, is_ext_write) = match self
                    .resolve_ptr(inst.operands[1].virtual_register)
                {
                    Some(PtrOrigin::External { base, offset }) => {
                        (self.ext_addr_at_offset(out, base, offset)?, true)
                    }
                    Some(PtrOrigin::Local { slot, offset }) => {
                        let total = (count as u32) * chunk_bytes;
                        if let Some(end) = (offset as usize).checked_add(total as usize)
                            && self.slot_bytes.get(&slot).is_some_and(|b| end <= b.len())
                        {
                            self.flush_pending_overlap(out, slot, offset, total, true)?;
                            if let Some(bytes) = self.slot_bytes.get_mut(&slot) {
                                bytes[(offset as usize)..end].fill(SymByte::Unknown);
                            }
                        } else if let Some(len) = self.slot_bytes.get(&slot).map(|b| b.len() as u32)
                        {
                            self.flush_pending_overlap(out, slot, 0, len, false)?;
                            if let Some(bytes) = self.slot_bytes.get_mut(&slot) {
                                bytes.fill(SymByte::Unknown);
                            }
                        }
                        (self.local_addr_at_offset(out, slot, offset)?, false)
                    }
                    None => return Err(StructuralRewriteError::custody()),
                };
                ops[0] = dst_addr;
                let s_inst =
                    self.make_inst(reg_kind, reg_key, &ops[..=count], inst.provenance.clone())?;
                let s_id = s_inst.id;
                out.push(s_inst);
                if is_ext_write {
                    self.invalidate_ext_loads();
                }
                if remapped_read_count == 0 && !is_ext_write {
                    self.mem_delete.insert(inst.id);
                } else {
                    let entry = self.mem_remap.entry(inst.id).or_default();
                    for &r in &remapped_reads[..remapped_read_count] {
                        entry.push((true, r));
                    }
                    if is_ext_write {
                        entry.push((false, s_id));
                    }
                }
                return Ok(());
            }
            SelectedInstructionKind::PackedMovemaskU8x16
            | SelectedInstructionKind::PackedMovemaskU32x4
            | SelectedInstructionKind::PackedMovemaskU64x2 => {
                let (movemask_key, reg_kind) = match inst.kind {
                    SelectedInstructionKind::PackedMovemaskU8x16 => (
                        self.packed_keys
                            .movemask_u8x16_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                        SelectedInstructionKind::PackedMovemaskU8x16Reg,
                    ),
                    SelectedInstructionKind::PackedMovemaskU32x4 => (
                        self.packed_keys
                            .movemask_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                        SelectedInstructionKind::PackedMovemaskU32x4Reg,
                    ),
                    SelectedInstructionKind::PackedMovemaskU64x2 => (
                        self.packed_keys
                            .movemask_u64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                        SelectedInstructionKind::PackedMovemaskU64x2Reg,
                    ),
                    _ => unreachable!(),
                };
                let (read_id, v_in) = self.resolve_packed_input(
                    out,
                    inst.operands[0].virtual_register,
                    16,
                    false,
                    None,
                )?;
                let (_mm_id, gpr_dst) = self.emit_def_inst(
                    out,
                    reg_kind,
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

        let mut remapped_reads = [SelectedInstructionId(0); 4];
        let mut remapped_read_count = 0usize;
        let mut inputs = [VirtualRegisterId(0); 3];

        // For single-instruction LoadI16x4ZeroExtend, pass provenance directly to input resolve if
        // we can produce the zero-extended vector in one instruction.
        let is_zero_ext_load = matches!(
            inst.kind,
            SelectedInstructionKind::PackedLoadI16x4ZeroExtend
        );
        let need_zext = is_zero_ext_load
            || matches!(
                inst.kind,
                SelectedInstructionKind::PackedWidenU8x4ToI16x8
                    | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8
            );
        for i in 0..spec.in_count {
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
                remapped_reads[remapped_read_count] = id;
                remapped_read_count += 1;
            }
            inputs[i] = v;
        }

        #[allow(clippy::wildcard_enum_match_arm)]
        // Caller only invokes promote_packed_inst after packed_op_spec matched inst.kind.
        let (main_id_opt, v_out) = match &inst.kind {
            SelectedInstructionKind::PackedAddI16x8 => {
                // Fuse `(m & x) + ((!m) & y)` -> `PackedBitSelectI16x8Reg(m, x, y)` (bsl/bit/bif).
                let fused_bsl = self.match_bsl_fusion(inputs[0], inputs[1]);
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
            SelectedInstructionKind::PackedWidenAddU8x8ToI16x8
            | SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
            | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8 => {
                let key = self
                    .packed_keys
                    .abs_diff_i16x8_reg
                    .ok_or_else(StructuralRewriteError::custody)?;
                let reg_kind = match inst.kind {
                    SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8 => {
                        SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8Reg
                    }
                    _ => SelectedInstructionKind::PackedWidenAddU8x8ToI16x8Reg,
                };
                let (id, v) = self.emit_def_inst(
                    out,
                    reg_kind,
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
            | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8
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
                    SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8 => (
                        SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8Reg,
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
                // Self-OR (`v | v`, emitted by zero-cost `vload_le_*`/`vstore_le_*`/`vcast_*`)
                // folds directly to `inputs[0]` with zero register instructions.
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedBitOrU32x4
                        | SelectedInstructionKind::PackedBitOrU8x16
                ) && inputs[0] == inputs[1]
                    && is_pure_provenance(&inst.provenance)
                {
                    (None, inputs[0])
                } else {
                    let fused_bsl = if matches!(
                        inst.kind,
                        SelectedInstructionKind::PackedBitOrU32x4
                            | SelectedInstructionKind::PackedBitOrU8x16
                    ) {
                        self.match_bsl_fusion(inputs[0], inputs[1])
                    } else {
                        None
                    };
                    let (id, v) = if let Some((bsl_key, mask, if_true, if_false)) = fused_bsl {
                        self.emit_def_inst(
                            out,
                            SelectedInstructionKind::PackedBitSelectI16x8Reg,
                            bsl_key,
                            &[mask, if_true, if_false],
                            true,
                            inst.provenance.clone(),
                        )?
                    } else if matches!(inst.kind, SelectedInstructionKind::PackedBitXorU64x2)
                        && let Some(xor_key) = self.packed_keys.clmul_xor_u64x2_reg
                        && let Some((ca, cb, xm)) = self
                            .clmul_origin
                            .get(&inputs[0])
                            .map(|&(a, b)| (a, b, inputs[1]))
                            .or_else(|| {
                                self.clmul_origin
                                    .get(&inputs[1])
                                    .map(|&(a, b)| (a, b, inputs[0]))
                            })
                            .filter(|&(ca, cb, _)| {
                                !self.multi_def_vregs.contains(&ca)
                                    && !self.multi_def_vregs.contains(&cb)
                            })
                    {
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
                        let inputs_single_def = !self.multi_def_vregs.contains(&inputs[0])
                            && !self.multi_def_vregs.contains(&inputs[1]);
                        if inputs_single_def {
                            if matches!(inst.kind, SelectedInstructionKind::PackedClmulStepU64x2) {
                                self.clmul_origin.insert(v, (inputs[0], inputs[1]));
                            } else if matches!(
                                inst.kind,
                                SelectedInstructionKind::PackedBitAndI16x8
                                    | SelectedInstructionKind::PackedBitAndU32x4
                                    | SelectedInstructionKind::PackedBitAndU8x16
                            ) {
                                self.bit_and_origin.insert(v, (inputs[0], inputs[1]));
                            } else if matches!(
                                inst.kind,
                                SelectedInstructionKind::PackedBitAndNotI16x8
                                    | SelectedInstructionKind::PackedBitAndNotU32x4
                            ) {
                                self.bit_andnot_origin.insert(v, (inputs[0], inputs[1]));
                            }
                        }
                        (id, v)
                    };
                    self.vec_high8_zero.insert(v, false);
                    (Some(id), v)
                }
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
                if remapped_read_count == 0 && !is_pure_provenance(&inst.provenance) {
                    // Rare case: input resolved via reused register/materialized const while provenance
                    // had non-empty work/obligations/edges; force an explicit instruction to carry it.
                    let (id, v) = if spec.in_count > 0 {
                        let ptr_origin = self.resolve_ptr(inst.operands[0].virtual_register);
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
                    remapped_reads[remapped_read_count] = id;
                    remapped_read_count += 1;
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
                    if main_id_opt.is_none() && remapped_read_count == 0 {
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
        if remapped_read_count == 0 && store_id_opt.is_none() {
            self.mem_delete.insert(inst.id);
        } else {
            let entry = self.mem_remap.entry(inst.id).or_default();
            for &r in &remapped_reads[..remapped_read_count] {
                entry.push((true, r));
            }
            if let Some(s) = store_id_opt {
                entry.push((false, s));
            }
        }
        Ok(())
    }
}
