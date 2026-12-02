use super::*;

pub(super) struct BlockCtx<'a> {
    pub(super) environment: &'a ValidatedTargetRegisterEnvironment,
    pub(super) keys: &'a SelectedConstraintKeys,
    pub(super) packed_keys: &'a PackedRegKeys,
    pub(super) vec128_class: RegisterClassId,
    pub(super) gpr64_class: RegisterClassId,
    pub(super) local_slots: &'a HashSet<LocalStorageSlotId>,
    pub(super) multi_def_vregs: &'a HashSet<VirtualRegisterId>,
    pub(super) next_inst_id: &'a mut u32,
    pub(super) next_vreg_id: &'a mut u32,
    pub(super) added_vregs: &'a mut Vec<VirtualRegister>,
    pub(super) slot_bytes: HashMap<LocalStorageSlotId, Vec<SymByte>>,
    pub(super) pending_vec_writes: HashMap<LocalStorageSlotId, Vec<PendingVecWrite>>,
    pub(super) ptr_origin: HashMap<VirtualRegisterId, PtrOrigin>,
    pub(super) gpr_const: HashMap<VirtualRegisterId, u64>,
    pub(super) gpr_bytes: HashMap<VirtualRegisterId, [SymByte; 8]>,
    pub(super) vec_high8_zero: HashMap<VirtualRegisterId, bool>,
    pub(super) materialized_zero_xmm: Option<VirtualRegisterId>,
    pub(super) materialized_const_xmm: HashMap<(u64, u64), VirtualRegisterId>,
    pub(super) materialized_const_gpr: HashMap<u64, VirtualRegisterId>,
    pub(super) materialized_local_addr: HashMap<LocalStorageSlotId, VirtualRegisterId>,
    pub(super) gpr_linear_offset: HashMap<VirtualRegisterId, (VirtualRegisterId, u64)>,
    pub(super) gpr_scaled: HashMap<VirtualRegisterId, (VirtualRegisterId, u64, u64)>,
    pub(super) materialized_scaled_mul: HashMap<(VirtualRegisterId, u64), VirtualRegisterId>,
    pub(super) materialized_indexed_base:
        HashMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId>,
    pub(super) ext_store8_info: HashMap<SelectedInstructionId, ExtStore8Info>,
    pub(super) ext_load8_origin: HashMap<VirtualRegisterId, ExtLoad8Origin>,
    pub(super) ext_load_pair_vec:
        HashMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId>,
    pub(super) ext_load_single_vec: HashMap<VirtualRegisterId, VirtualRegisterId>,
    pub(super) clmul_origin: HashMap<VirtualRegisterId, (VirtualRegisterId, VirtualRegisterId)>,
    pub(super) bit_and_origin: HashMap<VirtualRegisterId, (VirtualRegisterId, VirtualRegisterId)>,
    pub(super) bit_andnot_origin:
        HashMap<VirtualRegisterId, (VirtualRegisterId, VirtualRegisterId)>,
    pub(super) folded_ext_load_groups: &'a mut Vec<FoldedExtLoadGroup>,
    pub(super) mem_remap:
        &'a mut HashMap<SelectedInstructionId, Vec<(bool, SelectedInstructionId)>>,
    pub(super) mem_delete: &'a mut HashSet<SelectedInstructionId>,
}

impl<'a> BlockCtx<'a> {
    pub(super) fn invalidate_ext_loads(&mut self) {
        self.ext_load8_origin.clear();
        self.ext_load_pair_vec.clear();
        self.ext_load_single_vec.clear();
    }

    pub(super) fn alloc_vreg(
        &mut self,
        class: RegisterClassId,
        scalar_type: ScalarType,
        inst_id: SelectedInstructionId,
        operand: u16,
    ) -> VirtualRegisterId {
        let id = VirtualRegisterId(*self.next_vreg_id);
        *self.next_vreg_id += 1;
        self.added_vregs.push(VirtualRegister {
            id,
            scalar_type,
            class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_id,
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        id
    }

    pub(super) fn alloc_vec_vreg(
        &mut self,
        inst_id: SelectedInstructionId,
        operand: u16,
    ) -> VirtualRegisterId {
        self.alloc_vreg(
            self.vec128_class,
            packed_vector_scalar_type(),
            inst_id,
            operand,
        )
    }

    pub(super) fn alloc_gpr_vreg(
        &mut self,
        inst_id: SelectedInstructionId,
        operand: u16,
    ) -> VirtualRegisterId {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type");
        self.alloc_vreg(
            self.gpr64_class,
            ScalarType::Integer(u64_ty),
            inst_id,
            operand,
        )
    }

    pub(super) fn make_inst(
        &mut self,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        vregs: &[VirtualRegisterId],
        provenance: SelectedInstructionProvenance,
    ) -> Result<SelectedInstruction, StructuralRewriteError> {
        let id = SelectedInstructionId(*self.next_inst_id);
        *self.next_inst_id += 1;
        let row = constraint_row(self.environment, key)?;
        Ok(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: make_operands(row, vregs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance,
        })
    }

    pub(super) fn emit_def_inst(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        uses: &[VirtualRegisterId],
        is_vec_def: bool,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(SelectedInstructionId, VirtualRegisterId), StructuralRewriteError> {
        let id = SelectedInstructionId(*self.next_inst_id);
        *self.next_inst_id += 1;
        let row = constraint_row(self.environment, key)?;
        let def_idx = row
            .operands
            .iter()
            .position(|o| matches!(o.access, RegisterOperandAccess::Def))
            .ok_or(StructuralRewriteError::MissingConstraint(key))?;
        let def_vreg = if is_vec_def {
            self.alloc_vec_vreg(id, def_idx as u16)
        } else {
            self.alloc_gpr_vreg(id, def_idx as u16)
        };
        let mut vregs = Vec::with_capacity(row.operands.len());
        let mut use_iter = uses.iter().copied();
        for (idx, op) in row.operands.iter().enumerate() {
            if idx == def_idx {
                vregs.push(def_vreg);
            } else {
                let u = use_iter
                    .next()
                    .ok_or(StructuralRewriteError::MissingConstraint(key))?;
                let _ = op;
                vregs.push(u);
            }
        }
        out.push(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: make_operands(row, &vregs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance,
        });
        Ok((id, def_vreg))
    }

    pub(super) fn local_addr_vreg(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        if let Some(&addr) = self.materialized_local_addr.get(&slot) {
            return Ok(addr);
        }
        let key = self
            .keys
            .frame_address
            .ok_or_else(StructuralRewriteError::custody)?;
        let (_, addr) = self.emit_def_inst(
            out,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            key,
            &[],
            false,
            SelectedInstructionProvenance::default(),
        )?;
        self.materialized_local_addr.insert(slot, addr);
        self.ptr_origin
            .insert(addr, PtrOrigin::Local { slot, offset: 0 });
        Ok(addr)
    }

    pub(super) fn resolve_ptr(&self, vreg: VirtualRegisterId) -> Option<PtrOrigin> {
        if let Some(&orig) = self.ptr_origin.get(&vreg) {
            return Some(orig);
        }
        if !self.multi_def_vregs.contains(&vreg) {
            return Some(PtrOrigin::External {
                base: vreg,
                offset: 0,
            });
        }
        None
    }

    pub(super) fn gpr_bytes_or_symbolic(&self, vreg: VirtualRegisterId) -> [SymByte; 8] {
        if let Some(&bytes) = self.gpr_bytes.get(&vreg) {
            return bytes;
        }
        if !self.multi_def_vregs.contains(&vreg) {
            return std::array::from_fn(|i| SymByte::GprByte {
                vreg,
                byte_index: i as u8,
            });
        }
        [SymByte::Unknown; 8]
    }

    /// Ensure `(base, offset)` is directly encodable for a `width`-byte packed
    /// memory operation on the target architecture, emitting `AddressOffset`
    /// when the offset exceeds the target's immediate addressing form.
    pub(super) fn prepare_packed_mem_addr(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        base: VirtualRegisterId,
        offset: u32,
        width: u32,
    ) -> Result<(VirtualRegisterId, u32), StructuralRewriteError> {
        if packed_mem_offset_supported(
            self.environment.physical().model().architecture,
            offset,
            width,
        ) {
            return Ok((base, offset));
        }
        let Some(addr_off_key) = self.keys.address_offset else {
            return Err(StructuralRewriteError::custody());
        };
        let (_, shifted) = self.emit_def_inst(
            out,
            SelectedInstructionKind::AddressOffset {
                byte_offset: offset,
            },
            addr_off_key,
            &[base],
            false,
            SelectedInstructionProvenance::default(),
        )?;
        Ok((shifted, 0))
    }

    pub(super) fn flush_pending_overlap(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
        write_off: u32,
        write_len: u32,
        drop_fully_covered: bool,
    ) -> Result<(), StructuralRewriteError> {
        let Some(entries) = self.pending_vec_writes.get_mut(&slot) else {
            return Ok(());
        };
        let w_end = write_off.saturating_add(write_len);
        let mut to_flush = Vec::new();
        let mut kept = Vec::with_capacity(entries.len());
        for entry in entries.drain(..) {
            let e_end = entry.offset.saturating_add(entry.len);
            let overlaps = entry.offset < w_end && write_off < e_end;
            if !overlaps {
                kept.push(entry);
                continue;
            }
            let covered = drop_fully_covered && write_off <= entry.offset && e_end <= w_end;
            if !covered {
                to_flush.push(entry);
            }
        }
        *entries = kept;

        for entry in to_flush {
            let base = self.local_addr_vreg(out, slot)?;
            let (addr, store_off) =
                self.prepare_packed_mem_addr(out, base, entry.offset, entry.len)?;
            let (kind, key) = match entry.len {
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
            let inst = self.make_inst(
                kind,
                key,
                &[addr, entry.vreg],
                SelectedInstructionProvenance::default(),
            )?;
            out.push(inst);
        }
        Ok(())
    }

    pub(super) fn record_local_vec_write(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
        offset: u32,
        len: u32,
        vreg: VirtualRegisterId,
    ) -> Result<(), StructuralRewriteError> {
        self.flush_pending_overlap(out, slot, offset, len, true)?;
        let bytes = self.slot_bytes.get_mut(&slot).unwrap();
        for i in 0..(len as usize) {
            bytes[(offset as usize) + i] = SymByte::VecLaneByte {
                vreg,
                byte_index: i as u8,
            };
        }
        self.pending_vec_writes
            .entry(slot)
            .or_default()
            .push(PendingVecWrite { offset, len, vreg });
        Ok(())
    }

    pub(super) fn get_or_materialize_zero(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        prov: Option<SelectedInstructionProvenance>,
    ) -> Result<(Option<SelectedInstructionId>, VirtualRegisterId), StructuralRewriteError> {
        if prov.as_ref().is_none_or(is_pure_provenance)
            && let Some(z) = self.materialized_zero_xmm
        {
            return Ok((None, z));
        }
        let p = prov.unwrap_or_default();
        let is_pure = is_pure_provenance(&p);
        let (id, z) = self.emit_def_inst(
            out,
            SelectedInstructionKind::PackedMaterializeZero,
            self.packed_keys.materialize_zero,
            &[],
            true,
            p,
        )?;
        self.vec_high8_zero.insert(z, true);
        if is_pure {
            self.materialized_zero_xmm = Some(z);
        }
        Ok((Some(id), z))
    }

    pub(super) fn get_or_materialize_gpr_const(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        val: u64,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        if let Some(&r) = self.materialized_const_gpr.get(&val) {
            return Ok(r);
        }
        let (_, r) = self.emit_def_inst(
            out,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(u128::from(val)),
            },
            self.keys.materialize_i64,
            &[],
            false,
            SelectedInstructionProvenance::default(),
        )?;
        self.materialized_const_gpr.insert(val, r);
        self.gpr_const.insert(r, val);
        self.gpr_bytes.insert(r, const_bytes_u64(val));
        Ok(r)
    }

    pub(super) fn get_or_materialize_vec_const(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        lo: u64,
        hi: u64,
        prov: Option<SelectedInstructionProvenance>,
    ) -> Result<(Option<SelectedInstructionId>, VirtualRegisterId), StructuralRewriteError> {
        if lo == 0 && hi == 0 {
            return self.get_or_materialize_zero(out, prov);
        }
        if prov.as_ref().is_none_or(is_pure_provenance)
            && let Some(&v) = self.materialized_const_xmm.get(&(lo, hi))
        {
            return Ok((None, v));
        }
        let p = prov.unwrap_or_default();
        let is_pure = is_pure_provenance(&p);
        let (id, v) = if hi == 0 {
            let g_lo = self.get_or_materialize_gpr_const(out, lo)?;
            let (id, v) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                self.packed_keys.from_gpr64_zero_extend,
                &[g_lo],
                true,
                p,
            )?;
            self.vec_high8_zero.insert(v, true);
            (id, v)
        } else {
            let g_lo = self.get_or_materialize_gpr_const(out, lo)?;
            let g_hi = self.get_or_materialize_gpr_const(out, hi)?;
            let (id, v) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedFromGpr64Pair,
                self.packed_keys.from_gpr64_pair,
                &[g_lo, g_hi],
                true,
                p,
            )?;
            self.vec_high8_zero.insert(v, false);
            (id, v)
        };
        if is_pure {
            self.materialized_const_xmm.insert((lo, hi), v);
        }
        Ok((Some(id), v))
    }

    /// Resolve an N-byte (`4`, `8`, or `16`) packed input operand into a `VECTOR128` register.
    /// Returns `(optional_read_inst_id_for_mem_access, vreg)`.
    pub(super) fn resolve_packed_input(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        ptr_vreg: VirtualRegisterId,
        width: u32,
        need_zero_ext_to_16: bool,
        prov_for_only_op: Option<SelectedInstructionProvenance>,
    ) -> Result<(Option<SelectedInstructionId>, VirtualRegisterId), StructuralRewriteError> {
        let Some(ptr) = self.resolve_ptr(ptr_vreg) else {
            return Err(StructuralRewriteError::custody());
        };
        let p_pure = prov_for_only_op.as_ref().is_none_or(is_pure_provenance);
        match ptr {
            PtrOrigin::External { base, offset } => {
                let (addr, load_off) = self.prepare_packed_mem_addr(out, base, offset, width)?;
                let (kind, key, high_zero) = match width {
                    16 => (
                        SelectedInstructionKind::PackedLoad128 {
                            byte_offset: load_off,
                        },
                        self.packed_keys.load_128,
                        false,
                    ),
                    8 => (
                        SelectedInstructionKind::PackedLoad64ZeroExtend {
                            byte_offset: load_off,
                        },
                        self.packed_keys.load_64,
                        true,
                    ),
                    4 => (
                        SelectedInstructionKind::PackedLoad32ZeroExtend {
                            byte_offset: load_off,
                        },
                        self.packed_keys.load_32,
                        true,
                    ),
                    _ => return Err(StructuralRewriteError::custody()),
                };
                let (id, v) = self.emit_def_inst(
                    out,
                    kind,
                    key,
                    &[addr],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, high_zero);
                Ok((Some(id), v))
            }
            PtrOrigin::Local { slot, offset } => {
                let slice: Vec<SymByte> = self.slot_bytes[&slot]
                    [(offset as usize)..(offset as usize + width as usize)]
                    .to_vec();

                // 1. All constant bytes -> zero or GPR constant materialization.
                if let Some((lo, hi)) = extract_const_pair(&slice) {
                    let (id_opt, v) =
                        self.get_or_materialize_vec_const(out, lo, hi, prov_for_only_op.clone())?;
                    return Ok((id_opt, v));
                }

                // 2. Exact full or low VecLaneByte match.
                if let Some(v) = match_vec_lanes(&slice, 0) {
                    let high_ok = !need_zero_ext_to_16
                        || width == 16
                        || (width == 8 && self.vec_high8_zero.get(&v).copied().unwrap_or(false));
                    if high_ok && p_pure {
                        return Ok((None, v));
                    }
                }

                // 3. Exact GprByte match (only when upper bytes zero if width == 4).
                if width == 8
                    && let Some(g) = match_gpr_bytes(&slice[..8])
                {
                    if let Some(&orig) = self.ext_load8_origin.get(&g) {
                        if p_pure && let Some(&v) = self.ext_load_single_vec.get(&g) {
                            return Ok((None, v));
                        }
                        let (id, v) = self.emit_def_inst(
                            out,
                            SelectedInstructionKind::PackedLoad64ZeroExtend {
                                byte_offset: orig.offset,
                            },
                            self.packed_keys.load_64,
                            &[orig.base],
                            true,
                            prov_for_only_op.unwrap_or_default(),
                        )?;
                        self.vec_high8_zero.insert(v, true);
                        if p_pure {
                            self.ext_load_single_vec.insert(g, v);
                        }
                        self.folded_ext_load_groups.push(FoldedExtLoadGroup {
                            lo_id: orig.inst_id,
                            hi_id: None,
                            replacement_id: id,
                        });
                        return Ok((Some(id), v));
                    }
                    let (id, v) = self.emit_def_inst(
                        out,
                        SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                        self.packed_keys.from_gpr64_zero_extend,
                        &[g],
                        true,
                        prov_for_only_op.unwrap_or_default(),
                    )?;
                    self.vec_high8_zero.insert(v, true);
                    return Ok((Some(id), v));
                }
                if width == 4
                    && let Some(g) = match_gpr_bytes(&slice[..4])
                    && self
                        .gpr_bytes
                        .get(&g)
                        .is_some_and(|b| b[4..8] == [SymByte::Const(0); 4])
                {
                    let (id, v) = self.emit_def_inst(
                        out,
                        SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                        self.packed_keys.from_gpr64_zero_extend,
                        &[g],
                        true,
                        prov_for_only_op.unwrap_or_default(),
                    )?;
                    self.vec_high8_zero.insert(v, true);
                    return Ok((Some(id), v));
                }
                if width == 16
                    && let Some(g_lo) = match_gpr_bytes(&slice[0..8])
                {
                    if slice[8..16].iter().all(|b| matches!(b, SymByte::Const(0))) {
                        if let Some(&orig) = self.ext_load8_origin.get(&g_lo) {
                            if p_pure && let Some(&v) = self.ext_load_single_vec.get(&g_lo) {
                                return Ok((None, v));
                            }
                            let (id, v) = self.emit_def_inst(
                                out,
                                SelectedInstructionKind::PackedLoad64ZeroExtend {
                                    byte_offset: orig.offset,
                                },
                                self.packed_keys.load_64,
                                &[orig.base],
                                true,
                                prov_for_only_op.unwrap_or_default(),
                            )?;
                            self.vec_high8_zero.insert(v, true);
                            if p_pure {
                                self.ext_load_single_vec.insert(g_lo, v);
                            }
                            self.folded_ext_load_groups.push(FoldedExtLoadGroup {
                                lo_id: orig.inst_id,
                                hi_id: None,
                                replacement_id: id,
                            });
                            return Ok((Some(id), v));
                        }
                        let (id, v) = self.emit_def_inst(
                            out,
                            SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                            self.packed_keys.from_gpr64_zero_extend,
                            &[g_lo],
                            true,
                            prov_for_only_op.unwrap_or_default(),
                        )?;
                        self.vec_high8_zero.insert(v, true);
                        return Ok((Some(id), v));
                    }
                    if let Some(g_hi) = match_gpr_bytes(&slice[8..16]) {
                        if let (Some(&orig_lo), Some(&orig_hi)) = (
                            self.ext_load8_origin.get(&g_lo),
                            self.ext_load8_origin.get(&g_hi),
                        ) && orig_lo.base == orig_hi.base
                            && orig_lo.offset.checked_add(8) == Some(orig_hi.offset)
                            && packed_mem_offset_supported(
                                self.environment.physical().model().architecture,
                                orig_lo.offset,
                                16,
                            )
                        {
                            if p_pure && let Some(&v) = self.ext_load_pair_vec.get(&(g_lo, g_hi)) {
                                return Ok((None, v));
                            }
                            let (id, v) = self.emit_def_inst(
                                out,
                                SelectedInstructionKind::PackedLoad128 {
                                    byte_offset: orig_lo.offset,
                                },
                                self.packed_keys.load_128,
                                &[orig_lo.base],
                                true,
                                prov_for_only_op.unwrap_or_default(),
                            )?;
                            self.vec_high8_zero.insert(v, false);
                            if p_pure {
                                self.ext_load_pair_vec.insert((g_lo, g_hi), v);
                            }
                            self.folded_ext_load_groups.push(FoldedExtLoadGroup {
                                lo_id: orig_lo.inst_id,
                                hi_id: Some(orig_hi.inst_id),
                                replacement_id: id,
                            });
                            return Ok((Some(id), v));
                        }
                        let (id, v) = self.emit_def_inst(
                            out,
                            SelectedInstructionKind::PackedFromGpr64Pair,
                            self.packed_keys.from_gpr64_pair,
                            &[g_lo, g_hi],
                            true,
                            prov_for_only_op.unwrap_or_default(),
                        )?;
                        self.vec_high8_zero.insert(v, false);
                        return Ok((Some(id), v));
                    }
                }

                // 4. Memory load from Local(slot): flush any deferred overlapping vec writes first.
                self.flush_pending_overlap(out, slot, offset, width, false)?;
                let base = self.local_addr_vreg(out, slot)?;
                let (addr, load_off) = self.prepare_packed_mem_addr(out, base, offset, width)?;
                let (kind, key, high_zero) = match width {
                    16 => (
                        SelectedInstructionKind::PackedLoad128 {
                            byte_offset: load_off,
                        },
                        self.packed_keys.load_128,
                        false,
                    ),
                    8 => (
                        SelectedInstructionKind::PackedLoad64ZeroExtend {
                            byte_offset: load_off,
                        },
                        self.packed_keys.load_64,
                        true,
                    ),
                    4 => (
                        SelectedInstructionKind::PackedLoad32ZeroExtend {
                            byte_offset: load_off,
                        },
                        self.packed_keys.load_32,
                        true,
                    ),
                    _ => return Err(StructuralRewriteError::custody()),
                };
                let (id, v) = self.emit_def_inst(
                    out,
                    kind,
                    key,
                    &[addr],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, high_zero);
                Ok((Some(id), v))
            }
        }
    }
}
