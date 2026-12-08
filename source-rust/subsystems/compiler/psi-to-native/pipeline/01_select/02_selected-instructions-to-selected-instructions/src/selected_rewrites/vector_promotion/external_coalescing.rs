use super::cleanup::merge_provenance_into;
use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn coalesce_external_stores(
    insts: &mut Vec<SelectedInstruction>,
    ext_store8_info: &mut HashMap<SelectedInstructionId, ExtStore8Info>,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    local_slots: &HashSet<LocalStorageSlotId>,
    dominating_ptrs: &HashMap<VirtualRegisterId, PtrOrigin>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    added_vregs: &mut Vec<VirtualRegister>,
    mem_remap: &mut HashMap<SelectedInstructionId, Vec<(bool, SelectedInstructionId)>>,
    mem_delete: &mut HashSet<SelectedInstructionId>,
) -> Result<(), StructuralRewriteError> {
    let mut block_local_ptrs = collect_block_local_ptrs(insts, local_slots, multi_def_vregs);
    for (&vreg, &orig) in dominating_ptrs {
        if let PtrOrigin::Local { slot, .. } = orig
            && local_slots.contains(&slot)
            && !multi_def_vregs.contains(&vreg)
        {
            block_local_ptrs.entry(vreg).or_insert(orig);
        }
    }
    #[derive(Clone, Copy)]
    enum CoalescedVecSource {
        Existing(VirtualRegisterId),
        Zero,
        GprSplat(VirtualRegisterId, u8),
    }

    let mut last_zero_store: Option<(usize, VirtualRegisterId)> = None;
    let mut last_broadcast: Option<(usize, VirtualRegisterId, u8, VirtualRegisterId)> = None;
    let mut removed = vec![false; insts.len()];

    let mut i = 0;
    while i < insts.len() {
        if removed[i] {
            i += 1;
            continue;
        }
        let Some(info1) = ext_store8_info.get(&insts[i].id).copied() else {
            i += 1;
            continue;
        };
        if !insts[i].provenance.obligations.is_empty() {
            i += 1;
            continue;
        }

        // Scan forward over instructions that do not touch memory or redefine `info1.base`.
        let mut match_idx = None;
        let limit = (i + 1 + MAX_EXTERNAL_COALESCE_WINDOW).min(insts.len());
        for (j, mid) in insts.iter().enumerate().take(limit).skip(i + 1) {
            if removed[j] {
                continue;
            }
            if let Some(info2) = ext_store8_info.get(&mid.id).copied()
                && info2.base == info1.base
                && (info1.offset.saturating_add(8) == info2.offset
                    || info2.offset.saturating_add(8) == info1.offset)
            {
                let compatible = match (info1.source, info2.source) {
                    (ExtStore8Source::Zero, ExtStore8Source::Zero) => {
                        Some(CoalescedVecSource::Zero)
                    }
                    (ExtStore8Source::VecLow8(v1), ExtStore8Source::VecHigh8(v2))
                        if v1 == v2 && info1.offset.saturating_add(8) == info2.offset =>
                    {
                        Some(CoalescedVecSource::Existing(v1))
                    }
                    (ExtStore8Source::VecHigh8(v1), ExtStore8Source::VecLow8(v2))
                        if v1 == v2 && info2.offset.saturating_add(8) == info1.offset =>
                    {
                        Some(CoalescedVecSource::Existing(v1))
                    }
                    (ExtStore8Source::GprSplat(g1, lb1), ExtStore8Source::GprSplat(g2, lb2))
                        if g1 == g2
                            && lb1 == lb2
                            && packed_keys.broadcast_gpr.is_some()
                            && !multi_def_vregs.contains(&g1) =>
                    {
                        Some(CoalescedVecSource::GprSplat(g1, lb1))
                    }
                    _ => None,
                };
                let low_off = info1.offset.min(info2.offset);
                if let Some(vec_src) = compatible
                    && mid.provenance.obligations.is_empty()
                    && packed_mem_offset_supported(
                        environment.physical().model().architecture,
                        low_off,
                        16,
                    )
                {
                    match_idx = Some((j, low_off, vec_src));
                    break;
                }
            }
            if !is_memory_barrier_free_for_coalesce(mid, local_slots, &block_local_ptrs)
                || mid.operands.iter().any(|o| {
                    matches!(
                        o.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && o.virtual_register == info1.base
                })
                || multi_def_vregs.contains(&info1.base)
            {
                break;
            }
        }

        if let Some((j, low_off, vec_src)) = match_idx {
            let old1 = insts[i].id;
            let prov1 = insts[i].provenance.clone();
            removed[i] = true;
            let store_vreg = match vec_src {
                CoalescedVecSource::Existing(v) => v,
                CoalescedVecSource::Zero => {
                    // Keep the zero in a vector register only across a store run that
                    // the selector can cross. An intervening call can clobber every lane.
                    let reusable = last_zero_store.filter(|&(last, _)| {
                        last < i
                            && insts[last + 1..i].iter().all(|instruction| {
                                is_memory_barrier_free_for_coalesce(
                                    instruction,
                                    local_slots,
                                    &block_local_ptrs,
                                )
                            })
                    });
                    let zero = if let Some((_, zero)) = reusable {
                        zero
                    } else {
                        let z_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let z_reg = VirtualRegisterId(*next_vreg_id);
                        *next_vreg_id += 1;
                        added_vregs.push(VirtualRegister {
                            id: z_reg,
                            scalar_type: packed_vector_scalar_type(),
                            class: vec128_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: z_id,
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        let z_row = constraint_row(environment, packed_keys.materialize_zero)?;
                        let z_inst = SelectedInstruction {
                            id: z_id,
                            kind: SelectedInstructionKind::PackedMaterializeZero,
                            constraint: packed_keys.materialize_zero,
                            operands: make_operands(z_row, &[z_reg]),
                            implicit_uses: z_row.implicit_uses.clone(),
                            implicit_defs: z_row.implicit_defs.clone(),
                            clobbers: z_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        };
                        insts[i] = z_inst;
                        removed[i] = false;
                        z_reg
                    };
                    last_zero_store = Some((j, zero));
                    zero
                }
                CoalescedVecSource::GprSplat(gpr, lane_bytes) => {
                    let reusable = last_broadcast.filter(|&(last, last_g, last_lb, _)| {
                        last < i
                            && last_g == gpr
                            && last_lb == lane_bytes
                            && insts[last + 1..i].iter().all(|instruction| {
                                is_memory_barrier_free_for_coalesce(
                                    instruction,
                                    local_slots,
                                    &block_local_ptrs,
                                )
                            })
                    });
                    let vec_reg = if let Some((_, _, _, v)) = reusable {
                        v
                    } else {
                        let b_key = packed_keys
                            .broadcast_gpr
                            .ok_or_else(StructuralRewriteError::custody)?;
                        let b_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let b_row = constraint_row(environment, b_key)?;
                        let def_idx = b_row
                            .operands
                            .iter()
                            .position(|o| matches!(o.access, RegisterOperandAccess::Def))
                            .ok_or(StructuralRewriteError::MissingConstraint(b_key))?;
                        let b_reg = VirtualRegisterId(*next_vreg_id);
                        *next_vreg_id += 1;
                        added_vregs.push(VirtualRegister {
                            id: b_reg,
                            scalar_type: packed_vector_scalar_type(),
                            class: vec128_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: b_id,
                                operand: def_idx as u16,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        let mut vregs = Vec::with_capacity(b_row.operands.len());
                        for idx in 0..b_row.operands.len() {
                            if idx == def_idx {
                                vregs.push(b_reg);
                            } else {
                                vregs.push(gpr);
                            }
                        }
                        let b_inst = SelectedInstruction {
                            id: b_id,
                            kind: SelectedInstructionKind::PackedBroadcastGpr { lane_bytes },
                            constraint: b_key,
                            operands: make_operands(b_row, &vregs),
                            implicit_uses: b_row.implicit_uses.clone(),
                            implicit_defs: b_row.implicit_defs.clone(),
                            clobbers: b_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        };
                        insts[i] = b_inst;
                        removed[i] = false;
                        b_reg
                    };
                    last_broadcast = Some((j, gpr, lane_bytes, vec_reg));
                    vec_reg
                }
            };
            let coalesced_id = SelectedInstructionId(*next_inst_id);
            *next_inst_id += 1;
            let store_row = constraint_row(environment, packed_keys.store_128)?;

            let old2 = insts[j].id;
            let mut prov = insts[j].provenance.clone();
            merge_provenance_into(&mut prov, prov1);
            insts[j] = SelectedInstruction {
                id: coalesced_id,
                kind: SelectedInstructionKind::PackedStore128 {
                    byte_offset: low_off,
                },
                constraint: packed_keys.store_128,
                operands: make_operands(store_row, &[info1.base, store_vreg]),
                implicit_uses: store_row.implicit_uses.clone(),
                implicit_defs: store_row.implicit_defs.clone(),
                clobbers: store_row.clobbers.clone(),
                provenance: prov,
            };
            mem_delete.insert(old1);
            let mut updated_existing = false;
            for targets in mem_remap.values_mut() {
                for (target_is_read, id) in targets.iter_mut() {
                    if !*target_is_read && *id == old2 {
                        *id = coalesced_id;
                        updated_existing = true;
                    }
                }
            }
            if !updated_existing {
                mem_remap
                    .entry(old2)
                    .or_default()
                    .push((false, coalesced_id));
            }
        }
        i += 1;
    }

    if removed.iter().any(|&r| r) {
        let mut idx = 0usize;
        insts.retain(|_| {
            let keep = !removed[idx];
            idx += 1;
            keep
        });
    }
    Ok(())
}

/// Folds generic and register-promoted AoS<->SoA structure-transpose instructions
/// (`PackedDeinterleave3U8x16` / `PackedInterleave3U8x16` /
/// `PackedDeinterleave4U8x16` / `PackedInterleave4U8x16` / `PackedInterleave4U8x8` /
/// `PackedInterleave3U8x16RegsToMem` / `PackedInterleave4U8x16RegsToMem` /
/// `PackedInterleave4U8x8RegsToMem`)
/// writing into a dead local stack temporary followed immediately by a `CopyBytes` or
/// contiguous `Load64 + Store(8)` / `PackedLoad128 + PackedStore128` copy sequence into
/// `dst_ptr`. Rewrites the packed instruction to write directly to `dst_ptr` and deletes
/// the staging copy instructions.
pub(super) fn coalesce_packed_dest_copies(
    insts: &mut Vec<SelectedInstruction>,
    block_idx: usize,
    all_blocks: &SelectedBlocks,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
    mem_remap: &mut HashMap<SelectedInstructionId, Vec<(bool, SelectedInstructionId)>>,
    mem_delete: &mut HashSet<SelectedInstructionId>,
) {
    // Map vreg -> LocalStorageSlotId for `FrameAddress { slot: Local(s), byte_offset: 0 }` in this block,
    // and vreg -> u64 for `MaterializeI64` constants used as `CopyBytes` lengths.
    let mut local_addr0: HashMap<VirtualRegisterId, LocalStorageSlotId> = HashMap::new();
    let mut const_u64: HashMap<VirtualRegisterId, u64> = HashMap::new();
    for inst in insts.iter() {
        match inst.kind {
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(s),
                byte_offset: 0,
            } if inst.operands.len() == 1
                && !multi_def_vregs.contains(&inst.operands[0].virtual_register) =>
            {
                local_addr0.insert(inst.operands[0].virtual_register, s);
            }
            SelectedInstructionKind::MaterializeI64 { value }
                if inst.operands.len() == 1
                    && !multi_def_vregs.contains(&inst.operands[0].virtual_register) =>
            {
                let v = match value {
                    IntegerValue::Unsigned(u) => u64::try_from(u).ok(),
                    IntegerValue::Signed(s) => u64::try_from(s).ok(),
                };
                if let Some(v) = v {
                    const_u64.insert(inst.operands[0].virtual_register, v);
                }
            }
            _ => {}
        }
    }
    if local_addr0.is_empty() {
        return;
    }

    let mut removed = vec![false; insts.len()];

    let mut i = 0;
    while i < insts.len() {
        if removed[i] {
            i += 1;
            continue;
        }
        let (dest_op, n_bytes) = match insts[i].kind {
            SelectedInstructionKind::PackedDeinterleave3U8x16
            | SelectedInstructionKind::PackedInterleave3U8x16 => (1usize, 48usize),
            SelectedInstructionKind::PackedDeinterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x16 => (1usize, 64usize),
            SelectedInstructionKind::PackedInterleave4U8x8 => (1usize, 32usize),
            SelectedInstructionKind::PackedInterleave3U8x16RegsToMem => (0usize, 48usize),
            SelectedInstructionKind::PackedInterleave4U8x16RegsToMem => (0usize, 64usize),
            SelectedInstructionKind::PackedInterleave4U8x8RegsToMem => (0usize, 32usize),
            _ => {
                i += 1;
                continue;
            }
        };
        if insts[i].operands.len() <= dest_op {
            i += 1;
            continue;
        }
        let tmp_reg = insts[i].operands[dest_op].virtual_register;
        let Some(&slot) = local_addr0.get(&tmp_reg) else {
            i += 1;
            continue;
        };

        // Branch A: large arrays (`> inline threshold`) copy out via `[MaterializeI64(n_bytes)] + CopyBytes`.
        let bulk_copy_idx =
            if i + 1 < insts.len() && insts[i + 1].kind == SelectedInstructionKind::CopyBytes {
                Some(i + 1)
            } else if i + 2 < insts.len()
                && matches!(
                    insts[i + 1].kind,
                    SelectedInstructionKind::MaterializeI64 { .. }
                )
                && insts[i + 2].kind == SelectedInstructionKind::CopyBytes
            {
                Some(i + 2)
            } else {
                None
            };
        if let Some(copy_idx) = bulk_copy_idx
            && insts[copy_idx].operands.len() >= 3
            && is_pure_provenance(&insts[copy_idx].provenance)
        {
            let src_reg = insts[copy_idx].operands[0].virtual_register;
            let dst_reg = insts[copy_idx].operands[1].virtual_register;
            let len_reg = insts[copy_idx].operands[2].virtual_register;
            let src_same_slot =
                src_reg == tmp_reg || local_addr0.get(&src_reg).copied() == Some(slot);
            if src_same_slot
                && dst_reg != tmp_reg
                && !multi_def_vregs.contains(&dst_reg)
                && const_u64.get(&len_reg).copied() == Some(n_bytes as u64)
            {
                let scratch_regs: Vec<VirtualRegisterId> = insts[copy_idx].operands[3..]
                    .iter()
                    .map(|op| op.virtual_register)
                    .collect();
                let slot_in_other_block = all_blocks.iter().enumerate().any(|(b_idx, blk)| {
                    if b_idx == block_idx {
                        return false;
                    }
                    blk.instructions.iter().any(|inst| match inst.kind {
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(s),
                            ..
                        } => s == slot,
                        SelectedInstructionKind::HostedReadByte { slot: s }
                        | SelectedInstructionKind::HostedWriteByteI32 { slot: s } => s == slot,
                        _ => matches!(
                            direct_frame_access(&inst.kind),
                            Some((FrameStorageSlotId::Local(s), ..)) if s == slot
                        ),
                    })
                });
                let tail = &insts[copy_idx + 1..];
                let used_later = slot_in_other_block
                    || tail.iter().any(|inst| {
                        let mentions_slot = matches!(
                            inst.kind,
                            SelectedInstructionKind::FrameAddress {
                                slot: FrameStorageSlotId::Local(s),
                                ..
                            } if s == slot
                        ) || matches!(
                            direct_frame_access(&inst.kind),
                            Some((FrameStorageSlotId::Local(s), ..)) if s == slot
                        );
                        mentions_slot
                            || inst.operands.iter().any(|op| {
                                !matches!(op.access, RegisterOperandAccess::Def)
                                    && (op.virtual_register == tmp_reg
                                        || scratch_regs.contains(&op.virtual_register))
                            })
                    });
                let term = terminator_instruction(&all_blocks[block_idx].terminator);
                let term_uses_tmp = term.operands.iter().any(|op| {
                    op.virtual_register == tmp_reg || scratch_regs.contains(&op.virtual_register)
                });
                let mut edge_uses_tmp = false;
                for succ in terminator_successors(&all_blocks[block_idx].terminator) {
                    successor_registers(succ, |_, reg| {
                        if reg == tmp_reg || scratch_regs.contains(&reg) {
                            edge_uses_tmp = true;
                        }
                    });
                }
                if !used_later && !term_uses_tmp && !edge_uses_tmp {
                    let packed_id = insts[i].id;
                    let copy_id = insts[copy_idx].id;
                    let copy_prov = insts[copy_idx].provenance.clone();
                    merge_provenance_into(&mut insts[i].provenance, copy_prov);
                    insts[i].operands[dest_op].virtual_register = dst_reg;
                    removed[copy_idx] = true;
                    mem_remap
                        .entry(copy_id)
                        .or_default()
                        .push((false, packed_id));
                    i = copy_idx + 1;
                    continue;
                }
            }
        }

        // Branch B: chunked copy sequence — either 16-byte `PackedLoad128 + PackedStore128`
        // pairs (AArch64 `byte_copy.rs`) or 8-byte `Load64 + Store(8)` pairs (x86-64).
        let chunk_bytes = if i + 1 < insts.len()
            && matches!(
                insts[i + 1].kind,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 }
            ) {
            16usize
        } else {
            8usize
        };
        let n_pairs = n_bytes / chunk_bytes;
        if i + 2 * n_pairs >= insts.len() {
            i += 1;
            continue;
        }

        let mut dst_ptr: Option<VirtualRegisterId> = None;
        let mut val_regs = Vec::with_capacity(n_pairs);
        let mut matched = true;
        for w in 0..n_pairs {
            let load_inst = &insts[i + 1 + 2 * w];
            let store_inst = &insts[i + 2 + 2 * w];
            let expected_off = (w * chunk_bytes) as u32;
            if !is_pure_provenance(&load_inst.provenance)
                || !is_pure_provenance(&store_inst.provenance)
            {
                matched = false;
                break;
            }
            let offsets = if chunk_bytes == 16 {
                match (load_inst.kind, store_inst.kind) {
                    (
                        SelectedInstructionKind::PackedLoad128 {
                            byte_offset: load_off,
                        },
                        SelectedInstructionKind::PackedStore128 {
                            byte_offset: store_off,
                        },
                    ) => Some((load_off, store_off)),
                    _ => None,
                }
            } else {
                match (load_inst.kind, store_inst.kind) {
                    (
                        SelectedInstructionKind::Load64 {
                            byte_offset: load_off,
                        },
                        SelectedInstructionKind::Store {
                            byte_offset: store_off,
                            byte_size: 8,
                        },
                    ) => Some((load_off, store_off)),
                    _ => None,
                }
            };
            let Some((load_off, store_off)) = offsets else {
                matched = false;
                break;
            };
            if load_off != expected_off
                || store_off != expected_off
                || load_inst.operands.len() < 2
                || store_inst.operands.len() < 2
            {
                matched = false;
                break;
            }
            let load_base = load_inst.operands[0].virtual_register;
            let load_same_slot =
                load_base == tmp_reg || local_addr0.get(&load_base).copied() == Some(slot);
            if !load_same_slot {
                matched = false;
                break;
            }
            let val_reg = load_inst.operands[1].virtual_register;
            let s_dst = store_inst.operands[0].virtual_register;
            let s_val = store_inst.operands[1].virtual_register;
            if s_val != val_reg || s_dst == val_reg || s_dst == tmp_reg {
                matched = false;
                break;
            }
            if let Some(prev_dst) = dst_ptr {
                if prev_dst != s_dst {
                    matched = false;
                    break;
                }
            } else {
                dst_ptr = Some(s_dst);
            }
            val_regs.push(val_reg);
        }

        let Some(dst_reg) = dst_ptr else {
            i += 1;
            continue;
        };
        if !matched || multi_def_vregs.contains(&dst_reg) {
            i += 1;
            continue;
        }

        // Ensure `slot` is never referenced in any other block, nor in this block's terminator,
        // nor after the copy sequence, and no loaded temporary chunk is used later.
        let slot_in_other_block = all_blocks.iter().enumerate().any(|(b_idx, blk)| {
            if b_idx == block_idx {
                return false;
            }
            blk.instructions.iter().any(|inst| match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    ..
                } => s == slot,
                SelectedInstructionKind::HostedReadByte { slot: s }
                | SelectedInstructionKind::HostedWriteByteI32 { slot: s } => s == slot,
                _ => matches!(
                    direct_frame_access(&inst.kind),
                    Some((FrameStorageSlotId::Local(s), ..)) if s == slot
                ),
            })
        });
        if slot_in_other_block {
            i += 1;
            continue;
        }
        let tail = &insts[i + 1 + 2 * n_pairs..];
        let used_later = tail.iter().any(|inst| {
            let mentions_slot = matches!(
                inst.kind,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    ..
                } if s == slot
            ) || matches!(
                direct_frame_access(&inst.kind),
                Some((FrameStorageSlotId::Local(s), ..)) if s == slot
            );
            mentions_slot
                || inst.operands.iter().any(|op| {
                    !matches!(op.access, RegisterOperandAccess::Def)
                        && (op.virtual_register == tmp_reg
                            || val_regs.contains(&op.virtual_register))
                })
        });
        if used_later {
            i += 1;
            continue;
        }
        let term = terminator_instruction(&all_blocks[block_idx].terminator);
        let term_uses_tmp = term
            .operands
            .iter()
            .any(|op| op.virtual_register == tmp_reg || val_regs.contains(&op.virtual_register));
        let mut edge_uses_tmp = false;
        for succ in terminator_successors(&all_blocks[block_idx].terminator) {
            successor_registers(succ, |_, reg| {
                if reg == tmp_reg || val_regs.contains(&reg) {
                    edge_uses_tmp = true;
                }
            });
        }
        if term_uses_tmp || edge_uses_tmp {
            i += 1;
            continue;
        }

        let packed_id = insts[i].id;
        insts[i].operands[dest_op].virtual_register = dst_reg;
        for k in 0..(2 * n_pairs) {
            let idx = i + 1 + k;
            removed[idx] = true;
            let old_id = insts[idx].id;
            let old_prov = insts[idx].provenance.clone();
            merge_provenance_into(&mut insts[i].provenance, old_prov);
            if k % 2 == 1 {
                for targets in mem_remap.values_mut() {
                    for (is_read, target_id) in targets.iter_mut() {
                        if !*is_read && *target_id == old_id {
                            *target_id = packed_id;
                        }
                    }
                }
                mem_remap
                    .entry(old_id)
                    .or_default()
                    .push((false, packed_id));
            } else {
                mem_delete.insert(old_id);
            }
        }
        i += 1 + 2 * n_pairs;
    }

    if removed.iter().any(|&r| r) {
        let mut idx = 0usize;
        insts.retain(|_| {
            let keep = !removed[idx];
            idx += 1;
            keep
        });
    }
}

pub(super) fn collect_block_local_ptrs(
    insts: &[SelectedInstruction],
    local_slots: &HashSet<LocalStorageSlotId>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> HashMap<VirtualRegisterId, PtrOrigin> {
    let mut ptrs = HashMap::new();
    for inst in insts {
        match &inst.kind {
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset,
            } if local_slots.contains(slot) => {
                if let Some(dst) = inst.operands.first().map(|o| o.virtual_register)
                    && !multi_def_vregs.contains(&dst)
                {
                    ptrs.insert(
                        dst,
                        PtrOrigin::Local {
                            slot: *slot,
                            offset: *byte_offset,
                        },
                    );
                }
            }
            SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                let dst = inst.operands[1].virtual_register;
                if !multi_def_vregs.contains(&dst)
                    && let Some(&orig) = ptrs.get(&inst.operands[0].virtual_register)
                {
                    ptrs.insert(dst, orig);
                }
            }
            SelectedInstructionKind::AddressOffset { byte_offset } if inst.operands.len() == 2 => {
                let dst = inst.operands[1].virtual_register;
                if !multi_def_vregs.contains(&dst)
                    && let Some(PtrOrigin::Local { slot, offset }) =
                        ptrs.get(&inst.operands[0].virtual_register).copied()
                    && let Some(sum) = offset.checked_add(*byte_offset)
                {
                    ptrs.insert(dst, PtrOrigin::Local { slot, offset: sum });
                }
            }
            _ => {}
        }
    }
    ptrs
}

pub(super) fn is_memory_barrier_free_for_coalesce(
    inst: &SelectedInstruction,
    local_slots: &HashSet<LocalStorageSlotId>,
    block_local_ptrs: &HashMap<VirtualRegisterId, PtrOrigin>,
) -> bool {
    match &inst.kind {
        _ if register_op_purity(&inst.kind).is_some() => true,
        _ if direct_frame_access(&inst.kind).is_some() => matches!(
            direct_frame_access(&inst.kind),
            Some((FrameStorageSlotId::Local(s), ..)) if local_slots.contains(&s)
        ),
        _ if pointer_access(&inst.kind).is_some() => {
            !inst.operands.is_empty()
                && block_local_ptrs.contains_key(&inst.operands[0].virtual_register)
        }
        _ => false,
    }
}

/// Register-only instructions that dead-code elimination may drop and store
/// coalescing may move across. `Some(true)` marks the scalar address and
/// arithmetic forms, which elimination drops when their provenance carries no
/// work or edges; `Some(false)` marks packed register forms, whose provenance
/// must also carry no obligations.
pub(super) fn register_op_purity(kind: &SelectedInstructionKind) -> Option<bool> {
    match kind {
        SelectedInstructionKind::MaterializeI64 { .. }
        | SelectedInstructionKind::CopyI64
        | SelectedInstructionKind::AddressOffset { .. }
        | SelectedInstructionKind::FrameAddress { .. }
        | SelectedInstructionKind::ByteViewAddress
        | SelectedInstructionKind::AddShiftedLeftI64 { .. }
        | SelectedInstructionKind::MultiplyAddI64
        | SelectedInstructionKind::ShiftedAluI64 { .. }
        | SelectedInstructionKind::WrappingMultiplyI64
        | SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::WrappingSubtractI64
        | SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::ExactAddI64Immediate { .. }
        | SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
        | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
        | SelectedInstructionKind::ShiftRightU64Immediate { .. }
        | SelectedInstructionKind::ShiftRightI64Immediate { .. }
        | SelectedInstructionKind::RotateRightI64Immediate { .. }
        | SelectedInstructionKind::BitwiseAndI64Mask { .. }
        | SelectedInstructionKind::Float32ToBits
        | SelectedInstructionKind::Float64ToBits
        | SelectedInstructionKind::BitsToFloat32
        | SelectedInstructionKind::BitsToFloat64 => Some(true),
        SelectedInstructionKind::PackedMaterializeZero
        | SelectedInstructionKind::PackedFromGpr64ZeroExtend
        | SelectedInstructionKind::PackedBroadcastGpr { .. }
        | SelectedInstructionKind::PackedToGpr64
        | SelectedInstructionKind::PackedHighToGpr64
        | SelectedInstructionKind::PackedMovemaskU8x16Reg
        | SelectedInstructionKind::Float64ToVector128
        | SelectedInstructionKind::Vector128ToFloat64
        | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
        | SelectedInstructionKind::PackedFromGpr64Pair
        | SelectedInstructionKind::PackedAddI16x8Reg
        | SelectedInstructionKind::PackedSubI16x8Reg
        | SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. }
        | SelectedInstructionKind::PackedShuffleI16x8Reg { .. }
        | SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
        | SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
        | SelectedInstructionKind::PackedAddU8x16Reg
        | SelectedInstructionKind::PackedMinI16x8Reg
        | SelectedInstructionKind::PackedCmpGtI16x8Reg
        | SelectedInstructionKind::PackedBitAndI16x8Reg
        | SelectedInstructionKind::PackedBitAndNotI16x8Reg
        | SelectedInstructionKind::PackedAbsI16x8Reg
        | SelectedInstructionKind::PackedAbsI8x16Reg
        | SelectedInstructionKind::PackedAbsI32x4Reg
        | SelectedInstructionKind::PackedSqrtF32x4Reg
        | SelectedInstructionKind::PackedNegF32x4Reg
        | SelectedInstructionKind::PackedSqrtF64x2Reg
        | SelectedInstructionKind::PackedConvertI32x4ToF32x4Reg
        | SelectedInstructionKind::PackedConvertF32x4ToI32x4SaturatingReg
        | SelectedInstructionKind::PackedAddU32x4Reg
        | SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg
        | SelectedInstructionKind::PackedBitXorU64x2Reg
        | SelectedInstructionKind::PackedClmulStepU64x2Reg
        | SelectedInstructionKind::PackedClmulXorU64x2Reg
        | SelectedInstructionKind::PackedAddF32x4Reg
        | SelectedInstructionKind::ScalarFloatBinaryReg { .. }
        | SelectedInstructionKind::ScalarFloatUnaryReg { .. }
        | SelectedInstructionKind::ScalarFloatCompareReg { .. }
        | SelectedInstructionKind::CopyFloat64
        | SelectedInstructionKind::PackedSubF32x4Reg
        | SelectedInstructionKind::PackedMulF32x4Reg
        | SelectedInstructionKind::PackedFmaF32x4Reg
        | SelectedInstructionKind::PackedFmaF64x2Reg
        | SelectedInstructionKind::PackedBitSelectF32x4Reg
        | SelectedInstructionKind::PackedTableLookup2U8x16Reg => Some(false),
        SelectedInstructionKind::PackedAbsDiffI16x8Reg
        | SelectedInstructionKind::PackedBitSelectI16x8Reg
        | SelectedInstructionKind::PackedMulI16x8Reg
        | SelectedInstructionKind::PackedTblU8x16Reg
        | SelectedInstructionKind::PackedAlignRightBytesU8x16Reg { .. }
        | SelectedInstructionKind::PackedBitOrU8x16Reg
        | SelectedInstructionKind::PackedCmpEqU8x16Reg
        | SelectedInstructionKind::PackedCmpGtI8x16Reg
        | SelectedInstructionKind::PackedBitAndU8x16Reg
        | SelectedInstructionKind::PackedShiftLeftU32x4Reg { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU32x4Reg { .. }
        | SelectedInstructionKind::PackedShiftLeftI16x8Reg { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalI16x8Reg { .. }
        | SelectedInstructionKind::PackedShiftLeftU64x2Reg { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU64x2Reg { .. }
        | SelectedInstructionKind::PackedShiftLeftBytesU8x16Reg { .. }
        | SelectedInstructionKind::PackedShiftRightBytesU8x16Reg { .. }
        | SelectedInstructionKind::PackedShuffleU32x4Reg { .. }
        | SelectedInstructionKind::PackedBitAndU32x4Reg
        | SelectedInstructionKind::PackedBitAndNotU32x4Reg
        | SelectedInstructionKind::PackedBitXorU32x4Reg
        | SelectedInstructionKind::PackedBitOrU32x4Reg
        | SelectedInstructionKind::PackedSubU8x16Reg
        | SelectedInstructionKind::PackedMinU8x16Reg
        | SelectedInstructionKind::PackedMaxU8x16Reg
        | SelectedInstructionKind::PackedCmpEqU32x4Reg
        | SelectedInstructionKind::PackedCmpGtI32x4Reg
        | SelectedInstructionKind::PackedDivF32x4Reg
        | SelectedInstructionKind::PackedAddF64x2Reg
        | SelectedInstructionKind::PackedSubF64x2Reg
        | SelectedInstructionKind::PackedMulF64x2Reg
        | SelectedInstructionKind::PackedDivF64x2Reg
        | SelectedInstructionKind::PackedMinF32x4Reg
        | SelectedInstructionKind::PackedMaxF32x4Reg
        | SelectedInstructionKind::PackedMinF64x2Reg
        | SelectedInstructionKind::PackedMaxF64x2Reg
        | SelectedInstructionKind::PackedCmpEqF32x4Reg
        | SelectedInstructionKind::PackedCmpLtF32x4Reg
        | SelectedInstructionKind::PackedCmpLeF32x4Reg
        | SelectedInstructionKind::PackedCmpEqF64x2Reg
        | SelectedInstructionKind::PackedCmpLtF64x2Reg
        | SelectedInstructionKind::PackedCmpLeF64x2Reg
        | SelectedInstructionKind::PackedMulHighI16x8Reg
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x8Reg
        | SelectedInstructionKind::PackedAddU64x2Reg
        | SelectedInstructionKind::PackedSubU64x2Reg
        | SelectedInstructionKind::PackedMaxI16x8Reg
        | SelectedInstructionKind::PackedCmpEqI16x8Reg
        | SelectedInstructionKind::PackedSaturatingAddU8x16Reg
        | SelectedInstructionKind::PackedSaturatingSubU8x16Reg
        | SelectedInstructionKind::PackedSaturatingAddI8x16Reg
        | SelectedInstructionKind::PackedSaturatingSubI8x16Reg
        | SelectedInstructionKind::PackedSaturatingAddI16x8Reg
        | SelectedInstructionKind::PackedSaturatingSubI16x8Reg
        | SelectedInstructionKind::PackedSaturatingAddU16x8Reg
        | SelectedInstructionKind::PackedSaturatingSubU16x8Reg
        | SelectedInstructionKind::PackedMinI8x16Reg
        | SelectedInstructionKind::PackedMaxI8x16Reg
        | SelectedInstructionKind::PackedMinU16x8Reg
        | SelectedInstructionKind::PackedMaxU16x8Reg
        | SelectedInstructionKind::PackedMinI32x4Reg
        | SelectedInstructionKind::PackedMaxI32x4Reg
        | SelectedInstructionKind::PackedMinU32x4Reg
        | SelectedInstructionKind::PackedMaxU32x4Reg
        | SelectedInstructionKind::PackedAvgU8x16Reg
        | SelectedInstructionKind::PackedAvgU16x8Reg
        | SelectedInstructionKind::PackedMulHighU16x8Reg
        | SelectedInstructionKind::PackedMulAddWordsToI32x4Reg
        | SelectedInstructionKind::PackedCmpEqU64x2Reg
        | SelectedInstructionKind::PackedCmpGtI64x2Reg
        | SelectedInstructionKind::PackedMulI32x4Reg
        | SelectedInstructionKind::PackedShiftRightArithmeticI32x4Reg { .. }
        | SelectedInstructionKind::PackedWidenI16x4ToI32x4Reg
        | SelectedInstructionKind::PackedNarrowI32x4ToI16x4SaturatingReg
        | SelectedInstructionKind::PackedSubI32x4Reg
        | SelectedInstructionKind::PackedPackI32x4PairToI16x8SaturatingReg
        | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
        | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8Reg
        | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
        | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4Reg
        | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4Reg
        | SelectedInstructionKind::PackedMulAddI32x4Reg
        | SelectedInstructionKind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
        | SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg {
            ..
        }
        | SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
            ..
        }
        | SelectedInstructionKind::PackedCopy128Reg
        | SelectedInstructionKind::PackedCopy256Reg
        | SelectedInstructionKind::PackedSplatF32x8Reg
        | SelectedInstructionKind::PackedAddF32x8Reg
        | SelectedInstructionKind::PackedSubF32x8Reg
        | SelectedInstructionKind::PackedMulF32x8Reg
        | SelectedInstructionKind::PackedFmaF32x8Reg
        | SelectedInstructionKind::PackedHsumF32x8ToF32Reg
        | SelectedInstructionKind::PackedConcatU8x8Reg
        | SelectedInstructionKind::PackedShuffleGeneralI16x8Reg { .. } => Some(false),
        _ => None,
    }
}

/// The frame slot and byte window a direct frame load or store reaches:
/// `(slot, writes, byte_offset, width)`.
pub(super) fn direct_frame_access(
    kind: &SelectedInstructionKind,
) -> Option<(FrameStorageSlotId, bool, u32, usize)> {
    Some(match *kind {
        SelectedInstructionKind::Load8Frame { slot, byte_offset } => (slot, false, byte_offset, 1),
        SelectedInstructionKind::Load16Frame { slot, byte_offset } => (slot, false, byte_offset, 2),
        SelectedInstructionKind::Load32Frame { slot, byte_offset } => (slot, false, byte_offset, 4),
        SelectedInstructionKind::Load64Frame { slot, byte_offset } => (slot, false, byte_offset, 8),
        SelectedInstructionKind::PackedLoad128Frame { slot, byte_offset } => {
            (slot, false, byte_offset, 16)
        }
        SelectedInstructionKind::Store8Frame { slot, byte_offset } => (slot, true, byte_offset, 1),
        SelectedInstructionKind::Store16Frame { slot, byte_offset } => (slot, true, byte_offset, 2),
        SelectedInstructionKind::Store32Frame { slot, byte_offset } => (slot, true, byte_offset, 4),
        SelectedInstructionKind::Store64 { slot, byte_offset } => (slot, true, byte_offset, 8),
        SelectedInstructionKind::PackedStore128Frame { slot, byte_offset } => {
            (slot, true, byte_offset, 16)
        }
        _ => return None,
    })
}

/// The byte window a load or store reaches through its pointer operand
/// (operand 0): whether it writes, its offset from the pointer and its width.
pub(super) fn pointer_access(kind: &SelectedInstructionKind) -> Option<(bool, u32, usize)> {
    Some(match *kind {
        SelectedInstructionKind::Load8 { byte_offset } => (false, byte_offset, 1),
        SelectedInstructionKind::Load16 { byte_offset } => (false, byte_offset, 2),
        SelectedInstructionKind::Load32 { byte_offset } => (false, byte_offset, 4),
        SelectedInstructionKind::Load64 { byte_offset } => (false, byte_offset, 8),
        SelectedInstructionKind::PackedLoad256 { byte_offset } => (false, byte_offset, 32),
        SelectedInstructionKind::PackedLoad128 { byte_offset } => (false, byte_offset, 16),
        SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset } => (false, byte_offset, 8),
        SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset } => (false, byte_offset, 4),
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } => (true, byte_offset, byte_size as usize),
        SelectedInstructionKind::PackedStore256 { byte_offset } => (true, byte_offset, 32),
        SelectedInstructionKind::PackedStore128 { byte_offset } => (true, byte_offset, 16),
        SelectedInstructionKind::PackedStore64 { byte_offset } => (true, byte_offset, 8),
        SelectedInstructionKind::PackedStore32 { byte_offset } => (true, byte_offset, 4),
        _ => return None,
    })
}

/// Coalesces 16-byte `2× (Load64 + Store(8))` copies touching vector-typed
/// slots into `PackedLoad128 + PackedStore128` before `compute_chunk_liveness`
/// and `block_promotion`.
///
/// Stage 01 keeps 16-byte inline copies scalar so 2-word structs written via
/// narrow scalar stores do not hit store-to-load forwarding stalls. When a
/// 16-byte copy touches a vector-typed slot (directly or transitively through
/// `EdgeSnapshot` / `StructuralBlockParameter` copies), keeping it as two
/// 8-byte scalar loads/stores causes a triple STLF stall (`str q -> 2× ldr x /
/// str x -> ldr q`). Folding it here eliminates the stall and lets
/// `block_promotion` forward the `VECTOR128` value directly across the copy and
/// promote the destination to a `VECTOR128` `BlockParameter` when eligible.
#[allow(clippy::too_many_arguments)]
pub(super) fn coalesce_16byte_vector_copies(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    non_escaping_slots: &HashSet<LocalStorageSlotId>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> Result<bool, StructuralRewriteError> {
    let arch = environment.physical().model().architecture;
    let load128_row = constraint_row(environment, packed_keys.load_128)?;
    let store128_row = constraint_row(environment, packed_keys.store_128)?;

    // 1. Track all single-def frame pointers (including escaping Local and
    //    Outgoing/Incoming slots) and general pointer offsets.
    let mut all_frame_ptrs: HashMap<VirtualRegisterId, (FrameStorageSlotId, u32)> = HashMap::new();
    let mut base_ptr_map: HashMap<VirtualRegisterId, (VirtualRegisterId, u32)> = HashMap::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::FrameAddress { slot, byte_offset } = inst.kind
                && inst.operands.len() == 1
                && !multi_def_vregs.contains(&inst.operands[0].virtual_register)
            {
                all_frame_ptrs.insert(inst.operands[0].virtual_register, (slot, byte_offset));
            }
        }
    }
    for _ in 0..8 {
        let prev_frame = all_frame_ptrs.len();
        let prev_base = base_ptr_map.len();
        for block in &function.blocks {
            for inst in &block.instructions {
                match inst.kind {
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&dst) {
                            if let Some(&orig) = all_frame_ptrs.get(&src) {
                                all_frame_ptrs.entry(dst).or_insert(orig);
                            }
                            if !multi_def_vregs.contains(&src) {
                                let (root, off) =
                                    base_ptr_map.get(&src).copied().unwrap_or((src, 0));
                                base_ptr_map.entry(dst).or_insert((root, off));
                            }
                        }
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&dst) {
                            if let Some(&(slot, off)) = all_frame_ptrs.get(&src)
                                && let Some(sum) = off.checked_add(byte_offset)
                            {
                                all_frame_ptrs.entry(dst).or_insert((slot, sum));
                            }
                            if !multi_def_vregs.contains(&src) {
                                let (root, off) =
                                    base_ptr_map.get(&src).copied().unwrap_or((src, 0));
                                if let Some(sum) = off.checked_add(byte_offset) {
                                    base_ptr_map.entry(dst).or_insert((root, sum));
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if all_frame_ptrs.len() == prev_frame && base_ptr_map.len() == prev_base {
            break;
        }
    }

    // 2. Seed vector-typed byte ranges on frame slots from 128-bit packed ops
    //    and packed loads/stores. Exclude slots touched by 256-bit vector ops
    //    so `vec256_promotion` retains full ownership of 32-byte VECTOR256 slots.
    let mut vec256_slots: HashSet<FrameStorageSlotId> = HashSet::new();
    let mut vector_ranges: HashMap<FrameStorageSlotId, Vec<(u32, u32)>> = HashMap::new();
    let mut add_vec_range = |slot: FrameStorageSlotId, start: u32, width: u32| {
        let end = start.saturating_add(width);
        let list = vector_ranges.entry(slot).or_default();
        if !list.contains(&(start, end)) {
            list.push((start, end));
        }
    };
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::PackedLoad128 { byte_offset }
                | SelectedInstructionKind::PackedStore128 { byte_offset } => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, base_off)) = all_frame_ptrs.get(&op0.virtual_register)
                    {
                        add_vec_range(slot, base_off.saturating_add(byte_offset), 16);
                    }
                }
                SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset }
                | SelectedInstructionKind::PackedStore64 { byte_offset } => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, base_off)) = all_frame_ptrs.get(&op0.virtual_register)
                    {
                        add_vec_range(slot, base_off.saturating_add(byte_offset), 8);
                    }
                }
                SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset }
                | SelectedInstructionKind::PackedStore32 { byte_offset } => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, base_off)) = all_frame_ptrs.get(&op0.virtual_register)
                    {
                        add_vec_range(slot, base_off.saturating_add(byte_offset), 4);
                    }
                }
                SelectedInstructionKind::PackedLoad128Frame { slot, byte_offset }
                | SelectedInstructionKind::PackedStore128Frame { slot, byte_offset } => {
                    add_vec_range(slot, byte_offset, 16);
                }
                SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedStore256 { .. } => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, _)) = all_frame_ptrs.get(&op0.virtual_register)
                    {
                        vec256_slots.insert(slot);
                    }
                }
                _ => {
                    if let Some(spec) = packed_op_spec(&inst.kind) {
                        for op_pos in 0..=spec.in_count {
                            if let Some(op) = inst.operands.get(op_pos)
                                && let Some(&(slot, off)) = all_frame_ptrs.get(&op.virtual_register)
                            {
                                let w = if op_pos < spec.in_count {
                                    spec.in_widths[op_pos]
                                } else {
                                    spec.out_bytes
                                };
                                add_vec_range(slot, off, w);
                            }
                        }
                    } else if vec256_promotion::is_vec256_instruction(&inst.kind) {
                        for op in &inst.operands {
                            if let Some(&(slot, _)) = all_frame_ptrs.get(&op.virtual_register) {
                                vec256_slots.insert(slot);
                            }
                        }
                    }
                }
            }
        }
    }
    vector_ranges.retain(|slot, _| !vec256_slots.contains(slot));
    if vector_ranges.is_empty() {
        return Ok(false);
    }

    // 3. Count uses of every vreg across the entire function.
    let mut vreg_use_count: HashMap<VirtualRegisterId, usize> = HashMap::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    *vreg_use_count.entry(op.virtual_register).or_default() += 1;
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if matches!(
                op.access,
                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
            ) {
                *vreg_use_count.entry(op.virtual_register).or_default() += 1;
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Argument | EdgeRegister::Structural) {
                    *vreg_use_count.entry(reg).or_default() += 1;
                }
            });
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum CopyAddr {
        Frame {
            slot: FrameStorageSlotId,
            offset: u32,
        },
        External {
            base: VirtualRegisterId,
            offset: u32,
        },
    }

    let resolve_addr = |ptr: VirtualRegisterId, byte_offset: u32| -> Option<CopyAddr> {
        if let Some(&(slot, base_off)) = all_frame_ptrs.get(&ptr) {
            Some(CopyAddr::Frame {
                slot,
                offset: base_off.checked_add(byte_offset)?,
            })
        } else if !multi_def_vregs.contains(&ptr) {
            let (root, base_off) = base_ptr_map.get(&ptr).copied().unwrap_or((ptr, 0));
            Some(CopyAddr::External {
                base: root,
                offset: base_off.checked_add(byte_offset)?,
            })
        } else {
            None
        }
    };

    let is_pure_intervening = |inst: &SelectedInstruction| -> bool {
        register_op_purity(&inst.kind).is_some()
            || matches!(
                inst.kind,
                SelectedInstructionKind::FrameAddress { .. }
                    | SelectedInstructionKind::AddressOffset { .. }
                    | SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::MaterializeI64 { .. }
            )
    };

    let has_fixed_or_tied = |inst: &SelectedInstruction| -> bool {
        inst.operands
            .iter()
            .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
    };

    #[derive(Clone, Copy)]
    struct CopyHalf {
        load_idx: usize,
        store_idx: usize,
        src_addr: CopyAddr,
        dst_addr: CopyAddr,
        load_ptr: VirtualRegisterId,
        load_off: u32,
        store_ptr: VirtualRegisterId,
        store_off: u32,
    }

    #[derive(Clone, Copy)]
    struct CopyQuad {
        block_idx: usize,
        lo: CopyHalf,
        hi: CopyHalf,
    }

    // 4. Discover all contiguous 16-byte Load64+Store(8) copy quads per block.
    let mut all_quads: Vec<CopyQuad> = Vec::new();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        let insts = &block.instructions;
        let mut halves: Vec<CopyHalf> = Vec::new();
        for (s_idx, store) in insts.iter().enumerate() {
            let SelectedInstructionKind::Store {
                byte_offset: store_off,
                byte_size: 8,
            } = store.kind
            else {
                continue;
            };
            if store.operands.len() != 2
                || !store.provenance.obligations.is_empty()
                || has_fixed_or_tied(store)
            {
                continue;
            }
            let store_ptr = store.operands[0].virtual_register;
            let val = store.operands[1].virtual_register;
            if val == store_ptr
                || multi_def_vregs.contains(&val)
                || vreg_use_count.get(&val) != Some(&1)
            {
                continue;
            }
            let Some(dst_addr) = resolve_addr(store_ptr, store_off) else {
                continue;
            };
            // Search backward within window for the defining single-use Load64.
            let min_scan = s_idx.saturating_sub(MAX_EXTERNAL_COALESCE_WINDOW);
            let mut found_load = None;
            for l_idx in (min_scan..s_idx).rev() {
                let cand = &insts[l_idx];
                if let SelectedInstructionKind::Load64 {
                    byte_offset: load_off,
                } = cand.kind
                    && cand.operands.len() == 2
                    && cand.operands[1].virtual_register == val
                {
                    let load_ptr = cand.operands[0].virtual_register;
                    if load_ptr != val
                        && cand.provenance.obligations.is_empty()
                        && !has_fixed_or_tied(cand)
                        && let Some(src_addr) = resolve_addr(load_ptr, load_off)
                    {
                        found_load = Some((l_idx, load_ptr, load_off, src_addr));
                    }
                    break;
                }
                // Allow pure ops and other Load64s (for batched L0,L1,S0,S1 order) between load and store.
                if !is_pure_intervening(cand)
                    && !matches!(cand.kind, SelectedInstructionKind::Load64 { .. })
                {
                    break;
                }
            }
            if let Some((load_idx, load_ptr, load_off, src_addr)) = found_load {
                halves.push(CopyHalf {
                    load_idx,
                    store_idx: s_idx,
                    src_addr,
                    dst_addr,
                    load_ptr,
                    load_off,
                    store_ptr,
                    store_off,
                });
            }
        }

        let mut used_half = vec![false; halves.len()];
        for a in 0..halves.len() {
            if used_half[a] {
                continue;
            }
            let ha = halves[a];
            for b in (a + 1)..halves.len() {
                if used_half[b] {
                    continue;
                }
                let hb = halves[b];
                if hb.store_idx.saturating_sub(ha.load_idx) > MAX_EXTERNAL_COALESCE_WINDOW {
                    break;
                }
                let is_contiguous = |x: CopyAddr, y: CopyAddr| -> bool {
                    match (x, y) {
                        (
                            CopyAddr::Frame {
                                slot: s1,
                                offset: o1,
                            },
                            CopyAddr::Frame {
                                slot: s2,
                                offset: o2,
                            },
                        ) => s1 == s2 && o1.checked_add(8) == Some(o2),
                        (
                            CopyAddr::External {
                                base: b1,
                                offset: o1,
                            },
                            CopyAddr::External {
                                base: b2,
                                offset: o2,
                            },
                        ) => b1 == b2 && o1.checked_add(8) == Some(o2),
                        _ => false,
                    }
                };
                let ordered = if is_contiguous(ha.src_addr, hb.src_addr)
                    && is_contiguous(ha.dst_addr, hb.dst_addr)
                {
                    Some((ha, hb))
                } else if is_contiguous(hb.src_addr, ha.src_addr)
                    && is_contiguous(hb.dst_addr, ha.dst_addr)
                {
                    Some((hb, ha))
                } else {
                    None
                };
                let Some((lo, hi)) = ordered else {
                    continue;
                };
                if !packed_mem_offset_supported(arch, lo.load_off, 16)
                    || !packed_mem_offset_supported(arch, lo.store_off, 16)
                {
                    continue;
                }
                let loads_before_stores =
                    lo.load_idx.max(hi.load_idx) < lo.store_idx.min(hi.store_idx);
                let non_overlapping = match (lo.src_addr, lo.dst_addr) {
                    (
                        CopyAddr::Frame {
                            slot: s1,
                            offset: o1,
                        },
                        CopyAddr::Frame {
                            slot: s2,
                            offset: o2,
                        },
                    ) => s1 != s2 || o1.saturating_add(16) <= o2 || o2.saturating_add(16) <= o1,
                    (
                        CopyAddr::Frame {
                            slot: FrameStorageSlotId::Local(s),
                            offset: o1,
                        },
                        CopyAddr::External { .. },
                    )
                    | (
                        CopyAddr::External { .. },
                        CopyAddr::Frame {
                            slot: FrameStorageSlotId::Local(s),
                            offset: o1,
                        },
                    ) => {
                        // A 16-byte local slot read/written at offset 0 cannot
                        // partially overlap an external 16-byte access by 8 bytes
                        // (it is either disjoint or the exact same 16 bytes, both
                        // of which preserve exact semantics under Load128+Store128).
                        non_escaping_slots.contains(&s)
                            || loads_before_stores
                            || (o1 == 0 && slot_sizes.get(&s) == Some(&16))
                    }
                    (
                        CopyAddr::External {
                            base: b1,
                            offset: o1,
                        },
                        CopyAddr::External {
                            base: b2,
                            offset: o2,
                        },
                    ) => {
                        loads_before_stores
                            || (b1 == b2
                                && (o1.saturating_add(16) <= o2 || o2.saturating_add(16) <= o1))
                    }
                    _ => loads_before_stores,
                };
                if !non_overlapping {
                    continue;
                }
                let min_i = lo
                    .load_idx
                    .min(hi.load_idx)
                    .min(lo.store_idx)
                    .min(hi.store_idx);
                let max_i = lo
                    .load_idx
                    .max(hi.load_idx)
                    .max(lo.store_idx)
                    .max(hi.store_idx);
                let mut span_ok = true;
                for (k, mid) in insts.iter().enumerate().take(max_i + 1).skip(min_i) {
                    if k == lo.load_idx
                        || k == hi.load_idx
                        || k == lo.store_idx
                        || k == hi.store_idx
                    {
                        continue;
                    }
                    if !is_pure_intervening(mid)
                        || mid.operands.iter().any(|o| {
                            matches!(
                                o.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            ) && (o.virtual_register == lo.load_ptr
                                || o.virtual_register == lo.store_ptr)
                        })
                    {
                        span_ok = false;
                        break;
                    }
                }
                if span_ok {
                    used_half[a] = true;
                    used_half[b] = true;
                    all_quads.push(CopyQuad { block_idx, lo, hi });
                    break;
                }
            }
        }
    }

    if all_quads.is_empty() {
        return Ok(false);
    }

    // 5. Propagate vector-typed slot ranges transitively across 16-byte copy
    //    quads (e.g. local -> EdgeSnapshot -> StructuralBlockParameter).
    let is_vec_addr =
        |ranges: &HashMap<FrameStorageSlotId, Vec<(u32, u32)>>, addr: CopyAddr| -> bool {
            match addr {
                CopyAddr::Frame { slot, offset } => ranges.get(&slot).is_some_and(|list| {
                    let end = offset.saturating_add(16);
                    list.iter().any(|&(s, e)| offset < e && s < end)
                }),
                CopyAddr::External { .. } => false,
            }
        };
    for _ in 0..8 {
        let mut changed = false;
        for q in &all_quads {
            let src_vec = is_vec_addr(&vector_ranges, q.lo.src_addr);
            let dst_vec = is_vec_addr(&vector_ranges, q.lo.dst_addr);
            if src_vec
                && !dst_vec
                && let CopyAddr::Frame { slot, offset } = q.lo.dst_addr
            {
                let end = offset.saturating_add(16);
                let list = vector_ranges.entry(slot).or_default();
                if !list.contains(&(offset, end)) {
                    list.push((offset, end));
                    changed = true;
                }
            }
            if dst_vec
                && !src_vec
                && let CopyAddr::Frame { slot, offset } = q.lo.src_addr
            {
                let end = offset.saturating_add(16);
                let list = vector_ranges.entry(slot).or_default();
                if !list.contains(&(offset, end)) {
                    list.push((offset, end));
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // 6. Rewrite every quad that touches a vector-typed slot into
    //    PackedLoad128 + PackedStore128 (never touching vec256-owned slots).
    //    Use BTreeMap so block iteration order and allocated IDs are deterministic.
    let is_vec256_addr = |addr: CopyAddr| -> bool {
        matches!(addr, CopyAddr::Frame { slot, .. } if vec256_slots.contains(&slot))
    };
    let mut quads_by_block: std::collections::BTreeMap<usize, Vec<CopyQuad>> =
        std::collections::BTreeMap::new();
    for q in all_quads {
        if is_vec256_addr(q.lo.src_addr) || is_vec256_addr(q.lo.dst_addr) {
            continue;
        }
        if is_vec_addr(&vector_ranges, q.lo.src_addr) || is_vec_addr(&vector_ranges, q.lo.dst_addr)
        {
            quads_by_block.entry(q.block_idx).or_default().push(q);
        }
    }
    if quads_by_block.is_empty() {
        return Ok(false);
    }

    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .map(|i| i.id.0)
                .chain(std::iter::once(terminator_instruction(&b.terminator).id.0))
        })
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|v| v.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);

    let mut added_vregs: Vec<VirtualRegister> = Vec::new();
    let mut mem_remap: HashMap<SelectedInstructionId, Vec<(bool, SelectedInstructionId)>> =
        HashMap::new();
    let mut mem_delete: HashSet<SelectedInstructionId> = HashSet::new();
    let mut widened_128_ids: HashSet<SelectedInstructionId> = HashSet::new();

    for (block_idx, quads) in quads_by_block {
        let insts = &mut function.blocks[block_idx].instructions;
        let mut removed = vec![false; insts.len()];
        for q in quads {
            let l_lo_id = insts[q.lo.load_idx].id;
            let l_hi_id = insts[q.hi.load_idx].id;
            let s_lo_id = insts[q.lo.store_idx].id;
            let s_hi_id = insts[q.hi.store_idx].id;

            let mut load_prov = insts[q.lo.load_idx].provenance.clone();
            merge_provenance_into(&mut load_prov, insts[q.hi.load_idx].provenance.clone());
            let mut store_prov = insts[q.lo.store_idx].provenance.clone();
            merge_provenance_into(&mut store_prov, insts[q.hi.store_idx].provenance.clone());

            let load128_id = SelectedInstructionId(next_inst_id);
            next_inst_id = next_inst_id.saturating_add(1);
            let store128_id = SelectedInstructionId(next_inst_id);
            next_inst_id = next_inst_id.saturating_add(1);
            let tmp_vreg = VirtualRegisterId(next_vreg_id);
            next_vreg_id = next_vreg_id.saturating_add(1);

            added_vregs.push(VirtualRegister {
                id: tmp_vreg,
                scalar_type: packed_vector_scalar_type(),
                class: vec128_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: load128_id,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            });

            let load128_inst = SelectedInstruction {
                id: load128_id,
                kind: SelectedInstructionKind::PackedLoad128 {
                    byte_offset: q.lo.load_off,
                },
                constraint: packed_keys.load_128,
                operands: make_operands(load128_row, &[q.lo.load_ptr, tmp_vreg]),
                implicit_uses: load128_row.implicit_uses.clone(),
                implicit_defs: load128_row.implicit_defs.clone(),
                clobbers: load128_row.clobbers.clone(),
                provenance: load_prov,
            };
            let store128_inst = SelectedInstruction {
                id: store128_id,
                kind: SelectedInstructionKind::PackedStore128 {
                    byte_offset: q.lo.store_off,
                },
                constraint: packed_keys.store_128,
                operands: make_operands(store128_row, &[q.lo.store_ptr, tmp_vreg]),
                implicit_uses: store128_row.implicit_uses.clone(),
                implicit_defs: store128_row.implicit_defs.clone(),
                clobbers: store128_row.clobbers.clone(),
                provenance: store_prov,
            };

            let store_keep_idx = q.lo.store_idx.max(q.hi.store_idx);
            let store_drop_idx = q.lo.store_idx.min(q.hi.store_idx);
            insts[q.lo.load_idx] = load128_inst;
            removed[q.hi.load_idx] = true;
            insts[store_keep_idx] = store128_inst;
            removed[store_drop_idx] = true;

            mem_remap
                .entry(l_lo_id)
                .or_default()
                .push((true, load128_id));
            mem_delete.insert(l_hi_id);
            mem_remap
                .entry(s_lo_id)
                .or_default()
                .push((false, store128_id));
            mem_delete.insert(s_hi_id);
            widened_128_ids.insert(load128_id);
            widened_128_ids.insert(store128_id);
        }
        let mut idx = 0usize;
        insts.retain(|_| {
            let keep = !removed[idx];
            idx += 1;
            keep
        });
    }

    function.virtual_registers.extend(added_vregs);
    reconcile_memory_accesses(function, &mem_remap, &mem_delete);
    for access in &mut function.memory_accesses {
        if widened_128_ids.contains(&access.instruction) && access.byte_count == 8 {
            access.byte_count = 16;
        }
    }
    Ok(true)
}
