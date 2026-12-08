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
