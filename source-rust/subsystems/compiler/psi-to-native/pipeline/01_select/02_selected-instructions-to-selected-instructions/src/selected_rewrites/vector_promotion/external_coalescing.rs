use super::cleanup::merge_provenance_into;
use super::*;

#[derive(Clone, Copy)]
enum CoalescedVecSource {
    Existing(VirtualRegisterId),
    Zero,
    GprSplat(VirtualRegisterId, u8),
}

#[allow(clippy::too_many_arguments)]
fn materialize_coalesced_vec(
    insts: &mut [SelectedInstruction],
    removed: &mut [bool],
    slot_idx: usize,
    vec_src: CoalescedVecSource,
    last_zero_store: &mut Option<(usize, VirtualRegisterId)>,
    last_broadcast: &mut Option<(usize, VirtualRegisterId, u8, VirtualRegisterId)>,
    end_idx: usize,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    is_barrier_free: &dyn Fn(&SelectedInstruction) -> bool,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    added_vregs: &mut Vec<VirtualRegister>,
) -> Result<VirtualRegisterId, StructuralRewriteError> {
    match vec_src {
        CoalescedVecSource::Existing(v) => Ok(v),
        CoalescedVecSource::Zero => {
            // Keep the zero in a vector register only across a store run that
            // the selector can cross. An intervening call can clobber every lane.
            let reusable = last_zero_store.filter(|&(last, _)| {
                last < slot_idx && insts[last + 1..slot_idx].iter().all(is_barrier_free)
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
                insts[slot_idx] = z_inst;
                removed[slot_idx] = false;
                z_reg
            };
            *last_zero_store = Some((end_idx, zero));
            Ok(zero)
        }
        CoalescedVecSource::GprSplat(gpr, lane_bytes) => {
            let reusable = last_broadcast.filter(|&(last, last_g, last_lb, _)| {
                last < slot_idx
                    && last_g == gpr
                    && last_lb == lane_bytes
                    && insts[last + 1..slot_idx].iter().all(is_barrier_free)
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
                insts[slot_idx] = b_inst;
                removed[slot_idx] = false;
                b_reg
            };
            *last_broadcast = Some((end_idx, gpr, lane_bytes, vec_reg));
            Ok(vec_reg)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_coalesced_store128(
    insts: &mut [SelectedInstruction],
    removed: &mut [bool],
    drop_indices: &[usize],
    last_idx: usize,
    base: VirtualRegisterId,
    low_off: u32,
    store_vreg: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    next_inst_id: &mut u32,
) -> Result<
    (
        Vec<SelectedInstructionId>,
        SelectedInstructionId,
        SelectedInstructionId,
    ),
    StructuralRewriteError,
> {
    let coalesced_id = SelectedInstructionId(*next_inst_id);
    *next_inst_id += 1;
    let store_row = constraint_row(environment, packed_keys.store_128)?;
    let old_last = insts[last_idx].id;
    let mut prov = insts[last_idx].provenance.clone();
    let mut deleted = Vec::with_capacity(drop_indices.len());
    for &idx in drop_indices {
        let old_id = insts[idx].id;
        let dropped_prov = insts[idx].provenance.clone();
        merge_provenance_into(&mut prov, dropped_prov);
        removed[idx] = true;
        deleted.push(old_id);
    }
    insts[last_idx] = SelectedInstruction {
        id: coalesced_id,
        kind: SelectedInstructionKind::PackedStore128 {
            byte_offset: low_off,
        },
        constraint: packed_keys.store_128,
        operands: make_operands(store_row, &[base, store_vreg]),
        implicit_uses: store_row.implicit_uses.clone(),
        implicit_defs: store_row.implicit_defs.clone(),
        clobbers: store_row.clobbers.clone(),
        provenance: prov,
    };
    Ok((deleted, old_last, coalesced_id))
}

fn inst_redefines(inst: &SelectedInstruction, vreg: VirtualRegisterId) -> bool {
    inst.operands.iter().any(|o| {
        matches!(
            o.access,
            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
        ) && o.virtual_register == vreg
    })
}

#[allow(clippy::too_many_arguments)]
pub(super) fn coalesce_external_stores(
    insts: &mut Vec<SelectedInstruction>,
    ext_store_info: &mut HashMap<SelectedInstructionId, ExtStoreInfo>,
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

    let is_barrier_free = |instruction: &SelectedInstruction| {
        is_memory_barrier_free_for_coalesce(instruction, local_slots, &block_local_ptrs)
    };
    let mut record_coalesced_mem =
        |deleted: &[SelectedInstructionId],
         old_last: SelectedInstructionId,
         coalesced_id: SelectedInstructionId| {
            mem_delete.extend(deleted.iter().copied());
            let mut updated_existing = false;
            for targets in mem_remap.values_mut() {
                for (target_is_read, id) in targets.iter_mut() {
                    if !*target_is_read && *id == old_last {
                        *id = coalesced_id;
                        updated_existing = true;
                    }
                }
            }
            if !updated_existing {
                mem_remap
                    .entry(old_last)
                    .or_default()
                    .push((false, coalesced_id));
            }
        };

    let mut last_zero_store: Option<(usize, VirtualRegisterId)> = None;
    let mut last_broadcast: Option<(usize, VirtualRegisterId, u8, VirtualRegisterId)> = None;
    let mut removed = vec![false; insts.len()];

    let mut i = 0;
    while i < insts.len() {
        if removed[i] {
            i += 1;
            continue;
        }
        let Some(info1) = ext_store_info.get(&insts[i].id).copied() else {
            i += 1;
            continue;
        };
        if info1.width != 8 || !insts[i].provenance.obligations.is_empty() {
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
            if let Some(info2) = ext_store_info.get(&mid.id).copied()
                && info2.width == 8
                && info2.base == info1.base
                && (info1.offset.saturating_add(8) == info2.offset
                    || info2.offset.saturating_add(8) == info1.offset)
            {
                let compatible = match (info1.source, info2.source) {
                    (ExtStoreSource::Zero, ExtStoreSource::Zero) => Some(CoalescedVecSource::Zero),
                    (ExtStoreSource::VecSlice(v1, 0), ExtStoreSource::VecSlice(v2, 8))
                        if v1 == v2 && info1.offset.saturating_add(8) == info2.offset =>
                    {
                        Some(CoalescedVecSource::Existing(v1))
                    }
                    (ExtStoreSource::VecSlice(v1, 8), ExtStoreSource::VecSlice(v2, 0))
                        if v1 == v2 && info2.offset.saturating_add(8) == info1.offset =>
                    {
                        Some(CoalescedVecSource::Existing(v1))
                    }
                    (ExtStoreSource::GprSplat(g1, lb1), ExtStoreSource::GprSplat(g2, lb2))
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
            if !is_barrier_free(mid)
                || inst_redefines(mid, info1.base)
                || multi_def_vregs.contains(&info1.base)
            {
                break;
            }
        }

        if let Some((j, low_off, vec_src)) = match_idx {
            let old1 = insts[i].id;
            let prov1 = insts[i].provenance.clone();
            removed[i] = true;
            let store_vreg = materialize_coalesced_vec(
                insts,
                &mut removed,
                i,
                vec_src,
                &mut last_zero_store,
                &mut last_broadcast,
                j,
                environment,
                packed_keys,
                vec128_class,
                &is_barrier_free,
                next_inst_id,
                next_vreg_id,
                added_vregs,
            )?;
            if !removed[i] {
                merge_provenance_into(&mut insts[j].provenance, prov1);
                let (mut deleted, old_last, coalesced_id) = emit_coalesced_store128(
                    insts,
                    &mut removed,
                    &[],
                    j,
                    info1.base,
                    low_off,
                    store_vreg,
                    environment,
                    packed_keys,
                    next_inst_id,
                )?;
                deleted.push(old1);
                record_coalesced_mem(&deleted, old_last, coalesced_id);
            } else {
                let (deleted, old_last, coalesced_id) = emit_coalesced_store128(
                    insts,
                    &mut removed,
                    &[i],
                    j,
                    info1.base,
                    low_off,
                    store_vreg,
                    environment,
                    packed_keys,
                    next_inst_id,
                )?;
                record_coalesced_mem(&deleted, old_last, coalesced_id);
            }
        }
        i += 1;
    }

    // Coalesce 4 x 4-byte external stores (offsets `low_off + {0, 4, 8, 12}` in any order)
    // from the same vec128 register, all-zero constants, or splatted GPR into `PackedStore128`.
    let arch = environment.physical().model().architecture;
    let find_4x4_group = |insts: &[SelectedInstruction],
                          removed: &[bool],
                          start: usize,
                          info0: ExtStoreInfo,
                          low_off: u32,
                          vec_src: CoalescedVecSource|
     -> Option<[usize; 4]> {
        if !packed_mem_offset_supported(arch, low_off, 16) {
            return None;
        }
        let rel0 = info0.offset.checked_sub(low_off)?;
        if !matches!(rel0, 0 | 4 | 8 | 12) {
            return None;
        }
        let mut slots = [None; 4];
        slots[(rel0 / 4) as usize] = Some(start);
        let limit = (start + 1 + MAX_EXTERNAL_COALESCE_WINDOW * 2).min(insts.len());
        for (j, mid) in insts.iter().enumerate().take(limit).skip(start + 1) {
            if removed[j] {
                continue;
            }
            if let Some(mid_info) = ext_store_info.get(&mid.id).copied()
                && mid_info.width == 4
                && mid_info.base == info0.base
                && mid.provenance.obligations.is_empty()
                && let Some(rel) = mid_info.offset.checked_sub(low_off)
                && matches!(rel, 0 | 4 | 8 | 12)
            {
                let lane = (rel / 4) as usize;
                let source_matches = match (vec_src, mid_info.source) {
                    (CoalescedVecSource::Existing(v), ExtStoreSource::VecSlice(v2, vo2)) => {
                        v == v2 && u32::from(vo2) == rel
                    }
                    (CoalescedVecSource::Zero, ExtStoreSource::Zero) => true,
                    (CoalescedVecSource::GprSplat(g, lb), ExtStoreSource::GprSplat(g2, lb2)) => {
                        g == g2 && lb == lb2
                    }
                    _ => false,
                };
                if !source_matches || slots[lane].is_some() {
                    break;
                }
                slots[lane] = Some(j);
                if let [Some(s0), Some(s1), Some(s2), Some(s3)] = slots {
                    return Some([s0, s1, s2, s3]);
                }
                continue;
            }
            if !is_barrier_free(mid)
                || inst_redefines(mid, info0.base)
                || match vec_src {
                    CoalescedVecSource::Existing(v) | CoalescedVecSource::GprSplat(v, _) => {
                        inst_redefines(mid, v)
                    }
                    CoalescedVecSource::Zero => false,
                }
            {
                break;
            }
        }
        None
    };

    let mut i = 0;
    while i < insts.len() {
        if removed[i] {
            i += 1;
            continue;
        }
        let Some(info0) = ext_store_info.get(&insts[i].id).copied() else {
            i += 1;
            continue;
        };
        if info0.width != 4
            || !insts[i].provenance.obligations.is_empty()
            || multi_def_vregs.contains(&info0.base)
        {
            i += 1;
            continue;
        }
        let found = match info0.source {
            ExtStoreSource::VecSlice(v, vec_off)
                if vec_off.is_multiple_of(4) && vec_off <= 12 && !multi_def_vregs.contains(&v) =>
            {
                info0
                    .offset
                    .checked_sub(u32::from(vec_off))
                    .and_then(|low_off| {
                        let vec_src = CoalescedVecSource::Existing(v);
                        find_4x4_group(insts, &removed, i, info0, low_off, vec_src)
                            .map(|group| (low_off, vec_src, group))
                    })
            }
            ExtStoreSource::Zero => {
                let vec_src = CoalescedVecSource::Zero;
                [info0.offset, info0.offset.saturating_sub(12)]
                    .into_iter()
                    .find_map(|low_off| {
                        find_4x4_group(insts, &removed, i, info0, low_off, vec_src)
                            .map(|group| (low_off, vec_src, group))
                    })
            }
            ExtStoreSource::GprSplat(g, lb)
                if packed_keys.broadcast_gpr.is_some() && !multi_def_vregs.contains(&g) =>
            {
                let vec_src = CoalescedVecSource::GprSplat(g, lb);
                [info0.offset, info0.offset.saturating_sub(12)]
                    .into_iter()
                    .find_map(|low_off| {
                        find_4x4_group(insts, &removed, i, info0, low_off, vec_src)
                            .map(|group| (low_off, vec_src, group))
                    })
            }
            _ => None,
        };

        if let Some((low_off, vec_src, mut group)) = found {
            group.sort_unstable();
            let [s0, s1, s2, s3] = group;
            debug_assert_eq!(s0, i);
            let old0_id = insts[s0].id;
            let old0_prov = insts[s0].provenance.clone();
            removed[s0] = true;
            let store_vreg = materialize_coalesced_vec(
                insts,
                &mut removed,
                s0,
                vec_src,
                &mut last_zero_store,
                &mut last_broadcast,
                s3,
                environment,
                packed_keys,
                vec128_class,
                &is_barrier_free,
                next_inst_id,
                next_vreg_id,
                added_vregs,
            )?;
            let (deleted, old_last, coalesced_id) = if !removed[s0] {
                // `s0` was reused to host `PackedMaterializeZero` / `PackedBroadcastGpr`;
                // record its old ID/provenance directly onto `s3` before replacing `s3`.
                merge_provenance_into(&mut insts[s3].provenance, old0_prov);
                let (mut deleted, old_last, coalesced_id) = emit_coalesced_store128(
                    insts,
                    &mut removed,
                    &[s1, s2],
                    s3,
                    info0.base,
                    low_off,
                    store_vreg,
                    environment,
                    packed_keys,
                    next_inst_id,
                )?;
                deleted.push(old0_id);
                (deleted, old_last, coalesced_id)
            } else {
                emit_coalesced_store128(
                    insts,
                    &mut removed,
                    &[s0, s1, s2],
                    s3,
                    info0.base,
                    low_off,
                    store_vreg,
                    environment,
                    packed_keys,
                    next_inst_id,
                )?
            };
            record_coalesced_mem(&deleted, old_last, coalesced_id);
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
/// coalescing may move across, delegating to the exhaustive
/// `SelectedInstructionKind::is_pure_dce_eligible`.
pub(super) fn register_op_purity(kind: &SelectedInstructionKind) -> Option<bool> {
    kind.is_pure_dce_eligible()
}

/// The frame slot and byte window a direct frame load or store reaches:
/// `(slot, writes, byte_offset, width)`, delegating to the exhaustive
/// `SelectedInstructionKind::direct_frame_access`.
pub(super) fn direct_frame_access(
    kind: &SelectedInstructionKind,
) -> Option<(FrameStorageSlotId, bool, u32, usize)> {
    kind.direct_frame_access()
}

/// The byte window a load or store reaches through its pointer operand
/// (operand 0), delegating to the exhaustive `SelectedInstructionKind::pointer_access`.
pub(super) fn pointer_access(kind: &SelectedInstructionKind) -> Option<(bool, u32, usize)> {
    kind.pointer_access()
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
    vec256_keys: Option<(RegisterConstraintKey, RegisterConstraintKey)>,
    vec128_class: RegisterClassId,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    non_escaping_slots: &HashSet<LocalStorageSlotId>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> Result<bool, StructuralRewriteError> {
    let arch = environment.physical().model().architecture;
    let load128_row = constraint_row(environment, packed_keys.load_128)?;
    let store128_row = constraint_row(environment, packed_keys.store_128)?;
    let vec256_rows = vec256_keys.and_then(|(load256_key, store256_key)| {
        let load256_row = environment.constraint(load256_key)?;
        let store256_row = environment.constraint(store256_key)?;
        let vec256_class = load256_row.operands.get(1)?.class;
        Some((
            load256_key,
            load256_row,
            store256_key,
            store256_row,
            vec256_class,
        ))
    });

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
    if vector_ranges.is_empty() && (vec256_slots.is_empty() || vec256_rows.is_none()) {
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
                // Allow pure ops, other Load64s, and (when coalescing 32-byte
                // vec256 copies) prior CopyHalf Store(8)s in the same batch.
                let is_prior_copy_store = vec256_rows.is_some()
                    && !vec256_slots.is_empty()
                    && matches!(
                        cand.kind,
                        SelectedInstructionKind::Store { byte_size: 8, .. }
                    )
                    && halves.iter().any(|h| h.store_idx == l_idx);
                if !is_pure_intervening(cand)
                    && !matches!(cand.kind, SelectedInstructionKind::Load64 { .. })
                    && !is_prior_copy_store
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
                            || (o1.is_multiple_of(16) && slot_sizes.get(&s) == Some(&32))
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
                let load_min = lo.load_idx.min(hi.load_idx);
                let load_max = lo.load_idx.max(hi.load_idx);
                let store_min = lo.store_idx.min(hi.store_idx);
                let store_max = lo.store_idx.max(hi.store_idx);
                let min_i = load_min.min(store_min);
                let max_i = load_max.max(store_max);
                let mut span_ok = true;
                for (k, mid) in insts.iter().enumerate().take(max_i + 1).skip(min_i) {
                    if k == lo.load_idx
                        || k == hi.load_idx
                        || k == lo.store_idx
                        || k == hi.store_idx
                    {
                        continue;
                    }
                    let allow_batched_256 = vec256_rows.is_some() && !vec256_slots.is_empty();
                    let mid_is_allowed_copy_part = allow_batched_256
                        && matches!(
                            mid.kind,
                            SelectedInstructionKind::Load64 { .. }
                                | SelectedInstructionKind::Store { byte_size: 8, .. }
                        )
                        && halves.iter().any(|h| h.load_idx == k || h.store_idx == k);
                    let mid_is_load_before_stores = allow_batched_256
                        && matches!(mid.kind, SelectedInstructionKind::Load64 { .. })
                        && k < store_min;
                    if (!is_pure_intervening(mid)
                        && !mid_is_allowed_copy_part
                        && !mid_is_load_before_stores)
                        || mid.operands.iter().any(|o| {
                            matches!(
                                o.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            ) && ((o.virtual_register == lo.load_ptr
                                && k >= load_min
                                && k <= load_max)
                                || (o.virtual_register == lo.store_ptr
                                    && k >= store_min
                                    && k <= store_max))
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
    if vec256_rows.is_some() && !vec256_slots.is_empty() {
        for _ in 0..8 {
            let mut changed = false;
            for q in &all_quads {
                let src_256 = matches!(q.lo.src_addr, CopyAddr::Frame { slot, .. } if vec256_slots.contains(&slot));
                let dst_256 = matches!(q.lo.dst_addr, CopyAddr::Frame { slot, .. } if vec256_slots.contains(&slot));
                if src_256
                    && !dst_256
                    && let CopyAddr::Frame { slot, .. } = q.lo.dst_addr
                {
                    changed |= vec256_slots.insert(slot);
                }
                if dst_256
                    && !src_256
                    && let CopyAddr::Frame { slot, .. } = q.lo.src_addr
                {
                    changed |= vec256_slots.insert(slot);
                }
            }
            if !changed {
                break;
            }
        }
    }

    // 6. Rewrite every quad that touches a vector-typed slot into
    //    PackedLoad128 + PackedStore128, and every contiguous 32-byte pair of
    //    quads touching a vec256-owned slot into PackedLoad256 + PackedStore256.
    //    Use BTreeMap so block iteration order and allocated IDs are deterministic.
    let is_vec256_addr = |addr: CopyAddr| -> bool {
        matches!(addr, CopyAddr::Frame { slot, .. } if vec256_slots.contains(&slot))
    };
    let is_contiguous_16 = |x: CopyAddr, y: CopyAddr| -> bool {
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
            ) => s1 == s2 && o1.checked_add(16) == Some(o2),
            (
                CopyAddr::External {
                    base: b1,
                    offset: o1,
                },
                CopyAddr::External {
                    base: b2,
                    offset: o2,
                },
            ) => b1 == b2 && o1.checked_add(16) == Some(o2),
            _ => false,
        }
    };
    let mut vec256_quads_by_block: std::collections::BTreeMap<usize, Vec<CopyQuad>> =
        std::collections::BTreeMap::new();
    let mut quads_by_block: std::collections::BTreeMap<usize, Vec<CopyQuad>> =
        std::collections::BTreeMap::new();
    for q in all_quads {
        if is_vec256_addr(q.lo.src_addr) || is_vec256_addr(q.lo.dst_addr) {
            if vec256_rows.is_some() {
                vec256_quads_by_block
                    .entry(q.block_idx)
                    .or_default()
                    .push(q);
            }
            continue;
        }
        if is_vec_addr(&vector_ranges, q.lo.src_addr) || is_vec_addr(&vector_ranges, q.lo.dst_addr)
        {
            quads_by_block.entry(q.block_idx).or_default().push(q);
        }
    }
    let mut octs_by_block: std::collections::BTreeMap<usize, Vec<(CopyQuad, CopyQuad)>> =
        std::collections::BTreeMap::new();
    for (block_idx, qlist) in vec256_quads_by_block {
        let insts = &function.blocks[block_idx].instructions;
        let mut used_q = vec![false; qlist.len()];
        for a in 0..qlist.len() {
            if used_q[a] {
                continue;
            }
            let qa = qlist[a];
            for b in (a + 1)..qlist.len() {
                if used_q[b] {
                    continue;
                }
                let qb = qlist[b];
                let (q0, q1) = if is_contiguous_16(qa.lo.src_addr, qb.lo.src_addr)
                    && is_contiguous_16(qa.lo.dst_addr, qb.lo.dst_addr)
                {
                    (qa, qb)
                } else if is_contiguous_16(qb.lo.src_addr, qa.lo.src_addr)
                    && is_contiguous_16(qb.lo.dst_addr, qa.lo.dst_addr)
                {
                    (qb, qa)
                } else {
                    continue;
                };
                if !packed_mem_offset_supported(arch, q0.lo.load_off, 16)
                    || !packed_mem_offset_supported(arch, q0.lo.store_off, 16)
                {
                    continue;
                }
                let load_idxs = [
                    q0.lo.load_idx,
                    q0.hi.load_idx,
                    q1.lo.load_idx,
                    q1.hi.load_idx,
                ];
                let store_idxs = [
                    q0.lo.store_idx,
                    q0.hi.store_idx,
                    q1.lo.store_idx,
                    q1.hi.store_idx,
                ];
                let load_min = load_idxs.iter().copied().min().unwrap_or(0);
                let load_max = load_idxs.iter().copied().max().unwrap_or(0);
                let store_min = store_idxs.iter().copied().min().unwrap_or(0);
                let store_max = store_idxs.iter().copied().max().unwrap_or(0);
                let min_i = load_min.min(store_min);
                let max_i = load_max.max(store_max);
                if max_i.saturating_sub(min_i) > MAX_EXTERNAL_COALESCE_WINDOW * 2 {
                    continue;
                }
                let mut span_ok = true;
                for (k, mid) in insts.iter().enumerate().take(max_i + 1).skip(min_i) {
                    if load_idxs.contains(&k) || store_idxs.contains(&k) {
                        continue;
                    }
                    let mid_is_load_before_stores =
                        matches!(mid.kind, SelectedInstructionKind::Load64 { .. }) && k < store_min;
                    if (!is_pure_intervening(mid) && !mid_is_load_before_stores)
                        || mid.operands.iter().any(|o| {
                            matches!(
                                o.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            ) && ((o.virtual_register == q0.lo.load_ptr
                                && k >= load_min
                                && k <= load_max)
                                || (o.virtual_register == q0.lo.store_ptr
                                    && k >= store_min
                                    && k <= store_max))
                        })
                    {
                        span_ok = false;
                        break;
                    }
                }
                if span_ok {
                    used_q[a] = true;
                    used_q[b] = true;
                    octs_by_block.entry(block_idx).or_default().push((q0, q1));
                    break;
                }
            }
        }
    }
    if quads_by_block.is_empty() && octs_by_block.is_empty() {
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
    let mut widened_256_ids: Vec<SelectedInstructionId> = Vec::new();

    let mut all_blocks: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
    all_blocks.extend(octs_by_block.keys().copied());
    all_blocks.extend(quads_by_block.keys().copied());

    for block_idx in all_blocks {
        let insts = &mut function.blocks[block_idx].instructions;
        let mut removed = vec![false; insts.len()];

        if let (
            Some((load256_key, load256_row, store256_key, store256_row, vec256_class)),
            Some(octs),
        ) = (vec256_rows, octs_by_block.remove(&block_idx))
        {
            for (q0, q1) in octs {
                let l_ids = [
                    insts[q0.lo.load_idx].id,
                    insts[q0.hi.load_idx].id,
                    insts[q1.lo.load_idx].id,
                    insts[q1.hi.load_idx].id,
                ];
                let s_ids = [
                    insts[q0.lo.store_idx].id,
                    insts[q0.hi.store_idx].id,
                    insts[q1.lo.store_idx].id,
                    insts[q1.hi.store_idx].id,
                ];
                let mut load_prov = insts[q0.lo.load_idx].provenance.clone();
                merge_provenance_into(&mut load_prov, insts[q0.hi.load_idx].provenance.clone());
                merge_provenance_into(&mut load_prov, insts[q1.lo.load_idx].provenance.clone());
                merge_provenance_into(&mut load_prov, insts[q1.hi.load_idx].provenance.clone());
                let mut store_prov = insts[q0.lo.store_idx].provenance.clone();
                merge_provenance_into(&mut store_prov, insts[q0.hi.store_idx].provenance.clone());
                merge_provenance_into(&mut store_prov, insts[q1.lo.store_idx].provenance.clone());
                merge_provenance_into(&mut store_prov, insts[q1.hi.store_idx].provenance.clone());

                let load256_id = SelectedInstructionId(next_inst_id);
                next_inst_id = next_inst_id.saturating_add(1);
                let store256_id = SelectedInstructionId(next_inst_id);
                next_inst_id = next_inst_id.saturating_add(1);
                let tmp_vreg = VirtualRegisterId(next_vreg_id);
                next_vreg_id = next_vreg_id.saturating_add(1);

                added_vregs.push(VirtualRegister {
                    id: tmp_vreg,
                    scalar_type: vec256_promotion::packed_vec256_scalar_type(),
                    class: vec256_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: load256_id,
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });

                let load256_inst = SelectedInstruction {
                    id: load256_id,
                    kind: SelectedInstructionKind::PackedLoad256 {
                        byte_offset: q0.lo.load_off,
                    },
                    constraint: load256_key,
                    operands: make_operands(load256_row, &[q0.lo.load_ptr, tmp_vreg]),
                    implicit_uses: load256_row.implicit_uses.clone(),
                    implicit_defs: load256_row.implicit_defs.clone(),
                    clobbers: load256_row.clobbers.clone(),
                    provenance: load_prov,
                };
                let store256_inst = SelectedInstruction {
                    id: store256_id,
                    kind: SelectedInstructionKind::PackedStore256 {
                        byte_offset: q0.lo.store_off,
                    },
                    constraint: store256_key,
                    operands: make_operands(store256_row, &[q0.lo.store_ptr, tmp_vreg]),
                    implicit_uses: store256_row.implicit_uses.clone(),
                    implicit_defs: store256_row.implicit_defs.clone(),
                    clobbers: store256_row.clobbers.clone(),
                    provenance: store_prov,
                };

                let store_idxs = [
                    q0.lo.store_idx,
                    q0.hi.store_idx,
                    q1.lo.store_idx,
                    q1.hi.store_idx,
                ];
                let store_keep_idx = store_idxs.iter().copied().max().unwrap_or(q0.lo.store_idx);
                let load_keep_idx = q0.lo.load_idx;
                insts[load_keep_idx] = load256_inst;
                removed[q0.hi.load_idx] = true;
                removed[q1.lo.load_idx] = true;
                removed[q1.hi.load_idx] = true;
                insts[store_keep_idx] = store256_inst;
                for &si in &store_idxs {
                    if si != store_keep_idx {
                        removed[si] = true;
                    }
                }

                mem_remap
                    .entry(l_ids[0])
                    .or_default()
                    .push((true, load256_id));
                mem_delete.insert(l_ids[1]);
                mem_delete.insert(l_ids[2]);
                mem_delete.insert(l_ids[3]);
                mem_remap
                    .entry(s_ids[0])
                    .or_default()
                    .push((false, store256_id));
                mem_delete.insert(s_ids[1]);
                mem_delete.insert(s_ids[2]);
                mem_delete.insert(s_ids[3]);
                widened_256_ids.push(load256_id);
                widened_256_ids.push(store256_id);
            }
        }

        if let Some(quads) = quads_by_block.remove(&block_idx) {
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
        } else if widened_256_ids.contains(&access.instruction) && access.byte_count == 8 {
            access.byte_count = 32;
        }
    }
    Ok(true)
}
