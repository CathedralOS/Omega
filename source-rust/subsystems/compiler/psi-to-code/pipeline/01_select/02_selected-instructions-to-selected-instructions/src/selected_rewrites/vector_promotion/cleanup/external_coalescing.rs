// Coalesces contiguous 4-byte/8-byte external stores, dead local-staging copies after
// packed interleave/deinterleave ops, and 16-/32-byte vector-slot copy sequences.

use super::cleanup::{merge_provenance_into, reconcile_memory_accesses_with};
use super::*;
use selected_instructions::scratch::{StampMap, StampSet};

#[derive(Clone, Copy)]
enum CoalescedVecSource {
    Existing(VirtualRegisterId),
    Zero,
    GprSplat(VirtualRegisterId, u8),
}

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
                last < slot_idx
                    && (last + 1..slot_idx).all(|k| removed[k] || is_barrier_free(&insts[k]))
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
                    && (last + 1..slot_idx).all(|k| {
                        removed[k]
                            || (is_barrier_free(&insts[k]) && !inst_redefines(&insts[k], gpr))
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
                    kind: SelectedInstructionKind::PackedBroadcastGpr {
                        lane_bytes,
                        half_width: false,
                    },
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

pub(super) fn is_obligation_memory_role(role: &SelectedMemoryAccessRole) -> bool {
    match role {
        SelectedMemoryAccessRole::ReadByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSpan { .. }
        | SelectedMemoryAccessRole::WriteByteSequence { .. }
        | SelectedMemoryAccessRole::ReadByteSequence { .. }
        | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
        | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
        | SelectedMemoryAccessRole::ReadElementView { .. }
        | SelectedMemoryAccessRole::WriteElementView { .. } => true,
        SelectedMemoryAccessRole::ReadReturnedView { .. }
        | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
        | SelectedMemoryAccessRole::ReadPlace
        | SelectedMemoryAccessRole::WritePlace
        | SelectedMemoryAccessRole::ReadBacking
        | SelectedMemoryAccessRole::WriteBacking
        | SelectedMemoryAccessRole::ReadBackingSpan
        | SelectedMemoryAccessRole::WriteBackingSpan
        | SelectedMemoryAccessRole::ReadLocal { .. }
        | SelectedMemoryAccessRole::WriteLocal { .. }
        | SelectedMemoryAccessRole::AddressLocal { .. }
        | SelectedMemoryAccessRole::WriteOutgoing { .. }
        | SelectedMemoryAccessRole::AddressOutgoing { .. } => false,
    }
}

pub(super) fn is_unconstrained_coalesce_inst(inst: &SelectedInstruction) -> bool {
    !inst.provenance.has_any_obligations()
        && inst.implicit_uses.is_empty()
        && inst.implicit_defs.is_empty()
        && inst.clobbers.is_empty()
        && inst.operands.iter().all(|o| {
            o.fixed_view.is_none()
                && o.tied_to.is_none()
                && (o.access == RegisterOperandAccess::Def || !o.early_clobber)
        })
}

fn inst_is_work_motion_barrier(inst: &SelectedInstruction) -> bool {
    inst.provenance.has_any_obligations()
        || inst.kind.is_call_or_barrier()
        || inst.kind.effect().may_trap
}

fn can_coalesce_store_provenances(
    insts: &[SelectedInstruction],
    removed: &[bool],
    drop_indices: &[usize],
    last_idx: usize,
) -> bool {
    let mut merged = insts[last_idx].provenance.clone();
    for &drop_idx in drop_indices {
        if !insts[drop_idx].provenance.work.is_empty()
            && (drop_idx + 1..last_idx).any(|k| {
                !removed[k] && !drop_indices.contains(&k) && inst_is_work_motion_barrier(&insts[k])
            })
        {
            return false;
        }
        merge_provenance_into(&mut merged, insts[drop_idx].provenance.clone());
    }
    merged.work_settles_only_claimed_sites()
}

fn can_skip_external_store_coalescing(ext8_count: usize, ext4_count: usize) -> bool {
    ext8_count < 2 && ext4_count < 4
}

pub(super) fn coalesce_external_stores(
    insts: &mut Vec<SelectedInstruction>,
    get_ext_store_info: impl Fn(SelectedInstructionId) -> Option<ExtStoreInfo>,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    is_local_slot: impl Fn(LocalStorageSlotId) -> bool,
    dominating_ptrs: impl IntoIterator<Item = (VirtualRegisterId, PtrOrigin)>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    added_vregs: &mut Vec<VirtualRegister>,
    mut record_coalesced_mem: impl FnMut(
        &[SelectedInstructionId],
        SelectedInstructionId,
        SelectedInstructionId,
    ),
) -> Result<(), StructuralRewriteError> {
    let mut ext8_count = 0usize;
    let mut ext4_count = 0usize;
    for inst in insts.iter() {
        if !is_unconstrained_coalesce_inst(inst) {
            continue;
        }
        if let Some(info) = get_ext_store_info(inst.id) {
            if info.width == 8 {
                ext8_count += 1;
            } else if info.width == 4 {
                ext4_count += 1;
            }
        }
    }
    if can_skip_external_store_coalescing(ext8_count, ext4_count) {
        return Ok(());
    }

    let mut block_local_ptrs = collect_block_local_ptrs(insts, &is_local_slot, &is_multi_def);
    for (vreg, orig) in dominating_ptrs {
        if let PtrOrigin::Local { slot, .. } = orig
            && is_local_slot(slot)
            && !is_multi_def(vreg)
        {
            block_local_ptrs.get_or_insert_with(vreg.0, || orig);
        }
    }

    let is_barrier_free = |instruction: &SelectedInstruction| {
        is_memory_barrier_free_for_coalesce(instruction, &is_local_slot, &block_local_ptrs)
    };

    let mut last_zero_store: Option<(usize, VirtualRegisterId)> = None;
    let mut last_broadcast: Option<(usize, VirtualRegisterId, u8, VirtualRegisterId)> = None;
    let mut removed = vec![false; insts.len()];

    if ext8_count >= 2 {
        let mut i = 0;
        while i < insts.len() {
            if removed[i] {
                i += 1;
                continue;
            }
            let Some(info1) = get_ext_store_info(insts[i].id) else {
                i += 1;
                continue;
            };
            if info1.width != 8 || !is_unconstrained_coalesce_inst(&insts[i]) {
                i += 1;
                continue;
            }
            let src_vreg_opt = match info1.source {
                ExtStoreSource::VecSlice(v, _) | ExtStoreSource::GprSplat(v, _) => Some(v),
                ExtStoreSource::Zero => None,
            };

            // Scan forward over instructions that do not touch memory or redefine `info1.base`
            // or the source register carried by `info1`.
            let mut match_idx = None;
            let limit = (i + 1 + MAX_EXTERNAL_COALESCE_WINDOW).min(insts.len());
            for (j, mid) in insts.iter().enumerate().take(limit).skip(i + 1) {
                if removed[j] {
                    continue;
                }
                if let Some(info2) = get_ext_store_info(mid.id)
                    && info2.width == 8
                    && info2.base == info1.base
                    && (info1.offset.checked_add(8) == Some(info2.offset)
                        || info2.offset.checked_add(8) == Some(info1.offset))
                {
                    let compatible = match (info1.source, info2.source) {
                        (ExtStoreSource::Zero, ExtStoreSource::Zero) => {
                            Some(CoalescedVecSource::Zero)
                        }
                        (ExtStoreSource::VecSlice(v1, 0), ExtStoreSource::VecSlice(v2, 8))
                            if v1 == v2
                                && !is_multi_def(v1)
                                && info1.offset.checked_add(8) == Some(info2.offset) =>
                        {
                            Some(CoalescedVecSource::Existing(v1))
                        }
                        (ExtStoreSource::VecSlice(v1, 8), ExtStoreSource::VecSlice(v2, 0))
                            if v1 == v2
                                && !is_multi_def(v1)
                                && info2.offset.checked_add(8) == Some(info1.offset) =>
                        {
                            Some(CoalescedVecSource::Existing(v1))
                        }
                        (ExtStoreSource::GprSplat(g1, lb1), ExtStoreSource::GprSplat(g2, lb2))
                            if g1 == g2
                                && lb1 == lb2
                                && packed_keys.broadcast_gpr.is_some()
                                && !is_multi_def(g1) =>
                        {
                            Some(CoalescedVecSource::GprSplat(g1, lb1))
                        }
                        _ => None,
                    };
                    let low_off = info1.offset.min(info2.offset);
                    if let Some(vec_src) = compatible
                        && is_unconstrained_coalesce_inst(mid)
                        && packed_mem_offset_supported(
                            environment.physical().model().architecture,
                            low_off,
                            16,
                        )
                        && can_coalesce_store_provenances(insts, &removed, &[i], j)
                    {
                        match_idx = Some((j, low_off, vec_src));
                        break;
                    }
                }
                if !is_barrier_free(mid)
                    || inst_redefines(mid, info1.base)
                    || is_multi_def(info1.base)
                    || src_vreg_opt.is_some_and(|v| inst_redefines(mid, v))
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
    }

    // Coalesce 4 x 4-byte external stores (offsets `low_off + {0, 4, 8, 12}` in any order)
    // from the same vec128 register, all-zero constants, or splatted GPR into `PackedStore128`.
    if ext4_count >= 4 {
        last_zero_store = None;
        last_broadcast = None;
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
                if let Some(mid_info) = get_ext_store_info(mid.id)
                    && mid_info.width == 4
                    && mid_info.base == info0.base
                    && is_unconstrained_coalesce_inst(mid)
                    && let Some(rel) = mid_info.offset.checked_sub(low_off)
                    && matches!(rel, 0 | 4 | 8 | 12)
                {
                    let lane = (rel / 4) as usize;
                    let source_matches = match (vec_src, mid_info.source) {
                        (CoalescedVecSource::Existing(v), ExtStoreSource::VecSlice(v2, vo2)) => {
                            v == v2 && u32::from(vo2) == rel
                        }
                        (CoalescedVecSource::Zero, ExtStoreSource::Zero) => true,
                        (
                            CoalescedVecSource::GprSplat(g, lb),
                            ExtStoreSource::GprSplat(g2, lb2),
                        ) => g == g2 && lb == lb2,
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
            let Some(info0) = get_ext_store_info(insts[i].id) else {
                i += 1;
                continue;
            };
            if info0.width != 4
                || !is_unconstrained_coalesce_inst(&insts[i])
                || is_multi_def(info0.base)
            {
                i += 1;
                continue;
            }
            let found = match info0.source {
                ExtStoreSource::VecSlice(v, vec_off)
                    if vec_off.is_multiple_of(4) && vec_off <= 12 && !is_multi_def(v) =>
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
                    if packed_keys.broadcast_gpr.is_some() && !is_multi_def(g) =>
                {
                    let vec_src = CoalescedVecSource::GprSplat(g, lb);
                    [info0.offset, info0.offset.saturating_sub(12)]
                        .into_iter()
                        .find_map(|low_off| {
                            find_4x4_group(insts, &removed, i, info0, low_off, vec_src)
                                .map(|group| (low_off, vec_src, group))
                        })
                }
                ExtStoreSource::GprSplat(..) | ExtStoreSource::VecSlice(..) => None,
            };

            if let Some((low_off, vec_src, mut group)) = found {
                group.sort_unstable();
                let [s0, s1, s2, s3] = group;
                debug_assert_eq!(s0, i);
                if !can_coalesce_store_provenances(insts, &removed, &[s0, s1, s2], s3) {
                    i += 1;
                    continue;
                }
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

fn successor_references_local_slot(
    succ: &selected_instructions::SelectedSuccessor,
    slot: LocalStorageSlotId,
) -> bool {
    if succ
        .structural_bindings
        .iter()
        .any(|binding| match binding.transport {
            selected_instructions::SelectedStructuralTransport::Unused => false,
            selected_instructions::SelectedStructuralTransport::WholeValue {
                destination, ..
            } => destination == slot,
            selected_instructions::SelectedStructuralTransport::ScalarReference {
                base,
                destination,
                ..
            }
            | selected_instructions::SelectedStructuralTransport::Address {
                base,
                destination,
                ..
            } => {
                destination == slot
                    || matches!(
                        base,
                        selected_instructions::SelectedAddressBase::Local(s) if s == slot
                    )
            }
        })
    {
        return true;
    }
    succ.structural_case
        .as_ref()
        .is_some_and(|case| case.source.local_slot() == Some(slot))
}

fn collect_slot_ptrs_in_block(
    insts: &[SelectedInstruction],
    slot: LocalStorageSlotId,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
) -> Option<Vec<VirtualRegisterId>> {
    let mut ptrs: Vec<VirtualRegisterId> = Vec::new();
    for inst in insts {
        if let SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(s),
            ..
        } = inst.kind
            && s == slot
        {
            let [dst] = inst.operands.as_slice() else {
                return None;
            };
            if is_multi_def(dst.virtual_register) {
                return None;
            }
            if !ptrs.contains(&dst.virtual_register) {
                ptrs.push(dst.virtual_register);
            }
        }
    }
    loop {
        let mut grew = false;
        for inst in insts {
            if matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64 | SelectedInstructionKind::AddressOffset { .. }
            ) {
                let [src, dst] = inst.operands.as_slice() else {
                    if inst
                        .operands
                        .iter()
                        .any(|op| ptrs.contains(&op.virtual_register))
                    {
                        return None;
                    }
                    continue;
                };
                if ptrs.contains(&src.virtual_register) {
                    if is_multi_def(dst.virtual_register) {
                        return None;
                    }
                    if !ptrs.contains(&dst.virtual_register) {
                        ptrs.push(dst.virtual_register);
                        grew = true;
                    }
                }
            }
        }
        if !grew {
            break;
        }
    }
    Some(ptrs)
}

fn inst_escapes_slot_ptr(inst: &SelectedInstruction, slot_ptrs: &[VirtualRegisterId]) -> bool {
    let uses_slot_ptr = inst.operands.iter().any(|op| {
        !matches!(op.access, RegisterOperandAccess::Def) && slot_ptrs.contains(&op.virtual_register)
    });
    if !uses_slot_ptr {
        return false;
    }
    if matches!(
        inst.kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::AddressOffset { .. }
            | SelectedInstructionKind::CopyBytes
            | SelectedInstructionKind::PackedDeinterleave3U8x16
            | SelectedInstructionKind::PackedInterleave3U8x16
            | SelectedInstructionKind::PackedDeinterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x16
            | SelectedInstructionKind::PackedInterleave4U8x8
            | SelectedInstructionKind::PackedInterleave3U8x16RegsToMem
            | SelectedInstructionKind::PackedInterleave4U8x16RegsToMem
            | SelectedInstructionKind::PackedInterleave4U8x8RegsToMem
    ) {
        return false;
    }
    if pointer_access(&inst.kind).is_some() {
        // Dereferencing a slot pointer as operand 0 does not escape its address;
        // storing the pointer value itself (operand 1+) does.
        return inst.operands.iter().skip(1).any(|op| {
            !matches!(op.access, RegisterOperandAccess::Def)
                && slot_ptrs.contains(&op.virtual_register)
        });
    }
    true
}

fn block_can_reach_self(block_idx: usize, all_blocks: &SelectedBlocks) -> bool {
    let find_block_idx = |target: SelectedBlockId| -> Option<usize> {
        let direct = target.0 as usize;
        if all_blocks
            .get(direct)
            .is_some_and(|block| block.id == target)
        {
            return Some(direct);
        }
        all_blocks.iter().position(|block| block.id == target)
    };
    let mut visited = vec![false; all_blocks.len()];
    let mut stack = Vec::new();
    for succ in terminator_successors(&all_blocks[block_idx].terminator) {
        if let Some(succ_idx) = find_block_idx(succ.block) {
            if succ_idx == block_idx {
                return true;
            }
            if !visited[succ_idx] {
                visited[succ_idx] = true;
                stack.push(succ_idx);
            }
        }
    }
    while let Some(curr) = stack.pop() {
        for succ in terminator_successors(&all_blocks[curr].terminator) {
            if let Some(succ_idx) = find_block_idx(succ.block) {
                if succ_idx == block_idx {
                    return true;
                }
                if !visited[succ_idx] {
                    visited[succ_idx] = true;
                    stack.push(succ_idx);
                }
            }
        }
    }
    false
}

fn packed_dest_slot_or_regs_live_outside(
    insts: &[SelectedInstruction],
    packed_idx: usize,
    copy_start: usize,
    copy_end_exclusive: usize,
    block_idx: usize,
    all_blocks: &SelectedBlocks,
    slot: LocalStorageSlotId,
    slot_ptrs: &[VirtualRegisterId],
    dst_reg: VirtualRegisterId,
    dead_copy_regs: &[VirtualRegisterId],
) -> bool {
    if slot_ptrs.contains(&dst_reg) {
        return true;
    }
    // Any earlier escape of a pointer to `slot` can let a later memory op or call observe `slot`.
    if insts[..packed_idx]
        .iter()
        .any(|inst| inst_escapes_slot_ptr(inst, slot_ptrs))
    {
        return true;
    }
    // If `block_idx` lies on a CFG cycle, instructions before `packed_idx` execute again
    // on the next iteration and can observe `slot` or `dead_copy_regs` from this iteration.
    if block_can_reach_self(block_idx, all_blocks)
        && insts[..packed_idx].iter().any(|inst| {
            (inst.kind.local_slot() == Some(slot)
                && !matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. }))
                || inst.operands.iter().any(|op| {
                    !matches!(op.access, RegisterOperandAccess::Def)
                        && (dead_copy_regs.contains(&op.virtual_register)
                            || (slot_ptrs.contains(&op.virtual_register)
                                && !matches!(
                                    inst.kind,
                                    SelectedInstructionKind::CopyI64
                                        | SelectedInstructionKind::AddressOffset { .. }
                                )))
                })
        })
    {
        return true;
    }
    // Intervening instructions (e.g. `MaterializeI64` before `CopyBytes`) must not define `dst_reg`
    // or touch `slot` / `slot_ptrs` before the rewritten packed store executes.
    for inst in &insts[packed_idx + 1..copy_start] {
        if inst.kind.local_slot() == Some(slot)
            || inst.operands.iter().any(|op| {
                (!matches!(op.access, RegisterOperandAccess::Def)
                    && slot_ptrs.contains(&op.virtual_register))
                    || (!matches!(op.access, RegisterOperandAccess::Use)
                        && op.virtual_register == dst_reg)
            })
        {
            return true;
        }
    }
    let reg_forbidden =
        |reg: VirtualRegisterId| slot_ptrs.contains(&reg) || dead_copy_regs.contains(&reg);
    // Check tail of this block after the deleted copy sequence.
    if insts[copy_end_exclusive..].iter().any(|inst| {
        inst.kind.local_slot() == Some(slot)
            || inst.operands.iter().any(|op| {
                !matches!(op.access, RegisterOperandAccess::Def)
                    && reg_forbidden(op.virtual_register)
            })
    }) {
        return true;
    }
    // Check this block's terminator and outgoing edges.
    let this_term = &all_blocks[block_idx].terminator;
    let term_inst = terminator_instruction(this_term);
    if term_inst.kind.local_slot() == Some(slot)
        || term_inst
            .operands
            .iter()
            .any(|op| reg_forbidden(op.virtual_register))
    {
        return true;
    }
    let mut edge_forbidden = false;
    for succ in terminator_successors(this_term) {
        if successor_references_local_slot(succ, slot) {
            return true;
        }
        successor_registers(succ, |_, reg| {
            if reg_forbidden(reg) {
                edge_forbidden = true;
            }
        });
    }
    if edge_forbidden {
        return true;
    }
    // Check every other block (instructions, terminators, and outgoing edges).
    for (b_idx, blk) in all_blocks.iter().enumerate() {
        if b_idx == block_idx {
            continue;
        }
        if block_instructions(blk).any(|inst| {
            inst.kind.local_slot() == Some(slot)
                || inst.operands.iter().any(|op| {
                    !matches!(op.access, RegisterOperandAccess::Def)
                        && reg_forbidden(op.virtual_register)
                })
        }) {
            return true;
        }
        for succ in terminator_successors(&blk.terminator) {
            if successor_references_local_slot(succ, slot) {
                return true;
            }
            successor_registers(succ, |_, reg| {
                if reg_forbidden(reg) {
                    edge_forbidden = true;
                }
            });
            if edge_forbidden {
                return true;
            }
        }
    }
    false
}

/// Destination operand and number of bytes written by a structure transpose.
#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "only transpose stores can absorb a destination copy"
)]
pub(super) fn packed_copy_destination(kind: &SelectedInstructionKind) -> Option<(usize, usize)> {
    match kind {
        SelectedInstructionKind::PackedDeinterleave3U8x16
        | SelectedInstructionKind::PackedInterleave3U8x16 => Some((1, 48)),
        SelectedInstructionKind::PackedDeinterleave4U8x16
        | SelectedInstructionKind::PackedInterleave4U8x16 => Some((1, 64)),
        SelectedInstructionKind::PackedInterleave4U8x8 => Some((1, 32)),
        SelectedInstructionKind::PackedInterleave3U8x16RegsToMem => Some((0, 48)),
        SelectedInstructionKind::PackedInterleave4U8x16RegsToMem => Some((0, 64)),
        SelectedInstructionKind::PackedInterleave4U8x8RegsToMem => Some((0, 32)),
        _ => None,
    }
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
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    is_obligation_mem: impl Fn(SelectedInstructionId) -> bool,
    mut on_remap_write: impl FnMut(SelectedInstructionId, SelectedInstructionId, bool),
    mut on_delete_mem: impl FnMut(SelectedInstructionId),
) {
    // Map vreg -> LocalStorageSlotId for `FrameAddress { slot: Local(s), byte_offset: 0 }` in this block,
    // and vreg -> u64 for `MaterializeI64` constants used as `CopyBytes` lengths.
    let mut local_addr0: StampMap<LocalStorageSlotId> = StampMap::new();
    let mut has_local_addr0 = false;
    let mut const_u64: StampMap<u64> = StampMap::new();
    for inst in insts.iter() {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Seed frame-address and constant-u64 maps from FrameAddress/MaterializeI64 only.
        match inst.kind {
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(s),
                byte_offset: 0,
            } if inst.operands.len() == 1 && !is_multi_def(inst.operands[0].virtual_register) => {
                local_addr0.insert(inst.operands[0].virtual_register.0, s);
                has_local_addr0 = true;
            }
            SelectedInstructionKind::MaterializeI64 { value }
                if inst.operands.len() == 1 && !is_multi_def(inst.operands[0].virtual_register) =>
            {
                let v = match value {
                    IntegerValue::Unsigned(u) => u64::try_from(u).ok(),
                    IntegerValue::Signed(s) => u64::try_from(s).ok(),
                };
                if let Some(v) = v {
                    const_u64.insert(inst.operands[0].virtual_register.0, v);
                }
            }
            _ => {}
        }
    }
    if !has_local_addr0 {
        return;
    }

    let mut removed = vec![false; insts.len()];

    let mut i = 0;
    while i < insts.len() {
        if removed[i] {
            i += 1;
            continue;
        }
        let Some((dest_op, n_bytes)) = packed_copy_destination(&insts[i].kind) else {
            i += 1;
            continue;
        };
        if insts[i].operands.len() <= dest_op
            || insts[i].operands[dest_op].access != RegisterOperandAccess::Use
            || insts[i].operands[dest_op].fixed_view.is_some()
            || insts[i].operands[dest_op].tied_to.is_some()
            || insts[i].operands[dest_op].early_clobber
        {
            i += 1;
            continue;
        }
        let tmp_reg = insts[i].operands[dest_op].virtual_register;
        let Some(&slot) = local_addr0.get(tmp_reg.0) else {
            i += 1;
            continue;
        };
        let Some(slot_ptrs) = collect_slot_ptrs_in_block(insts, slot, &is_multi_def) else {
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
            && !is_obligation_mem(insts[copy_idx].id)
            && insts[copy_idx].implicit_uses.is_empty()
            && insts[copy_idx].implicit_defs.is_empty()
            && matches!(
                insts[copy_idx].operands[0].access,
                RegisterOperandAccess::Use
            )
            && matches!(
                insts[copy_idx].operands[1].access,
                RegisterOperandAccess::Use
            )
            && matches!(
                insts[copy_idx].operands[2].access,
                RegisterOperandAccess::Use
            )
            && insts[copy_idx].operands[3..]
                .iter()
                .all(|o| matches!(o.access, RegisterOperandAccess::Def))
            && insts[copy_idx].operands.iter().all(|o| {
                o.fixed_view.is_none()
                    && o.tied_to.is_none()
                    && (o.access == RegisterOperandAccess::Def || !o.early_clobber)
            })
        {
            let src_reg = insts[copy_idx].operands[0].virtual_register;
            let dst_reg = insts[copy_idx].operands[1].virtual_register;
            let len_reg = insts[copy_idx].operands[2].virtual_register;
            let src_same_slot =
                src_reg == tmp_reg || local_addr0.get(src_reg.0).copied() == Some(slot);
            if src_same_slot
                && dst_reg != tmp_reg
                && !is_multi_def(dst_reg)
                && const_u64.get(len_reg.0).copied() == Some(n_bytes as u64)
            {
                let scratch_regs: Vec<VirtualRegisterId> = insts[copy_idx].operands[3..]
                    .iter()
                    .map(|op| op.virtual_register)
                    .collect();
                if !packed_dest_slot_or_regs_live_outside(
                    insts,
                    i,
                    copy_idx,
                    copy_idx + 1,
                    block_idx,
                    all_blocks,
                    slot,
                    &slot_ptrs,
                    dst_reg,
                    &scratch_regs,
                ) {
                    let packed_id = insts[i].id;
                    let copy_id = insts[copy_idx].id;
                    let copy_prov = insts[copy_idx].provenance.clone();
                    merge_provenance_into(&mut insts[i].provenance, copy_prov);
                    insts[i].operands[dest_op].virtual_register = dst_reg;
                    removed[copy_idx] = true;
                    on_remap_write(copy_id, packed_id, false);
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
                || is_obligation_mem(load_inst.id)
                || is_obligation_mem(store_inst.id)
                || !load_inst.implicit_uses.is_empty()
                || !load_inst.implicit_defs.is_empty()
                || !store_inst.implicit_uses.is_empty()
                || !store_inst.implicit_defs.is_empty()
                || load_inst.operands.iter().any(|o| {
                    o.fixed_view.is_some()
                        || o.tied_to.is_some()
                        || (o.access != RegisterOperandAccess::Def && o.early_clobber)
                })
                || store_inst.operands.iter().any(|o| {
                    o.fixed_view.is_some()
                        || o.tied_to.is_some()
                        || (o.access != RegisterOperandAccess::Def && o.early_clobber)
                })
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
                load_base == tmp_reg || local_addr0.get(load_base.0).copied() == Some(slot);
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
        if !matched || is_multi_def(dst_reg) || val_regs.contains(&dst_reg) {
            i += 1;
            continue;
        }

        // Ensure `slot`, any alias derived from `slot`, and the loaded temporary chunks
        // are never observed outside this rewritten packed instruction and deleted copy.
        if packed_dest_slot_or_regs_live_outside(
            insts,
            i,
            i + 1,
            i + 1 + 2 * n_pairs,
            block_idx,
            all_blocks,
            slot,
            &slot_ptrs,
            dst_reg,
            &val_regs,
        ) {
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
                on_remap_write(old_id, packed_id, true);
            } else {
                on_delete_mem(old_id);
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
    is_local_slot: impl Fn(LocalStorageSlotId) -> bool,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> StampMap<PtrOrigin> {
    let mut ptrs = StampMap::new();
    for inst in insts {
        #[allow(clippy::wildcard_enum_match_arm)]
        // Local-pointer tracking recognizes only FrameAddress/CopyI64/AddressOffset.
        match &inst.kind {
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset,
            } if is_local_slot(*slot) => {
                if let Some(dst) = inst.operands.first().map(|o| o.virtual_register)
                    && !is_multi_def(dst)
                {
                    ptrs.insert(
                        dst.0,
                        PtrOrigin::Local {
                            slot: *slot,
                            offset: *byte_offset,
                        },
                    );
                }
            }
            SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                let dst = inst.operands[1].virtual_register;
                if !is_multi_def(dst)
                    && let Some(&orig) = ptrs.get(inst.operands[0].virtual_register.0)
                {
                    ptrs.insert(dst.0, orig);
                }
            }
            SelectedInstructionKind::AddressOffset { byte_offset } if inst.operands.len() == 2 => {
                let dst = inst.operands[1].virtual_register;
                if !is_multi_def(dst)
                    && let Some(PtrOrigin::Local { slot, offset }) =
                        ptrs.get(inst.operands[0].virtual_register.0).copied()
                    && let Some(sum) = offset.checked_add(*byte_offset)
                {
                    ptrs.insert(dst.0, PtrOrigin::Local { slot, offset: sum });
                }
            }
            _ => {}
        }
    }
    ptrs
}

pub(super) fn is_memory_barrier_free_for_coalesce(
    inst: &SelectedInstruction,
    is_local_slot: impl Fn(LocalStorageSlotId) -> bool,
    block_local_ptrs: &StampMap<PtrOrigin>,
) -> bool {
    if register_op_purity(&inst.kind).is_some() {
        true
    } else if let Some((slot, ..)) = direct_frame_access(&inst.kind) {
        matches!(slot, FrameStorageSlotId::Local(s) if is_local_slot(s))
    } else if pointer_access(&inst.kind).is_some() {
        !inst.operands.is_empty()
            && block_local_ptrs.contains_key(inst.operands[0].virtual_register.0)
    } else {
        false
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

// A ZMM transfer also establishes vector ownership for 32-byte subcopies.
// The copy itself still needs the YMM constraints and the usual alias proof.
fn wide_vector_transfer(kind: SelectedInstructionKind) -> bool {
    use selected_instructions::{VectorMemoryRole, VectorWidthBits};
    kind.vector_metadata().is_some_and(|metadata| {
        matches!(
            metadata.width_bits,
            VectorWidthBits::Bits256 | VectorWidthBits::Bits512
        ) && matches!(
            metadata.memory_role,
            VectorMemoryRole::Load | VectorMemoryRole::Store
        )
    }) && kind
        .pointer_access()
        .is_some_and(|(_, _, width)| width >= 32)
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
fn function_has_16byte_vector_copy_candidate(function: &SelectedFunction) -> bool {
    let mut has_vector_op = false;
    let mut has_copy_quad_block = false;
    for block in &function.blocks {
        let mut load64_count = 0usize;
        let mut store8_count = 0usize;
        for inst in &block.instructions {
            if !has_copy_quad_block {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted Load64 / 8-byte Store counter for 16-byte copy-quad precheck.
                match inst.kind {
                    SelectedInstructionKind::Load64 { .. } => {
                        load64_count += 1;
                    }
                    SelectedInstructionKind::Store { byte_size: 8, .. } => {
                        store8_count += 1;
                    }
                    _ => {}
                }
                if load64_count >= 2 && store8_count >= 2 {
                    has_copy_quad_block = true;
                }
            }
            if !has_vector_op {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Matches the exact vector-seeding instruction set in Step 2 below.
                let is_vec_seed = matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedLoad128 { .. }
                        | SelectedInstructionKind::PackedStore128 { .. }
                        | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                        | SelectedInstructionKind::PackedStore64 { .. }
                        | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
                        | SelectedInstructionKind::PackedStore32 { .. }
                        | SelectedInstructionKind::PackedLoad128Frame { .. }
                        | SelectedInstructionKind::PackedStore128Frame { .. }
                ) || wide_vector_transfer(inst.kind)
                    || packed_op_spec(&inst.kind).is_some()
                    || vec256_promotion::is_vec256_instruction(&inst.kind);
                if is_vec_seed {
                    has_vector_op = true;
                }
            }
            if has_vector_op && has_copy_quad_block {
                return true;
            }
        }
    }
    false
}

pub(super) fn coalesce_16byte_vector_copies(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    vec256_keys: Option<(RegisterConstraintKey, RegisterConstraintKey)>,
    vec128_class: RegisterClassId,
    slot_size_of: impl Fn(LocalStorageSlotId) -> Option<usize>,
    is_non_escaping_slot: impl Fn(LocalStorageSlotId) -> bool,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
) -> Result<bool, StructuralRewriteError> {
    let arch = environment.physical().model().architecture;
    let load128_row = constraint_row(environment, packed_keys.load_128)?;
    let store128_row = constraint_row(environment, packed_keys.store_128)?;
    if !load128_row.implicit_uses.is_empty()
        || !load128_row.implicit_defs.is_empty()
        || !load128_row.clobbers.is_empty()
        || !store128_row.implicit_uses.is_empty()
        || !store128_row.implicit_defs.is_empty()
        || !store128_row.clobbers.is_empty()
    {
        return Ok(false);
    }
    if !function_has_16byte_vector_copy_candidate(function) {
        return Ok(false);
    }
    let vec256_rows = vec256_keys.and_then(|(load256_key, store256_key)| {
        let load256_row = environment.constraint(load256_key)?;
        let store256_row = environment.constraint(store256_key)?;
        if !load256_row.implicit_uses.is_empty()
            || !load256_row.implicit_defs.is_empty()
            || !load256_row.clobbers.is_empty()
            || !store256_row.implicit_uses.is_empty()
            || !store256_row.implicit_defs.is_empty()
            || !store256_row.clobbers.is_empty()
        {
            return None;
        }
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
    let mut all_frame_ptrs: StampMap<(FrameStorageSlotId, u32)> = StampMap::new();
    let mut frame_roots: Vec<VirtualRegisterId> = Vec::new();
    let mut frame_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
    let mut base_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Single pass collects FrameAddress roots and CopyI64/AddressOffset propagation edges.
            match inst.kind {
                SelectedInstructionKind::FrameAddress { slot, byte_offset }
                    if inst.operands.len() == 1
                        && !is_multi_def(inst.operands[0].virtual_register) =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if !all_frame_ptrs.contains_key(dst.0) {
                        frame_roots.push(dst);
                    }
                    all_frame_ptrs.insert(dst.0, (slot, byte_offset));
                }
                SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst) {
                        frame_edges.push((src, dst, 0));
                        if !is_multi_def(src) {
                            base_edges.push((src, dst, 0));
                        }
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if !is_multi_def(dst) {
                        frame_edges.push((src, dst, byte_offset));
                        if !is_multi_def(src) {
                            base_edges.push((src, dst, byte_offset));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    propagate_frame_ptrs_worklist(frame_roots, &mut frame_edges, &mut all_frame_ptrs);

    // 2. Seed vector-typed byte ranges on frame slots from 128-bit packed ops
    //    and packed loads/stores. Reserve wide slots for wide promotion.
    let mut vec256_slots: FlatSet<FrameStorageSlotId> = FlatSet::new();
    let mut zmm_slots: FlatSet<FrameStorageSlotId> = FlatSet::new();
    let mut vector_ranges: FlatMap<FrameStorageSlotId, Vec<(u32, u32)>> = FlatMap::new();
    fn add_vec_range(
        ranges: &mut FlatMap<FrameStorageSlotId, Vec<(u32, u32)>>,
        slot: FrameStorageSlotId,
        start: u32,
        width: u32,
    ) -> bool {
        let end = start.saturating_add(width);
        let list = ranges.entry(slot).or_default();
        if !list.contains(&(start, end)) {
            list.push((start, end));
            true
        } else {
            false
        }
    }
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Vector-slot seeding matches packed load/store ops and delegates remaining ops to packed_op_spec/is_vec256_instruction.
            match inst.kind {
                SelectedInstructionKind::PackedLoad128 { byte_offset }
                | SelectedInstructionKind::PackedStore128 { byte_offset } => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, base_off)) = all_frame_ptrs.get(op0.virtual_register.0)
                        && let Some(off) = base_off.checked_add(byte_offset)
                    {
                        add_vec_range(&mut vector_ranges, slot, off, 16);
                    }
                }
                SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset }
                | SelectedInstructionKind::PackedStore64 { byte_offset } => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, base_off)) = all_frame_ptrs.get(op0.virtual_register.0)
                        && let Some(off) = base_off.checked_add(byte_offset)
                    {
                        add_vec_range(&mut vector_ranges, slot, off, 8);
                    }
                }
                SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset }
                | SelectedInstructionKind::PackedStore32 { byte_offset } => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, base_off)) = all_frame_ptrs.get(op0.virtual_register.0)
                        && let Some(off) = base_off.checked_add(byte_offset)
                    {
                        add_vec_range(&mut vector_ranges, slot, off, 4);
                    }
                }
                SelectedInstructionKind::PackedLoad128Frame { slot, byte_offset }
                | SelectedInstructionKind::PackedStore128Frame { slot, byte_offset } => {
                    add_vec_range(&mut vector_ranges, slot, byte_offset, 16);
                }
                kind if wide_vector_transfer(kind) => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, _)) = all_frame_ptrs.get(op0.virtual_register.0)
                    {
                        vec256_slots.insert(slot);
                        if matches!(kind.pointer_access(), Some((_, _, 64))) {
                            zmm_slots.insert(slot);
                        }
                    }
                }
                _ => {
                    if let Some(spec) = packed_op_spec(&inst.kind) {
                        for op_pos in 0..=spec.in_count {
                            if let Some(op) = inst.operands.get(op_pos)
                                && let Some(&(slot, off)) =
                                    all_frame_ptrs.get(op.virtual_register.0)
                            {
                                let w = if op_pos < spec.in_count {
                                    spec.in_widths[op_pos]
                                } else {
                                    spec.out_bytes
                                };
                                add_vec_range(&mut vector_ranges, slot, off, w);
                            }
                        }
                    } else if vec256_promotion::is_vec256_instruction(&inst.kind) {
                        for op in &inst.operands {
                            if let Some(&(slot, _)) = all_frame_ptrs.get(op.virtual_register.0) {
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

    let mut base_ptr_map: StampMap<(VirtualRegisterId, u32)> = StampMap::new();
    propagate_base_ptrs_worklist(&mut base_edges, &mut base_ptr_map);

    // 3. Count uses of every vreg across the entire function (including spill references).
    let vreg_use_count = cleanup::collect_vreg_use_counts(function);
    let (has_settlements, settled_blocks) = cleanup::collect_settled_blocks(function);
    let mut obligation_mem_insts = StampSet::new();
    for access in &function.memory_accesses {
        if is_obligation_memory_role(&access.role) {
            obligation_mem_insts.insert(access.instruction.0);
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

    let copy_addrs_disjoint = |a: CopyAddr, len_a: u32, b: CopyAddr, len_b: u32| -> bool {
        match (a, b) {
            (
                CopyAddr::Frame {
                    slot: s1,
                    offset: o1,
                },
                CopyAddr::Frame {
                    slot: s2,
                    offset: o2,
                },
            ) => {
                s1 != s2
                    || u64::from(o1) + u64::from(len_a) <= u64::from(o2)
                    || u64::from(o2) + u64::from(len_b) <= u64::from(o1)
            }
            (
                CopyAddr::Frame {
                    slot: FrameStorageSlotId::Local(s),
                    ..
                },
                CopyAddr::External { .. },
            )
            | (
                CopyAddr::External { .. },
                CopyAddr::Frame {
                    slot: FrameStorageSlotId::Local(s),
                    ..
                },
            ) => is_non_escaping_slot(s),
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
                b1 == b2
                    && (u64::from(o1) + u64::from(len_a) <= u64::from(o2)
                        || u64::from(o2) + u64::from(len_b) <= u64::from(o1))
            }
            _ => false,
        }
    };

    let can_merge_copy_provenances =
        |insts: &[SelectedInstruction], keep_idx: usize, group_idxs: &[usize]| -> bool {
            let mut merged = insts[keep_idx].provenance.clone();
            for &idx in group_idxs {
                if idx == keep_idx {
                    continue;
                }
                if !insts[idx].provenance.work.is_empty() {
                    let lo_k = idx.min(keep_idx);
                    let hi_k = idx.max(keep_idx);
                    if (lo_k + 1..hi_k)
                        .any(|k| !group_idxs.contains(&k) && inst_is_work_motion_barrier(&insts[k]))
                    {
                        return false;
                    }
                }
                merge_provenance_into(&mut merged, insts[idx].provenance.clone());
            }
            merged.work_settles_only_claimed_sites()
        };

    let resolve_addr = |ptr: VirtualRegisterId, byte_offset: u32| -> Option<CopyAddr> {
        if let Some(&(slot, base_off)) = all_frame_ptrs.get(ptr.0) {
            Some(CopyAddr::Frame {
                slot,
                offset: base_off.checked_add(byte_offset)?,
            })
        } else if !is_multi_def(ptr) {
            let (root, base_off) = base_ptr_map.get(ptr.0).copied().unwrap_or((ptr, 0));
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
    let mut halves: Vec<CopyHalf> = Vec::new();
    let mut half_inst_ids = StampSet::new();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        if has_settlements && settled_blocks.contains(block.id.0) {
            continue;
        }
        let insts = &block.instructions;
        halves.clear();
        half_inst_ids.clear();
        for (s_idx, store) in insts.iter().enumerate() {
            let SelectedInstructionKind::Store {
                byte_offset: store_off,
                byte_size: 8,
            } = store.kind
            else {
                continue;
            };
            if store.operands.len() != 2
                || !is_unconstrained_coalesce_inst(store)
                || obligation_mem_insts.contains(store.id.0)
            {
                continue;
            }
            let store_ptr = store.operands[0].virtual_register;
            let val = store.operands[1].virtual_register;
            if val == store_ptr || is_multi_def(val) || vreg_use_count.get(val.0) != Some(&1) {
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
                        && is_unconstrained_coalesce_inst(cand)
                        && !obligation_mem_insts.contains(cand.id.0)
                        && let Some(src_addr) = resolve_addr(load_ptr, load_off)
                    {
                        found_load = Some((l_idx, load_ptr, load_off, src_addr));
                    }
                    break;
                }
                // Allow pure ops, other Load64s, and prior CopyHalf Store(8)s (so
                // loads-before-stores `L0, L1, S0, S1` and batched 256-bit copies
                // can pair; `span_ok` enforces disjointness for any non-quad store).
                let is_prior_copy_store = matches!(
                    cand.kind,
                    SelectedInstructionKind::Store { byte_size: 8, .. }
                ) && half_inst_ids.contains(cand.id.0);
                if !is_pure_intervening(cand)
                    && !matches!(cand.kind, SelectedInstructionKind::Load64 { .. })
                    && !is_prior_copy_store
                {
                    break;
                }
            }
            if let Some((load_idx, load_ptr, load_off, src_addr)) = found_load {
                half_inst_ids.insert(insts[load_idx].id.0);
                half_inst_ids.insert(store.id.0);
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
                    ) => {
                        s1 != s2
                            || u64::from(o1) + 16 <= u64::from(o2)
                            || u64::from(o2) + 16 <= u64::from(o1)
                    }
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
                        // An escaping 32-byte local slot CAN partially overlap an
                        // external 16-byte access at offset +8 (`bytes 8..24`), so
                        // it must NOT be exempted unless `loads_before_stores` holds.
                        is_non_escaping_slot(s)
                            || loads_before_stores
                            || (o1 == 0 && slot_size_of(s) == Some(16))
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
                                && (u64::from(o1) + 16 <= u64::from(o2)
                                    || u64::from(o2) + 16 <= u64::from(o1)))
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
                let allow_batched_256 = vec256_rows.is_some() && !vec256_slots.is_empty();
                let mut span_ok = true;
                for (k, mid) in insts.iter().enumerate().take(max_i + 1).skip(min_i) {
                    if k == lo.load_idx
                        || k == hi.load_idx
                        || k == lo.store_idx
                        || k == hi.store_idx
                    {
                        continue;
                    }
                    let in_load_span = k >= load_min && k <= load_max;
                    let in_store_span = k >= store_min && k <= store_max;
                    let mid_allowed = if is_pure_intervening(mid) {
                        true
                    } else if allow_batched_256 {
                        #[allow(clippy::wildcard_enum_match_arm)]
                        // Only Load64 and 8-byte Store copy halves may interleave in batched 256-bit copies.
                        match mid.kind {
                            SelectedInstructionKind::Load64 { byte_offset }
                                if !mid.operands.is_empty() =>
                            {
                                !in_store_span
                                    || (half_inst_ids.contains(mid.id.0)
                                        && resolve_addr(
                                            mid.operands[0].virtual_register,
                                            byte_offset,
                                        )
                                        .is_some_and(
                                            |addr| copy_addrs_disjoint(addr, 8, lo.dst_addr, 16),
                                        ))
                            }
                            SelectedInstructionKind::Store {
                                byte_offset,
                                byte_size: 8,
                            } if !mid.operands.is_empty() && half_inst_ids.contains(mid.id.0) => {
                                (!in_load_span && !in_store_span)
                                    || resolve_addr(mid.operands[0].virtual_register, byte_offset)
                                        .is_some_and(|addr| {
                                            (!in_load_span
                                                || copy_addrs_disjoint(addr, 8, lo.src_addr, 16))
                                                && (!in_store_span
                                                    || copy_addrs_disjoint(
                                                        addr,
                                                        8,
                                                        lo.dst_addr,
                                                        16,
                                                    ))
                                        })
                            }
                            _ => false,
                        }
                    } else {
                        false
                    };
                    if !mid_allowed
                        || mid.operands.iter().any(|o| {
                            matches!(
                                o.access,
                                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                            ) && ((o.virtual_register == lo.load_ptr && in_load_span)
                                || (o.virtual_register == lo.store_ptr && in_store_span))
                        })
                    {
                        span_ok = false;
                        break;
                    }
                }
                if span_ok
                    && can_merge_copy_provenances(insts, lo.load_idx, &[lo.load_idx, hi.load_idx])
                    && can_merge_copy_provenances(insts, store_max, &[lo.store_idx, hi.store_idx])
                {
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
    //    quads via a slot-to-quad CSR worklist (e.g. local -> EdgeSnapshot -> StructuralBlockParameter).
    let is_vec_addr =
        |ranges: &FlatMap<FrameStorageSlotId, Vec<(u32, u32)>>, addr: CopyAddr| -> bool {
            match addr {
                CopyAddr::Frame { slot, offset } => ranges.get(&slot).is_some_and(|list| {
                    let end = offset.saturating_add(16);
                    list.iter().any(|&(s, e)| offset < e && s < end)
                }),
                CopyAddr::External { .. } => false,
            }
        };
    if !vector_ranges.is_empty() {
        let mut slot_list: Vec<FrameStorageSlotId> = Vec::with_capacity(all_quads.len() * 2);
        for q in &all_quads {
            if let CopyAddr::Frame { slot, .. } = q.lo.src_addr {
                slot_list.push(slot);
            }
            if let CopyAddr::Frame { slot, .. } = q.lo.dst_addr {
                slot_list.push(slot);
            }
        }
        slot_list.sort_unstable();
        slot_list.dedup();
        let slot_count = slot_list.len();
        if slot_count > 0 {
            let mut slot_quad_offsets = vec![0usize; slot_count + 1];
            for q in &all_quads {
                let src_pos = match q.lo.src_addr {
                    CopyAddr::Frame { slot, .. } => slot_list.binary_search(&slot).ok(),
                    CopyAddr::External { .. } => None,
                };
                let dst_pos = match q.lo.dst_addr {
                    CopyAddr::Frame { slot, .. } => slot_list.binary_search(&slot).ok(),
                    CopyAddr::External { .. } => None,
                };
                if let Some(pos) = src_pos {
                    slot_quad_offsets[pos + 1] += 1;
                }
                if let Some(pos) = dst_pos
                    && dst_pos != src_pos
                {
                    slot_quad_offsets[pos + 1] += 1;
                }
            }
            for slot_pos in 0..slot_count {
                slot_quad_offsets[slot_pos + 1] += slot_quad_offsets[slot_pos];
            }
            let mut slot_quad_cursor = slot_quad_offsets[..slot_count].to_vec();
            let mut slot_quad_indices = vec![0usize; slot_quad_offsets[slot_count]];
            for (quad_index, q) in all_quads.iter().enumerate() {
                let src_pos = match q.lo.src_addr {
                    CopyAddr::Frame { slot, .. } => slot_list.binary_search(&slot).ok(),
                    CopyAddr::External { .. } => None,
                };
                let dst_pos = match q.lo.dst_addr {
                    CopyAddr::Frame { slot, .. } => slot_list.binary_search(&slot).ok(),
                    CopyAddr::External { .. } => None,
                };
                if let Some(pos) = src_pos {
                    let write_pos = slot_quad_cursor[pos];
                    slot_quad_indices[write_pos] = quad_index;
                    slot_quad_cursor[pos] = write_pos + 1;
                }
                if let Some(pos) = dst_pos
                    && dst_pos != src_pos
                {
                    let write_pos = slot_quad_cursor[pos];
                    slot_quad_indices[write_pos] = quad_index;
                    slot_quad_cursor[pos] = write_pos + 1;
                }
            }

            let mut in_worklist = vec![false; slot_count];
            let mut pop_counts = vec![0u8; slot_count];
            let mut worklist = std::collections::VecDeque::new();
            for (slot_pos, &slot_id) in slot_list.iter().enumerate() {
                if vector_ranges.contains_key(&slot_id)
                    && slot_quad_offsets[slot_pos] < slot_quad_offsets[slot_pos + 1]
                {
                    in_worklist[slot_pos] = true;
                    worklist.push_back(slot_pos);
                }
            }
            while let Some(slot_pos) = worklist.pop_front() {
                in_worklist[slot_pos] = false;
                if pop_counts[slot_pos] >= 8 {
                    continue;
                }
                pop_counts[slot_pos] += 1;
                let start = slot_quad_offsets[slot_pos];
                let end = slot_quad_offsets[slot_pos + 1];
                for &quad_index in &slot_quad_indices[start..end] {
                    let q = &all_quads[quad_index];
                    let src_vec = is_vec_addr(&vector_ranges, q.lo.src_addr);
                    let dst_vec = is_vec_addr(&vector_ranges, q.lo.dst_addr);
                    if src_vec
                        && !dst_vec
                        && let CopyAddr::Frame { slot, offset } = q.lo.dst_addr
                        && add_vec_range(&mut vector_ranges, slot, offset, 16)
                        && let Ok(partner_pos) = slot_list.binary_search(&slot)
                        && !in_worklist[partner_pos]
                        && pop_counts[partner_pos] < 8
                    {
                        in_worklist[partner_pos] = true;
                        worklist.push_back(partner_pos);
                    }
                    if dst_vec
                        && !src_vec
                        && let CopyAddr::Frame { slot, offset } = q.lo.src_addr
                        && add_vec_range(&mut vector_ranges, slot, offset, 16)
                        && let Ok(partner_pos) = slot_list.binary_search(&slot)
                        && !in_worklist[partner_pos]
                        && pop_counts[partner_pos] < 8
                    {
                        in_worklist[partner_pos] = true;
                        worklist.push_back(partner_pos);
                    }
                }
            }
        }
    }
    if vec256_rows.is_some() && !vec256_slots.is_empty() {
        let mut slot_pairs: Vec<(FrameStorageSlotId, FrameStorageSlotId)> = Vec::new();
        for quad in &all_quads {
            if let (CopyAddr::Frame { slot: src_slot, .. }, CopyAddr::Frame { slot: dst_slot, .. }) =
                (quad.lo.src_addr, quad.lo.dst_addr)
                && src_slot != dst_slot
            {
                slot_pairs.push((src_slot, dst_slot));
                slot_pairs.push((dst_slot, src_slot));
            }
        }
        propagate_wide_slots_worklist(&mut slot_pairs, &mut vec256_slots);
        if !zmm_slots.is_empty() {
            // Keep whole ZMM copies available to promote_wide_vectors::<8>.
            // Splitting them into two YMM moves hides the scalar copy chain.
            let fits_zmm = |slot| {
                matches!(slot, FrameStorageSlotId::Local(local)
                if slot_size_of(local).is_some_and(|size| size >= 64))
            };
            slot_pairs.retain(|&(left, right)| fits_zmm(left) && fits_zmm(right));
            propagate_wide_slots_worklist(&mut slot_pairs, &mut zmm_slots);
        }
    }

    // 6. Rewrite every quad that touches a vector-typed slot into
    //    PackedLoad128 + PackedStore128, and every contiguous 32-byte pair of
    //    quads touching a vec256-owned slot into PackedLoad256 + PackedStore256.
    //    Dense block-indexed vectors keep block iteration order and allocated IDs deterministic.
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
            (CopyAddr::Frame { .. }, CopyAddr::External { .. })
            | (CopyAddr::External { .. }, CopyAddr::Frame { .. }) => false,
        }
    };
    // `all_quads` was collected in ascending `block_idx` order; partition into
    // flat Vecs instead of `3 * num_blocks` empty per-block Vecs.
    let mut vec256_quads: Vec<CopyQuad> = Vec::new();
    let mut vec128_quads: Vec<CopyQuad> = Vec::new();
    for q in all_quads {
        if let (
            CopyAddr::Frame { slot: source, .. },
            CopyAddr::Frame {
                slot: destination, ..
            },
        ) = (q.lo.src_addr, q.lo.dst_addr)
            && zmm_slots.contains(&source)
            && zmm_slots.contains(&destination)
        {
            continue;
        }
        if is_vec256_addr(q.lo.src_addr) || is_vec256_addr(q.lo.dst_addr) {
            if vec256_rows.is_some() {
                vec256_quads.push(q);
            }
            continue;
        }
        if is_vec_addr(&vector_ranges, q.lo.src_addr) || is_vec_addr(&vector_ranges, q.lo.dst_addr)
        {
            vec128_quads.push(q);
        }
    }
    let mut octs: Vec<(CopyQuad, CopyQuad)> = Vec::new();
    let mut used_q: Vec<bool> = Vec::new();
    let mut run_start = 0usize;
    while run_start < vec256_quads.len() {
        let block_idx = vec256_quads[run_start].block_idx;
        let mut run_end = run_start + 1;
        while run_end < vec256_quads.len() && vec256_quads[run_end].block_idx == block_idx {
            run_end += 1;
        }
        let qlist = &vec256_quads[run_start..run_end];
        run_start = run_end;
        if qlist.len() < 2 {
            continue;
        }
        let insts = &function.blocks[block_idx].instructions;
        used_q.clear();
        used_q.resize(qlist.len(), false);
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
                if !packed_mem_offset_supported(arch, q0.lo.load_off, 32)
                    || !packed_mem_offset_supported(arch, q0.lo.store_off, 32)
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
                let loads_before_stores_32 = load_max < store_min;
                let non_overlapping_32 = loads_before_stores_32
                    || copy_addrs_disjoint(q0.lo.src_addr, 32, q0.lo.dst_addr, 32)
                    || matches!(
                        (q0.lo.src_addr, q0.lo.dst_addr),
                        (
                            CopyAddr::Frame {
                                slot: FrameStorageSlotId::Local(s),
                                offset: 0,
                            },
                            CopyAddr::External { .. },
                        ) | (
                            CopyAddr::External { .. },
                            CopyAddr::Frame {
                                slot: FrameStorageSlotId::Local(s),
                                offset: 0,
                            },
                        ) if slot_size_of(s) == Some(32)
                    );
                if !non_overlapping_32 {
                    continue;
                }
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
                if span_ok
                    && can_merge_copy_provenances(insts, q0.lo.load_idx, &load_idxs)
                    && can_merge_copy_provenances(insts, store_max, &store_idxs)
                {
                    used_q[a] = true;
                    used_q[b] = true;
                    octs.push((q0, q1));
                    break;
                }
            }
        }
    }
    if vec128_quads.is_empty() && octs.is_empty() {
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
    let mut origin_remaps: Vec<(SelectedInstructionId, SelectedInstructionId)> = Vec::new();
    let mut mem_remap: StampMap<Vec<(bool, SelectedInstructionId)>> = StampMap::new();
    let mut mem_delete: StampSet = StampSet::new();
    let mut widened_128_ids: StampSet = StampSet::new();
    let mut widened_256_ids: StampSet = StampSet::new();
    let mut has_widened_256 = false;
    let mut removed: Vec<bool> = Vec::new();
    let mut oct_cursor = 0usize;
    let mut quad_cursor = 0usize;

    while oct_cursor < octs.len() || quad_cursor < vec128_quads.len() {
        let next_oct_block = octs
            .get(oct_cursor)
            .map_or(usize::MAX, |(q0, _)| q0.block_idx);
        let next_quad_block = vec128_quads
            .get(quad_cursor)
            .map_or(usize::MAX, |q| q.block_idx);
        let block_idx = next_oct_block.min(next_quad_block);
        let insts = &mut function.blocks[block_idx].instructions;
        removed.clear();
        removed.resize(insts.len(), false);

        if let Some((load256_key, load256_row, store256_key, store256_row, vec256_class)) =
            vec256_rows
        {
            while oct_cursor < octs.len() && octs[oct_cursor].0.block_idx == block_idx {
                let (q0, q1) = octs[oct_cursor];
                oct_cursor += 1;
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
                let mut load_prov = std::mem::take(&mut insts[q0.lo.load_idx].provenance);
                let p1 = std::mem::take(&mut insts[q0.hi.load_idx].provenance);
                let p2 = std::mem::take(&mut insts[q1.lo.load_idx].provenance);
                let p3 = std::mem::take(&mut insts[q1.hi.load_idx].provenance);
                merge_provenance_into(&mut load_prov, p1);
                merge_provenance_into(&mut load_prov, p2);
                merge_provenance_into(&mut load_prov, p3);
                let mut store_prov = std::mem::take(&mut insts[q0.lo.store_idx].provenance);
                let sp1 = std::mem::take(&mut insts[q0.hi.store_idx].provenance);
                let sp2 = std::mem::take(&mut insts[q1.lo.store_idx].provenance);
                let sp3 = std::mem::take(&mut insts[q1.hi.store_idx].provenance);
                merge_provenance_into(&mut store_prov, sp1);
                merge_provenance_into(&mut store_prov, sp2);
                merge_provenance_into(&mut store_prov, sp3);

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
                    .get_or_insert_with(l_ids[0].0, Vec::new)
                    .push((true, load256_id));
                mem_delete.insert(l_ids[1].0);
                mem_delete.insert(l_ids[2].0);
                mem_delete.insert(l_ids[3].0);
                mem_remap
                    .get_or_insert_with(s_ids[0].0, Vec::new)
                    .push((false, store256_id));
                mem_delete.insert(s_ids[1].0);
                mem_delete.insert(s_ids[2].0);
                mem_delete.insert(s_ids[3].0);
                for old_l in l_ids {
                    origin_remaps.push((old_l, load256_id));
                }
                for old_s in s_ids {
                    origin_remaps.push((old_s, store256_id));
                }
                widened_256_ids.insert(load256_id.0);
                widened_256_ids.insert(store256_id.0);
                has_widened_256 = true;
            }
        } else {
            while oct_cursor < octs.len() && octs[oct_cursor].0.block_idx == block_idx {
                oct_cursor += 1;
            }
        }

        while quad_cursor < vec128_quads.len() && vec128_quads[quad_cursor].block_idx == block_idx {
            let q = vec128_quads[quad_cursor];
            quad_cursor += 1;
            let l_lo_id = insts[q.lo.load_idx].id;
            let l_hi_id = insts[q.hi.load_idx].id;
            let s_lo_id = insts[q.lo.store_idx].id;
            let s_hi_id = insts[q.hi.store_idx].id;

            let mut load_prov = std::mem::take(&mut insts[q.lo.load_idx].provenance);
            let lp_hi = std::mem::take(&mut insts[q.hi.load_idx].provenance);
            merge_provenance_into(&mut load_prov, lp_hi);
            let mut store_prov = std::mem::take(&mut insts[q.lo.store_idx].provenance);
            let sp_hi = std::mem::take(&mut insts[q.hi.store_idx].provenance);
            merge_provenance_into(&mut store_prov, sp_hi);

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
                .get_or_insert_with(l_lo_id.0, Vec::new)
                .push((true, load128_id));
            mem_delete.insert(l_hi_id.0);
            mem_remap
                .get_or_insert_with(s_lo_id.0, Vec::new)
                .push((false, store128_id));
            mem_delete.insert(s_hi_id.0);
            origin_remaps.push((l_lo_id, load128_id));
            origin_remaps.push((l_hi_id, load128_id));
            origin_remaps.push((s_lo_id, store128_id));
            origin_remaps.push((s_hi_id, store128_id));
            widened_128_ids.insert(load128_id.0);
            widened_128_ids.insert(store128_id.0);
        }

        let mut idx = 0usize;
        insts.retain(|_| {
            let keep = !removed[idx];
            idx += 1;
            keep
        });
    }

    selected_instructions::compaction::rebind_origin_instructions(
        &mut function.virtual_registers,
        &origin_remaps,
    );
    function.virtual_registers.extend(added_vregs);
    reconcile_memory_accesses_with(
        function,
        |id| mem_remap.get(id.0).map(Vec::as_slice),
        |id| mem_delete.contains(id.0),
    );
    for access in &mut function.memory_accesses {
        if widened_128_ids.contains(access.instruction.0) && access.byte_count == 8 {
            access.byte_count = 16;
        } else if has_widened_256
            && widened_256_ids.contains(access.instruction.0)
            && access.byte_count == 8
        {
            access.byte_count = 32;
        }
    }
    Ok(true)
}

fn propagate_frame_ptrs_worklist(
    mut worklist: Vec<VirtualRegisterId>,
    edges: &mut [(VirtualRegisterId, VirtualRegisterId, u32)],
    all_frame_ptrs: &mut StampMap<(FrameStorageSlotId, u32)>,
) {
    if worklist.is_empty() || edges.is_empty() {
        return;
    }
    edges.sort_by_key(|edge| edge.0.0);
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let src_vreg = worklist[head_index];
        head_index += 1;
        let Some(&(slot, base_offset)) = all_frame_ptrs.get(src_vreg.0) else {
            continue;
        };
        let start_edge = edges.partition_point(|edge| edge.0.0 < src_vreg.0);
        for &(edge_src, dst_vreg, byte_offset) in &edges[start_edge..] {
            if edge_src != src_vreg {
                break;
            }
            if !all_frame_ptrs.contains_key(dst_vreg.0)
                && let Some(sum) = base_offset.checked_add(byte_offset)
            {
                all_frame_ptrs.insert(dst_vreg.0, (slot, sum));
                worklist.push(dst_vreg);
            }
        }
    }
}

fn propagate_base_ptrs_worklist(
    edges: &mut [(VirtualRegisterId, VirtualRegisterId, u32)],
    base_ptr_map: &mut StampMap<(VirtualRegisterId, u32)>,
) {
    if edges.is_empty() {
        return;
    }
    let mut has_incoming = StampSet::new();
    for &(_, dst_vreg, _) in edges.iter() {
        has_incoming.insert(dst_vreg.0);
    }
    edges.sort_by_key(|edge| edge.0.0);
    let mut worklist: Vec<(VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
    let mut seeded_roots = StampSet::new();
    for &(src_vreg, _, _) in edges.iter() {
        if !has_incoming.contains(src_vreg.0) && seeded_roots.insert(src_vreg.0) {
            worklist.push((src_vreg, src_vreg, 0));
        }
    }
    let drain = |worklist: &mut Vec<(VirtualRegisterId, VirtualRegisterId, u32)>,
                 head_index: &mut usize,
                 edges: &[(VirtualRegisterId, VirtualRegisterId, u32)],
                 base_ptr_map: &mut StampMap<(VirtualRegisterId, u32)>| {
        while *head_index < worklist.len() {
            let (src_vreg, root_vreg, base_offset) = worklist[*head_index];
            *head_index += 1;
            let start_edge = edges.partition_point(|edge| edge.0.0 < src_vreg.0);
            for &(edge_src, dst_vreg, byte_offset) in &edges[start_edge..] {
                if edge_src != src_vreg {
                    break;
                }
                if !base_ptr_map.contains_key(dst_vreg.0)
                    && let Some(sum) = base_offset.checked_add(byte_offset)
                {
                    base_ptr_map.insert(dst_vreg.0, (root_vreg, sum));
                    worklist.push((dst_vreg, root_vreg, sum));
                }
            }
        }
    };
    let mut head_index = 0usize;
    drain(&mut worklist, &mut head_index, edges, base_ptr_map);
    // Fallback for any disconnected pure cycle where every node has an incoming edge.
    for &(src_vreg, dst_vreg, _) in edges.iter() {
        if !base_ptr_map.contains_key(dst_vreg.0) && seeded_roots.insert(src_vreg.0) {
            worklist.push((src_vreg, src_vreg, 0));
            drain(&mut worklist, &mut head_index, edges, base_ptr_map);
        }
    }
}

fn propagate_wide_slots_worklist(
    slot_pairs: &mut Vec<(FrameStorageSlotId, FrameStorageSlotId)>,
    wide_slots: &mut FlatSet<FrameStorageSlotId>,
) {
    if wide_slots.is_empty() || slot_pairs.is_empty() {
        return;
    }
    slot_pairs.sort_unstable();
    slot_pairs.dedup();
    let mut worklist: Vec<FrameStorageSlotId> = wide_slots.iter().copied().collect();
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let src_slot = worklist[head_index];
        head_index += 1;
        let start_edge = slot_pairs.partition_point(|&(left, _)| left < src_slot);
        for &(left, right) in &slot_pairs[start_edge..] {
            if left != src_slot {
                break;
            }
            if wide_slots.insert(right) {
                worklist.push(right);
            }
        }
    }
}

#[cfg(test)]
mod ptr_and_slot_bfs_tests {
    use super::*;

    #[test]
    fn frame_base_and_vec256_slot_bfs_propagate_deep_reverse_chains() {
        let slot_a = FrameStorageSlotId::Local(LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        });
        let slot_b = FrameStorageSlotId::Local(LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(2).unwrap(),
        });
        let slot_c = FrameStorageSlotId::Local(LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(3).unwrap(),
        });
        let slot_d = FrameStorageSlotId::Local(LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(4).unwrap(),
        });

        let mut all_frame_ptrs: StampMap<(FrameStorageSlotId, u32)> = StampMap::new();
        all_frame_ptrs.insert(1, (slot_a, 8));
        let mut frame_edges = vec![
            (VirtualRegisterId(3), VirtualRegisterId(4), 16),
            (VirtualRegisterId(2), VirtualRegisterId(3), 0),
            (VirtualRegisterId(1), VirtualRegisterId(2), 8),
        ];
        propagate_frame_ptrs_worklist(
            vec![VirtualRegisterId(1)],
            &mut frame_edges,
            &mut all_frame_ptrs,
        );
        assert_eq!(all_frame_ptrs.get(4), Some(&(slot_a, 32)));

        let mut base_edges = vec![
            (VirtualRegisterId(12), VirtualRegisterId(13), 16),
            (VirtualRegisterId(11), VirtualRegisterId(12), 8),
            (VirtualRegisterId(10), VirtualRegisterId(11), 4),
        ];
        let mut base_map: StampMap<(VirtualRegisterId, u32)> = StampMap::new();
        propagate_base_ptrs_worklist(&mut base_edges, &mut base_map);
        assert_eq!(base_map.get(11), Some(&(VirtualRegisterId(10), 4)));
        assert_eq!(base_map.get(12), Some(&(VirtualRegisterId(10), 12)));
        assert_eq!(base_map.get(13), Some(&(VirtualRegisterId(10), 28)));

        // Undirected slot chain: a -> b -> c <- d (starting from a reaches b, c, d).
        let mut vec256_slots: FlatSet<FrameStorageSlotId> = FlatSet::new();
        vec256_slots.insert(slot_a);
        let mut pairs = vec![
            (slot_a, slot_b),
            (slot_b, slot_a),
            (slot_b, slot_c),
            (slot_c, slot_b),
            (slot_d, slot_c),
            (slot_c, slot_d),
        ];
        propagate_wide_slots_worklist(&mut pairs, &mut vec256_slots);
        assert!(vec256_slots.contains(&slot_a));
        assert!(vec256_slots.contains(&slot_b));
        assert!(vec256_slots.contains(&slot_c));
        assert!(vec256_slots.contains(&slot_d));
    }

    #[test]
    fn coalesce_packed_dest_copies_refuses_aliases_escapes_cross_block_and_case_edges() {
        use selected_instructions::{SelectedCaseDispatchSource, SelectedStructuralCaseEdge};

        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let gpr = env
            .physical()
            .model()
            .classes
            .first()
            .map(|c| c.id)
            .unwrap();
        let key = env.selected_keys().jump;
        let op_use = |idx: u16, reg: u32| SelectedOperand {
            operand: idx,
            virtual_register: VirtualRegisterId(reg),
            access: RegisterOperandAccess::Use,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let op_def = |idx: u16, reg: u32| SelectedOperand {
            operand: idx,
            virtual_register: VirtualRegisterId(reg),
            access: RegisterOperandAccess::Def,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands,
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let slot = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        };
        let b0 = SelectedBlockId(0);
        let b1 = SelectedBlockId(1);
        let sb0 = semantic_vocabulary::BlockId::new(1).unwrap();
        let sb1 = semantic_vocabulary::BlockId::new(2).unwrap();

        let base_insts = || {
            vec![
                mk_inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    vec![op_def(0, 10)],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(64),
                    },
                    vec![op_def(0, 11)],
                ),
                mk_inst(
                    3,
                    SelectedInstructionKind::PackedInterleave4U8x16,
                    vec![op_use(0, 1), op_use(1, 10)],
                ),
                mk_inst(
                    4,
                    SelectedInstructionKind::CopyBytes,
                    vec![op_use(0, 10), op_use(1, 2), op_use(2, 11)],
                ),
            ]
        };

        let jump_term = |id: u32, structural_case: Option<SelectedStructuralCaseEdge>| {
            SelectedTerminator::Jump {
                instruction: mk_inst(id, SelectedInstructionKind::Jump, Vec::new()),
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: b1,
                    source_target: sb1,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case,
                    work: Vec::new(),
                },
            }
        };
        let ret_block = |insts: Vec<SelectedInstruction>| SelectedBlock {
            id: b1,
            origin: SelectedBlockOrigin::Source(sb1),
            instructions: insts,
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(99, SelectedInstructionKind::ReturnUnit, Vec::new()),
                psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            },
        };

        // Positive twin: clean dead temporary slot folds CopyBytes into PackedInterleave4U8x16.
        {
            let mut insts = base_insts();
            let blocks = SelectedBlocks::from(vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(sb0),
                    instructions: insts.clone(),
                    terminator: jump_term(90, None),
                },
                ret_block(Vec::new()),
            ]);
            let mut remapped = Vec::new();
            coalesce_packed_dest_copies(
                &mut insts,
                0,
                &blocks,
                |_| false,
                |_| false,
                |old, new, _| remapped.push((old, new)),
                |_| {},
            );
            assert_eq!(
                remapped,
                vec![(SelectedInstructionId(4), SelectedInstructionId(3))]
            );
            assert_eq!(insts.len(), 3);
            assert_eq!(insts[2].operands[1].virtual_register, VirtualRegisterId(2));
        }

        // Negative twin 6: obligation-bearing CopyBytes must block folding.
        {
            let mut insts = base_insts();
            let blocks = SelectedBlocks::from(vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(sb0),
                    instructions: insts.clone(),
                    terminator: jump_term(90, None),
                },
                ret_block(Vec::new()),
            ]);
            let mut remapped = Vec::new();
            coalesce_packed_dest_copies(
                &mut insts,
                0,
                &blocks,
                |_| false,
                |id| id == SelectedInstructionId(4),
                |old, new, _| remapped.push((old, new)),
                |_| {},
            );
            assert!(
                remapped.is_empty(),
                "obligation-bearing CopyBytes must block folding"
            );
        }

        // Negative twin 7: CopyBytes with UseDef on destination pointer must block folding.
        {
            let mut insts = base_insts();
            insts[3].operands[1].access = RegisterOperandAccess::UseDef;
            let blocks = SelectedBlocks::from(vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(sb0),
                    instructions: insts.clone(),
                    terminator: jump_term(90, None),
                },
                ret_block(Vec::new()),
            ]);
            let mut remapped = Vec::new();
            coalesce_packed_dest_copies(
                &mut insts,
                0,
                &blocks,
                |_| false,
                |_| false,
                |old, new, _| remapped.push((old, new)),
                |_| {},
            );
            assert!(
                remapped.is_empty(),
                "UseDef destination operand on CopyBytes must block folding"
            );
        }

        // Negative twin 1: same-block alias FrameAddress(Local(slot), 0) read after CopyBytes.
        {
            let mut insts = base_insts();
            insts.insert(
                1,
                mk_inst(
                    20,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    vec![op_def(0, 12)],
                ),
            );
            insts.push(mk_inst(
                21,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![op_use(0, 12), op_def(1, 13)],
            ));
            let blocks = SelectedBlocks::from(vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(sb0),
                    instructions: insts.clone(),
                    terminator: jump_term(90, None),
                },
                ret_block(Vec::new()),
            ]);
            let mut remapped = Vec::new();
            coalesce_packed_dest_copies(
                &mut insts,
                0,
                &blocks,
                |_| false,
                |_| false,
                |old, new, _| remapped.push((old, new)),
                |_| {},
            );
            assert!(
                remapped.is_empty(),
                "same-block slot alias read must block folding"
            );
        }

        // Negative twin 2: cross-block Load64 reading tmp_reg in successor block.
        {
            let mut insts = base_insts();
            let blocks = SelectedBlocks::from(vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(sb0),
                    instructions: insts.clone(),
                    terminator: jump_term(90, None),
                },
                ret_block(vec![mk_inst(
                    30,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    vec![op_use(0, 10), op_def(1, 14)],
                )]),
            ]);
            let mut remapped = Vec::new();
            coalesce_packed_dest_copies(
                &mut insts,
                0,
                &blocks,
                |_| false,
                |_| false,
                |old, new, _| remapped.push((old, new)),
                |_| {},
            );
            assert!(
                remapped.is_empty(),
                "cross-block read of tmp_reg must block folding"
            );
        }

        // Negative twin 3: successor structural_case dispatches directly on Local(slot).
        {
            let mut insts = base_insts();
            let case_edge = SelectedStructuralCaseEdge {
                source: SelectedCaseDispatchSource::Local { slot },
                case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                case_tag: 0,
                payloads: Vec::new(),
                cleanup_actions: Vec::new(),
            };
            let blocks = SelectedBlocks::from(vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(sb0),
                    instructions: insts.clone(),
                    terminator: jump_term(90, Some(case_edge)),
                },
                ret_block(Vec::new()),
            ]);
            let mut remapped = Vec::new();
            coalesce_packed_dest_copies(
                &mut insts,
                0,
                &blocks,
                |_| false,
                |_| false,
                |old, new, _| remapped.push((old, new)),
                |_| {},
            );
            assert!(
                remapped.is_empty(),
                "local case dispatch edge must block folding"
            );
        }

        // Negative twin 4: tmp_reg address stored into external memory before PackedInterleave.
        {
            let mut insts = base_insts();
            insts.insert(
                1,
                mk_inst(
                    40,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    vec![op_use(0, 3), op_use(1, 10)],
                ),
            );
            let blocks = SelectedBlocks::from(vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(sb0),
                    instructions: insts.clone(),
                    terminator: jump_term(90, None),
                },
                ret_block(Vec::new()),
            ]);
            let mut remapped = Vec::new();
            coalesce_packed_dest_copies(
                &mut insts,
                0,
                &blocks,
                |_| false,
                |_| false,
                |old, new, _| remapped.push((old, new)),
                |_| {},
            );
            assert!(
                remapped.is_empty(),
                "escaping tmp_reg store before packed op must block folding"
            );
        }

        // Negative twin 5: self-loop / 2-block cycle where `insts[..packed_idx]` loads
        // `slot` written by the previous iteration's PackedInterleave.
        {
            let mut insts = base_insts();
            insts.insert(
                1,
                mk_inst(
                    50,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    vec![op_use(0, 10), op_def(1, 15)],
                ),
            );
            let backedge_block = SelectedBlock {
                id: b1,
                origin: SelectedBlockOrigin::Source(sb1),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: mk_inst(91, SelectedInstructionKind::Jump, Vec::new()),
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: None,
                        block: b0,
                        source_target: sb0,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            };
            let blocks = SelectedBlocks::from(vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(sb0),
                    instructions: insts.clone(),
                    terminator: jump_term(90, None),
                },
                backedge_block,
            ]);
            let mut remapped = Vec::new();
            coalesce_packed_dest_copies(
                &mut insts,
                0,
                &blocks,
                |_| false,
                |_| false,
                |old, new, _| remapped.push((old, new)),
                |_| {},
            );
            assert!(
                remapped.is_empty(),
                "loop-carried read of tmp_reg before packed op must block folding"
            );
        }
    }

    #[test]
    fn coalesce_external_stores_guards_source_redefs_edges_and_work_barriers() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let vec_class = env.constraint(packed_keys.store_128).unwrap().operands[1].class;

        let mk_op = |ordinal, vreg, class, access| SelectedOperand {
            operand: ordinal,
            virtual_register: VirtualRegisterId(vreg),
            class,
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_store8 = |id, base, val, off, provenance| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Store {
                byte_offset: off,
                byte_size: 8,
            },
            constraint: keys.copy_i64,
            operands: vec![
                mk_op(0, base, gpr_class, RegisterOperandAccess::Use),
                mk_op(1, val, gpr_class, RegisterOperandAccess::Use),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance,
        };

        let base = VirtualRegisterId(1);
        let vec_src = VirtualRegisterId(2);
        let store_info = |id: SelectedInstructionId| match id.0 {
            10 => Some(ExtStoreInfo {
                base,
                offset: 0,
                width: 8,
                source: ExtStoreSource::VecSlice(vec_src, 0),
            }),
            12 => Some(ExtStoreInfo {
                base,
                offset: 8,
                width: 8,
                source: ExtStoreSource::VecSlice(vec_src, 8),
            }),
            _ => None,
        };

        let run_case = |mut insts: Vec<SelectedInstruction>, multi_vec: bool| {
            let mut next_inst = 100u32;
            let mut next_vreg = 100u32;
            let mut added_vregs = Vec::new();
            let mut coalesced = Vec::new();
            coalesce_external_stores(
                &mut insts,
                store_info,
                &env,
                &packed_keys,
                vec_class,
                |_| false,
                std::iter::empty(),
                |v| multi_vec && v == vec_src,
                &mut next_inst,
                &mut next_vreg,
                &mut added_vregs,
                |deleted, old_last, new_id| {
                    coalesced.push((deleted.to_vec(), old_last, new_id));
                },
            )
            .unwrap();
            (insts, coalesced)
        };

        // Positive twin: clean intervening pure op coalesces 2x8 VecSlice stores into PackedStore128.
        {
            let pure_mid = SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(7),
                },
                constraint: keys.materialize_i64,
                operands: vec![mk_op(0, 9, gpr_class, RegisterOperandAccess::Def)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            };
            let insts = vec![
                mk_store8(10, 1, 3, 0, SelectedInstructionProvenance::default()),
                pure_mid,
                mk_store8(12, 1, 4, 8, SelectedInstructionProvenance::default()),
            ];
            let (out, coalesced) = run_case(insts, false);
            assert_eq!(coalesced.len(), 1);
            assert!(out.iter().any(|inst| matches!(
                inst.kind,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 }
            )));
        }

        // Negative twin 1: intervening instruction redefines `vec_src` -> must not coalesce.
        {
            let redef_mid = SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::PackedMaterializeZero,
                constraint: packed_keys.materialize_zero,
                operands: vec![mk_op(0, 2, vec_class, RegisterOperandAccess::Def)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            };
            let insts = vec![
                mk_store8(10, 1, 3, 0, SelectedInstructionProvenance::default()),
                redef_mid,
                mk_store8(12, 1, 4, 8, SelectedInstructionProvenance::default()),
            ];
            let (_, coalesced) = run_case(insts, false);
            assert!(
                coalesced.is_empty(),
                "redefining VecSlice source between stores must block 2x8 coalescing"
            );
        }

        // Negative twin 2: unclaimed work settlement on a store must block coalescing.
        {
            let mut bad_work_prov = SelectedInstructionProvenance::default();
            bad_work_prov
                .work
                .push(operation_evidence::provenance::WorkSettlement {
                    site: operation_evidence::provenance::PsiProvenance::Operation(
                        semantic_vocabulary::OperationId::new(1).unwrap(),
                    ),
                    units: 1,
                });
            let insts = vec![
                mk_store8(10, 1, 3, 0, bad_work_prov),
                mk_store8(12, 1, 4, 8, SelectedInstructionProvenance::default()),
            ];
            let (_, coalesced) = run_case(insts, false);
            assert!(
                coalesced.is_empty(),
                "unclaimed work settlement on store must block coalescing"
            );
        }

        // Negative twin 3: work settlement on first store moving across an obligation barrier.
        {
            let op_id = semantic_vocabulary::OperationId::new(1).unwrap();
            let mut work_prov = SelectedInstructionProvenance::default();
            work_prov.operations.push(op_id);
            work_prov
                .work
                .push(operation_evidence::provenance::WorkSettlement {
                    site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                    units: 1,
                });
            let mut oblig_prov = SelectedInstructionProvenance::default();
            oblig_prov
                .obligations
                .push(semantic_vocabulary::ObligationId::new(1).unwrap());
            let barrier_mid = SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(7),
                },
                constraint: keys.materialize_i64,
                operands: vec![mk_op(0, 9, gpr_class, RegisterOperandAccess::Def)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: oblig_prov,
            };
            let insts = vec![
                mk_store8(10, 1, 3, 0, work_prov.clone()),
                barrier_mid,
                mk_store8(12, 1, 4, 8, SelectedInstructionProvenance::default()),
            ];
            let (_, coalesced) = run_case(insts, false);
            assert!(
                coalesced.is_empty(),
                "moving store provenance.work across obligation barrier must block coalescing"
            );

            // Negative twin 4: store with inlined_obligations must block coalescing.
            let mut inlined_obl_prov = SelectedInstructionProvenance::default();
            inlined_obl_prov.push_inlined_obligation(
                semantic_vocabulary::MachineId::new(2).unwrap(),
                semantic_vocabulary::ObligationId::new(1).unwrap(),
            );
            let insts = vec![
                mk_store8(10, 1, 3, 0, inlined_obl_prov.clone()),
                mk_store8(12, 1, 4, 8, SelectedInstructionProvenance::default()),
            ];
            let (_, coalesced) = run_case(insts, false);
            assert!(
                coalesced.is_empty(),
                "store carrying inlined_obligations must block coalescing"
            );

            // Negative twin 5: work moving across an intervening inlined_obligations barrier.
            let inlined_barrier_mid = SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(7),
                },
                constraint: keys.materialize_i64,
                operands: vec![mk_op(0, 9, gpr_class, RegisterOperandAccess::Def)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: inlined_obl_prov,
            };
            let insts = vec![
                mk_store8(10, 1, 3, 0, work_prov),
                inlined_barrier_mid,
                mk_store8(12, 1, 4, 8, SelectedInstructionProvenance::default()),
            ];
            let (_, coalesced) = run_case(insts, false);
            assert!(
                coalesced.is_empty(),
                "moving store provenance.work across inlined_obligations barrier must block coalescing"
            );
        }
    }

    #[test]
    fn coalesce_16byte_vector_copies_guards_escaping_32byte_overlap_and_batched_aliasing() {
        let env = register_environment::baseline_target_register_environment(
            target::NativeTarget::linux_x64(),
        )
        .unwrap();
        let keys = env.selected_keys();
        let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
        let vec256_keys = keys.packed_load_256.zip(keys.packed_store_256);
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let vec128_class = env.constraint(packed_keys.load_128).unwrap().operands[1].class;
        let vec256_class = vec256_keys
            .and_then(|(load256, _)| env.constraint(load256))
            .map(|row| row.operands[1].class);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let slot_a = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        };
        let slot_b = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(2).unwrap(),
        };
        let slot_256 = LocalStorageSlotId::Boundary {
            operation: semantic_vocabulary::OperationId::new(3).unwrap(),
        };

        let mk_op = |ordinal, vreg, class, access| SelectedOperand {
            operand: ordinal,
            virtual_register: VirtualRegisterId(vreg),
            class,
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id, kind, constraint, operands| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands,
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        };
        let mk_load64 = |id, ptr, dst, off| {
            mk_inst(
                id,
                SelectedInstructionKind::Load64 { byte_offset: off },
                keys.load64.unwrap(),
                vec![
                    mk_op(0, ptr, gpr_class, RegisterOperandAccess::Use),
                    mk_op(1, dst, gpr_class, RegisterOperandAccess::Def),
                ],
            )
        };
        let mk_store8 = |id, ptr, val, off| {
            mk_inst(
                id,
                SelectedInstructionKind::Store {
                    byte_offset: off,
                    byte_size: 8,
                },
                keys.copy_i64,
                vec![
                    mk_op(0, ptr, gpr_class, RegisterOperandAccess::Use),
                    mk_op(1, val, gpr_class, RegisterOperandAccess::Use),
                ],
            )
        };
        let build_func =
            |insts: Vec<SelectedInstruction>, extra_vregs: Vec<VirtualRegister>| SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: target_vocabulary::TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![
                        selected_instructions::SelectedLocalStorageSlot {
                            id: slot_a,
                            byte_size: 32,
                            alignment: 16,
                        },
                        selected_instructions::SelectedLocalStorageSlot {
                            id: slot_b,
                            byte_size: 32,
                            alignment: 16,
                        },
                        selected_instructions::SelectedLocalStorageSlot {
                            id: slot_256,
                            byte_size: 64,
                            alignment: 32,
                        },
                    ],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    virtual_registers: extra_vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(
                        semantic_vocabulary::BlockId::new(1).unwrap(),
                    ),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            99,
                            SelectedInstructionKind::ReturnUnit,
                            keys.return_unit,
                            vec![],
                        ),
                        psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    },
                }]),
            };
        let mk_vreg = |id, class, origin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let entry_vreg = |id: u32, class| {
            mk_vreg(
                id,
                class,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: id as usize,
                    source_value: semantic_vocabulary::ValueId::new(u64::from(id.max(1))).unwrap(),
                },
            )
        };
        let frame_addr_key = keys.frame_address.unwrap();

        // Case 1 (Negative twin): escaping 32-byte local slot copied to external pointer
        // via interleaved Load64/Store(8) can partially overlap (`ext == &slot_a + 8`) -> MUST NOT coalesce.
        {
            let insts = vec![
                mk_inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_a),
                        byte_offset: 0,
                    },
                    frame_addr_key,
                    vec![mk_op(0, 10, gpr_class, RegisterOperandAccess::Def)],
                ),
                // Seed slot_a as vector-typed.
                mk_inst(
                    2,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    packed_keys.store_128,
                    vec![
                        mk_op(0, 10, gpr_class, RegisterOperandAccess::Use),
                        mk_op(1, 20, vec128_class, RegisterOperandAccess::Use),
                    ],
                ),
                mk_load64(3, 10, 11, 0),
                mk_store8(4, 1, 11, 0),
                mk_load64(5, 10, 12, 8),
                mk_store8(6, 1, 12, 8),
            ];
            let mut func = build_func(
                insts,
                vec![
                    entry_vreg(1, gpr_class),
                    entry_vreg(20, vec128_class),
                    mk_vreg(
                        10,
                        gpr_class,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        11,
                        gpr_class,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 1,
                        },
                    ),
                    mk_vreg(
                        12,
                        gpr_class,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(5),
                            operand: 1,
                        },
                    ),
                ],
            );
            let changed = coalesce_16byte_vector_copies(
                &mut func,
                &env,
                &packed_keys,
                vec256_keys,
                vec128_class,
                |_| Some(32),
                |_| false, // escaping!
                |_| false,
            )
            .unwrap();
            assert!(
                !changed,
                "interleaved copy from escaping 32-byte local slot to external ptr must not coalesce"
            );
        }

        // Case 2 (Positive twin): same escaping 32-byte local slot with loads_before_stores DOES coalesce.
        {
            let insts = vec![
                mk_inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_a),
                        byte_offset: 0,
                    },
                    frame_addr_key,
                    vec![mk_op(0, 10, gpr_class, RegisterOperandAccess::Def)],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    packed_keys.store_128,
                    vec![
                        mk_op(0, 10, gpr_class, RegisterOperandAccess::Use),
                        mk_op(1, 20, vec128_class, RegisterOperandAccess::Use),
                    ],
                ),
                mk_load64(3, 10, 11, 0),
                mk_load64(5, 10, 12, 8),
                mk_store8(4, 1, 11, 0),
                mk_store8(6, 1, 12, 8),
            ];
            let mut func = build_func(
                insts,
                vec![
                    entry_vreg(1, gpr_class),
                    entry_vreg(20, vec128_class),
                    mk_vreg(
                        10,
                        gpr_class,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        11,
                        gpr_class,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 1,
                        },
                    ),
                    mk_vreg(
                        12,
                        gpr_class,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(5),
                            operand: 1,
                        },
                    ),
                ],
            );
            let changed = coalesce_16byte_vector_copies(
                &mut func,
                &env,
                &packed_keys,
                vec256_keys,
                vec128_class,
                |_| Some(32),
                |_| false,
                |_| false,
            )
            .unwrap();
            assert!(
                changed,
                "loads-before-stores copy from escaping 32-byte slot must still coalesce"
            );
        }

        // Case 2b (Negative twins): inlined_obligations or obligation-bearing SelectedMemoryAccess
        // on a Load64 half must block 16-byte vector copy coalescing.
        for use_mem_access_obligation in [false, true] {
            let mut load_hi = mk_load64(5, 10, 12, 8);
            if !use_mem_access_obligation {
                load_hi.provenance.push_inlined_obligation(
                    semantic_vocabulary::MachineId::new(2).unwrap(),
                    semantic_vocabulary::ObligationId::new(1).unwrap(),
                );
            }
            let insts = vec![
                mk_inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_a),
                        byte_offset: 0,
                    },
                    frame_addr_key,
                    vec![mk_op(0, 10, gpr_class, RegisterOperandAccess::Def)],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    packed_keys.store_128,
                    vec![
                        mk_op(0, 10, gpr_class, RegisterOperandAccess::Use),
                        mk_op(1, 20, vec128_class, RegisterOperandAccess::Use),
                    ],
                ),
                mk_load64(3, 10, 11, 0),
                load_hi,
                mk_store8(4, 1, 11, 0),
                mk_store8(6, 1, 12, 8),
            ];
            let mut func = build_func(
                insts,
                vec![
                    entry_vreg(1, gpr_class),
                    entry_vreg(20, vec128_class),
                    mk_vreg(
                        10,
                        gpr_class,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        11,
                        gpr_class,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 1,
                        },
                    ),
                    mk_vreg(
                        12,
                        gpr_class,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(5),
                            operand: 1,
                        },
                    ),
                ],
            );
            if use_mem_access_obligation {
                std::sync::Arc::make_mut(&mut func.contracts)
                    .memory_accesses
                    .push(selected_instructions::SelectedMemoryAccess {
                        instruction: SelectedInstructionId(5),
                        origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(
                            semantic_vocabulary::OperationId::new(1).unwrap(),
                        ),
                        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                        byte_offset: 8,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::ReadByteSpan {
                            length: semantic_vocabulary::ValueId::new(1).unwrap(),
                            obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                            accepted_fact:
                                optimization_core::AcceptedObligationFactIdentity::from_bytes(
                                    [1; 32],
                                ),
                        },
                    });
            }
            let changed = coalesce_16byte_vector_copies(
                &mut func,
                &env,
                &packed_keys,
                vec256_keys,
                vec128_class,
                |_| Some(32),
                |_| true,
                |_| false,
            )
            .unwrap();
            assert!(
                !changed,
                "inlined or memory_access obligations on Load64 must block 16-byte copy coalescing"
            );
        }

        if let (Some((load256_key, store256_key)), Some(v256_class)) = (vec256_keys, vec256_class) {
            // Case 3 (Negative twin): `allow_batched_256` active due to an unrelated vec256 slot,
            // with an aliasing CopyHalf Store(slot_b, 0) sitting between Q_A.lo.store and Q_A.hi.store.
            {
                let insts = vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        frame_addr_key,
                        vec![mk_op(0, 10, gpr_class, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot_b),
                            byte_offset: 0,
                        },
                        frame_addr_key,
                        vec![mk_op(0, 11, gpr_class, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot_256),
                            byte_offset: 0,
                        },
                        frame_addr_key,
                        vec![mk_op(0, 12, gpr_class, RegisterOperandAccess::Def)],
                    ),
                    // Seed slot_256 as vec256 and slot_a as vec128.
                    mk_inst(
                        4,
                        SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                        store256_key,
                        vec![
                            mk_op(0, 12, gpr_class, RegisterOperandAccess::Use),
                            mk_op(1, 21, v256_class, RegisterOperandAccess::Use),
                        ],
                    ),
                    mk_inst(
                        5,
                        SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                        packed_keys.store_128,
                        vec![
                            mk_op(0, 10, gpr_class, RegisterOperandAccess::Use),
                            mk_op(1, 20, vec128_class, RegisterOperandAccess::Use),
                        ],
                    ),
                    // Q_A.lo: slot_a[0..8] -> slot_b[0..8]
                    mk_load64(10, 10, 30, 0),
                    mk_store8(11, 11, 30, 0),
                    // Intervening CopyHalf overwriting slot_b[0..8]!
                    mk_load64(12, 1, 31, 0),
                    mk_store8(13, 11, 31, 0),
                    // Q_A.hi: slot_a[8..16] -> slot_b[8..16]
                    mk_load64(14, 10, 32, 8),
                    mk_store8(15, 11, 32, 8),
                ];
                let mut func = build_func(
                    insts,
                    vec![
                        entry_vreg(1, gpr_class),
                        entry_vreg(20, vec128_class),
                        entry_vreg(21, v256_class),
                        mk_vreg(
                            10,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                        ),
                        mk_vreg(
                            11,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 0,
                            },
                        ),
                        mk_vreg(
                            12,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(3),
                                operand: 0,
                            },
                        ),
                        mk_vreg(
                            30,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(10),
                                operand: 1,
                            },
                        ),
                        mk_vreg(
                            31,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(12),
                                operand: 1,
                            },
                        ),
                        mk_vreg(
                            32,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(14),
                                operand: 1,
                            },
                        ),
                    ],
                );
                let changed = coalesce_16byte_vector_copies(
                    &mut func,
                    &env,
                    &packed_keys,
                    Some((load256_key, store256_key)),
                    vec128_class,
                    |_| Some(32),
                    |_| true,
                    |_| false,
                )
                .unwrap();
                assert!(
                    !changed,
                    "intervening aliasing CopyHalf store must block quad coalescing under batched 256 mode"
                );
            }

            // Case 4 (Negative twin): 32-byte self-overlapping copy slot_256[0..32] -> slot_256[16..48]
            // executed as two sequential 16-byte copies MUST NOT fuse into PackedLoad256 + PackedStore256.
            {
                let insts = vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot_256),
                            byte_offset: 0,
                        },
                        frame_addr_key,
                        vec![mk_op(0, 12, gpr_class, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                        store256_key,
                        vec![
                            mk_op(0, 12, gpr_class, RegisterOperandAccess::Use),
                            mk_op(1, 21, v256_class, RegisterOperandAccess::Use),
                        ],
                    ),
                    // q0: [0..16] -> [16..32]
                    mk_load64(10, 12, 30, 0),
                    mk_load64(11, 12, 31, 8),
                    mk_store8(12, 12, 30, 16),
                    mk_store8(13, 12, 31, 24),
                    // q1: [16..32] -> [32..48] (reads bytes written by q0!)
                    mk_load64(14, 12, 32, 16),
                    mk_load64(15, 12, 33, 24),
                    mk_store8(16, 12, 32, 32),
                    mk_store8(17, 12, 33, 40),
                ];
                let mut func = build_func(
                    insts,
                    vec![
                        entry_vreg(21, v256_class),
                        mk_vreg(
                            12,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                        ),
                        mk_vreg(
                            30,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(10),
                                operand: 1,
                            },
                        ),
                        mk_vreg(
                            31,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(11),
                                operand: 1,
                            },
                        ),
                        mk_vreg(
                            32,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(14),
                                operand: 1,
                            },
                        ),
                        mk_vreg(
                            33,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(15),
                                operand: 1,
                            },
                        ),
                    ],
                );
                let changed = coalesce_16byte_vector_copies(
                    &mut func,
                    &env,
                    &packed_keys,
                    Some((load256_key, store256_key)),
                    vec128_class,
                    |s| Some(if s == slot_256 { 64 } else { 32 }),
                    |_| true,
                    |_| false,
                )
                .unwrap();
                assert!(
                    !changed,
                    "overlapping 32-byte copy [0..32] -> [16..48] must not fuse into PackedLoad256 + PackedStore256"
                );
            }

            // Case 5 (Positive twin): disjoint 32-byte copy slot_256[0..32] -> slot_a[0..32]
            // executed as batched Load64s + Store(8)s DOES fuse into PackedLoad256 + PackedStore256.
            for (seed, key) in [
                (
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    store256_key,
                ),
                (
                    SelectedInstructionKind::PackedStore512 { byte_offset: 0 },
                    keys.packed_store_512.unwrap(),
                ),
                (
                    SelectedInstructionKind::PackedLoad512 { byte_offset: 0 },
                    keys.packed_load_512.unwrap(),
                ),
            ] {
                let value = &env.constraint(key).unwrap().operands[1];
                let insts = vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot_256),
                            byte_offset: 0,
                        },
                        frame_addr_key,
                        vec![mk_op(0, 12, gpr_class, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        frame_addr_key,
                        vec![mk_op(0, 10, gpr_class, RegisterOperandAccess::Def)],
                    ),
                    mk_inst(
                        3,
                        seed,
                        key,
                        vec![
                            mk_op(0, 12, gpr_class, RegisterOperandAccess::Use),
                            mk_op(1, 21, value.class, value.access),
                        ],
                    ),
                    mk_load64(10, 12, 30, 0),
                    mk_load64(11, 12, 31, 8),
                    mk_load64(12, 12, 32, 16),
                    mk_load64(13, 12, 33, 24),
                    mk_store8(14, 10, 30, 0),
                    mk_store8(15, 10, 31, 8),
                    mk_store8(16, 10, 32, 16),
                    mk_store8(17, 10, 33, 24),
                ];
                let mut func = build_func(
                    insts,
                    vec![
                        entry_vreg(21, value.class),
                        mk_vreg(
                            12,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                        ),
                        mk_vreg(
                            10,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(2),
                                operand: 0,
                            },
                        ),
                        mk_vreg(
                            30,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(10),
                                operand: 1,
                            },
                        ),
                        mk_vreg(
                            31,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(11),
                                operand: 1,
                            },
                        ),
                        mk_vreg(
                            32,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(12),
                                operand: 1,
                            },
                        ),
                        mk_vreg(
                            33,
                            gpr_class,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(13),
                                operand: 1,
                            },
                        ),
                    ],
                );
                let changed = coalesce_16byte_vector_copies(
                    &mut func,
                    &env,
                    &packed_keys,
                    Some((load256_key, store256_key)),
                    vec128_class,
                    |s| Some(if s == slot_256 { 64 } else { 32 }),
                    |_| true,
                    |_| false,
                )
                .unwrap();
                assert!(
                    changed,
                    "disjoint batched 32-byte copy must fuse into PackedLoad256 + PackedStore256"
                );
                assert!(func.blocks[0].instructions.iter().any(|inst| matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 }
                )));
                assert!(func.blocks[0].instructions.iter().any(|inst| matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 }
                )));
            }
        }
    }

    #[test]
    fn fast_exit_gates_for_external_stores_and_vector_copies() {
        assert!(can_skip_external_store_coalescing(0, 0));
        assert!(can_skip_external_store_coalescing(1, 3));
        assert!(!can_skip_external_store_coalescing(2, 0));
        assert!(!can_skip_external_store_coalescing(0, 4));
        assert!(!can_skip_external_store_coalescing(2, 4));
    }

    #[test]
    fn coalesce_packed_dest_copies_refuses_constrained_copy_bytes_and_early_clobber_dest() {
        use register_model::{
            RegisterClassId, RegisterConstraintKey, RegisterOperandAccess, RegisterUnitId,
            RegisterViewId,
        };
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
            SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
            SelectedInstructionProvenance, SelectedOperand, SelectedTerminator,
        };
        use semantic_vocabulary::{BlockId, EdgeId, IntegerValue, OperationId, PlaceId};

        let op = |index: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
            operand: index,
            virtual_register: VirtualRegisterId(reg),
            access,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };

        #[derive(Clone, Copy)]
        enum Mutation {
            Clean,
            DestEarlyClobber,
            CopyImplicitUse,
            CopyFixedView,
            CopyExtraUseOperand,
        }

        let run = |mutation: Mutation| {
            let mut packed_ops = vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ];
            if matches!(mutation, Mutation::DestEarlyClobber) {
                packed_ops[1].early_clobber = true;
            }
            let mut copy_ops = vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
                op(2, 3, RegisterOperandAccess::Use),
                op(
                    3,
                    4,
                    if matches!(mutation, Mutation::CopyExtraUseOperand) {
                        RegisterOperandAccess::Use
                    } else {
                        RegisterOperandAccess::Def
                    },
                ),
            ];
            if matches!(mutation, Mutation::CopyFixedView) {
                copy_ops[0].fixed_view = Some(RegisterViewId(0));
            }
            let copy_implicit_uses = if matches!(mutation, Mutation::CopyImplicitUse) {
                vec![RegisterUnitId(0)]
            } else {
                Vec::new()
            };
            let mut insts = vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    constraint: RegisterConstraintKey::instruction(0),
                    operands: vec![op(0, 2, RegisterOperandAccess::Def)],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(48),
                    },
                    constraint: RegisterConstraintKey::instruction(1),
                    operands: vec![op(0, 3, RegisterOperandAccess::Def)],
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::PackedDeinterleave3U8x16,
                    constraint: RegisterConstraintKey::instruction(2),
                    operands: packed_ops,
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::CopyBytes,
                    constraint: RegisterConstraintKey::instruction(3),
                    operands: copy_ops,
                    implicit_uses: copy_implicit_uses,
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ];
            let all_blocks = SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: insts.clone(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: RegisterConstraintKey::instruction(4),
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]);
            let mut remapped = false;
            coalesce_packed_dest_copies(
                &mut insts,
                0,
                &all_blocks,
                |_| false,
                |_| false,
                |_, _, _| remapped = true,
                |_| {},
            );
            remapped
        };

        assert!(
            run(Mutation::Clean),
            "unconstrained PackedDeinterleave3U8x16 + CopyBytes should coalesce"
        );
        assert!(
            !run(Mutation::DestEarlyClobber),
            "early-clobber destination operand must block packed dest coalescing"
        );
        assert!(
            !run(Mutation::CopyImplicitUse),
            "CopyBytes with implicit_uses must block packed dest coalescing"
        );
        assert!(
            !run(Mutation::CopyFixedView),
            "CopyBytes with fixed_view must block packed dest coalescing"
        );
        assert!(
            !run(Mutation::CopyExtraUseOperand),
            "CopyBytes with extra Use operand must block packed dest coalescing"
        );
    }
}
