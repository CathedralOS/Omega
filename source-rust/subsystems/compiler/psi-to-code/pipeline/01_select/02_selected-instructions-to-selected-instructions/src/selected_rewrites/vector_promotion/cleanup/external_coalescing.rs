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
        if !inst.provenance.obligations.is_empty() {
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
                            if v1 == v2 && info1.offset.checked_add(8) == Some(info2.offset) =>
                        {
                            Some(CoalescedVecSource::Existing(v1))
                        }
                        (ExtStoreSource::VecSlice(v1, 8), ExtStoreSource::VecSlice(v2, 0))
                            if v1 == v2 && info2.offset.checked_add(8) == Some(info1.offset) =>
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
                    || is_multi_def(info1.base)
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
                || !insts[i].provenance.obligations.is_empty()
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
        #[allow(clippy::wildcard_enum_match_arm)]
        // Targeted packed-interleave/deinterleave copy elision; unmatched instructions are skipped unchanged.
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
                        | SelectedInstructionKind::PackedLoad256 { .. }
                        | SelectedInstructionKind::PackedStore256 { .. }
                ) || packed_op_spec(&inst.kind).is_some()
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
    if !function_has_16byte_vector_copy_candidate(function) {
        return Ok(false);
    }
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
    //    and packed loads/stores. Exclude slots touched by 256-bit vector ops
    //    so `vec256_promotion` retains full ownership of 32-byte VECTOR256 slots.
    let mut vec256_slots: FlatSet<FrameStorageSlotId> = FlatSet::new();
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
                    {
                        add_vec_range(
                            &mut vector_ranges,
                            slot,
                            base_off.saturating_add(byte_offset),
                            16,
                        );
                    }
                }
                SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset }
                | SelectedInstructionKind::PackedStore64 { byte_offset } => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, base_off)) = all_frame_ptrs.get(op0.virtual_register.0)
                    {
                        add_vec_range(
                            &mut vector_ranges,
                            slot,
                            base_off.saturating_add(byte_offset),
                            8,
                        );
                    }
                }
                SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset }
                | SelectedInstructionKind::PackedStore32 { byte_offset } => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, base_off)) = all_frame_ptrs.get(op0.virtual_register.0)
                    {
                        add_vec_range(
                            &mut vector_ranges,
                            slot,
                            base_off.saturating_add(byte_offset),
                            4,
                        );
                    }
                }
                SelectedInstructionKind::PackedLoad128Frame { slot, byte_offset }
                | SelectedInstructionKind::PackedStore128Frame { slot, byte_offset } => {
                    add_vec_range(&mut vector_ranges, slot, byte_offset, 16);
                }
                SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedStore256 { .. } => {
                    if let Some(op0) = inst.operands.first()
                        && let Some(&(slot, _)) = all_frame_ptrs.get(op0.virtual_register.0)
                    {
                        vec256_slots.insert(slot);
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
                || !store.provenance.obligations.is_empty()
                || has_fixed_or_tied(store)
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
                    && half_inst_ids.contains(cand.id.0);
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
                        is_non_escaping_slot(s)
                            || loads_before_stores
                            || (o1 == 0 && slot_size_of(s) == Some(16))
                            || (o1.is_multiple_of(16) && slot_size_of(s) == Some(32))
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
                        && half_inst_ids.contains(mid.id.0);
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
        propagate_vec256_slots_worklist(&mut slot_pairs, &mut vec256_slots);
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

fn propagate_vec256_slots_worklist(
    slot_pairs: &mut Vec<(FrameStorageSlotId, FrameStorageSlotId)>,
    vec256_slots: &mut FlatSet<FrameStorageSlotId>,
) {
    if vec256_slots.is_empty() || slot_pairs.is_empty() {
        return;
    }
    slot_pairs.sort_unstable();
    slot_pairs.dedup();
    let mut worklist: Vec<FrameStorageSlotId> = vec256_slots.iter().copied().collect();
    let mut head_index = 0usize;
    while head_index < worklist.len() {
        let src_slot = worklist[head_index];
        head_index += 1;
        let start_edge = slot_pairs.partition_point(|&(left, _)| left < src_slot);
        for &(left, right) in &slot_pairs[start_edge..] {
            if left != src_slot {
                break;
            }
            if vec256_slots.insert(right) {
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
        propagate_vec256_slots_worklist(&mut pairs, &mut vec256_slots);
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
                |old, new, _| remapped.push((old, new)),
                |_| {},
            );
            assert!(
                remapped.is_empty(),
                "escaping tmp_reg store before packed op must block folding"
            );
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
}
