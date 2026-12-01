use super::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn coalesce_external_stores(
    insts: &mut Vec<SelectedInstruction>,
    ext_store8_info: &mut HashMap<SelectedInstructionId, ExtStore8Info>,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    local_slots: &HashSet<LocalStorageSlotId>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    added_vregs: &mut Vec<VirtualRegister>,
    mem_remap: &mut HashMap<SelectedInstructionId, Vec<(bool, SelectedInstructionId)>>,
    mem_delete: &mut HashSet<SelectedInstructionId>,
) -> Result<(), StructuralRewriteError> {
    let block_local_ptrs = collect_block_local_ptrs(insts, local_slots, multi_def_vregs);
    let mut last_zero_store: Option<(usize, VirtualRegisterId)> = None;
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
        if !is_pure_provenance(&insts[i].provenance) {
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
                    (ExtStore8Source::Zero, ExtStore8Source::Zero) => Some(None),
                    (ExtStore8Source::VecLow8(v1), ExtStore8Source::VecHigh8(v2))
                        if v1 == v2 && info1.offset.saturating_add(8) == info2.offset =>
                    {
                        Some(Some(v1))
                    }
                    (ExtStore8Source::VecHigh8(v1), ExtStore8Source::VecLow8(v2))
                        if v1 == v2 && info2.offset.saturating_add(8) == info1.offset =>
                    {
                        Some(Some(v1))
                    }
                    _ => None,
                };
                if let Some(vec_opt) = compatible
                    && is_pure_provenance(&mid.provenance)
                {
                    match_idx = Some((j, info1.offset.min(info2.offset), vec_opt));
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

        if let Some((j, low_off, vec_opt)) = match_idx {
            let old1 = insts[i].id;
            removed[i] = true;
            let store_vreg = match vec_opt {
                Some(v) => v,
                None => {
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
            };
            let coalesced_id = SelectedInstructionId(*next_inst_id);
            *next_inst_id += 1;
            let store_row = constraint_row(environment, packed_keys.store_128)?;

            let old2 = insts[j].id;
            let prov = insts[j].provenance.clone();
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
            mem_remap
                .entry(old2)
                .or_default()
                .push((false, coalesced_id));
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

/// Whether any of `later` may read `slot`'s memory. A load whose flush is
/// elided leaves its destination register without the slot's bytes, so a copy
/// of it stored to another local slot leaves that slot's memory stale too; the
/// elision is sound only while nothing reads that slot's memory afterwards.
/// Writing through a pointer and deriving a pointer are not reads; every other
/// use of a pointer into the slot counts as one.
pub(super) fn slot_read_later(
    later: &[SelectedInstruction],
    block_local_ptrs: &HashMap<VirtualRegisterId, PtrOrigin>,
    slot: LocalStorageSlotId,
) -> bool {
    later.iter().any(|inst| {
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
        SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(s),
            ..
        } => local_slots.contains(s),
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
        | SelectedInstructionKind::WrappingMultiplyI64
        | SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::WrappingSubtractI64
        | SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::ExactAddI64Immediate { .. }
        | SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::ExactSubtractI64Immediate { .. } => Some(true),
        SelectedInstructionKind::PackedMaterializeZero
        | SelectedInstructionKind::PackedFromGpr64ZeroExtend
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
        | SelectedInstructionKind::PackedAddU32x4Reg
        | SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg
        | SelectedInstructionKind::PackedBitXorU64x2Reg
        | SelectedInstructionKind::PackedClmulStepU64x2Reg
        | SelectedInstructionKind::PackedClmulXorU64x2Reg
        | SelectedInstructionKind::PackedAddF32x4Reg
        | SelectedInstructionKind::PackedSubF32x4Reg
        | SelectedInstructionKind::PackedMulF32x4Reg
        | SelectedInstructionKind::PackedFmaF32x4Reg => Some(false),
        _ => None,
    }
}

/// The byte window a load or store reaches through its pointer operand
/// (operand 0): whether it writes, its offset from the pointer and its width.
pub(super) fn pointer_access(kind: &SelectedInstructionKind) -> Option<(bool, u32, usize)> {
    Some(match *kind {
        SelectedInstructionKind::Load8 { byte_offset } => (false, byte_offset, 1),
        SelectedInstructionKind::Load16 { byte_offset } => (false, byte_offset, 2),
        SelectedInstructionKind::Load32 { byte_offset } => (false, byte_offset, 4),
        SelectedInstructionKind::Load64 { byte_offset } => (false, byte_offset, 8),
        SelectedInstructionKind::PackedLoad128 { byte_offset } => (false, byte_offset, 16),
        SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset } => (false, byte_offset, 8),
        SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset } => (false, byte_offset, 4),
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } => (true, byte_offset, byte_size as usize),
        SelectedInstructionKind::PackedStore128 { byte_offset } => (true, byte_offset, 16),
        SelectedInstructionKind::PackedStore64 { byte_offset } => (true, byte_offset, 8),
        SelectedInstructionKind::PackedStore32 { byte_offset } => (true, byte_offset, 4),
        _ => return None,
    })
}
