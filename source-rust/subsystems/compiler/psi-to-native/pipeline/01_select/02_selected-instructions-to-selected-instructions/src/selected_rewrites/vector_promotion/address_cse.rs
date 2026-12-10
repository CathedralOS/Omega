/*
  AArch64 large-offset page splitting and call-free same-block CSE for
  `AddressOffset` and `MaterializeI64`.

  1. On AArch64, `AddressOffset { byte_offset: hi + lo }` (with `hi >= 0x1000`
     and `0 < lo <= 0xFFF`) lowers to two `add` instructions (`lsl #12` + low
     12-bit add). When every use of that pointer is a scalar `Load{8,16,32,64}`
     or `Store(1|2|4|8)` sharing the same 4 KiB page `hi` with an aligned low
     offset `lo`, splitting the offset in place to `AddressOffset { byte_offset: hi }`
     plus `[base, #lo]` eliminates the low `add` instruction and exposes a
     shared page base across adjacent struct fields (for example `0x18000`,
     `0x18008`, `0x18010`).
  2. Within each call-free segment of a basic block, identical pure
     `AddressOffset(base, off)` and `MaterializeI64(value)` definitions whose
     duplicate result is used only in that block (and not in edge bindings)
     reuse the earlier register and transfer any `work`/`edges` provenance to
     the surviving definition.
*/

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterOperandAccess};
use selected_instructions::compaction::{EdgeRegister, successor_registers};
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{IntegerValue, ScalarType};

use super::block_promotion::is_call_like_inst;
use super::cleanup::merge_provenance_into;

const MAX_MAT_CSE_DISTANCE: usize = 32;
const MAX_ADDR_CSE_DISTANCE: usize = 64;

const fn origin_instruction(origin: VirtualRegisterOrigin) -> Option<SelectedInstructionId> {
    match origin {
        VirtualRegisterOrigin::InstructionScratch { instruction, .. }
        | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => Some(instruction),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => None,
    }
}

struct ProtectedSets {
    foreign_ops: Vec<semantic_vocabulary::OperationId>,
    structural_obs_insts: Vec<SelectedInstructionId>,
    abi_transport_vregs: Vec<VirtualRegisterId>,
    is_multi_def: Vec<bool>,
    max_vreg: usize,
}

impl ProtectedSets {
    #[inline]
    fn is_multi_def(&self, v: VirtualRegisterId) -> bool {
        self.is_multi_def
            .get(v.0 as usize)
            .copied()
            .unwrap_or(false)
    }
}

fn collect_protected_sets(function: &SelectedFunction) -> ProtectedSets {
    let foreign_ops = super::cleanup::collect_protected_foreign_ops(function);

    let max_vreg = function
        .virtual_registers
        .iter()
        .map(|r| r.id.0 as usize)
        .max()
        .unwrap_or(0);

    let mut def_counts: Vec<u8> = vec![0; max_vreg + 1];
    let mut structural_obs_insts: Vec<SelectedInstructionId> = Vec::new();
    for r in &function.virtual_registers {
        match r.origin {
            VirtualRegisterOrigin::StructuralObservation { instruction, .. } => {
                structural_obs_insts.push(instruction);
            }
            VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. } => {
                let idx = r.id.0 as usize;
                def_counts[idx] = def_counts[idx].saturating_add(1);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => {}
        }
    }
    structural_obs_insts.sort_unstable();
    structural_obs_insts.dedup();

    let mut protected_foreign_places: Vec<semantic_vocabulary::PlaceId> = function
        .normalized_foreign_calls
        .iter()
        .filter_map(|call| call.call.result.structural_home().map(|home| home.place()))
        .collect();
    protected_foreign_places.sort_unstable();
    protected_foreign_places.dedup();

    let mut abi_transport_vregs: Vec<VirtualRegisterId> = if protected_foreign_places.is_empty() {
        Vec::new()
    } else {
        function
            .virtual_registers
            .iter()
            .filter_map(|r| match r.origin {
                VirtualRegisterOrigin::AbiTransport { place, .. }
                    if protected_foreign_places.binary_search(&place).is_ok() =>
                {
                    Some(r.id)
                }
                VirtualRegisterOrigin::ActivationOwner
                | VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::BlockParameter { .. }
                | VirtualRegisterOrigin::InstructionScratch { .. }
                | VirtualRegisterOrigin::StructuralObservation { .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                | VirtualRegisterOrigin::SpillAddress { .. }
                | VirtualRegisterOrigin::AbiTransport { .. }
                | VirtualRegisterOrigin::InstructionResult { .. } => None,
            })
            .collect()
    };
    abi_transport_vregs.sort_unstable();
    abi_transport_vregs.dedup();

    for block in &function.blocks {
        for inst in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    let idx = op.virtual_register.0 as usize;
                    if idx >= def_counts.len() {
                        def_counts.resize(idx + 1, 0);
                    }
                    def_counts[idx] = def_counts[idx].saturating_add(1);
                }
            }
        }
    }
    let is_multi_def: Vec<bool> = def_counts.into_iter().map(|c| c > 1).collect();

    ProtectedSets {
        foreign_ops,
        structural_obs_insts,
        abi_transport_vregs,
        is_multi_def,
        max_vreg,
    }
}

fn is_inst_unprotected(inst: &SelectedInstruction, protected: &ProtectedSets) -> bool {
    if !inst.provenance.obligations.is_empty()
        || !inst.implicit_defs.is_empty()
        || !inst.clobbers.is_empty()
        || (!protected.structural_obs_insts.is_empty()
            && protected
                .structural_obs_insts
                .binary_search(&inst.id)
                .is_ok())
    {
        return false;
    }
    if !protected.foreign_ops.is_empty()
        && inst
            .provenance
            .operations
            .iter()
            .any(|op| protected.foreign_ops.binary_search(op).is_ok())
    {
        return false;
    }
    let check_abi = !protected.abi_transport_vregs.is_empty();
    inst.operands.iter().all(|op| {
        op.fixed_view.is_none()
            && op.tied_to.is_none()
            && (!check_abi
                || protected
                    .abi_transport_vregs
                    .binary_search(&op.virtual_register)
                    .is_err())
    })
}

const fn scalar_mem_spec(kind: SelectedInstructionKind) -> Option<(u32, u32)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted scalar memory-op recognizer; other kinds return None.
    match kind {
        SelectedInstructionKind::Load8 { byte_offset } => Some((byte_offset, 1)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((byte_offset, 2)),
        SelectedInstructionKind::Load32 { byte_offset } => Some((byte_offset, 4)),
        SelectedInstructionKind::Load64 { byte_offset } => Some((byte_offset, 8)),
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } if matches!(byte_size, 1 | 2 | 4 | 8) => Some((byte_offset, byte_size as u32)),
        _ => None,
    }
}

const fn set_scalar_mem_offset(
    kind: SelectedInstructionKind,
    new_offset: u32,
) -> SelectedInstructionKind {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted scalar memory-op offset update; unmatched kinds return unchanged.
    match kind {
        SelectedInstructionKind::Load8 { .. } => SelectedInstructionKind::Load8 {
            byte_offset: new_offset,
        },
        SelectedInstructionKind::Load16 { .. } => SelectedInstructionKind::Load16 {
            byte_offset: new_offset,
        },
        SelectedInstructionKind::Load32 { .. } => SelectedInstructionKind::Load32 {
            byte_offset: new_offset,
        },
        SelectedInstructionKind::Load64 { .. } => SelectedInstructionKind::Load64 {
            byte_offset: new_offset,
        },
        SelectedInstructionKind::Store { byte_size, .. } => SelectedInstructionKind::Store {
            byte_offset: new_offset,
            byte_size,
        },
        other => other,
    }
}

/// Splits AArch64 large `AddressOffset { byte_offset: hi + lo }` instructions
/// (`hi >= 0x1000`, `0 < lo <= 0xFFF`) in place into `AddressOffset { byte_offset: hi }`
/// paired with `[ptr, #lo]` whenever every use of the pointer is an eligible
/// scalar load/store landing in the same 4 KiB page with an aligned low offset.
pub(super) fn split_aarch64_large_address_offsets(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
) -> bool {
    if environment.physical().model().architecture != target::Architecture::Aarch64 {
        return false;
    }

    // Zero-allocation fast path: skip all analysis when no large AddressOffset exists.
    let has_large_offset = function.blocks.iter().any(|block| {
        block.instructions.iter().any(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if (byte_offset & !0xFFF) > 0 && (byte_offset & 0xFFF) > 0
            )
        })
    });
    if !has_large_offset {
        return false;
    }

    let protected = collect_protected_sets(function);

    // Candidate large `AddressOffset` definitions keyed densely by `dst.0`.
    // Stores `Some((block_idx, inst_idx, off1))` for eligible candidates.
    let mut candidates: Vec<Option<(usize, usize, u32)>> = vec![None; protected.max_vreg + 1];
    let mut has_any_candidate = false;

    for (b_idx, block) in function.blocks.iter().enumerate() {
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            if let SelectedInstructionKind::AddressOffset { byte_offset } = inst.kind
                && inst.operands.len() == 2
                && (byte_offset & !0xFFF) > 0
                && (byte_offset & 0xFFF) > 0
                && is_inst_unprotected(inst, &protected)
            {
                let dst = inst.operands[1].virtual_register;
                if (dst.0 as usize) < candidates.len() && !protected.is_multi_def(dst) {
                    candidates[dst.0 as usize] = Some((b_idx, i_idx, byte_offset));
                    has_any_candidate = true;
                }
            }
        }
    }

    if !has_any_candidate {
        return false;
    }

    // Track per-candidate user list: `None` = disqualified, `Some((target_hi, users))` where
    // each user is `(block_idx, inst_idx, new_lo)`.
    let mut state: Vec<Option<(Option<u32>, Vec<(usize, usize, u32)>)>> = candidates
        .iter()
        .map(|c| c.map(|_| (None, Vec::new())))
        .collect();

    let disqualify = |st: &mut [Option<(Option<u32>, Vec<(usize, usize, u32)>)>],
                      v: VirtualRegisterId| {
        if let Some(slot) = st.get_mut(v.0 as usize) {
            *slot = None;
        }
    };

    for (b_idx, block) in function.blocks.iter().enumerate() {
        for (i_idx, inst) in block.instructions.iter().enumerate() {
            let mut mem_spec_eval: Option<Option<(u32, u32)>> = None;

            for (op_pos, op) in inst.operands.iter().enumerate() {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let v = op.virtual_register;
                let Some(Some((_, _, off1))) = candidates.get(v.0 as usize).copied() else {
                    continue;
                };
                if state[v.0 as usize].is_none() {
                    continue;
                }
                let mem_ok = *mem_spec_eval.get_or_insert_with(|| {
                    scalar_mem_spec(inst.kind).filter(|_| {
                        inst.operands.len() == 2 && is_inst_unprotected(inst, &protected)
                    })
                });
                if op_pos == 0
                    && let Some((off2, scale)) = mem_ok
                    && let Some(combined) = off1.checked_add(off2)
                {
                    let hi = combined & !0xFFF;
                    let lo = combined & 0xFFF;
                    if hi > 0 && (lo & (scale - 1)) == 0 {
                        let entry = state[v.0 as usize].as_mut().unwrap();
                        match entry.0 {
                            None => {
                                entry.0 = Some(hi);
                                entry.1.push((b_idx, i_idx, lo));
                                continue;
                            }
                            Some(prev_hi) if prev_hi == hi => {
                                entry.1.push((b_idx, i_idx, lo));
                                continue;
                            }
                            Some(_) => {}
                        }
                    }
                }
                disqualify(&mut state, v);
            }
        }

        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def) {
                disqualify(&mut state, op.virtual_register);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Argument) {
                    disqualify(&mut state, reg);
                }
            });
        }
    }

    let mut changed = false;
    for (v_idx, cand) in candidates.into_iter().enumerate() {
        let Some((def_b, def_i, _)) = cand else {
            continue;
        };
        let Some((Some(hi), users)) = state[v_idx].take() else {
            continue;
        };
        if users.is_empty() {
            continue;
        }
        function.blocks[def_b].instructions[def_i].kind =
            SelectedInstructionKind::AddressOffset { byte_offset: hi };
        for (ub, ui, lo) in users {
            let inst = &mut function.blocks[ub].instructions[ui];
            inst.kind = set_scalar_mem_offset(inst.kind, lo);
        }
        changed = true;
    }

    changed
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PureKey {
    AddressOffset {
        base: VirtualRegisterId,
        byte_offset: u32,
        class: RegisterClassId,
        scalar_type: ScalarType,
    },
    MaterializeI64 {
        value: IntegerValue,
        class: RegisterClassId,
        scalar_type: ScalarType,
    },
}

/// Deduplicates identical pure `AddressOffset` and `MaterializeI64` definitions
/// within each call-free segment of a basic block when the duplicate result is
/// used only by instructions/terminator in that same block (never across blocks
/// or in edge bindings).
pub(super) fn cse_same_block_address_offsets_and_immediates(
    function: &mut SelectedFunction,
) -> bool {
    // Zero-allocation fast path: skip setup when no block has >= 2 pure CSE candidates.
    let has_candidate_block = function.blocks.iter().any(|block| {
        if block.instructions.len() < 2 {
            return false;
        }
        let mut pure_count = 0usize;
        for inst in &block.instructions {
            if matches!(
                inst.kind,
                SelectedInstructionKind::AddressOffset { .. }
                    | SelectedInstructionKind::MaterializeI64 { .. }
            ) {
                pure_count += 1;
                if pure_count >= 2 {
                    return true;
                }
            }
        }
        false
    });
    if !has_candidate_block {
        return false;
    }

    let protected = collect_protected_sets(function);

    let mut mem_access_insts: Vec<SelectedInstructionId> = function
        .memory_accesses
        .iter()
        .map(|a| a.instruction)
        .collect();
    mem_access_insts.sort_unstable();
    mem_access_insts.dedup();

    let mut origin_pairs: Vec<(SelectedInstructionId, VirtualRegisterId)> = function
        .virtual_registers
        .iter()
        .filter_map(|r| origin_instruction(r.origin).map(|id| (id, r.id)))
        .collect();
    origin_pairs.sort_unstable();

    let max_vreg = protected.max_vreg;

    let mut vreg_meta: Vec<Option<(RegisterClassId, ScalarType)>> = vec![None; max_vreg + 1];
    for r in &function.virtual_registers {
        if (r.id.0 as usize) < vreg_meta.len() {
            vreg_meta[r.id.0 as usize] = Some((r.class, r.scalar_type));
        }
    }

    // Track per-vreg usage scope:
    // - `None` = unused
    // - `Some(Some(block_idx))` = used only in ordinary instruction/terminator operands of `block_idx`
    // - `Some(None)` = used in multiple blocks or in a successor edge argument (ineligible)
    let mut use_scope: Vec<Option<Option<usize>>> = vec![None; max_vreg + 1];
    let mut use_counts: Vec<usize> = vec![0; max_vreg + 1];

    let record_block_use = |scope: &mut [Option<Option<usize>>],
                            counts: &mut [usize],
                            v: VirtualRegisterId,
                            b_idx: usize| {
        let idx = v.0 as usize;
        if idx >= scope.len() {
            return;
        }
        counts[idx] += 1;
        scope[idx] = match scope[idx] {
            None => Some(Some(b_idx)),
            Some(Some(prev)) if prev == b_idx => Some(Some(b_idx)),
            _ => Some(None),
        };
    };
    let mark_nonlocal =
        |scope: &mut [Option<Option<usize>>], counts: &mut [usize], v: VirtualRegisterId| {
            let idx = v.0 as usize;
            if idx >= scope.len() {
                return;
            }
            counts[idx] += 1;
            scope[idx] = Some(None);
        };

    for (b_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            for op in &inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def) {
                    record_block_use(&mut use_scope, &mut use_counts, op.virtual_register, b_idx);
                }
            }
        }
        for op in &terminator_instruction(&block.terminator).operands {
            if !matches!(op.access, RegisterOperandAccess::Def) {
                record_block_use(&mut use_scope, &mut use_counts, op.virtual_register, b_idx);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, reg| {
                if matches!(role, EdgeRegister::Argument) {
                    mark_nonlocal(&mut use_scope, &mut use_counts, reg);
                }
            });
        }
    }

    let other_origin_depends =
        |inst_id: SelectedInstructionId, allowed: VirtualRegisterId| -> bool {
            let start = origin_pairs.partition_point(|&(id, _)| id < inst_id);
            for &(id, reg) in &origin_pairs[start..] {
                if id != inst_id {
                    break;
                }
                if reg != allowed && use_counts.get(reg.0 as usize).copied().unwrap_or(0) > 0 {
                    return true;
                }
            }
            false
        };

    let mut any_changed = false;
    // Reusable per-block scratch buffers and O(1) dense replacement table.
    let mut seen: Vec<(PureKey, VirtualRegisterId, usize)> = Vec::new();
    let mut repl_vregs: Vec<VirtualRegisterId> = Vec::new();
    let mut repl_map: Vec<Option<VirtualRegisterId>> = vec![None; max_vreg + 1];
    let mut delete: Vec<bool> = Vec::new();
    let mut prov_moves: Vec<(usize, usize)> = Vec::new();

    for (b_idx, block) in function.blocks.iter_mut().enumerate() {
        let len = block.instructions.len();
        if len < 2 {
            continue;
        }

        seen.clear();
        repl_vregs.clear();
        delete.clear();
        delete.resize(len, false);
        prov_moves.clear();

        for i in 0..len {
            let inst = &block.instructions[i];
            if is_call_like_inst(&inst.kind) {
                seen.clear();
                continue;
            }

            if (mem_access_insts.is_empty() || mem_access_insts.binary_search(&inst.id).is_err())
                && is_inst_unprotected(inst, &protected)
            {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Targeted address/constant CSE key extraction; other instructions are skipped.
                let (key, dst, max_dist) = match inst.kind {
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        let raw_base = inst.operands[0].virtual_register;
                        let base = repl_map
                            .get(raw_base.0 as usize)
                            .copied()
                            .flatten()
                            .unwrap_or(raw_base);
                        let dst = inst.operands[1].virtual_register;
                        if base != dst
                            && !protected.is_multi_def(base)
                            && !protected.is_multi_def(dst)
                            && let Some((class, scalar_type)) =
                                vreg_meta.get(dst.0 as usize).copied().flatten()
                        {
                            (
                                Some(PureKey::AddressOffset {
                                    base,
                                    byte_offset,
                                    class,
                                    scalar_type,
                                }),
                                Some(dst),
                                MAX_ADDR_CSE_DISTANCE,
                            )
                        } else {
                            (None, None, 0)
                        }
                    }
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1
                            && inst.operands[0].access == RegisterOperandAccess::Def =>
                    {
                        let dst = inst.operands[0].virtual_register;
                        if !protected.is_multi_def(dst)
                            && let Some((class, scalar_type)) =
                                vreg_meta.get(dst.0 as usize).copied().flatten()
                        {
                            (
                                Some(PureKey::MaterializeI64 {
                                    value,
                                    class,
                                    scalar_type,
                                }),
                                Some(dst),
                                MAX_MAT_CSE_DISTANCE,
                            )
                        } else {
                            (None, None, 0)
                        }
                    }
                    _ => (None, None, 0),
                };

                if let (Some(k), Some(dst)) = (key, dst) {
                    let local_only = matches!(
                        use_scope.get(dst.0 as usize).copied().flatten(),
                        Some(Some(ub)) if ub == b_idx
                    );
                    if local_only
                        && (dst.0 as usize) < repl_map.len()
                        && !other_origin_depends(inst.id, dst)
                        && let Some(&(_, prev_vreg, prev_idx)) = seen
                            .iter()
                            .find(|&&(sk, _, pi)| sk == k && i - pi <= max_dist)
                    {
                        repl_map[dst.0 as usize] = Some(prev_vreg);
                        repl_vregs.push(dst);
                        delete[i] = true;
                        prov_moves.push((i, prev_idx));
                        continue;
                    }
                    if let Some(entry) = seen.iter_mut().find(|(sk, _, _)| *sk == k) {
                        entry.1 = dst;
                        entry.2 = i;
                    } else {
                        seen.push((k, dst, i));
                    }
                }
            }
        }

        if repl_vregs.is_empty() {
            continue;
        }
        any_changed = true;

        for &(src_idx, dst_idx) in &prov_moves {
            let dead_prov = std::mem::take(&mut block.instructions[src_idx].provenance);
            merge_provenance_into(&mut block.instructions[dst_idx].provenance, dead_prov);
        }

        for (i, inst) in block.instructions.iter_mut().enumerate() {
            if delete[i] {
                continue;
            }
            for op in &mut inst.operands {
                if !matches!(op.access, RegisterOperandAccess::Def)
                    && let Some(mapped) = repl_map
                        .get(op.virtual_register.0 as usize)
                        .copied()
                        .flatten()
                {
                    op.virtual_register = mapped;
                }
            }
        }
        for op in
            &mut selected_instructions::terminator_instruction_mut(&mut block.terminator).operands
        {
            if !matches!(op.access, RegisterOperandAccess::Def)
                && let Some(mapped) = repl_map
                    .get(op.virtual_register.0 as usize)
                    .copied()
                    .flatten()
            {
                op.virtual_register = mapped;
            }
        }

        for &v in &repl_vregs {
            repl_map[v.0 as usize] = None;
        }

        let mut idx = 0usize;
        block.instructions.retain(|_| {
            let keep = !delete[idx];
            idx += 1;
            keep
        });
    }

    any_changed
}
