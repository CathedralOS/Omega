// Deletes dead pure `MaterializeI64` instructions and hoists loop-invariant scalar float constants into unique loop preheaders within FP register headroom.

use super::*;

fn has_provenance_to_merge(provenance: &SelectedInstructionProvenance) -> bool {
    !provenance.operations.is_empty()
        || !provenance.values.is_empty()
        || !provenance.work.is_empty()
        || provenance.has_any_obligations()
}

fn merge_provenance_preserving_inlined(
    target: &mut SelectedInstructionProvenance,
    extra: &SelectedInstructionProvenance,
) {
    if !has_provenance_to_merge(extra) {
        return;
    }
    if !extra.operations.is_empty() {
        target.operations.extend(extra.operations.iter().copied());
        if target.operations.len() > 1 {
            if !target.operations.is_sorted() {
                target.operations.sort_unstable();
            }
            target.operations.dedup();
        }
    }
    if !extra.values.is_empty() {
        target.values.extend(extra.values.iter().copied());
        if target.values.len() > 1 {
            if !target.values.is_sorted() {
                target.values.sort_unstable();
            }
            target.values.dedup();
        }
    }
    if !extra.obligations.is_empty() {
        target.obligations.extend(extra.obligations.iter().copied());
        if target.obligations.len() > 1 {
            if !target.obligations.is_sorted() {
                target.obligations.sort_unstable();
            }
            target.obligations.dedup();
        }
    }
    if !extra.work.is_empty() {
        for &item in &extra.work {
            if let Some(existing) = target.work.iter_mut().find(|w| w.site == item.site) {
                existing.units = existing.units.saturating_add(item.units);
            } else {
                target.work.push(item);
            }
        }
    }
    if !extra.inlined_obligations().is_empty() {
        target.extend_inlined_obligations(extra.inlined_obligations().iter().copied());
    }
}

fn flush_merged_terminator_provenance_preserving_inlined(
    function: &mut SelectedFunction,
    merged_term_prov: Vec<Option<SelectedInstructionProvenance>>,
) {
    for (block_index, prov_opt) in merged_term_prov.into_iter().enumerate() {
        if let Some(prov) = prov_opt {
            terminator_instruction_mut(&mut function.blocks[block_index].terminator).provenance =
                prov;
        }
    }
}

#[cfg(test)]
pub(super) fn delete_dead_pure_materializations(
    function: &mut SelectedFunction,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
) {
    let mut indexes = SharedCleanupIndexes::empty();
    delete_dead_pure_materializations_with_indexes(function, foreign_call_ops, &mut indexes);
}

pub(super) fn delete_dead_pure_materializations_with_indexes(
    function: &mut SelectedFunction,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
    indexes: &mut SharedCleanupIndexes,
) {
    let has_materialize_i64 = function.blocks.iter().any(|block| {
        block
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. }))
    });
    if !has_materialize_i64 {
        return;
    }

    let has_memory_accesses = !function.memory_accesses.is_empty();
    indexes.ensure(function, has_memory_accesses);
    let has_settlements = !function.boundary_settlements.is_empty();
    let mut deleted: Vec<bool> = Vec::new();
    let mut merged_term_prov: Vec<Option<SelectedInstructionProvenance>> = Vec::new();
    let mut block_settlement_indices: Vec<usize> = Vec::new();

    for (block_index, block) in function.blocks.iter().enumerate() {
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        let last_barrier_pos = block.instructions.iter().rposition(|mid| {
            mid.kind.is_call_or_barrier()
                || mid.kind.effect().may_trap
                || mid.provenance.has_any_obligations()
        });
        let last_work_pos = block
            .instructions
            .iter()
            .rposition(|mid| !mid.provenance.work.is_empty());
        block_settlement_indices.clear();
        if has_settlements {
            for settlement in &function.boundary_settlements {
                if settlement.block == block.id {
                    block_settlement_indices.push(settlement.instruction_index as usize);
                }
            }
        }
        for (instruction_index, inst) in block.instructions.iter().enumerate() {
            let instruction_has_work = !inst.provenance.work.is_empty();
            let instruction_has_obl = inst.provenance.has_any_obligations();
            let instruction_has_work_or_obl = instruction_has_work || instruction_has_obl;
            if !matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. })
                || !inst.clobbers.is_empty()
                || !inst.implicit_defs.is_empty()
                || !inst.implicit_uses.is_empty()
                || (has_memory_accesses && !indexes.inst_accesses.of(inst.id).is_empty())
                || inst_in_sorted_foreign_call_ops(foreign_call_ops, inst)
                || !inst.provenance.edges.is_empty()
                || (!term_accepts_prov && instruction_has_work_or_obl)
                || (instruction_has_work_or_obl
                    && last_barrier_pos.is_some_and(|b_pos| b_pos > instruction_index))
                || (instruction_has_obl
                    && last_work_pos.is_some_and(|w_pos| w_pos > instruction_index))
                || (!block_settlement_indices.is_empty()
                    && block_settlement_indices.iter().any(|&idx| {
                        idx == instruction_index
                            || (instruction_has_work_or_obl && idx > instruction_index)
                    }))
            {
                continue;
            }
            let Some(dst) = single_unpinned_def(inst) else {
                continue;
            };
            if indexes.usage.uses_of(dst) == 0
                && indexes.usage.is_ssa_value(dst)
                && !is_entry_fixed(function, dst)
                && indexes.usage.is_not_edge_transported(dst)
                && !indexes.origin_index_has_other(function, inst.id, dst)
            {
                let next_term_prov =
                    if term_accepts_prov && has_provenance_to_merge(&inst.provenance) {
                        let mut candidate = merged_term_prov
                            .get(block_index)
                            .and_then(|slot| slot.as_ref())
                            .cloned()
                            .unwrap_or_else(|| {
                                terminator_instruction(&block.terminator).provenance.clone()
                            });
                        merge_provenance_preserving_inlined(&mut candidate, &inst.provenance);
                        if !candidate.work_settles_only_claimed_sites() {
                            continue;
                        }
                        Some(candidate)
                    } else {
                        None
                    };
                if deleted.is_empty() {
                    deleted.resize(indexes.usage.instruction_bound, false);
                    merged_term_prov.resize(function.blocks.len(), None);
                }
                deleted[inst.id.0 as usize] = true;
                if let Some(candidate) = next_term_prov {
                    merged_term_prov[block_index] = Some(candidate);
                }
            }
        }
    }

    if !deleted.is_empty() {
        flush_merged_terminator_provenance_preserving_inlined(function, merged_term_prov);
        let accesses_changed = remove_deleted_instructions(function, &deleted);
        indexes.invalidate_after_mutation(accesses_changed);
    }
}

/// Hoist loop-invariant scalar-float constant materializations
/// (`MaterializeScalarFloatImmediate`, or an ephemeral single-use
/// `MaterializeI64` feeding `BitsToFloat32`/`BitsToFloat64`) out of natural
/// loops into their unique `Jump` preheader when target FP register headroom
/// permits (including call-containing loops on targets with callee-saved FP
/// registers such as Windows x64 and AArch64).
pub(super) fn hoist_loop_float_constants(
    function: &mut SelectedFunction,
    callee_saved_fp_regs: usize,
    shared_cfg: &mut Option<CfgDominators>,
    reusable_cfg: &mut Option<CfgDominators>,
    cfg_scratch: &mut super::dominators_and_mutability::CfgDomScratch,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
) -> bool {
    let block_count = function.blocks.len();
    let vreg_count = function.virtual_registers.len();
    if block_count < 2 || vreg_count == 0 {
        return false;
    }

    // Quick exit: only scan loops if the function actually materializes a
    // scalar float constant.
    let block_has_float_const = |block: &selected_instructions::SelectedBlock| -> bool {
        block.instructions.iter().any(|i| {
            matches!(
                i.kind,
                SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
                    | SelectedInstructionKind::BitsToFloat32
                    | SelectedInstructionKind::BitsToFloat64
            )
        })
    };
    if !function.blocks.iter().any(block_has_float_const) {
        return false;
    }

    let cfg = shared_cfg.get_or_insert_with(|| {
        CfgDominators::compute_with_scratch(function, reusable_cfg.take(), cfg_scratch)
    });
    if !cfg.has_any_loop {
        return false;
    }
    let Some(entry_idx) = cfg.entry_idx else {
        return false;
    };

    // Collect natural loops ordered innermost-first using one reused worklist.
    let mut loops: Vec<(u32, Vec<u32>)> = Vec::new();
    let mut in_body = vec![false; block_count];
    let mut worklist: Vec<u32> = Vec::new();
    for h in 0..block_count {
        if !cfg.in_loop(h) || cfg.idom(h) == super::NONE_BLOCK_IDX {
            continue;
        }
        worklist.clear();
        for &p in cfg.preds(h) {
            if cfg.dominates(h, p as usize) {
                worklist.push(p);
            }
        }
        if worklist.is_empty() {
            continue;
        }
        in_body[h] = true;
        let mut body: Vec<u32> = vec![h as u32];
        while let Some(u_u32) = worklist.pop() {
            let u = u_u32 as usize;
            if !in_body[u] {
                in_body[u] = true;
                body.push(u_u32);
                for &p_u32 in cfg.preds(u) {
                    let p = p_u32 as usize;
                    if !in_body[p] && cfg.idom(p) != super::NONE_BLOCK_IDX {
                        worklist.push(p_u32);
                    }
                }
            }
        }
        for &u_u32 in &body {
            in_body[u_u32 as usize] = false;
        }
        if !body.is_sorted() {
            body.sort_unstable();
        }
        loops.push((h as u32, body));
    }
    loops.retain(|(_, body)| {
        body.iter()
            .any(|&block_index| block_has_float_const(&function.blocks[block_index as usize]))
    });
    if loops.is_empty() {
        return false;
    }
    if loops.len() > 1 {
        loops.sort_unstable_by_key(|(h, body)| (body.len(), *h));
    }
    let mut inst_accesses = InstructionAccessIndex::new(function);
    let mut usage = RegisterUsage::new(function);
    let mut origin_index =
        selected_instructions::compaction::OriginInstructionIndex::from_function(function);
    let has_settlements = !function.boundary_settlements.is_empty();

    // Build flat CSR block-parameter membership per block for liveness analysis.
    let mut block_param_offsets: Vec<u32> = Vec::new();
    let mut block_param_vregs: Vec<VirtualRegisterId> = Vec::new();
    let has_block_params = function
        .virtual_registers
        .iter()
        .any(|vr| matches!(vr.origin, VirtualRegisterOrigin::BlockParameter { .. }));
    if has_block_params {
        let mut id_to_idx = vec![
            super::NONE_BLOCK_IDX;
            function
                .blocks
                .iter()
                .map(|b| b.id.0 as usize + 1)
                .max()
                .unwrap_or(0)
        ];
        for (idx, b) in function.blocks.iter().enumerate() {
            id_to_idx[b.id.0 as usize] = idx as u32;
        }
        block_param_offsets.resize(block_count + 1, 0);
        for vr in &function.virtual_registers {
            if let VirtualRegisterOrigin::BlockParameter { block, .. } = vr.origin
                && let Some(&b_u32) = id_to_idx.get(block.0 as usize)
                && b_u32 != super::NONE_BLOCK_IDX
            {
                block_param_offsets[b_u32 as usize + 1] += 1;
            }
        }
        for b_idx in 0..block_count {
            block_param_offsets[b_idx + 1] += block_param_offsets[b_idx];
        }
        let total_params = block_param_offsets[block_count] as usize;
        block_param_vregs.resize(total_params, VirtualRegisterId(0));
        let mut write_cursors = block_param_offsets[..block_count].to_vec();
        for vr in &function.virtual_registers {
            if let VirtualRegisterOrigin::BlockParameter { block, .. } = vr.origin
                && let Some(&b_u32) = id_to_idx.get(block.0 as usize)
                && b_u32 != super::NONE_BLOCK_IDX
            {
                let b_idx = b_u32 as usize;
                let slot = write_cursors[b_idx] as usize;
                block_param_vregs[slot] = vr.id;
                write_cursors[b_idx] += 1;
            }
        }
    }

    struct FloatConstCandidate {
        block_idx: usize,          // Loop block containing the float constant.
        mat_pos: Option<usize>,    // Index of paired single-use `MaterializeI64`, if any.
        conv_pos: usize,           // Index of `MaterializeScalarFloatImmediate` or `BitsToFloat*`.
        fp_key: (u8, u64),         // `(format_tag, raw_bits)` deduplication key.
        fp_dst: VirtualRegisterId, // Defined FP virtual register.
        fp_class: register_model::RegisterClassId, // Register class of `fp_dst`.
    }

    let mut total_changed = false;
    let mut dirty = false;
    let mut block_to_loop_pos = vec![u32::MAX; block_count];
    let mut fp_reg_slot: Vec<u32> = Vec::new();
    let mut touched_fp_regs: Vec<u32> = Vec::new();
    let mut candidates: Vec<FloatConstCandidate> = Vec::new();
    let mut local_mats: Vec<(VirtualRegisterId, usize, u64)> = Vec::new();
    let mut liveness_scratch: Vec<u64> = Vec::new();
    let mut remove_positions: Vec<(u32, u32)> = Vec::new();
    let mut hoist_actions: Vec<(usize, Option<usize>, usize, Option<VirtualRegisterId>)> =
        Vec::new();
    let mut to_preheader: Vec<SelectedInstruction> = Vec::new();

    for (header_u32, loop_blocks) in loops {
        let header = header_u32 as usize;
        if dirty {
            inst_accesses.rebuild(function);
            usage.rebuild(function);
            origin_index =
                selected_instructions::compaction::OriginInstructionIndex::from_function(function);
            dirty = false;
        }
        if header == entry_idx {
            continue;
        }
        for (loop_pos, &b_u32) in loop_blocks.iter().enumerate() {
            block_to_loop_pos[b_u32 as usize] = loop_pos as u32;
        }
        let mut unique_preheader: Option<usize> = None;
        let mut multiple_outside_preds = false;
        for &p_u32 in cfg.preds(header) {
            let p = p_u32 as usize;
            if block_to_loop_pos[p] == u32::MAX && cfg.idom(p) != super::NONE_BLOCK_IDX {
                if unique_preheader.is_some() {
                    multiple_outside_preds = true;
                    break;
                }
                unique_preheader = Some(p);
            }
        }
        let Some(preheader) = unique_preheader.filter(|_| !multiple_outside_preds) else {
            for &b_u32 in &loop_blocks {
                block_to_loop_pos[b_u32 as usize] = u32::MAX;
            }
            continue;
        };
        if cfg.succs(preheader).len() != 1
            || matches!(
                function.blocks[preheader].origin,
                selected_instructions::SelectedBlockOrigin::EdgeTransfer { .. }
                    | selected_instructions::SelectedBlockOrigin::CaseDispatch { .. }
            )
            || !matches!(
                &function.blocks[preheader].terminator,
                selected_instructions::SelectedTerminator::Jump { successor, .. }
                    if successor.role == selected_instructions::SelectedSuccessorRole::Semantic
            )
            || (has_settlements
                && function
                    .boundary_settlements
                    .iter()
                    .any(|s| s.block == function.blocks[preheader].id))
        {
            for &b_u32 in &loop_blocks {
                block_to_loop_pos[b_u32 as usize] = u32::MAX;
            }
            continue;
        }

        // Skip loops with non-ordinary call barriers (foreign calls, hosted ops,
        // heavy clobbers) or loops with ordinary calls on targets without
        // callee-saved FP registers.
        let mut loop_has_machine_call = false;
        let mut loop_has_unsafe_barrier = false;
        'barrier_scan: for &b_u32 in &loop_blocks {
            let block = &function.blocks[b_u32 as usize];
            for inst in block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(&block.terminator)))
            {
                if is_cse_call_barrier(inst) {
                    if inst.kind.call_target().is_some() {
                        loop_has_machine_call = true;
                        if callee_saved_fp_regs == 0 {
                            break 'barrier_scan;
                        }
                    } else {
                        loop_has_unsafe_barrier = true;
                        break 'barrier_scan;
                    }
                }
            }
        }
        if loop_has_unsafe_barrier || (loop_has_machine_call && callee_saved_fp_regs == 0) {
            for &b_u32 in &loop_blocks {
                block_to_loop_pos[b_u32 as usize] = u32::MAX;
            }
            continue;
        }

        // Identify candidate scalar-float constants in `loop_blocks`.
        let is_hoistable_inst = |inst: &SelectedInstruction,
                                 pos: usize,
                                 term_accepts_prov: bool,
                                 term_work_valid: bool,
                                 last_barrier_pos: Option<usize>|
         -> bool {
            let has_work = !inst.provenance.work.is_empty();
            inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
                && inst_accesses.of(inst.id).is_empty()
                && !inst_in_sorted_foreign_call_ops(foreign_call_ops, inst)
                && inst.provenance.edges.is_empty()
                && !inst.provenance.has_any_obligations()
                && (term_accepts_prov
                    || (!has_work
                        && inst.provenance.operations.is_empty()
                        && inst.provenance.values.is_empty()))
                && (!has_work
                    || (term_work_valid
                        && inst.provenance.work_settles_only_claimed_sites()
                        && last_barrier_pos.is_none_or(|b_pos| b_pos <= pos)))
                && inst
                    .operands
                    .iter()
                    .all(|o| o.fixed_view.is_none() && o.tied_to.is_none() && !o.early_clobber)
        };

        candidates.clear();
        for &b_u32 in &loop_blocks {
            let b = b_u32 as usize;
            let block = &function.blocks[b];
            if has_settlements
                && function
                    .boundary_settlements
                    .iter()
                    .any(|s| s.block == block.id)
            {
                continue;
            }
            let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
            let term_work_valid = terminator_instruction(&block.terminator)
                .provenance
                .work_settles_only_claimed_sites();
            let last_barrier_pos = block.instructions.iter().rposition(|mid| {
                mid.kind.is_call_or_barrier()
                    || mid.kind.effect().may_trap
                    || mid.provenance.has_any_obligations()
            });
            local_mats.clear();

            for (pos, inst) in block.instructions.iter().enumerate() {
                if !is_hoistable_inst(
                    inst,
                    pos,
                    term_accepts_prov,
                    term_work_valid,
                    last_barrier_pos,
                ) {
                    continue;
                }
                match inst.kind {
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1 =>
                    {
                        if let Some(dst) = single_unpinned_def(inst)
                            && let Some(bits) = integer_value_u64_bits(value)
                            && usage.is_ssa_value(dst)
                            && usage.uses_of(dst) == 1
                            && !is_entry_fixed(function, dst)
                            && !origin_index.has_other(inst.id, dst)
                            && usage.is_not_edge_transported(dst)
                            && !usage.has_tied_use(dst)
                            && !usage.has_fixed_operand(dst)
                        {
                            local_mats.push((dst, pos, bits));
                        }
                    }
                    SelectedInstructionKind::MaterializeScalarFloatImmediate { format, bits }
                        if inst.operands.len() == 1 =>
                    {
                        if let Some(dst) = single_unpinned_def(inst)
                            && usage.is_ssa_value(dst)
                            && usage.uses_of(dst) > 0
                            && !is_entry_fixed(function, dst)
                            && !origin_index.has_other(inst.id, dst)
                            && usage.is_not_edge_transported(dst)
                            && !usage.has_tied_use(dst)
                            && !usage.has_fixed_operand(dst)
                            && let Some(vr) = function.virtual_registers.get(dst.0 as usize)
                        {
                            let fmt_tag = match format {
                                semantic_vocabulary::IeeeFloatFormat::Binary32 => 0,
                                semantic_vocabulary::IeeeFloatFormat::Binary64 => 1,
                            };
                            candidates.push(FloatConstCandidate {
                                block_idx: b,
                                mat_pos: None,
                                conv_pos: pos,
                                fp_key: (fmt_tag, bits),
                                fp_dst: dst,
                                fp_class: vr.class,
                            });
                        }
                    }
                    SelectedInstructionKind::BitsToFloat32
                    | SelectedInstructionKind::BitsToFloat64
                        if inst.operands.len() == 2
                            && inst.operands[0].access == RegisterOperandAccess::Use
                            && inst.operands[1].access == RegisterOperandAccess::Def =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(_, mat_pos, bits)) =
                            local_mats.iter().rev().find(|&&(r, _, _)| r == src)
                            && usage.is_ssa_value(dst)
                            && usage.uses_of(dst) > 0
                            && !is_entry_fixed(function, dst)
                            && !origin_index.has_other(inst.id, dst)
                            && usage.is_not_edge_transported(dst)
                            && !usage.has_tied_use(dst)
                            && !usage.has_fixed_operand(dst)
                            && let Some(vr) = function.virtual_registers.get(dst.0 as usize)
                        {
                            let fmt_tag =
                                if matches!(inst.kind, SelectedInstructionKind::BitsToFloat32) {
                                    0u8
                                } else {
                                    1u8
                                };
                            candidates.push(FloatConstCandidate {
                                block_idx: b,
                                mat_pos: Some(mat_pos),
                                conv_pos: pos,
                                fp_key: (fmt_tag, bits),
                                fp_dst: dst,
                                fp_class: vr.class,
                            });
                        }
                    }
                    SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::CopyI64
                    | selected_instructions::selected_instruction_family!(packed_memory)
                    | selected_instructions::selected_instruction_family!(packed_float)
                    | selected_instructions::selected_instruction_family!(
                        packed_integer_arithmetic
                    )
                    | selected_instructions::selected_instruction_family!(packed_shifts)
                    | selected_instructions::selected_instruction_family!(packed_width_changes)
                    | selected_instructions::selected_instruction_family!(packed_permutation)
                    | selected_instructions::selected_instruction_family!(packed_bitwise)
                    | selected_instructions::selected_instruction_family!(packed_register)
                    | selected_instructions::selected_instruction_family!(scalar_float)
                    | selected_instructions::selected_instruction_family!(system)
                    | selected_instructions::selected_instruction_family!(byte_sequence)
                    | selected_instructions::selected_instruction_family!(frame_access)
                    | selected_instructions::selected_instruction_family!(memory)
                    | selected_instructions::selected_instruction_family!(branch)
                    | selected_instructions::selected_instruction_family!(call_return)
                    | selected_instructions::selected_instruction_family!(comparison)
                    | selected_instructions::selected_instruction_family!(bit_count)
                    | selected_instructions::selected_instruction_family!(shift)
                    | selected_instructions::selected_instruction_family!(extension)
                    | selected_instructions::selected_instruction_family!(bitwise)
                    | selected_instructions::selected_instruction_family!(division)
                    | selected_instructions::selected_instruction_family!(integer_arithmetic) => {}
                }
            }
        }
        if candidates.is_empty() {
            for &b_u32 in &loop_blocks {
                block_to_loop_pos[b_u32 as usize] = u32::MAX;
            }
            continue;
        }

        // Compute exact peak live FP/vector registers across `loop_blocks`
        // (and peak live across any call in `loop_blocks`) using dense
        // loop-local multi-word bitsets (1:1 generalization of
        // `float_constant_hoist.omg::compute_loop_fp_liveness_and_peaks`).
        let fp_class = candidates[0].fp_class;
        let is_fp_or_vec = |reg: VirtualRegisterId| -> bool {
            function
                .virtual_registers
                .get(reg.0 as usize)
                .is_some_and(|vr| {
                    vr.class == fp_class
                        || matches!(
                            vr.scalar_type,
                            semantic_vocabulary::ScalarType::IeeeFloat(_)
                        )
                        || vr
                            .scalar_type
                            .as_integer()
                            .is_some_and(|int_ty| int_ty.bits().is_some_and(|b| b > 64))
                })
        };

        if fp_reg_slot.is_empty() {
            fp_reg_slot.resize(vreg_count, u32::MAX);
        }
        touched_fp_regs.clear();
        let assign_fp_slot = |reg: VirtualRegisterId,
                              fp_reg_slot: &mut [u32],
                              touched_fp_regs: &mut Vec<u32>| {
            let reg_idx = reg.0 as usize;
            if reg_idx < fp_reg_slot.len() && fp_reg_slot[reg_idx] == u32::MAX && is_fp_or_vec(reg)
            {
                fp_reg_slot[reg_idx] = touched_fp_regs.len() as u32;
                touched_fp_regs.push(reg.0);
            }
        };

        for &b_u32 in &loop_blocks {
            let b = b_u32 as usize;
            if has_block_params {
                let param_start = block_param_offsets[b] as usize;
                let param_end = block_param_offsets[b + 1] as usize;
                for &p in &block_param_vregs[param_start..param_end] {
                    assign_fp_slot(p, &mut fp_reg_slot, &mut touched_fp_regs);
                }
            }
            let block = &function.blocks[b];
            for inst in &block.instructions {
                for op in &inst.operands {
                    assign_fp_slot(op.virtual_register, &mut fp_reg_slot, &mut touched_fp_regs);
                }
            }
            for op in &terminator_instruction(&block.terminator).operands {
                if !matches!(op.access, RegisterOperandAccess::Def) {
                    assign_fp_slot(op.virtual_register, &mut fp_reg_slot, &mut touched_fp_regs);
                }
            }
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                        assign_fp_slot(argument, &mut fp_reg_slot, &mut touched_fp_regs);
                    }
                }
                for binding in &succ.structural_bindings {
                    match binding.transport {
                        selected_instructions::SelectedStructuralTransport::Address {
                            base: selected_instructions::SelectedAddressBase::Register(reg),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            base: selected_instructions::SelectedAddressBase::Register(reg),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::WholeValue {
                            argument: reg,
                            ..
                        } => {
                            assign_fp_slot(reg, &mut fp_reg_slot, &mut touched_fp_regs);
                        }
                        selected_instructions::SelectedStructuralTransport::Address {
                            base: selected_instructions::SelectedAddressBase::Local(_),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            base: selected_instructions::SelectedAddressBase::Local(_),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::Unused => {}
                    }
                }
                if let Some(case) = &succ.structural_case {
                    if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                        pointer,
                        ..
                    } = case.source
                    {
                        assign_fp_slot(pointer, &mut fp_reg_slot, &mut touched_fp_regs);
                    }
                    for payload in &case.payloads {
                        if let selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            ..
                        } = payload.transport
                        {
                            assign_fp_slot(argument, &mut fp_reg_slot, &mut touched_fp_regs);
                        }
                    }
                }
            }
        }

        let loop_block_count = loop_blocks.len();
        let word_count = touched_fp_regs.len().div_ceil(64);
        let mut peak_live_fp = 0usize;
        let mut peak_live_across_call = 0usize;

        if word_count > 0 {
            let total_words = loop_block_count * word_count;
            let scratch_len = total_words * 6 + word_count;
            liveness_scratch.clear();
            liveness_scratch.resize(scratch_len, 0);
            let (block_param_bits, rest) = liveness_scratch.split_at_mut(total_words);
            let (block_use_bits, rest) = rest.split_at_mut(total_words);
            let (block_def_bits, rest) = rest.split_at_mut(total_words);
            let (edge_arg_bits, rest) = rest.split_at_mut(total_words);
            let (live_in_bits, rest) = rest.split_at_mut(total_words);
            let (live_out_bits, live_words) = rest.split_at_mut(total_words);

            for (loop_pos, &b_u32) in loop_blocks.iter().enumerate() {
                let b = b_u32 as usize;
                let row = loop_pos * word_count;
                let block = &function.blocks[b];
                if has_block_params {
                    let param_start = block_param_offsets[b] as usize;
                    let param_end = block_param_offsets[b + 1] as usize;
                    for &p in &block_param_vregs[param_start..param_end] {
                        let slot = fp_reg_slot[p.0 as usize];
                        if slot != u32::MAX {
                            let word = (slot as usize) >> 6;
                            let mask = 1u64 << ((slot as usize) & 63);
                            block_param_bits[row + word] |= mask;
                            block_def_bits[row + word] |= mask;
                        }
                    }
                }
                for inst in &block.instructions {
                    for op in &inst.operands {
                        if !matches!(op.access, RegisterOperandAccess::Def) {
                            let reg_idx = op.virtual_register.0 as usize;
                            if let Some(&slot) = fp_reg_slot.get(reg_idx)
                                && slot != u32::MAX
                            {
                                let word = (slot as usize) >> 6;
                                let mask = 1u64 << ((slot as usize) & 63);
                                if (block_def_bits[row + word] & mask) == 0 {
                                    block_use_bits[row + word] |= mask;
                                }
                            }
                        }
                    }
                    for op in &inst.operands {
                        if !matches!(op.access, RegisterOperandAccess::Use) {
                            let reg_idx = op.virtual_register.0 as usize;
                            if let Some(&slot) = fp_reg_slot.get(reg_idx)
                                && slot != u32::MAX
                            {
                                let word = (slot as usize) >> 6;
                                let mask = 1u64 << ((slot as usize) & 63);
                                block_def_bits[row + word] |= mask;
                            }
                        }
                    }
                }
                for op in &terminator_instruction(&block.terminator).operands {
                    if !matches!(op.access, RegisterOperandAccess::Def) {
                        let reg_idx = op.virtual_register.0 as usize;
                        if let Some(&slot) = fp_reg_slot.get(reg_idx)
                            && slot != u32::MAX
                        {
                            let word = (slot as usize) >> 6;
                            let mask = 1u64 << ((slot as usize) & 63);
                            if (block_def_bits[row + word] & mask) == 0 {
                                block_use_bits[row + word] |= mask;
                            }
                        }
                    }
                }
                for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                    let mut record_edge_arg = |reg: VirtualRegisterId| {
                        let reg_idx = reg.0 as usize;
                        if let Some(&slot) = fp_reg_slot.get(reg_idx)
                            && slot != u32::MAX
                        {
                            let word = (slot as usize) >> 6;
                            let mask = 1u64 << ((slot as usize) & 63);
                            edge_arg_bits[row + word] |= mask;
                            if (block_def_bits[row + word] & mask) == 0 {
                                block_use_bits[row + word] |= mask;
                            }
                        }
                    };
                    for binding in &succ.bindings {
                        if let SelectedValueTransport::Registers { argument, .. } =
                            binding.transport
                        {
                            record_edge_arg(argument);
                        }
                    }
                    for binding in &succ.structural_bindings {
                        match binding.transport {
                            selected_instructions::SelectedStructuralTransport::Address {
                                base: selected_instructions::SelectedAddressBase::Register(reg),
                                ..
                            }
                            | selected_instructions::SelectedStructuralTransport::ScalarReference {
                                base: selected_instructions::SelectedAddressBase::Register(reg),
                                ..
                            }
                            | selected_instructions::SelectedStructuralTransport::WholeValue {
                                argument: reg,
                                ..
                            } => {
                                record_edge_arg(reg);
                            }
                            selected_instructions::SelectedStructuralTransport::Address {
                                base: selected_instructions::SelectedAddressBase::Local(_),
                                ..
                            }
                            | selected_instructions::SelectedStructuralTransport::ScalarReference {
                                base: selected_instructions::SelectedAddressBase::Local(_),
                                ..
                            }
                            | selected_instructions::SelectedStructuralTransport::Unused => {}
                        }
                    }
                    if let Some(case) = &succ.structural_case {
                        if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                            pointer,
                            ..
                        } = case.source
                        {
                            record_edge_arg(pointer);
                        }
                        for payload in &case.payloads {
                            if let selected_instructions::SelectedCasePayloadTransport::Registers {
                                argument,
                                ..
                            } = payload.transport
                            {
                                record_edge_arg(argument);
                            }
                        }
                    }
                }
                live_in_bits[row..row + word_count]
                    .copy_from_slice(&block_use_bits[row..row + word_count]);
            }

            let mut lv_changed = true;
            while lv_changed {
                lv_changed = false;
                for loop_pos in (0..loop_block_count).rev() {
                    let b = loop_blocks[loop_pos] as usize;
                    let row = loop_pos * word_count;
                    for word in 0..word_count {
                        let mut new_out_word = 0u64;
                        for &s in cfg.succs(b) {
                            let succ_pos = block_to_loop_pos[s as usize];
                            if succ_pos != u32::MAX {
                                let succ_row = (succ_pos as usize) * word_count;
                                new_out_word |= live_in_bits[succ_row + word]
                                    & !block_param_bits[succ_row + word];
                            }
                        }
                        let new_in_word = block_use_bits[row + word]
                            | (new_out_word & !block_def_bits[row + word]);
                        if new_out_word != live_out_bits[row + word]
                            || new_in_word != live_in_bits[row + word]
                        {
                            live_out_bits[row + word] = new_out_word;
                            live_in_bits[row + word] = new_in_word;
                            lv_changed = true;
                        }
                    }
                }
            }

            for (loop_pos, &b_u32) in loop_blocks.iter().enumerate() {
                let b = b_u32 as usize;
                let row = loop_pos * word_count;
                let block = &function.blocks[b];
                let mut live_count = 0usize;
                for word in 0..word_count {
                    let bits = live_out_bits[row + word] | edge_arg_bits[row + word];
                    live_words[word] = bits;
                    live_count += bits.count_ones() as usize;
                }
                for op in &terminator_instruction(&block.terminator).operands {
                    if !matches!(op.access, RegisterOperandAccess::Def) {
                        let reg_idx = op.virtual_register.0 as usize;
                        if let Some(&slot) = fp_reg_slot.get(reg_idx)
                            && slot != u32::MAX
                        {
                            let word = (slot as usize) >> 6;
                            let mask = 1u64 << ((slot as usize) & 63);
                            if (live_words[word] & mask) == 0 {
                                live_words[word] |= mask;
                                live_count += 1;
                            }
                        }
                    }
                }
                peak_live_fp = peak_live_fp.max(live_count);
                for inst in block.instructions.iter().rev() {
                    for op in &inst.operands {
                        if matches!(op.access, RegisterOperandAccess::Def) {
                            let reg_idx = op.virtual_register.0 as usize;
                            if let Some(&slot) = fp_reg_slot.get(reg_idx)
                                && slot != u32::MAX
                            {
                                let word = (slot as usize) >> 6;
                                let mask = 1u64 << ((slot as usize) & 63);
                                if (live_words[word] & mask) != 0 {
                                    live_words[word] &= !mask;
                                    live_count -= 1;
                                }
                            }
                        }
                    }
                    if inst.kind.call_target().is_some() {
                        peak_live_across_call = peak_live_across_call.max(live_count);
                    }
                    for op in &inst.operands {
                        if !matches!(op.access, RegisterOperandAccess::Def) {
                            let reg_idx = op.virtual_register.0 as usize;
                            if let Some(&slot) = fp_reg_slot.get(reg_idx)
                                && slot != u32::MAX
                            {
                                let word = (slot as usize) >> 6;
                                let mask = 1u64 << ((slot as usize) & 63);
                                if (live_words[word] & mask) == 0 {
                                    live_words[word] |= mask;
                                    live_count += 1;
                                }
                            }
                        }
                    }
                    peak_live_fp = peak_live_fp.max(live_count);
                }
            }
        }

        for &reg_idx in &touched_fp_regs {
            fp_reg_slot[reg_idx as usize] = u32::MAX;
        }
        touched_fp_regs.clear();

        // Reserve headroom (1 callee-saved FP reg across calls, or 4 allocatable
        // FP regs in call-free loops) and cap at 4 hoisted constants per loop so
        // hoisting does not trigger spills inside the loop body.
        let budget = if loop_has_machine_call {
            callee_saved_fp_regs
                .saturating_sub(1)
                .saturating_sub(peak_live_across_call)
                .min(4)
        } else {
            let alloc_fp: usize = if callee_saved_fp_regs == 8 { 24 } else { 12 };
            alloc_fp
                .saturating_sub(4)
                .saturating_sub(peak_live_fp)
                .min(4)
        };
        if budget == 0 {
            for &b_u32 in &loop_blocks {
                block_to_loop_pos[b_u32 as usize] = u32::MAX;
            }
            continue;
        }

        // Prioritize two-instruction GPR->FP constant pairs (`MaterializeI64` +
        // `BitsToFloat*`) and heavily-reused constants over single-instruction
        // float immediates when target FP budget is tighter than candidate count.
        if candidates.len() > 1 {
            candidates.sort_unstable_by_key(|cand| {
                (
                    cand.mat_pos.is_none(),
                    std::cmp::Reverse(usage.uses_of(cand.fp_dst)),
                    cand.block_idx,
                    cand.conv_pos,
                )
            });
        }

        // Select up to `budget` distinct float constants to hoist (and deduplicate
        // any additional occurrences of those same constants inside the loop).
        let mut hoisted_keys = [(
            (0u8, 0u64),
            register_model::RegisterClassId(0),
            VirtualRegisterId(0),
        ); 4];
        let mut hoisted_count = 0usize;
        remove_positions.clear();
        hoist_actions.clear();

        for cand in &candidates {
            if let Some(&(_, _, existing_reg)) =
                hoisted_keys[..hoisted_count].iter().find(|&&(k, cls, r)| {
                    k == cand.fp_key
                        && cls == cand.fp_class
                        && same_register_class_and_type(function, r, cand.fp_dst)
                })
            {
                hoist_actions.push((
                    cand.block_idx,
                    cand.mat_pos,
                    cand.conv_pos,
                    Some(existing_reg),
                ));
                if let Some(mp) = cand.mat_pos {
                    remove_positions.push((cand.block_idx as u32, mp as u32));
                }
                remove_positions.push((cand.block_idx as u32, cand.conv_pos as u32));
            } else if hoisted_count < budget {
                hoisted_keys[hoisted_count] = (cand.fp_key, cand.fp_class, cand.fp_dst);
                hoisted_count += 1;
                hoist_actions.push((cand.block_idx, cand.mat_pos, cand.conv_pos, None));
                if let Some(mp) = cand.mat_pos {
                    remove_positions.push((cand.block_idx as u32, mp as u32));
                }
                remove_positions.push((cand.block_idx as u32, cand.conv_pos as u32));
            }
        }

        for &b_u32 in &loop_blocks {
            block_to_loop_pos[b_u32 as usize] = u32::MAX;
        }
        if hoist_actions.is_empty() {
            continue;
        }

        let mut merged_term_prov: Vec<Option<SelectedInstructionProvenance>> =
            vec![None; block_count];
        let needs_subst = hoist_actions
            .iter()
            .any(|&(_, _, _, reuse_reg)| reuse_reg.is_some());
        let mut substitutions: Vec<Option<VirtualRegisterId>> = if needs_subst {
            vec![None; vreg_count]
        } else {
            Vec::new()
        };
        let mut any_sub = false;
        to_preheader.clear();

        for &(b_idx, mat_pos, conv_pos, reuse_reg) in &hoist_actions {
            let block = &function.blocks[b_idx];
            let merge_into_term = |slot: &mut Option<SelectedInstructionProvenance>,
                                   inst: &SelectedInstruction| {
                if !has_provenance_to_merge(&inst.provenance) {
                    return;
                }
                let target = slot.get_or_insert_with(|| {
                    terminator_instruction(&block.terminator).provenance.clone()
                });
                merge_provenance_preserving_inlined(target, &inst.provenance);
            };
            if let Some(mp) = mat_pos {
                merge_into_term(&mut merged_term_prov[b_idx], &block.instructions[mp]);
            }
            merge_into_term(&mut merged_term_prov[b_idx], &block.instructions[conv_pos]);

            if let Some(existing_reg) = reuse_reg {
                let dst = block.instructions[conv_pos]
                    .operands
                    .iter()
                    .find(|o| o.access == RegisterOperandAccess::Def)
                    .map(|o| o.virtual_register);
                if let Some(dst) = dst {
                    substitutions[dst.0 as usize] = Some(existing_reg);
                    any_sub = true;
                }
            } else {
                // Strip provenance from the hoisted preheader copies because their
                // original loop-body provenance was already merged onto `block`'s terminator.
                if let Some(mp) = mat_pos {
                    let mut mat_inst = block.instructions[mp].clone();
                    mat_inst.provenance = SelectedInstructionProvenance::default();
                    to_preheader.push(mat_inst);
                }
                let mut conv_inst = block.instructions[conv_pos].clone();
                conv_inst.provenance = SelectedInstructionProvenance::default();
                to_preheader.push(conv_inst);
            }
        }

        // Remove hoisted/deduplicated instructions from each touched loop block in a single linear pass.
        if remove_positions.len() > 1 {
            remove_positions.sort_unstable();
            remove_positions.dedup();
        }
        let mut rem_idx = 0usize;
        while rem_idx < remove_positions.len() {
            let b_idx = remove_positions[rem_idx].0;
            let mut group_end = rem_idx + 1;
            while group_end < remove_positions.len() && remove_positions[group_end].0 == b_idx {
                group_end += 1;
            }
            let block_insts = &mut function.blocks[b_idx as usize].instructions;
            let mut drop_cursor = rem_idx;
            let mut inst_pos = 0u32;
            block_insts.retain(|_| {
                let drop = drop_cursor < group_end && remove_positions[drop_cursor].1 == inst_pos;
                if drop {
                    drop_cursor += 1;
                }
                inst_pos += 1;
                !drop
            });
            rem_idx = group_end;
        }

        // Append hoisted instructions to the end of `preheader`.
        function.blocks[preheader]
            .instructions
            .append(&mut to_preheader);
        flush_merged_terminator_provenance_preserving_inlined(function, merged_term_prov);
        if any_sub {
            apply_substitutions(function, &substitutions);
        }
        total_changed = true;
        dirty = true;
    }

    total_changed
}

#[cfg(test)]
mod tests {
    use super::{delete_dead_pure_materializations, hoist_loop_float_constants};
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use optimization_core::AcceptedObligationFactIdentity;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBoundarySettlement,
        SelectedBoundarySettlementPayload, SelectedCallTarget, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand, SelectedSuccessor,
        SelectedSuccessorRole, SelectedTerminator, VirtualRegister, VirtualRegisterId,
        VirtualRegisterOrigin, terminator_instruction,
    };
    use semantic_vocabulary::{
        BlockId, BoundaryMachineId, EdgeId, IeeeFloatFormat, IntegerSign, IntegerType,
        IntegerValue, MachineId, ObligationId, OperationId, ScalarType, ValueId,
    };
    use std::sync::Arc;

    fn sample_settlement(
        block: SelectedBlockId,
        instruction_index: u32,
    ) -> SelectedBoundarySettlement {
        SelectedBoundarySettlement {
            block,
            instruction_index,
            settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                edge: EdgeId::new(10).unwrap(),
                execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                    target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                ),
                boundary: BoundaryMachineId::new(1).unwrap(),
                source: ValueId::new(1).unwrap(),
            },
        }
    }

    fn op(operand: u16, virtual_register: u32, access: RegisterOperandAccess) -> SelectedOperand {
        SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(virtual_register),
            access,
            class: RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn make_inst(
        id: u32,
        kind: SelectedInstructionKind,
        operands: Vec<SelectedOperand>,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn make_succ(target: u32, source_block: u64) -> SelectedSuccessor {
        SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: SelectedBlockId(target),
            source_target: BlockId::new(source_block).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        }
    }

    fn build_dead_materialize_fn(with_trap_after: bool, with_work_after: bool) -> SelectedFunction {
        let gpr_class = RegisterClassId(0);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let v = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let i0 = make_inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(42),
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        );
        let mut instructions = vec![i0];
        let mut virtual_registers = vec![
            v(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            v(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            v(
                2,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
            ),
        ];
        if with_trap_after {
            let i1 = make_inst(
                1,
                SelectedInstructionKind::ExactRemainderI64 {
                    obligation: ObligationId::new(1).unwrap(),
                    accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                    op(2, 3, RegisterOperandAccess::Def),
                ],
            );
            instructions.push(i1);
            virtual_registers.push(v(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 2,
                },
            ));
        } else if with_work_after {
            let op2 = OperationId::new(2).unwrap();
            let mut i1 = make_inst(
                1,
                SelectedInstructionKind::CopyI64,
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            );
            i1.provenance.operations.push(op2);
            i1.provenance.work.push(WorkSettlement {
                site: PsiProvenance::Operation(op2),
                units: 1,
            });
            instructions.push(i1);
            virtual_registers.push(v(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 1,
                },
            ));
        }
        let ret = make_inst(
            instructions.len() as u32,
            SelectedInstructionKind::ReturnScalar,
            vec![op(0, 0, RegisterOperandAccess::Use)],
        );
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: ret,
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            }]
            .into(),
        }
    }

    fn build_loop_float_fn(with_call_after_const: bool) -> SelectedFunction {
        let gpr_class = RegisterClassId(0);
        let fp_class = RegisterClassId(1);
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let pre_jump = make_inst(0, SelectedInstructionKind::Jump, Vec::new());
        let fconst = make_inst(
            1,
            SelectedInstructionKind::MaterializeScalarFloatImmediate {
                format: IeeeFloatFormat::Binary64,
                bits: 1.5_f64.to_bits(),
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        );
        let fbits = make_inst(
            2,
            SelectedInstructionKind::Float64ToBits,
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        );
        let mut loop_insts = vec![fconst, fbits];
        if with_call_after_const {
            loop_insts.push(make_inst(
                3,
                SelectedInstructionKind::CallUnit {
                    target: SelectedCallTarget::Machine(MachineId::new(2).unwrap()),
                },
                Vec::new(),
            ));
        }
        let br = make_inst(
            4,
            SelectedInstructionKind::ConditionalBranchZero,
            vec![op(0, 3, RegisterOperandAccess::Use)],
        );
        let ret = make_inst(
            5,
            SelectedInstructionKind::ReturnScalar,
            vec![op(0, 3, RegisterOperandAccess::Use)],
        );
        let virtual_registers = vec![
            VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: f64_ty,
                class: fp_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: f64_ty,
                class: fp_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(3),
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Jump {
                        instruction: pre_jump,
                        successor: make_succ(1, 2),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: loop_insts,
                    terminator: SelectedTerminator::ConditionalBranchZero {
                        instruction: br,
                        when_nonzero: make_succ(1, 2),
                        when_zero: make_succ(2, 3),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: ret,
                        psi_return_edge: EdgeId::new(4).unwrap(),
                    },
                },
            ]
            .into(),
        }
    }

    #[test]
    fn delete_dead_pure_materializations_preserves_inlined_obligations_and_guards_barriers() {
        // Positive: preserves inlined obligations on both deleted inst and terminator, and sums work.
        let mut ok_fn = build_dead_materialize_fn(false, false);
        let op1 = OperationId::new(1).unwrap();
        let instruction_prov = &mut ok_fn.blocks[0].instructions[0].provenance;
        instruction_prov.operations.push(op1);
        instruction_prov.work.push(WorkSettlement {
            site: PsiProvenance::Operation(op1),
            units: 2,
        });
        instruction_prov
            .push_inlined_obligation(MachineId::new(5).unwrap(), ObligationId::new(9).unwrap());
        let term_prov =
            &mut selected_instructions::terminator_instruction_mut(&mut ok_fn.blocks[0].terminator)
                .provenance;
        term_prov.operations.push(op1);
        term_prov.work.push(WorkSettlement {
            site: PsiProvenance::Operation(op1),
            units: 4,
        });
        term_prov
            .push_inlined_obligation(MachineId::new(6).unwrap(), ObligationId::new(10).unwrap());
        delete_dead_pure_materializations(&mut ok_fn, &[]);
        assert!(ok_fn.blocks[0].instructions.is_empty());
        let term = terminator_instruction(&ok_fn.blocks[0].terminator);
        assert!(term.provenance.work_settles_only_claimed_sites());
        assert_eq!(term.provenance.work.len(), 1);
        assert_eq!(term.provenance.work[0].units, 6);
        assert_eq!(
            term.provenance.inlined_obligations(),
            &[
                (MachineId::new(6).unwrap(), ObligationId::new(10).unwrap()),
                (MachineId::new(5).unwrap(), ObligationId::new(9).unwrap()),
            ]
        );

        // Negative 1: inlined obligation cannot sink past trapping ExactRemainderI64.
        let mut trap_fn = build_dead_materialize_fn(true, false);
        trap_fn.blocks[0].instructions[0]
            .provenance
            .push_inlined_obligation(MachineId::new(5).unwrap(), ObligationId::new(9).unwrap());
        delete_dead_pure_materializations(&mut trap_fn, &[]);
        assert_eq!(trap_fn.blocks[0].instructions.len(), 2);

        // Negative 2: inlined obligation cannot sink past intervening work.
        let mut work_fn = build_dead_materialize_fn(false, true);
        work_fn.blocks[0].instructions[0]
            .provenance
            .push_inlined_obligation(MachineId::new(5).unwrap(), ObligationId::new(9).unwrap());
        delete_dead_pure_materializations(&mut work_fn, &[]);
        assert_eq!(work_fn.blocks[0].instructions.len(), 2);

        // Negative 3: boundary settlement at instruction blocks deletion.
        let mut settled_fn = build_dead_materialize_fn(false, false);
        Arc::make_mut(&mut settled_fn.contracts)
            .boundary_settlements
            .push(sample_settlement(SelectedBlockId(0), 0));
        delete_dead_pure_materializations(&mut settled_fn, &[]);
        assert_eq!(settled_fn.blocks[0].instructions.len(), 1);
    }

    #[test]
    fn hoist_loop_float_constants_guards_inlined_obligations_barriers_and_settlements() {
        // Negative 1: float constant with inlined obligation must NOT hoist.
        let mut obl_fn = build_loop_float_fn(false);
        obl_fn.blocks[1].instructions[0]
            .provenance
            .push_inlined_obligation(MachineId::new(5).unwrap(), ObligationId::new(9).unwrap());
        let mut cfg = None;
        let mut reusable_cfg = None;
        let mut cfg_scratch = super::super::dominators_and_mutability::CfgDomScratch::default();
        assert!(!hoist_loop_float_constants(
            &mut obl_fn,
            8,
            &mut cfg,
            &mut reusable_cfg,
            &mut cfg_scratch,
            &[]
        ));
        assert!(obl_fn.blocks[0].instructions.is_empty());

        // Negative 2: work-bearing float constant must NOT hoist past CallUnit in same block.
        let mut call_work_fn = build_loop_float_fn(true);
        let op1 = OperationId::new(1).unwrap();
        let prov = &mut call_work_fn.blocks[1].instructions[0].provenance;
        prov.operations.push(op1);
        prov.work.push(WorkSettlement {
            site: PsiProvenance::Operation(op1),
            units: 1,
        });
        let mut cfg = None;
        assert!(!hoist_loop_float_constants(
            &mut call_work_fn,
            8,
            &mut cfg,
            &mut reusable_cfg,
            &mut cfg_scratch,
            &[]
        ));
        assert!(call_work_fn.blocks[0].instructions.is_empty());

        // Negative 3: loop block or preheader with boundary_settlement must NOT hoist.
        let mut settled_loop_fn = build_loop_float_fn(false);
        Arc::make_mut(&mut settled_loop_fn.contracts)
            .boundary_settlements
            .push(sample_settlement(SelectedBlockId(1), 1));
        let mut cfg = None;
        assert!(!hoist_loop_float_constants(
            &mut settled_loop_fn,
            8,
            &mut cfg,
            &mut reusable_cfg,
            &mut cfg_scratch,
            &[]
        ));
        assert!(settled_loop_fn.blocks[0].instructions.is_empty());

        let mut settled_pre_fn = build_loop_float_fn(false);
        Arc::make_mut(&mut settled_pre_fn.contracts)
            .boundary_settlements
            .push(sample_settlement(SelectedBlockId(0), 0));
        let mut cfg = None;
        assert!(!hoist_loop_float_constants(
            &mut settled_pre_fn,
            8,
            &mut cfg,
            &mut reusable_cfg,
            &mut cfg_scratch,
            &[]
        ));
        assert!(settled_pre_fn.blocks[0].instructions.is_empty());

        // Positive: hoisting work-bearing float constant with no intervening barrier preserves terminator inlined_obligations.
        let mut ok_fn = build_loop_float_fn(false);
        let prov = &mut ok_fn.blocks[1].instructions[0].provenance;
        prov.operations.push(op1);
        prov.work.push(WorkSettlement {
            site: PsiProvenance::Operation(op1),
            units: 3,
        });
        selected_instructions::terminator_instruction_mut(&mut ok_fn.blocks[1].terminator)
            .provenance
            .push_inlined_obligation(MachineId::new(7).unwrap(), ObligationId::new(11).unwrap());
        let mut cfg = None;
        assert!(hoist_loop_float_constants(
            &mut ok_fn,
            8,
            &mut cfg,
            &mut reusable_cfg,
            &mut cfg_scratch,
            &[]
        ));
        assert_eq!(ok_fn.blocks[0].instructions.len(), 1);
        let loop_term = terminator_instruction(&ok_fn.blocks[1].terminator);
        assert_eq!(
            loop_term.provenance.inlined_obligations(),
            &[(MachineId::new(7).unwrap(), ObligationId::new(11).unwrap())]
        );
        assert_eq!(loop_term.provenance.work.len(), 1);
        assert_eq!(loop_term.provenance.work[0].units, 3);

        // Negative 4: float constant with early_clobber must NOT hoist.
        let mut ec_fn = build_loop_float_fn(false);
        ec_fn.blocks[1].instructions[0].operands[0].early_clobber = true;
        let mut cfg = None;
        assert!(!hoist_loop_float_constants(
            &mut ec_fn,
            8,
            &mut cfg,
            &mut reusable_cfg,
            &mut cfg_scratch,
            &[]
        ));
        assert!(ec_fn.blocks[0].instructions.is_empty());

        // Negative 5: EdgeTransfer preheader or non-Semantic preheader Jump must NOT receive hoisted constants.
        let mut edge_pre_fn = build_loop_float_fn(false);
        edge_pre_fn.blocks[0].origin = SelectedBlockOrigin::EdgeTransfer {
            edge: EdgeId::new(5).unwrap(),
            target: BlockId::new(2).unwrap(),
        };
        let mut cfg = None;
        assert!(!hoist_loop_float_constants(
            &mut edge_pre_fn,
            8,
            &mut cfg,
            &mut reusable_cfg,
            &mut cfg_scratch,
            &[]
        ));
        assert!(edge_pre_fn.blocks[0].instructions.is_empty());

        let mut cont_pre_fn = build_loop_float_fn(false);
        if let SelectedTerminator::Jump { successor, .. } = &mut cont_pre_fn.blocks[0].terminator {
            successor.role = SelectedSuccessorRole::OperationContinuation {
                operation: OperationId::new(9).unwrap(),
            };
        }
        let mut cfg = None;
        assert!(!hoist_loop_float_constants(
            &mut cont_pre_fn,
            8,
            &mut cfg,
            &mut reusable_cfg,
            &mut cfg_scratch,
            &[]
        ));
        assert!(cont_pre_fn.blocks[0].instructions.is_empty());
    }
}
