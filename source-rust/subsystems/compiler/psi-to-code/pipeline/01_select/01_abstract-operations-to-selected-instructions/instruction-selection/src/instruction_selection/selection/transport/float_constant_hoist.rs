// Deletes dead pure `MaterializeI64` instructions and hoists loop-invariant scalar float constants into unique loop preheaders within FP register headroom.

use super::*;

pub(super) fn delete_dead_pure_materializations(
    function: &mut SelectedFunction,
    foreign_call_ops: &[semantic_vocabulary::OperationId],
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

    let inst_accesses = InstructionAccessIndex::new(function);
    let usage = RegisterUsage::new(function);
    let edge_transported = collect_edge_transported_registers(function);
    let mut deleted: Vec<bool> = Vec::new();
    let mut merged_term_prov: Vec<
        Option<selected_instructions::SelectedInstructionProvenanceData>,
    > = Vec::new();

    for (block_idx, block) in function.blocks.iter().enumerate() {
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        for inst in &block.instructions {
            if !matches!(inst.kind, SelectedInstructionKind::MaterializeI64 { .. })
                || !inst.clobbers.is_empty()
                || !inst.implicit_defs.is_empty()
                || !inst.implicit_uses.is_empty()
                || !inst_accesses.of(inst.id).is_empty()
                || inst_in_sorted_foreign_call_ops(foreign_call_ops, inst)
                || !inst.provenance.edges.is_empty()
                || (!term_accepts_prov
                    && (!inst.provenance.work.is_empty()
                        || !inst.provenance.obligations.is_empty()))
            {
                continue;
            }
            let Some(dst) = single_unpinned_def(inst) else {
                continue;
            };
            if usage.uses_of(dst) == 0
                && usage.is_ssa_value(dst)
                && !is_entry_fixed(function, dst)
                && !edge_transported
                    .get(dst.0 as usize)
                    .copied()
                    .unwrap_or(true)
            {
                if deleted.is_empty() {
                    let max_inst_id = function
                        .blocks
                        .iter()
                        .flat_map(|b| b.instructions.iter())
                        .map(|i| i.id.0 as usize + 1)
                        .max()
                        .unwrap_or(0);
                    deleted.resize(max_inst_id, false);
                    merged_term_prov.resize(function.blocks.len(), None);
                }
                deleted[inst.id.0 as usize] = true;
                if term_accepts_prov {
                    append_merged_provenance(&mut merged_term_prov[block_idx], inst);
                }
            }
        }
    }

    if !deleted.is_empty() {
        flush_merged_terminator_provenance(function, merged_term_prov);
        remove_deleted_instructions(function, &deleted);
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

    let cfg = shared_cfg.get_or_insert_with(|| CfgDominators::compute(function));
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
        if !cfg.in_loop[h] || cfg.idom[h] == super::NONE_BLOCK_IDX {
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
                    if !in_body[p] && cfg.idom[p] != super::NONE_BLOCK_IDX {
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
    let mut edge_transported = collect_edge_transported_registers(function);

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
            inst_accesses = InstructionAccessIndex::new(function);
            usage = RegisterUsage::new(function);
            edge_transported = collect_edge_transported_registers(function);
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
            if block_to_loop_pos[p] == u32::MAX && cfg.idom[p] != super::NONE_BLOCK_IDX {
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
            || !matches!(
                function.blocks[preheader].terminator,
                selected_instructions::SelectedTerminator::Jump { .. }
            )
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
            for inst in &function.blocks[b_u32 as usize].instructions {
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
        let is_hoistable_inst = |inst: &SelectedInstruction, term_accepts_prov: bool| -> bool {
            inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
                && inst_accesses.of(inst.id).is_empty()
                && !inst_in_sorted_foreign_call_ops(foreign_call_ops, inst)
                && inst.provenance.edges.is_empty()
                && inst.provenance.obligations.is_empty()
                && (term_accepts_prov
                    || (inst.provenance.work.is_empty()
                        && inst.provenance.operations.is_empty()
                        && inst.provenance.values.is_empty()))
                && inst
                    .operands
                    .iter()
                    .all(|o| o.fixed_view.is_none() && o.tied_to.is_none())
        };

        candidates.clear();
        for &b_u32 in &loop_blocks {
            let b = b_u32 as usize;
            let block = &function.blocks[b];
            let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
            local_mats.clear();

            for (pos, inst) in block.instructions.iter().enumerate() {
                if !is_hoistable_inst(inst, term_accepts_prov) {
                    continue;
                }
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                match inst.kind {
                    SelectedInstructionKind::MaterializeI64 { value }
                        if inst.operands.len() == 1 =>
                    {
                        if let Some(dst) = single_unpinned_def(inst)
                            && let Some(bits) = integer_value_u64_bits(value)
                            && usage.is_ssa_value(dst)
                            && usage.uses_of(dst) == 1
                            && !is_entry_fixed(function, dst)
                            && !edge_transported
                                .get(dst.0 as usize)
                                .copied()
                                .unwrap_or(true)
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
                            && !edge_transported
                                .get(dst.0 as usize)
                                .copied()
                                .unwrap_or(true)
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
                            && !edge_transported
                                .get(dst.0 as usize)
                                .copied()
                                .unwrap_or(true)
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
                    _ => {}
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
            for succ in terminator_successors(&block.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                        assign_fp_slot(argument, &mut fp_reg_slot, &mut touched_fp_regs);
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
                for succ in terminator_successors(&block.terminator) {
                    for binding in &succ.bindings {
                        if let SelectedValueTransport::Registers { argument, .. } =
                            binding.transport
                        {
                            let reg_idx = argument.0 as usize;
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

        let mut merged_term_prov: Vec<
            Option<selected_instructions::SelectedInstructionProvenanceData>,
        > = vec![None; block_count];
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
            if let Some(mp) = mat_pos {
                append_merged_provenance(&mut merged_term_prov[b_idx], &block.instructions[mp]);
            }
            append_merged_provenance(&mut merged_term_prov[b_idx], &block.instructions[conv_pos]);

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
        flush_merged_terminator_provenance(function, merged_term_prov);
        if any_sub {
            apply_substitutions(function, &substitutions);
        }
        total_changed = true;
        dirty = true;
    }

    total_changed
}
