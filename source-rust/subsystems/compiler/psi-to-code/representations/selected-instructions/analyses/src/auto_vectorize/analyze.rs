// Recognizes canonical counted scalar loops at a candidate header block,
// symbolically lifts the body into a pure `VecDagNode` DAG, and verifies
// Stage-03 disjointness, bounds, and purity before emitting `VectorizableLoop`.

use super::*;

pub(super) fn analyze_loop_at_header(
    function: &SelectedFunction,
    structural: Option<&target_vocabulary::LegalizedStructuralContract>,
    header_idx: usize,
    constraints: &SelectedSelectionConstraints,
    cfg_index_opt: &mut Option<LoopCfgIndex>,
    place_index_opt: &mut Option<MemoryPlaceIndex>,
    broadcast_classes: Option<BroadcastClasses>,
    pass: LoopPass,
) -> Result<VectorizableLoop, &'static str> {
    let header = &function.blocks[header_idx];
    let header_src_block = match header.origin {
        SelectedBlockOrigin::Source(source) => source,
        SelectedBlockOrigin::Operation { source, .. }
            if matches!(pass, LoopPass::PromotedConversions { .. }) =>
        {
            source
        }
        SelectedBlockOrigin::Operation { .. }
        | SelectedBlockOrigin::CaseDispatch { .. }
        | SelectedBlockOrigin::EdgeTransfer { .. } => return Err("header_not_source"),
    };
    let bases = reduction::ForwardedBases::parse(header).ok_or("invalid_base_reload")?;
    let reloads = bases.instruction_count();
    let (iv, limit, body_edge) = match_header_branch(header, reloads).ok_or("no_header_branch")?;
    if limit == LoopLimit::Register(iv) {
        return Err("iv_eq_limit");
    }

    // `iv` and `limit` must be live-in to `header` (not defined inside `header`).
    for inst in &header.instructions {
        if inst
            .vreg_defs()
            .any(|defined| defined == iv || limit == LoopLimit::Register(defined))
        {
            return Err("iv_or_limit_defined_in_header");
        }
    }

    let cfg_index = cfg_index_opt.get_or_insert_with(|| LoopCfgIndex::build(function));

    // Keep both arms of a proved invariant choice in the liveness checks.
    // Only the symbolic walk below treats the two identical reads as one.
    let promoted = matches!(pass, LoopPass::PromotedConversions { .. });
    let mut diamond = None;
    const MAX_CHAIN_BLOCKS: usize = 8;
    let mut loop_blocks = [SelectedBlockId(0); MAX_CHAIN_BLOCKS];
    let mut loop_block_count = 0usize;
    let mut cur_id = body_edge.block;
    let mut prev_id = header.id;
    loop {
        if cur_id == header.id {
            break;
        }
        if loop_block_count >= MAX_CHAIN_BLOCKS || loop_blocks[..loop_block_count].contains(&cur_id)
        {
            return Err("chain_too_long_or_cycle");
        }
        let at_join = diamond
            .as_ref()
            .is_some_and(|choice: &saturating::Diamond| choice.join == cur_id);
        if !at_join
            && cfg_index.predecessors.get(cur_id.0 as usize).copied()
                != Some(BlockPredecessor::Single(prev_id))
        {
            return Err("chain_multi_pred");
        }
        let blk = cfg_index.block(function, cur_id).ok_or("missing_block")?;
        let next_id = match &blk.terminator {
            SelectedTerminator::Jump { successor, .. } => successor.block,
            _ if promoted && loop_block_count == 0 => {
                let choice = saturating::Diamond::recognize(function, cfg_index, blk, iv)
                    .ok_or("unproved_choice")?;
                if [choice.raw, choice.adjusted, choice.join].contains(&header.id)
                    || choice.join == cur_id
                {
                    return Err("invalid_choice_cycle");
                }
                loop_blocks[..3].copy_from_slice(&[cur_id, choice.raw, choice.adjusted]);
                loop_block_count = 3;
                cur_id = choice.join;
                diamond = Some(choice);
                continue;
            }
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => return Err("chain_non_jump"),
        };
        loop_blocks[loop_block_count] = cur_id;
        loop_block_count += 1;
        prev_id = cur_id;
        cur_id = next_id;
    }
    if loop_block_count == 0 {
        return Err("empty_chain");
    }
    let loop_blocks = &loop_blocks[..loop_block_count];

    // A boundary can settle work between instructions. The packed vector path
    // skips scalar loop iterations, so any settlement in the header or body
    // would be silently dropped.
    if function
        .boundary_settlements
        .iter()
        .any(|settlement| settlement.block == header.id || loop_blocks.contains(&settlement.block))
    {
        return Err("loop_has_boundary_settlement");
    }

    // Require a unit-stride load and identify the output (store or carried
    // sum) before allocating register tables. Track only observed auxiliaries.
    let mut has_select = false;
    let mut smallest_load = u8::MAX;
    let mut largest_load = 0;
    let mut destination_bytes = 0;
    let mut has_conversion = false;
    let mut has_narrow_store = false;
    let mut has_local_slot_op = false;
    let mut has_uniform_definition = false;
    let mut has_desc_load = false;
    let mut has_scaled_iv = false;
    for &bid in loop_blocks {
        let block = cfg_index.block(function, bid).ok_or("missing_body_blk")?;
        for inst in &block.instructions {
            has_select |=
                promoted && matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. });
            has_conversion |= promoted && signed_lane_width(inst.kind).is_some();
            has_narrow_store |= promoted && is_narrow_store(inst.kind);
            // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for store width inference.
            #[allow(clippy::wildcard_enum_match_arm)]
            match inst.kind {
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size: byte_size @ (1 | 2 | 4),
                } if byte_offset == 0 || promoted => destination_bytes = byte_size,
                SelectedInstructionKind::StoreIndexed {
                    byte_offset,
                    byte_size,
                    scale,
                } if (byte_offset == 0 || promoted && byte_offset > 0)
                    && byte_size == scale
                    && matches!(byte_size, 1 | 2 | 4) =>
                {
                    destination_bytes = byte_size;
                }
                SelectedInstructionKind::MaterializeI64 { .. } => has_uniform_definition = true,
                SelectedInstructionKind::CopyI64
                | SelectedInstructionKind::BitsToFloat32
                | SelectedInstructionKind::Float32ToBits
                | SelectedInstructionKind::CopyFloat64
                | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
                    if broadcast_classes.is_some() =>
                {
                    has_uniform_definition = true
                }
                SelectedInstructionKind::Load64 { byte_offset: 0 } => has_desc_load = true,
                SelectedInstructionKind::ShiftLeftI64Immediate { shift: 1 | 2 } => {
                    has_scaled_iv = true;
                }
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                }
                | SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                }
                | SelectedInstructionKind::Load64Frame {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                } => has_local_slot_op = true,
                kind => {
                    if let Some(bytes) = unit_stride_load_bytes(kind, promoted) {
                        smallest_load = smallest_load.min(bytes);
                        largest_load = largest_load.max(bytes);
                    }
                }
            }
        }
    }
    let can_narrow = has_narrow_store
        && (constraints
            .keys
            .packed_narrow_i32x4_to_i16x4_wrapping_reg
            .is_some()
            || constraints
                .keys
                .packed_narrow_i32x4_to_i16x4_saturating_reg
                .is_some());
    let x86 = matches!(
        pass,
        LoopPass::Selection {
            isa: LoopIsa::X86(_),
            ..
        } | LoopPass::PromotedConversions {
            isa: LoopIsa::X86(_)
        }
    );
    let supports_extensions = matches!(
        pass,
        LoopPass::Selection {
            isa: LoopIsa::Neon | LoopIsa::X86(_),
            ..
        } | LoopPass::PromotedConversions {
            isa: LoopIsa::Neon | LoopIsa::X86(_)
        }
    );
    if has_select
        && supports_extensions
        && reloads == 0
        && largest_load != 0
        && let Some(candidate) = absolute_difference::recognize(
            function,
            structural,
            header,
            loop_blocks,
            place_index_opt.get_or_insert_with(|| MemoryPlaceIndex::build(function)),
            constraints,
            x86,
        )
    {
        return Ok(candidate);
    }
    let widening = (smallest_load < destination_bytes && largest_load <= destination_bytes)
        .then_some(destination_bytes);
    if widening.is_some()
        && (!supports_extensions
            || broadcast_classes.is_none()
            || constraints.keys.packed_load32_indexed.is_none()
            || constraints.keys.packed_store32_indexed.is_none())
    {
        return Err("missing_neon_indexed_memory");
    }
    if promoted && !has_conversion && !can_narrow && widening.is_none() {
        return Err("no_new_conversion");
    }
    if largest_load == 0 {
        return Err("no_load");
    }
    let recurrence = if destination_bytes != 0 {
        if reloads != 0 {
            return Err("store_with_base_reload");
        }
        None
    } else {
        if !matches!(
            pass,
            LoopPass::Selection {
                isa: LoopIsa::Neon | LoopIsa::X86(_),
                ..
            }
        ) || matches!(limit, LoopLimit::Constant(end) if !(4..=(u64::MAX >> 2)).contains(&end))
            || constraints.keys.packed_load32_indexed.is_none()
            || constraints.keys.packed_store32_indexed.is_none()
        {
            return Err("no_store");
        }
        Some(
            reduction::Recurrence::recognize(function, loop_blocks, iv, limit)
                .ok_or("not_a_reduction")?,
        )
    };

    // Collect all virtual registers defined in loop blocks (excluding `iv` itself),
    // and verify:
    // - `limit` is never redefined inside the loop,
    // - NO register defined inside the loop (other than `iv`) is used outside the loop.
    let vreg_len = vreg_table_len(function);
    let mut loop_defs = VregSet::new(vreg_len);
    // The scalar alias and constant tables describe a single definition.
    // Reject new broadcasts when a second write or edge transfer could make
    // those facts stale. The induction backedge is checked separately below.
    let rebinds =
        |edge: &SelectedSuccessor| {
            edge.structural_case.is_some()
            || (promoted && !edge.structural_bindings.is_empty())
            || (widening.is_some()
                && edge.structural_bindings.iter().any(|binding| {
                    !matches!(
                        binding.transport,
                        selected_instructions::SelectedStructuralTransport::Unused
                    )
                }))
            || (recurrence.is_some()
                && edge.structural_bindings.iter().any(|binding| !bases.preserves(binding)))
            || (edge.block != header.id && edge.bindings.iter().any(|binding| {
                matches!(
                    binding.transport,
                    selected_instructions::SelectedValueTransport::Registers { parameter, argument }
                        if parameter != argument
                )
            }))
        };
    let mut stable_inputs = !rebinds(body_edge);
    for &bid in loop_blocks {
        let blk = cfg_index.block(function, bid).ok_or("missing_loop_block")?;
        for inst in &blk.instructions {
            for def in inst.vreg_defs() {
                if limit == LoopLimit::Register(def) {
                    return Err("limit_modified");
                }
                // A folded compare/select or rescale must not hide a write
                // to the scalar induction variable. Only the explicit unit
                // increment and its checked backedge copy may define it.
                if (promoted || recurrence.is_some())
                    && def == iv
                    && !matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyI64
                            | SelectedInstructionKind::ExactAddI64Immediate { .. }
                            | SelectedInstructionKind::WrappingAddI64Immediate { .. }
                    )
                {
                    return Err("unexpected_index_write");
                }
                // The final copies on mutually exclusive arms define one joined value.
                if loop_defs.contains(&def)
                    && !diamond.as_ref().is_some_and(|choice| {
                        bid == choice.adjusted
                            && def == choice.result
                            && blk
                                .instructions
                                .last()
                                .is_some_and(|last| last.id == inst.id)
                    })
                {
                    stable_inputs = false;
                }
                loop_defs.insert(def);
            }
        }
        if stable_inputs
            && let SelectedTerminator::Jump { successor, .. } = &blk.terminator
            && rebinds(successor)
        {
            stable_inputs = false;
        }
        let term = terminator_instruction(&blk.terminator);
        if term.vreg_defs().next().is_some() {
            return Err("term_defs");
        }
    }

    if widening.is_some() && !stable_inputs {
        return Err("unstable_widening_input");
    }
    if recurrence.is_some() && !stable_inputs {
        return Err("unstable_reduction_input");
    }
    if header.instructions[..reloads]
        .iter()
        .flat_map(SelectedInstruction::vreg_defs)
        .any(|register| loop_defs.contains(&register))
    {
        return Err("overwritten_base_reload");
    }
    let broadcast_classes = broadcast_classes.filter(|_| stable_inputs);

    // Single pass over non-loop blocks: verify no loop-defined register escapes
    // and record local stack slots referenced outside the loop (when needed).
    let mut entry = None;
    let mut slots_used_outside_loop: Vec<LocalStorageSlotId> = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        if loop_blocks.contains(&block.id) {
            continue;
        }
        // An exact number of vector groups skips the scalar body entirely. No
        // outgoing edge outside the loop may observe a loop-defined temporary.
        for edge in terminator_successors(&block.terminator) {
            let mut escapes = false;
            selected_instructions::compaction::successor_registers(edge, |_, register| {
                escapes |= register != iv && loop_defs.contains(&register);
            });
            if escapes {
                return Err("loop_def_live_out_edge");
            }
        }
        if promoted {
            for edge in terminator_successors(&block.terminator) {
                if diamond
                    .as_ref()
                    .is_some_and(|choice| choice.join == edge.block)
                {
                    return Err("external_choice_predecessor");
                }
                if edge.block == header.id
                    && (block.id == header.id
                        || entry.replace(block).is_some()
                        || !edge.bindings.is_empty()
                        || !edge.structural_bindings.is_empty()
                        || edge.structural_case.is_some())
                {
                    return Err("ambiguous_conversion_entry");
                }
            }
        }
        for inst in &block.instructions {
            for used in inst.vreg_uses() {
                if used != iv && loop_defs.contains(&used) {
                    return Err("loop_def_live_out");
                }
            }
        }
        if has_local_slot_op {
            // A terminator or structural edge can observe a descriptor
            // even when no outside instruction explicitly loads its slot.
            use selected_instructions::BlockSlotEvent;
            let summary = function
                .blocks
                .block_slot_summary(block_index)
                .ok_or("missing_slot_summary")?;
            slots_used_outside_loop.extend(summary.events.iter().map(|event| match *event {
                BlockSlotEvent::FrameAddress { slot, .. }
                | BlockSlotEvent::Store { slot, .. }
                | BlockSlotEvent::Load { slot, .. }
                | BlockSlotEvent::Invalidate { slot } => slot,
            }));
        }
        let term = terminator_instruction(&block.terminator);
        for used in term.vreg_uses() {
            if used != iv && loop_defs.contains(&used) {
                return Err("loop_def_live_out_term");
            }
        }
    }
    if slots_used_outside_loop.len() > 1 {
        if !slots_used_outside_loop.is_sorted() {
            slots_used_outside_loop.sort_unstable();
        }
        slots_used_outside_loop.dedup();
    }

    if promoted && (entry.is_none() || !stable_inputs || function.entry_block == header.id) {
        return Err("unstable_conversion_input");
    }
    let backedge_bindings = match &cfg_index
        .block(function, *loop_blocks.last().ok_or("empty_chain")?)
        .ok_or("missing_backedge_blk")?
        .terminator
    {
        SelectedTerminator::Jump { successor, .. } => &successor.bindings,
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::ConditionalBranchU64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => return Err("backedge_not_jump"),
    };

    let place_index = place_index_opt.get_or_insert_with(|| MemoryPlaceIndex::build(function));

    // Symbolic tracking across the linear loop body chain (only allocate
    // optional auxiliary tables when the pre-scan observed their defining ops):
    let mut iv_aliases = VregSet::new(vreg_len);
    iv_aliases.insert(iv);
    let mut uniform: VregTable<UniformScalar> =
        VregTable::new(if has_uniform_definition { vreg_len } else { 0 });
    let mut desc_loads: VregTable<(BasePointerSource, Option<PlaceId>)> =
        VregTable::new(if has_desc_load { vreg_len } else { 0 });
    let mut scaled_iv: VregTable<u8> = VregTable::new(if has_scaled_iv { vreg_len } else { 0 });
    let mut indexed_addr: VregTable<(BasePointerSource, Option<PlaceId>, u8)> =
        VregTable::new(vreg_len);
    let mut slot_ptr_vregs: VregTable<(LocalStorageSlotId, u32)> =
        VregTable::new(if has_local_slot_op { vreg_len } else { 0 });
    let mut local_slot_addr: SmallMap<
        LocalStorageSlotId,
        (BasePointerSource, Option<PlaceId>, u8),
    > = SmallMap::new();
    let mut dag: Vec<VecDagNode> = Vec::new();
    let mut dag_of: VregTable<usize> = VregTable::new(vreg_len);
    let mut broadcasts = SmallMap::<UniformScalar, usize>::new();
    let mut inferred_elem_size = widening;
    let mut saw_float_op = false;
    let mut saw_int_op = false;

    let mut store_info: Option<(BasePointerSource, PlaceId, usize, u8, SelectedInstructionId)> =
        None;
    let mut reduction_root = None;
    let mut iv_incremented_to: Option<VirtualRegisterId> = None;
    let mut iv_updated_in_place = false;
    let mut offset_index = None;
    let mut source_offset = None;
    let mut masked_count = None;
    let mut shifted_word = None;
    let mut narrow = None;
    let mut signed_word = None;
    let mut clamped = None;
    let mut scale_word = diamond.as_ref().map(|choice| choice.scale);

    let resolve_base = |vreg: VirtualRegisterId,
                        desc_loads: &VregTable<(BasePointerSource, Option<PlaceId>)>|
     -> Option<(BasePointerSource, Option<PlaceId>)> {
        if let Some(&entry) = desc_loads.get(&vreg) {
            Some(entry)
        } else if !loop_defs.contains(&vreg) && vreg != iv {
            Some((BasePointerSource::Direct { ptr_vreg: vreg }, None))
        } else {
            None
        }
    };

    let access_place = |base: BasePointerSource, known: Option<PlaceId>, instruction| {
        if widening.is_some() {
            // Only a view's first word is a proved data pointer, whether
            // the descriptor load is inside the loop or already hoisted.
            if let BasePointerSource::Descriptor { desc_vreg } = base {
                return place_index.view_data_parameter(function, structural?, desc_vreg);
            }
            if promoted {
                // A callee's memory row can name an unrelated caller parameter.
                return place_index.mixed_width_parameter(function, entry?, structural?, base);
            }
        }
        known.or_else(|| resolve_memory_place(function, place_index, instruction, base))
    };

    let check_elem_size = |inferred: &mut Option<u8>, size: u8| -> bool {
        if !matches!(size, 1 | 2 | 4) {
            return false;
        }
        if let Some(prev) = *inferred {
            prev == size
        } else {
            *inferred = Some(size);
            true
        }
    };

    let shift_for_size = |size: u8| -> Option<u8> {
        match size {
            1 => Some(0),
            2 => Some(1),
            4 => Some(2),
            _ => None,
        }
    };

    // The original header executes only on the scalar path. A broadcast must
    // read a stable register already available at the vector preheader.
    let invariant = |source: VirtualRegisterId| -> Option<UniformScalar> {
        let classes = broadcast_classes?;
        let register = function.virtual_register(source)?;
        if source == iv
            || loop_defs.contains(&source)
            || header
                .instructions
                .iter()
                .any(|inst| inst.vreg_defs().any(|id| id == source))
        {
            return None;
        }
        match register.scalar_type {
            ScalarType::Integer(_) | ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)
                if register.class == classes.gpr =>
            {
                Some(UniformScalar::Gpr(source))
            }
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)
                if Some(register.class) == classes.float32 =>
            {
                Some(UniformScalar::Float32(source))
            }
            ScalarType::BooleanBits(_)
            | ScalarType::Integer(_)
            | ScalarType::IeeeFloat(_)
            | ScalarType::Callable(_) => None,
        }
    };
    let live_in = |source: VirtualRegisterId| -> Option<VirtualRegisterId> {
        let UniformScalar::Gpr(register) = invariant(source)? else {
            return None;
        };
        matches!(
            function.virtual_register(register)?.scalar_type,
            ScalarType::Integer(_)
        )
        .then_some(register)
    };

    // The scalar body retains its original logical work sites. A physical
    // vector operation cannot discharge a proof or settle unrelated work.
    let can_pack = |instruction: &SelectedInstruction| {
        !instruction.provenance.has_any_obligations()
            && instruction.provenance.work_settles_only_claimed_sites()
    };
    let body_ok: Option<()> = (|| {
        if let Some((mode, _)) = scale_word.and_then(|scale| scale.when)
            && (mode == iv
                || loop_defs.contains(&mode)
                || header
                    .instructions
                    .iter()
                    .any(|inst| inst.vreg_defs().any(|id| id == mode)))
        {
            return None;
        }
        for &bid in loop_blocks {
            if diamond
                .as_ref()
                .is_some_and(|choice| choice.adjusted == bid)
            {
                continue;
            }
            let block = cfg_index.block(function, bid)?;
            let mut instructions = block.instructions.iter();
            while let Some(inst) = instructions.next() {
                // The packed addresses all use the iteration's entry index.
                if iv_updated_in_place && inst.vreg_uses().any(|used| used == iv) {
                    return None;
                }
                // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for vectorizable loop ops.
                #[allow(clippy::wildcard_enum_match_arm)]
                match inst.kind {
                    // 1. CopyI64: track iv aliases, iv backedge update, or transparent value copy.
                    SelectedInstructionKind::CopyI64 => {
                        if inst.operands.len() != 2 {
                            return None;
                        }
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if dst == iv {
                            if iv_incremented_to == Some(src) && !iv_updated_in_place {
                                iv_updated_in_place = true;
                                continue;
                            }
                            return None;
                        }
                        if signed_word == Some(src) {
                            signed_word = Some(dst);
                        }
                        if iv_aliases.contains(&src) {
                            iv_aliases.insert(dst);
                        } else if iv_incremented_to == Some(src) {
                            iv_incremented_to = Some(dst);
                        } else if let Some((masked, source)) = masked_count
                            && src == masked
                        {
                            // A fixed count register (CL on x86) can require a copy.
                            // Preserve both the width and the original invariant.
                            masked_count = Some((dst, source));
                        } else if let Some(&node) = dag_of.get(&src) {
                            dag_of.insert(dst, node);
                        } else if let Some(&entry) = desc_loads.get(&src) {
                            desc_loads.insert(dst, entry);
                        } else if let Some(&entry) = indexed_addr.get(&src) {
                            indexed_addr.insert(dst, entry);
                        } else if let Some(&entry) = slot_ptr_vregs.get(&src) {
                            slot_ptr_vregs.insert(dst, entry);
                        } else if let Some(&value) = uniform.get(&src) {
                            uniform.insert(dst, value);
                        } else if !loop_defs.contains(&src) {
                            if let Some(original) = invariant(src) {
                                uniform.insert(dst, original);
                            }
                        } else {
                            return None;
                        }
                    }

                    SelectedInstructionKind::MaterializeScalarFloatImmediate {
                        format: IeeeFloatFormat::Binary32,
                        bits,
                    } => {
                        broadcast_classes?;
                        let [output] = inst.operands.as_slice() else {
                            return None;
                        };
                        if !can_pack(inst) {
                            return None;
                        }
                        uniform.insert(output.virtual_register, UniformScalar::Literal(bits));
                    }

                    // 2. MaterializeI64: track constants (e.g. `1` for `i + 1` or element-ref meta tags).
                    SelectedInstructionKind::MaterializeI64 { value } => {
                        if inst.operands.len() != 1 {
                            return None;
                        }
                        let dst = inst.operands[0].virtual_register;
                        let val = match value {
                            IntegerValue::Unsigned(v) => u64::try_from(v).ok()?,
                            IntegerValue::Signed(v) if v >= 0 => u64::try_from(v).ok()?,
                            IntegerValue::Signed(v) => {
                                broadcast_classes?;
                                i64::try_from(v).ok()? as u64
                            }
                        };
                        uniform.insert(dst, UniformScalar::Literal(val));
                    }

                    // 3. Descriptor base pointer load (`ptr = Load64 { byte_offset: 0 }(desc)`)
                    //    OR reload from a loop-local element-ref slot pointer (`Load64 { 0 }(slot_ptr)`).
                    SelectedInstructionKind::Load64 { byte_offset: 0 } => {
                        if inst.operands.len() != 2 {
                            return None;
                        }
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(local, 0)) = slot_ptr_vregs.get(&src) {
                            let entry = *local_slot_addr.get(&local)?;
                            indexed_addr.insert(dst, entry);
                            continue;
                        }
                        if loop_defs.contains(&src) || src == iv {
                            return None;
                        }
                        let base = BasePointerSource::Descriptor { desc_vreg: src };
                        let place = resolve_memory_place(function, place_index, inst.id, base);
                        desc_loads.insert(dst, (base, place));
                    }

                    // 4. Induction variable increment (`i + 1`).
                    SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 } => {
                        if inst.operands.len() != 2 {
                            return None;
                        }
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if iv_aliases.contains(&src) {
                            if dst == iv {
                                if iv_updated_in_place {
                                    return None;
                                }
                                iv_updated_in_place = true;
                            } else if iv_incremented_to.is_none() {
                                iv_incremented_to = Some(dst);
                            } else {
                                return None;
                            }
                        } else {
                            return None;
                        }
                    }
                    SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
                        if inst.operands.len() != 2 {
                            return None;
                        }
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let is_one = matches!(
                            immediate,
                            IntegerValue::Unsigned(1) | IntegerValue::Signed(1)
                        );
                        if is_one && iv_aliases.contains(&src) {
                            if dst == iv {
                                if iv_updated_in_place {
                                    return None;
                                }
                                iv_updated_in_place = true;
                            } else if iv_incremented_to.is_none() {
                                iv_incremented_to = Some(dst);
                            } else {
                                return None;
                            }
                        } else {
                            return None;
                        }
                    }

                    // 5. Index scaling (`iv << shift`).
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift }
                        if matches!(shift, 1 | 2)
                            && inst.operands.len() == 2
                            && iv_aliases.contains(&inst.operands[0].virtual_register) =>
                    {
                        scaled_iv.insert(inst.operands[1].virtual_register, shift);
                    }

                    // 6. Address arithmetic (`base + (iv << shift)`).
                    SelectedInstructionKind::AddShiftedLeftI64 { shift }
                        if matches!(shift, 1 | 2) && inst.operands.len() == 3 =>
                    {
                        let base_reg = inst.operands[0].virtual_register;
                        let idx_reg = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !iv_aliases.contains(&idx_reg) {
                            return None;
                        }
                        let (base, place) = resolve_base(base_reg, &desc_loads)?;
                        indexed_addr.insert(dst, (base, place, shift));
                    }
                    SelectedInstructionKind::ShiftedAluI64 {
                        op: selected_instructions::ShiftedAluOp::Add,
                        shift_kind: selected_instructions::ShiftDirection::Left,
                        shift,
                    } if matches!(shift, 1 | 2) && inst.operands.len() == 3 => {
                        let base_reg = inst.operands[0].virtual_register;
                        let idx_reg = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !iv_aliases.contains(&idx_reg) {
                            return None;
                        }
                        let (base, place) = resolve_base(base_reg, &desc_loads)?;
                        indexed_addr.insert(dst, (base, place, shift));
                    }
                    SelectedInstructionKind::ByteViewAddress if inst.operands.len() == 3 => {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if let Some((base, place, shift)) = match_base_plus_index(
                            lhs,
                            rhs,
                            &iv_aliases,
                            &scaled_iv,
                            &desc_loads,
                            &loop_defs,
                            iv,
                        ) {
                            indexed_addr.insert(dst, (base, place, shift));
                        } else {
                            return None;
                        }
                    }

                    // 7. Loop-local dead element-reference stack slot addressing, writes, and reads.
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(local),
                        byte_offset,
                    } if slots_used_outside_loop.binary_search(&local).is_err()
                        && inst.operands.len() == 1 =>
                    {
                        slot_ptr_vregs
                            .insert(inst.operands[0].virtual_register, (local, byte_offset));
                    }
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(local),
                        byte_offset: 0,
                    } if recurrence.is_some()
                        && inst
                            .operands
                            .first()
                            .is_some_and(|value| bases.forwards(local, value.virtual_register)) => {
                    }
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(local),
                        byte_offset,
                    } if slots_used_outside_loop.binary_search(&local).is_err()
                        && !inst.operands.is_empty() =>
                    {
                        let val = inst.operands[0].virtual_register;
                        if byte_offset == 0 {
                            let entry = *indexed_addr.get(&val)?;
                            local_slot_addr.insert(local, entry);
                        } else if byte_offset == 8
                            && matches!(uniform.get(&val), Some(UniformScalar::Literal(_)))
                        {
                            // Metadata word of temporary element-reference descriptor — dead outside loop.
                        } else {
                            return None;
                        }
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size: 8,
                    } if inst.operands.len() == 2
                        && slot_ptr_vregs.contains_key(&inst.operands[0].virtual_register) =>
                    {
                        let (local, base_off) =
                            *slot_ptr_vregs.get(&inst.operands[0].virtual_register)?;
                        let total_off = base_off.checked_add(byte_offset)?;
                        let val = inst.operands[1].virtual_register;
                        if total_off == 0 {
                            let entry = *indexed_addr.get(&val)?;
                            local_slot_addr.insert(local, entry);
                        } else if total_off == 8
                            && matches!(uniform.get(&val), Some(UniformScalar::Literal(_)))
                        {
                            // Metadata word of temporary element-reference descriptor — dead outside loop.
                        } else {
                            return None;
                        }
                    }
                    SelectedInstructionKind::Load64Frame {
                        slot: FrameStorageSlotId::Local(local),
                        byte_offset: 0,
                    } if slots_used_outside_loop.binary_search(&local).is_err()
                        && inst.operands.len() == 1 =>
                    {
                        let dst = inst.operands[0].virtual_register;
                        let entry = *local_slot_addr.get(&local)?;
                        indexed_addr.insert(dst, entry);
                    }

                    // 8. Unit-stride element loads. The width comes from the
                    // transfer even when the result is already sign-extended.
                    kind if unit_stride_load_bytes(kind, promoted).is_some() => {
                        let lane_bytes = unit_stride_load_bytes(kind, promoted)?;
                        if let Some(width) = widening {
                            if store_info.is_some() || lane_bytes > width {
                                return None;
                            }
                        } else if !check_elem_size(&mut inferred_elem_size, lane_bytes) {
                            return None;
                        }
                        let (base, known_place, result) = match (kind, inst.operands.as_slice()) {
                            (
                                SelectedInstructionKind::Load8 { .. }
                                | SelectedInstructionKind::Load16 { .. }
                                | SelectedInstructionKind::Load32 { .. },
                                [address, result],
                            ) => {
                                let (base, place, shift) =
                                    *indexed_addr.get(&address.virtual_register)?;
                                if Some(shift) != shift_for_size(lane_bytes) {
                                    return None;
                                }
                                (base, place, result)
                            }
                            (_, [pointer, index, result]) => {
                                if !iv_aliases.contains(&index.virtual_register) {
                                    let (source_index, offset) = offset_index?;
                                    if source_index != index.virtual_register
                                        || !matches!(
                                            kind,
                                            SelectedInstructionKind::LoadIndexed {
                                                byte_size: 4,
                                                ..
                                            }
                                        )
                                    {
                                        return None;
                                    }
                                    source_offset = Some(offset);
                                }
                                let (base, place) =
                                    resolve_base(pointer.virtual_register, &desc_loads)?;
                                (base, place, result)
                            }
                            _ => return None,
                        };
                        if can_narrow
                            && matches!(
                                kind,
                                SelectedInstructionKind::LoadIndexed {
                                    byte_size: 4,
                                    signed: true,
                                    ..
                                }
                            )
                        {
                            signed_word = Some(result.virtual_register);
                        }
                        let base = match kind {
                            SelectedInstructionKind::LoadIndexed { byte_offset, .. } => {
                                base.indexed_field(byte_offset)?
                            }
                            _ => base,
                        };
                        let place = access_place(base, known_place, inst.id)?;
                        dag.push(VecDagNode::Load {
                            lane_bytes,
                            base,
                            place,
                            instruction: inst.id,
                        });
                        dag_of.insert(
                            result.virtual_register,
                            widening::load(&mut dag, kind, lane_bytes, widening)?,
                        );
                    }

                    // 9. Transparent extensions and float register bridges.
                    SelectedInstructionKind::ZeroExtendU8
                    | SelectedInstructionKind::SignExtendI8
                    | SelectedInstructionKind::ZeroExtendU16
                    | SelectedInstructionKind::SignExtendI16
                    | SelectedInstructionKind::ZeroExtendU32
                    | SelectedInstructionKind::SignExtendI32
                    | SelectedInstructionKind::ExtendIntegerWord(_)
                    | SelectedInstructionKind::BitsToFloat32
                    | SelectedInstructionKind::Float32ToBits
                    | SelectedInstructionKind::PackedFromGpr64ZeroExtend
                    | SelectedInstructionKind::PackedToGpr64
                    | SelectedInstructionKind::CopyFloat64
                    | SelectedInstructionKind::Float64ToVector128
                    | SelectedInstructionKind::Vector128ToFloat64 => {
                        // An extension may discard high bits of a wider lane.
                        // Only erase it if it preserves all bits being stored.
                        let preserved = match inst.kind {
                            SelectedInstructionKind::ZeroExtendU8
                            | SelectedInstructionKind::SignExtendI8 => 8,
                            SelectedInstructionKind::ZeroExtendU16
                            | SelectedInstructionKind::SignExtendI16 => 16,
                            SelectedInstructionKind::ExtendIntegerWord(extension) => {
                                extension.bits()
                            }
                            _ => 32,
                        };
                        let [input, output] = inst.operands.as_slice() else {
                            return None;
                        };
                        // Scalar selection can bridge the same invariant between a
                        // GPR and an FP register inside the loop. Follow only raw
                        // bit transfers, never a conversion or an induction value.
                        if matches!(
                            inst.kind,
                            SelectedInstructionKind::BitsToFloat32
                                | SelectedInstructionKind::Float32ToBits
                                | SelectedInstructionKind::CopyFloat64
                        ) && !dag_of.contains_key(&input.virtual_register)
                        {
                            broadcast_classes?;
                            if !can_pack(inst) {
                                return None;
                            }
                            let source = uniform
                                .get(&input.virtual_register)
                                .copied()
                                .or_else(|| invariant(input.virtual_register))?;
                            uniform.insert(output.virtual_register, source);
                            continue;
                        }
                        let mut node = *dag_of.get(&input.virtual_register)?;
                        if preserved < inferred_elem_size? * 8 {
                            if widening.is_some() {
                                let normalized = widening::normalize(
                                    &mut dag,
                                    node,
                                    preserved,
                                    signed_lane_width(inst.kind).is_some(),
                                )?;
                                dag_of.insert(output.virtual_register, normalized);
                                continue;
                            }
                            if !promoted || inferred_elem_size != Some(4) {
                                return None;
                            }
                            let shift = 32 - signed_lane_width(inst.kind)?;
                            constraints.keys.packed_shift_left_u32x4_reg?;
                            constraints.keys.packed_shift_right_i32x4_reg?;
                            dag.push(VecDagNode::SignExtend { input: node, shift });
                            node = dag.len() - 1;
                            saw_int_op = true;
                        }
                        dag_of.insert(output.virtual_register, node);
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width }
                        if inst.operands.len() == 2
                            && inferred_elem_size
                                .is_some_and(|e| u16::from(width) == u16::from(e) * 8) =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        let node = *dag_of.get(&src)?;
                        dag_of.insert(dst, node);
                    }

                    SelectedInstructionKind::AddressOffset { .. }
                        if can_narrow && scale_word.is_none() && clamped.is_none() =>
                    {
                        let input = signed_word?;
                        let (scale, result) = saturating::Scale::parse(
                            input,
                            inst,
                            instructions.next()?,
                            instructions.next()?,
                        )?;
                        scale_word = Some(scale);
                        signed_word = Some(result);
                        dag_of.insert(result, *dag_of.get(&input)?);
                    }
                    SelectedInstructionKind::CompareI64
                    | SelectedInstructionKind::CompareI64Immediate { .. }
                    | SelectedInstructionKind::CompareI64Zero
                        if can_narrow && clamped.is_none() =>
                    {
                        let input = signed_word?;
                        let literal = |register| {
                            if let Some(UniformScalar::Literal(value)) = uniform.get(&register) {
                                return Some(*value as i64);
                            }
                            saturating::constant(entry?, live_in(register)?)
                        };
                        let (result, range) =
                            saturating::clamp(input, inst, &mut instructions, literal)?;
                        clamped = Some((result, range, *dag_of.get(&input)?));
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width } if widening.is_some() => {
                        let [input, output] = inst.operands.as_slice() else {
                            return None;
                        };
                        let node = *dag_of.get(&input.virtual_register)?;
                        let normalized = widening::normalize(&mut dag, node, width, false)?;
                        dag_of.insert(output.virtual_register, normalized);
                    }
                    SelectedInstructionKind::BitwiseAndI64Mask { width: 5 } if can_narrow => {
                        let [input, result] = inst.operands.as_slice() else {
                            return None;
                        };
                        masked_count =
                            Some((result.virtual_register, live_in(input.virtual_register)?));
                    }
                    SelectedInstructionKind::WrappingShiftLeftI64 if can_narrow => {
                        let [input, amount, output] = inst.operands.as_slice() else {
                            return None;
                        };
                        let count = amount.virtual_register;
                        let shift = if let Some((masked, source)) = masked_count
                            && masked == count
                        {
                            WordShift::LowFiveBits(source)
                        } else {
                            let register = match uniform.get(&count) {
                                Some(UniformScalar::Gpr(original)) => *original,
                                _ => live_in(count)?,
                            };
                            let entry_block = entry?;
                            if terminator_instruction(&entry_block.terminator)
                                .vreg_defs()
                                .any(|id| id == register)
                            {
                                return None;
                            }
                            let definition = entry_block
                                .instructions
                                .iter()
                                .rev()
                                .find(|inst| inst.vreg_defs().any(|id| id == register))?;
                            if !matches!(
                                definition.kind,
                                SelectedInstructionKind::BitwiseAndI64Mask { width: 5 }
                            ) {
                                return None;
                            }
                            WordShift::Masked(register)
                        };
                        constraints.keys.packed_shift_lanes_i16x8_reg?;
                        constraints.keys.packed_broadcast_gpr?;
                        let input_node = *dag_of.get(&input.virtual_register)?;
                        if shifted_word
                            .replace((output.virtual_register, input_node, shift))
                            .is_some()
                        {
                            return None;
                        }
                    }

                    // Separate induction and address arithmetic before resolving
                    // element inputs. A uniform value cannot establish a lane width.
                    SelectedInstructionKind::SaturatingAdd { .. }
                    | SelectedInstructionKind::SaturatingSubtract { .. }
                    | SelectedInstructionKind::WrappingAddI64
                    | SelectedInstructionKind::ExactAddI64 { .. }
                    | SelectedInstructionKind::WrappingSubtractI64
                    | SelectedInstructionKind::ExactSubtractI64 { .. }
                    | SelectedInstructionKind::WrappingMultiplyI64
                    | SelectedInstructionKind::ExactMultiplyI64 { .. }
                    | SelectedInstructionKind::BitwiseAndI64
                    | SelectedInstructionKind::BitwiseOrI64
                    | SelectedInstructionKind::BitwiseXorI64
                    | SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
                    | SelectedInstructionKind::ScalarFloatBinaryReg { .. } => {
                        // Clamped scalar arithmetic defines one extra scratch.
                        // It is never a lane input and cannot be a live result.
                        let operands = match inst.operands.as_slice() {
                            [left, right, result] => [left, right, result],
                            [left, right, result, scratch]
                                if matches!(
                                    inst.kind,
                                    SelectedInstructionKind::SaturatingAdd { .. }
                                        | SelectedInstructionKind::SaturatingSubtract { .. }
                                ) && scratch.access
                                    == register_model::RegisterOperandAccess::Def
                                    && function
                                        .virtual_register(scratch.virtual_register)?
                                        .origin
                                        == (VirtualRegisterOrigin::InstructionScratch {
                                            instruction: inst.id,
                                            operand: 3,
                                        })
                                    && !function.instructions_and_terminators().any(|user| {
                                        user.vreg_uses()
                                            .any(|used| used == scratch.virtual_register)
                                    }) =>
                            {
                                [left, right, result]
                            }
                            _ => return None,
                        };
                        let [left, right, result] = operands;
                        // The packed carrier must match the complete scalar lane.
                        // No narrowing or mixed-width arithmetic can precede saturation.
                        if matches!(
                            inst.kind,
                            SelectedInstructionKind::SaturatingAdd { .. }
                                | SelectedInstructionKind::SaturatingSubtract { .. }
                        ) && (!x86
                            || !can_pack(inst)
                            || widening.is_some()
                            || recurrence.is_some()
                            || inferred_elem_size != Some(destination_bytes))
                        {
                            return None;
                        }
                        let lhs = left.virtual_register;
                        let rhs = right.virtual_register;
                        let dst = result.virtual_register;
                        if matches!(
                            inst.kind,
                            SelectedInstructionKind::WrappingAddI64
                                | SelectedInstructionKind::ExactAddI64 { .. }
                        ) {
                            // Case A: `iv + 1`
                            if (iv_aliases.contains(&lhs)
                                && uniform.get(&rhs) == Some(&UniformScalar::Literal(1)))
                                || (iv_aliases.contains(&rhs)
                                    && uniform.get(&lhs) == Some(&UniformScalar::Literal(1)))
                            {
                                if dst == iv {
                                    if iv_updated_in_place {
                                        return None;
                                    }
                                    iv_updated_in_place = true;
                                } else if iv_incremented_to.is_none() {
                                    iv_incremented_to = Some(dst);
                                } else {
                                    return None;
                                }
                                continue;
                            }
                            // Only an exact addition proves contiguous source indices
                            // across the group. A wrapping offset could cross zero.
                            if can_narrow
                                && matches!(inst.kind, SelectedInstructionKind::ExactAddI64 { .. })
                                && (iv_aliases.contains(&lhs) || iv_aliases.contains(&rhs))
                            {
                                let offset = if iv_aliases.contains(&lhs) { rhs } else { lhs };
                                if offset_index.replace((dst, live_in(offset)?)).is_some() {
                                    return None;
                                }
                                continue;
                            }
                            // Case B: address calculation `base + iv` or `base + (iv << shift)`
                            if let Some((base, place, shift)) = match_base_plus_index(
                                lhs,
                                rhs,
                                &iv_aliases,
                                &scaled_iv,
                                &desc_loads,
                                &loop_defs,
                                iv,
                            ) {
                                indexed_addr.insert(dst, (base, place, shift));
                                continue;
                            }
                        }
                        if let Some(sum) = recurrence {
                            if inst.id == sum.update {
                                let term = *dag_of.get(&sum.term)?;
                                reduction_root = Some(term);
                                dag_of.insert(dst, term);
                                continue;
                            }
                            // Address and induction additions have already been consumed.
                            // Do not turn an exact or trapping product into an MLA.
                            if inst.kind != SelectedInstructionKind::WrappingMultiplyI64
                                || inst.provenance.has_any_obligations()
                            {
                                return None;
                            }
                        }
                        // A product followed by an addition has two rounding
                        // points. Keep two ordered nodes even for a uniform factor.
                        let op = match inst.kind {
                            SelectedInstructionKind::NearestIeeeFloatArithmetic { form }
                            | SelectedInstructionKind::ScalarFloatBinaryReg { form } => {
                                if form.format != IeeeFloatFormat::Binary32
                                    || inferred_elem_size != Some(4)
                                    || !can_pack(inst)
                                {
                                    return None;
                                }
                                saw_float_op = true;
                                match form.operation {
                                    IeeeFloatArithmeticOperation::Add => VectorBinaryOp::AddF32x4,
                                    IeeeFloatArithmeticOperation::Subtract => {
                                        VectorBinaryOp::SubF32x4
                                    }
                                    IeeeFloatArithmeticOperation::Multiply => {
                                        VectorBinaryOp::MulF32x4
                                    }
                                    IeeeFloatArithmeticOperation::DirectedBinary { .. }
                                    | IeeeFloatArithmeticOperation::DirectedSquareRoot { .. }
                                    | IeeeFloatArithmeticOperation::DirectedFusedMultiplyAdd {
                                        ..
                                    }
                                    | IeeeFloatArithmeticOperation::Divide
                                    | IeeeFloatArithmeticOperation::Minimum
                                    | IeeeFloatArithmeticOperation::Maximum
                                    | IeeeFloatArithmeticOperation::Negate
                                    | IeeeFloatArithmeticOperation::SquareRoot
                                    | IeeeFloatArithmeticOperation::ConvertFormat
                                    | IeeeFloatArithmeticOperation::FromInteger(_)
                                    | IeeeFloatArithmeticOperation::TruncateToInteger { .. }
                                    | IeeeFloatArithmeticOperation::MultiplyThenAdd
                                    | IeeeFloatArithmeticOperation::FusedMultiplyAdd
                                    | IeeeFloatArithmeticOperation::IsNan
                                    | IeeeFloatArithmeticOperation::IsInfinite
                                    | IeeeFloatArithmeticOperation::IsFinite
                                    | IeeeFloatArithmeticOperation::IsNormal
                                    | IeeeFloatArithmeticOperation::IsSubnormal
                                    | IeeeFloatArithmeticOperation::Classify
                                    | IeeeFloatArithmeticOperation::Compare(_) => return None,
                                }
                            }
                            _ => {
                                saw_int_op = true;
                                VectorBinaryOp::integer(inst.kind, inferred_elem_size?)?
                            }
                        };
                        let (left, right) = match (dag_of.get(&lhs), dag_of.get(&rhs)) {
                            (Some(&left), Some(&right)) => (left, right),
                            (None, None) => return None,
                            (left, right) => {
                                broadcast_classes?;
                                if (saw_float_op && !supports_extensions)
                                    || !can_pack(inst)
                                    || !matches!(
                                        inst.kind,
                                        SelectedInstructionKind::WrappingAddI64
                                            | SelectedInstructionKind::SaturatingAdd { .. }
                                            | SelectedInstructionKind::SaturatingSubtract { .. }
                                            | SelectedInstructionKind::WrappingSubtractI64
                                            | SelectedInstructionKind::WrappingMultiplyI64
                                            | SelectedInstructionKind::BitwiseAndI64
                                            | SelectedInstructionKind::BitwiseOrI64
                                            | SelectedInstructionKind::BitwiseXorI64
                                            | SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
                                            | SelectedInstructionKind::ScalarFloatBinaryReg { .. }
                                    )
                                {
                                    return None;
                                }
                                let scalar = if left.is_none() { lhs } else { rhs };
                                if iv_aliases.contains(&scalar) {
                                    return None;
                                }
                                let source = match uniform.get(&scalar) {
                                    Some(&value) => value,
                                    None => invariant(scalar)?,
                                };
                                let broadcast = if let Some(&index) = broadcasts.get(&source) {
                                    index
                                } else {
                                    let index = dag.len();
                                    dag.push(VecDagNode::Broadcast(source));
                                    broadcasts.insert(source, index);
                                    index
                                };
                                (
                                    left.copied().unwrap_or(broadcast),
                                    right.copied().unwrap_or(broadcast),
                                )
                            }
                        };
                        dag_of.insert(dst, dag.len());
                        dag.push(VecDagNode::Binary {
                            op,
                            lhs: left,
                            rhs: right,
                        });
                    }

                    // 12. Single unit-stride element store.
                    SelectedInstructionKind::StoreIndexed {
                        byte_offset,
                        byte_size,
                        scale,
                    } if (byte_offset == 0 || promoted && byte_offset > 0)
                        && byte_size == scale
                        && matches!(byte_size, 1 | 2 | 4) =>
                    {
                        if store_info.is_some() || inst.operands.len() != 3 {
                            return None;
                        }
                        let base_reg = inst.operands[0].virtual_register;
                        let idx_reg = inst.operands[1].virtual_register;
                        let val_reg = inst.operands[2].virtual_register;
                        if !iv_aliases.contains(&idx_reg) {
                            return None;
                        }
                        let (base, desc_place) = resolve_base(base_reg, &desc_loads)?;
                        let base = base.indexed_field(byte_offset)?;
                        let narrowing = can_narrow
                            && matches!(byte_size, 1 | 2)
                            && inferred_elem_size == Some(4);
                        let place = if narrowing {
                            place_index.mixed_width_parameter(
                                function,
                                entry?,
                                structural?,
                                base,
                            )?
                        } else {
                            access_place(base, desc_place, inst.id)?
                        };
                        let val_node = if narrowing {
                            let (node, conversion) = if let Some((result, range, node)) = clamped {
                                if result != val_reg
                                    || byte_size != range.bytes()
                                    || shifted_word.is_some()
                                    || scale_word.is_some_and(|scale| !scale.supported(constraints))
                                {
                                    return None;
                                }
                                constraints
                                    .keys
                                    .packed_narrow_i32x4_to_i16x4_saturating_reg?;
                                if byte_size == 1 {
                                    constraints
                                        .keys
                                        .packed_narrow_i16x8_to_u8x8_saturating_reg?;
                                    constraints.keys.packed_store32_indexed?;
                                }
                                (node, NarrowConversion::Saturating(range, scale_word))
                            } else {
                                if byte_size != 2 || scale_word.is_some() {
                                    return None;
                                }
                                constraints.keys.packed_narrow_i32x4_to_i16x4_wrapping_reg?;
                                match shifted_word {
                                    Some((result, node, shift)) if result == val_reg => {
                                        (node, NarrowConversion::Wrapping(Some(shift)))
                                    }
                                    None => {
                                        (*dag_of.get(&val_reg)?, NarrowConversion::Wrapping(None))
                                    }
                                    _ => return None,
                                }
                            };
                            if byte_size == 2 {
                                constraints.keys.packed_store64_indexed?;
                            }
                            let [
                                VecDagNode::Load {
                                    base: source,
                                    place: source_place,
                                    ..
                                },
                            ] = dag.as_mut_slice()
                            else {
                                return None;
                            };
                            let (origin, source_displacement) =
                                place_index.projected_parameter(function, source.root_vreg())?;
                            *source_place = origin;
                            narrow = Some(NarrowStore {
                                source: *source,
                                source_displacement,
                                source_offset,
                                conversion,
                            });
                            node
                        } else {
                            if !check_elem_size(&mut inferred_elem_size, byte_size) {
                                return None;
                            }
                            *dag_of.get(&val_reg)?
                        };
                        store_info = Some((base, place, val_node, byte_size, inst.id));
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size,
                    } if matches!(byte_size, 1 | 2 | 4) && (byte_offset == 0 || promoted) => {
                        if store_info.is_some() || inst.operands.len() != 2 {
                            return None;
                        }
                        if !check_elem_size(&mut inferred_elem_size, byte_size) {
                            return None;
                        }
                        let addr = inst.operands[0].virtual_register;
                        let val_reg = inst.operands[1].virtual_register;
                        let (base, addr_place, shift) = *indexed_addr.get(&addr)?;
                        let base = if byte_offset != 0 {
                            constraints.keys.address_offset?;
                            let BasePointerSource::Direct { ptr_vreg } = base else {
                                return None;
                            };
                            BasePointerSource::Field {
                                root: ptr_vreg,
                                byte_offset,
                            }
                        } else {
                            base
                        };
                        if Some(shift) != shift_for_size(byte_size) {
                            return None;
                        }
                        let place = access_place(base, addr_place, inst.id)?;
                        let val_node = *dag_of.get(&val_reg)?;
                        store_info = Some((base, place, val_node, byte_size, inst.id));
                    }

                    // Anything else (calls, traps, atomics, barriers, unknown ops): fail closed!
                    _ => return None,
                }
            }
        }
        Some(())
    })();
    if body_ok.is_none() {
        return Err("body_inst_rejected");
    }

    // Only the induction and the proved sum may change on the backedge.
    for binding in backedge_bindings {
        if let selected_instructions::SelectedValueTransport::Registers {
            parameter,
            argument,
        } = binding.transport
        {
            if parameter == iv {
                if iv_incremented_to == Some(argument) && !iv_updated_in_place {
                    iv_updated_in_place = true;
                } else {
                    return Err("backedge_iv_mismatch");
                }
            } else if parameter != argument && recurrence.is_none() {
                return Err("extra_loop_carried_param");
            } else if recurrence.is_some() && loop_defs.contains(&parameter) {
                return Err("redefined_reduction_parameter");
            }
        }
    }

    // Both output forms require exactly one unit increment.
    if !iv_updated_in_place {
        return Err("iv_not_updated_in_place");
    }
    // Pick a valid `OperationId` for `SelectedBlockOrigin::Operation` / `OperationContinuation`.
    let owner_op = header
        .instructions
        .iter()
        .chain(std::iter::once(terminator_instruction(&header.terminator)))
        .chain(loop_blocks.iter().flat_map(|&bid| {
            cfg_index
                .block(function, bid)
                .into_iter()
                .flat_map(|block| block.instructions.iter())
        }))
        .find_map(|inst| inst.provenance.operations.first().copied())
        .ok_or("no_owner_op")?;

    let candidate = |domain, output, dag, root| VectorizableLoop {
        header_block: header.id,
        latch: loop_blocks[loop_blocks.len() - 1],
        header_src_block,
        owner_op,
        iv,
        limit,
        domain,
        output,
        dag,
        root,
        narrow,
        widening: widening.is_some(),
    };
    if let Some(sum) = recurrence {
        if inferred_elem_size != Some(4) || saw_float_op || store_info.is_some() {
            return Err("not_a_word_sum");
        }
        let (root, reduction) = sum
            .finish(
                &mut dag,
                reduction_root.ok_or("no_sum")?,
                constraints,
                header,
                reloads,
            )
            .ok_or("unsupported_reduction")?;
        return Ok(candidate(
            ElementDomain::Int { elem_size: 4 },
            LoopOutput::Reduce(reduction),
            dag,
            root,
        ));
    }
    let (dst_base, dst_place, store_root, store_size, store_instruction) =
        store_info.ok_or("no_store")?;
    if narrow.is_none()
        && (offset_index.is_some()
            || masked_count.is_some()
            || shifted_word.is_some()
            || clamped.is_some()
            || scale_word.is_some())
    {
        return Err("requires_narrow_store");
    }
    if let Some(narrow) = narrow
        && (dag.len() != 1
            || store_root != 0
            || matches!(dst_base, BasePointerSource::Field { .. })
            || matches!(narrow.source, BasePointerSource::Field { .. }))
    {
        return Err("unproved_narrow_store");
    }
    let elem_size = if narrow.is_some() { 4 } else { store_size };
    if saw_float_op && (saw_int_op || widening.is_some()) {
        return Err("mixed_float_int");
    }
    let domain = if saw_float_op {
        if elem_size != 4 {
            return Err("float_non_4byte");
        }
        ElementDomain::Float32
    } else {
        ElementDomain::Int { elem_size }
    };

    if matches!(limit, LoopLimit::Constant(end) if end < domain.vector_lanes()) {
        return Err("no_complete_vector");
    }

    // A single, disjoint load and store is an identity copy. Its promotion
    // requires the separate vector-copy policy at candidate selection.
    let store_root = if let Some(width) = widening {
        widening::select(&mut dag, store_root, width, constraints, !x86)
            .ok_or("unproved_widening")?
    } else {
        store_root
    };
    let mut src_places = Vec::new();
    let mut has_binary_op = false;
    let mut has_signed_map = false;
    for node in &dag {
        match node {
            VecDagNode::Widening(operation) => {
                if !x86 {
                    operation
                        .instruction(constraints)
                        .ok_or("missing_widening_key")?;
                }
            }
            VecDagNode::Load {
                base,
                place,
                instruction,
                lane_bytes,
            } => {
                if widening.is_some() {
                    if *lane_bytes < elem_size
                        && u64::from(*lane_bytes) * domain.vector_lanes() == 8
                        && constraints.keys.packed_load64_zero_extend_indexed.is_none()
                    {
                        return Err("missing_indexed_half_vector_load");
                    }
                    // Every widening load precedes the single store and uses
                    // the unmodified induction index. Only the exact same
                    // address and width may read the old destination lane.
                    if *base == dst_base && *place == dst_place && *lane_bytes == store_size {
                        continue;
                    }
                    if *place == dst_place || base.root_vreg() == dst_base.root_vreg() {
                        return Err("overlapping_widening_input");
                    }
                }
                if narrow.is_some() && *place == dst_place {
                    return Err("overlapping_narrow_store");
                }
                if promoted && *place == dst_place {
                    let load = place_index
                        .access(function, *instruction)
                        .ok_or("missing_read")?;
                    let store = place_index
                        .access(function, store_instruction)
                        .ok_or("missing_write")?;
                    if !disjoint_array_fields(
                        entry.ok_or("missing_entry")?,
                        limit,
                        elem_size,
                        (load, *base),
                        (store, dst_base),
                    ) {
                        return Err("overlapping_or_unknown_fields");
                    }
                } else {
                    if base.root_vreg() == dst_base.root_vreg() {
                        return Err("same_base_vreg");
                    }
                    src_places.push(*place);
                }
            }
            VecDagNode::SignExtend { .. } => has_signed_map = true,
            VecDagNode::Broadcast(_) => {}
            VecDagNode::Binary { op, .. } => {
                op.kind_and_key(constraints).ok_or("missing_simd_key")?;
                has_binary_op = true;
            }
        }
    }
    if promoted && !has_signed_map && narrow.is_none() && widening.is_none() {
        return Err("no_signed_map");
    }
    if widening.is_none()
        && !has_binary_op
        && !has_signed_map
        && !matches!(dag.as_slice(), [VecDagNode::Load { .. }])
    {
        return Err("not_an_identity_copy");
    }

    // Guarantee 1: Stage-03 non-aliasing / disjointness proof.
    if src_places.is_empty() {
        if !promoted
            || !dag
                .iter()
                .any(|node| matches!(node, VecDagNode::Load { .. }))
            || !structural.is_some_and(|contract| {
                contract.parameters.iter().any(|parameter| {
                    parameter.semantic.place == dst_place
                        && parameter_is_exclusive(contract, parameter)
                })
            })
        {
            return Err("nonexclusive_field_base");
        }
    } else if !proves_stage03_disjointness(structural, dst_place, &src_places) {
        return Err("disjointness_unproven");
    }

    Ok(candidate(
        domain,
        LoopOutput::Store {
            base: dst_base,
            place: dst_place,
            instruction: store_instruction,
        },
        dag,
        store_root,
    ))
}

pub(super) fn match_base_plus_index(
    lhs: VirtualRegisterId,
    rhs: VirtualRegisterId,
    iv_aliases: &VregSet,
    scaled_iv: &VregTable<u8>,
    desc_loads: &VregTable<(BasePointerSource, Option<PlaceId>)>,
    loop_defs: &VregSet,
    iv: VirtualRegisterId,
) -> Option<(BasePointerSource, Option<PlaceId>, u8)> {
    let try_pair = |base_reg: VirtualRegisterId, idx_reg: VirtualRegisterId| {
        let shift = if iv_aliases.contains(&idx_reg) {
            0
        } else {
            *scaled_iv.get(&idx_reg)?
        };
        let (base, place) = if let Some(&entry) = desc_loads.get(&base_reg) {
            entry
        } else if !loop_defs.contains(&base_reg) && base_reg != iv {
            (BasePointerSource::Direct { ptr_vreg: base_reg }, None)
        } else {
            return None;
        };
        Some((base, place, shift))
    };
    try_pair(lhs, rhs).or_else(|| try_pair(rhs, lhs))
}
