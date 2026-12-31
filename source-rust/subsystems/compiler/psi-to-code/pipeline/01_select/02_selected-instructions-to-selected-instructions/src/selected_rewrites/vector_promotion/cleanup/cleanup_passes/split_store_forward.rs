// Split 32-bit store-to-64-bit load forwarding.

use super::*;

#[derive(Clone, Copy)]
enum SplitStore32Val {
    Gpr(VirtualRegisterId),
    Xmm(VirtualRegisterId),
    Zero,
}

/// Same-block store-to-load forwarding for split 32-bit local stores feeding a
/// 64-bit load (`Store32(off) + Store32(off+4) -> Load64(off)` or
/// `PackedStore32(off) + PackedStore32(off+4) -> Load64(off)`).
///
/// Eliminates the ~20-30 cycle x86-64 Store-To-Load Forwarding (STLF) stall on
/// local staging arrays (e.g. `[f32; 2]` stereo outputs in `swr` and `[u32; 4]`
/// pixel blocks in WebP). Returns the non-escaping `LocalStorageSlotId`s that
/// were forwarded so downstream dead-store elimination can drop the dead local
/// 32-bit stores too.
#[derive(Default)]
pub(in crate::selected_rewrites::vector_promotion) struct SplitStoreScratch {
    flags: crate::selected_rewrites::vector_promotion::strength_reduce::FlagLivenessScratch,
    frame_ptr: StampMap<(LocalStorageSlotId, u32)>,
    fptr_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)>,
    fptr_worklist: Vec<VirtualRegisterId>,
    escaped_local: FlatSet<LocalStorageSlotId>,
    edge_only_escaped: FlatSet<LocalStorageSlotId>,
    obligation_read_insts: StampSet,
    zero_gpr_vregs: StampSet,
    zero_vec_vregs: StampSet,
    zero_high64_vec_vregs: StampSet,
    block_idx_by_id: StampMap<usize>,
    stores32: FlatMap<(LocalStorageSlotId, u32), SplitStore32Val>,
    stores64_vec: FlatMap<(LocalStorageSlotId, u32), StoredVec64>,
    edge_defs: StampSet,
    candidate_blocks: ScratchArena<usize>,
}

#[derive(Clone, Copy)]
enum StoredVec64 {
    Low(VirtualRegisterId),
    High(VirtualRegisterId),
}

#[derive(Clone, Copy)]
pub(in crate::selected_rewrites::vector_promotion) struct SplitStoreTarget<'a> {
    pub(in crate::selected_rewrites::vector_promotion) environment:
        &'a ValidatedTargetRegisterEnvironment,
    pub(in crate::selected_rewrites::vector_promotion) keys: &'a SelectedConstraintKeys,
    pub(in crate::selected_rewrites::vector_promotion) packed_keys: &'a PackedRegKeys,
    pub(in crate::selected_rewrites::vector_promotion) vec128_class: RegisterClassId,
    pub(in crate::selected_rewrites::vector_promotion) gpr64_class: RegisterClassId,
}

#[cfg(test)]
pub(in crate::selected_rewrites::vector_promotion) fn forward_split_store32_to_load64(
    function: &mut SelectedFunction,
    target: SplitStoreTarget<'_>,
    is_multi_def: impl Fn(VirtualRegisterId) -> bool,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    on_delete_mem: impl FnMut(SelectedInstructionId),
) -> Vec<LocalStorageSlotId> {
    SplitStoreScratch::default().forward_split_store32_to_load64(
        function,
        target,
        is_multi_def,
        next_inst_id,
        next_vreg_id,
        on_delete_mem,
    )
}

impl SplitStoreScratch {
    pub(in crate::selected_rewrites::vector_promotion) fn forward_split_store32_to_load64(
        &mut self,
        function: &mut SelectedFunction,
        target: SplitStoreTarget<'_>,
        is_multi_def: impl Fn(VirtualRegisterId) -> bool,
        next_inst_id: &mut u32,
        next_vreg_id: &mut u32,
        mut on_delete_mem: impl FnMut(SelectedInstructionId),
    ) -> Vec<LocalStorageSlotId> {
        let scratch = self;
        let SplitStoreTarget {
            environment,
            keys,
            packed_keys,
            vec128_class,
            gpr64_class,
        } = target;
        let mut forwarded_slots: Vec<LocalStorageSlotId> = Vec::new();
        if function.local_storage_slots.is_empty() {
            return forwarded_slots;
        }
        let Some(copy_row) = environment.constraint(keys.copy_i64) else {
            return forwarded_slots;
        };
        let Some(ext_row) = environment.constraint(keys.extend_integer_word) else {
            return forwarded_slots;
        };
        let Some(or_row) = environment.constraint(keys.subtract_i64) else {
            return forwarded_slots;
        };
        let mat_row = environment.constraint(keys.materialize_i64).filter(|row| {
            row.operands.len() == 1
                && row.implicit_uses.is_empty()
                && row.operands[0].fixed_view.is_none()
                && row.operands[0].tied_to.is_none()
                && row.operands[0].class == gpr64_class
        });
        let is_untied = |row: &RegisterInstructionConstraint, expected: usize| {
            row.operands.len() == expected
                && row.implicit_uses.is_empty()
                && row
                    .operands
                    .iter()
                    .all(|operand| operand.fixed_view.is_none() && operand.tied_to.is_none())
        };
        let gpr_combine_ok = is_untied(copy_row, 2)
            && is_untied(ext_row, 2)
            && is_untied(or_row, 3)
            && copy_row
                .operands
                .iter()
                .all(|operand| operand.class == gpr64_class)
            && ext_row
                .operands
                .iter()
                .all(|operand| operand.class == gpr64_class)
            && or_row
                .operands
                .iter()
                .all(|operand| operand.class == gpr64_class);
        let vec_to_gpr64 = (|| {
            let candidates = [
                (keys.packed_to_gpr64, SelectedInstructionKind::PackedToGpr64),
                (keys.float64_to_bits, SelectedInstructionKind::Float64ToBits),
            ];
            for (opt_key, kind) in candidates {
                if let Some(key) = opt_key
                    && let Some(row) = environment.constraint(key)
                    && is_untied(row, 2)
                    && row.operands[0].class == vec128_class
                    && row.operands[1].class == gpr64_class
                {
                    return Some((kind, key, row));
                }
            }
            None
        })();
        let vec_to_gpr32 = (|| {
            let f2b_key = keys.float32_to_bits?;
            let f2b_row = environment.constraint(f2b_key)?;
            if !is_untied(f2b_row, 2)
                || f2b_row.operands[0].class != vec128_class
                || f2b_row.operands[1].class != gpr64_class
            {
                return None;
            }
            Some((f2b_key, f2b_row))
        })();
        let vec_hi_to_gpr64 = (|| {
            let hi_key = keys.packed_high_to_gpr64?;
            let hi_row = environment.constraint(hi_key)?;
            if !is_untied(hi_row, 2)
                || hi_row.operands[0].class != vec128_class
                || hi_row.operands[1].class != gpr64_class
            {
                return None;
            }
            Some((hi_key, hi_row))
        })();
        let xmm_combine = (|| {
            let shuf_row = environment.constraint(packed_keys.shuffle_reg)?;
            let (f2b_kind, f2b_key, f2b_row) = vec_to_gpr64?;
            if !is_untied(shuf_row, 3) {
                return None;
            }
            if !shuf_row
                .operands
                .iter()
                .all(|operand| operand.class == vec128_class)
            {
                return None;
            }
            Some((
                packed_keys.shuffle_reg,
                shuf_row,
                f2b_kind,
                f2b_key,
                f2b_row,
            ))
        })();
        let vec_copy128 = (|| {
            let copy_key =
                keys.for_semantic(selected_instructions::MachineSemanticKind::PackedCopy128Reg)?;
            let copy_row = environment.constraint(copy_key)?;
            if !is_untied(copy_row, 2)
                || copy_row.operands[0].class != vec128_class
                || copy_row.operands[1].class != vec128_class
            {
                return None;
            }
            Some((copy_key, copy_row))
        })();
        if !gpr_combine_ok
            && xmm_combine.is_none()
            && vec_to_gpr64.is_none()
            && vec_to_gpr32.is_none()
            && vec_hi_to_gpr64.is_none()
            && vec_copy128.is_none()
        {
            return forwarded_slots;
        }
        let mut has_store32 = false;
        let mut has_forward_load = false;
        let mut has_any_jump_prescan = false;
        let candidate_blocks = scratch.candidate_blocks.reset();
        for (block_idx, block) in function.blocks.iter().enumerate() {
            if matches!(block.terminator, SelectedTerminator::Jump { .. }) {
                has_any_jump_prescan = true;
            }
            let mut block_has_store32 = false;
            let mut block_has_forward_load = false;
            for inst in &block.instructions {
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::Store { byte_size: 4, .. }
                        | SelectedInstructionKind::Store32Frame { .. }
                        | SelectedInstructionKind::PackedStore32 { .. }
                        | SelectedInstructionKind::PackedStore64 { .. }
                        | SelectedInstructionKind::PackedStore128 { .. }
                        | SelectedInstructionKind::PackedStore128Frame { .. }
                ) {
                    block_has_store32 = true;
                    has_store32 = true;
                } else if matches!(
                    inst.kind,
                    SelectedInstructionKind::Load64 { .. }
                        | SelectedInstructionKind::Load64Frame { .. }
                        | SelectedInstructionKind::Load32 { .. }
                        | SelectedInstructionKind::Load32Frame { .. }
                        | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                ) {
                    block_has_forward_load = true;
                    has_forward_load = true;
                }
                if block_has_store32 && block_has_forward_load {
                    break;
                }
            }
            if block_has_store32 && block_has_forward_load {
                candidate_blocks.push(block_idx);
            }
        }
        if !has_store32
            || !has_forward_load
            || (!has_any_jump_prescan && candidate_blocks.is_empty())
        {
            return forwarded_slots;
        }

        // Track local frame pointers (`FrameAddress { slot: Local(s), byte_offset }`,
        // propagated through `CopyI64` and `AddressOffset`) in one block scan + worklist.
        let frame_ptr = &mut scratch.frame_ptr;
        frame_ptr.clear();
        let fptr_edges = &mut scratch.fptr_edges;
        fptr_edges.clear();
        let fptr_worklist = &mut scratch.fptr_worklist;
        fptr_worklist.clear();
        let mut frame_ptr_count = 0usize;
        for block in &function.blocks {
            for inst in &block.instructions {
                if let SelectedInstructionKind::FrameAddress {
                    slot: packed_slot,
                    byte_offset,
                } = inst.kind
                    && let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                    && !inst.operands.is_empty()
                {
                    let destination_register = inst.operands[0].virtual_register;
                    if !is_multi_def(destination_register) {
                        if frame_ptr
                            .insert(destination_register.0, (slot, byte_offset))
                            .is_none()
                        {
                            frame_ptr_count += 1;
                        }
                        fptr_worklist.push(destination_register);
                    }
                } else if let SelectedInstructionKind::CopyI64 = inst.kind
                    && inst.operands.len() == 2
                {
                    let src = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if !is_multi_def(destination_register) {
                        fptr_edges.push((src, destination_register, 0));
                    }
                } else if let SelectedInstructionKind::AddressOffset { byte_offset } = inst.kind
                    && inst.operands.len() == 2
                {
                    let src = inst.operands[0].virtual_register;
                    let destination_register = inst.operands[1].virtual_register;
                    if !is_multi_def(destination_register) {
                        fptr_edges.push((src, destination_register, byte_offset));
                    }
                }
            }
        }
        if frame_ptr_count == 0 {
            return forwarded_slots;
        }
        if !fptr_edges.is_empty() {
            if fptr_edges.len() > 1 {
                fptr_edges.sort_unstable_by_key(|&(src, _, _)| src);
            }
            while let Some(src) = fptr_worklist.pop() {
                let Some(&(slot, off)) = frame_ptr.get(src.0) else {
                    continue;
                };
                let start = fptr_edges.partition_point(|&(edge_src, _, _)| edge_src < src);
                for &(edge_src, destination_register, delta) in &fptr_edges[start..] {
                    if edge_src != src {
                        break;
                    }
                    if let Some(sum) = off.checked_add(delta)
                        && !frame_ptr.contains_key(destination_register.0)
                    {
                        frame_ptr.insert(destination_register.0, (slot, sum));
                        fptr_worklist.push(destination_register);
                    }
                }
            }
        }

        // Determine which local slots never escape (never passed to calls, never
        // returned, never stored into memory, never used in successor edges, and
        // never derived into an untracked register).
        let escaped_local = &mut scratch.escaped_local;
        escaped_local.clear();
        let edge_only_escaped = &mut scratch.edge_only_escaped;
        edge_only_escaped.clear();
        for block in &function.blocks {
            for inst in &block.instructions {
                if let SelectedInstructionKind::FrameAddress {
                    slot: packed_slot, ..
                } = inst.kind
                    && let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                    && (inst.operands.is_empty()
                        || !frame_ptr.contains_key(inst.operands[0].virtual_register.0))
                {
                    escaped_local.insert(slot);
                } else if let Some(selected_instructions::InstructionSlotRef::DedicatedLocal {
                    slot,
                    ..
                }) = inst.kind.slot_ref()
                {
                    escaped_local.insert(slot);
                }
                for (pos, operand) in inst.operands.iter().enumerate() {
                    if matches!(operand.access, RegisterOperandAccess::Def) {
                        continue;
                    }
                    let Some(&(slot, _)) = frame_ptr.get(operand.virtual_register.0) else {
                        continue;
                    };
                    let safe_propagated_ptr = pos == 0
                        && matches!(
                            inst.kind,
                            SelectedInstructionKind::CopyI64
                                | SelectedInstructionKind::AddressOffset { .. }
                        )
                        && inst.operands.len() == 2
                        && frame_ptr.contains_key(inst.operands[1].virtual_register.0);
                    let safe_use = safe_propagated_ptr
                        || (pos == 0
                            && (matches!(
                                inst.kind,
                                SelectedInstructionKind::CopyBytes
                                    | SelectedInstructionKind::ZeroBytes
                            ) || pointer_access(&inst.kind).is_some()));
                    let safe_copy_src =
                        pos == 1 && matches!(inst.kind, SelectedInstructionKind::CopyBytes);
                    if !safe_use && !safe_copy_src {
                        escaped_local.insert(slot);
                    }
                }
            }
            let term = terminator_instruction(&block.terminator);
            if let Some(slot) = term.kind.local_slot() {
                edge_only_escaped.insert(slot);
            }
            for operand in &term.operands {
                if let Some(&(slot, _)) = frame_ptr.get(operand.virtual_register.0) {
                    edge_only_escaped.insert(slot);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                successor_registers(succ, |role, r| {
                    if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                        && let Some(&(slot, _)) = frame_ptr.get(r.0)
                    {
                        edge_only_escaped.insert(slot);
                    }
                });
                if matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation) {
                    // EdgeTransfer blocks have already materialized their structural_bindings
                    // and structural_case loads as explicit instructions in the block body.
                    continue;
                }
                for sb in &succ.structural_bindings {
                    match sb.transport {
                        selected_instructions::SelectedStructuralTransport::Address {
                            base: selected_instructions::SelectedAddressBase::Local(slot),
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            base: selected_instructions::SelectedAddressBase::Local(slot),
                            ..
                        } => {
                            edge_only_escaped.insert(slot);
                        }
                        selected_instructions::SelectedStructuralTransport::Address { .. }
                        | selected_instructions::SelectedStructuralTransport::ScalarReference {
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::WholeValue {
                            ..
                        }
                        | selected_instructions::SelectedStructuralTransport::Unused => {}
                    }
                }
                if let Some(case) = &succ.structural_case
                    && let selected_instructions::SelectedCaseDispatchSource::Local { slot } =
                        case.source
                {
                    edge_only_escaped.insert(slot);
                }
            }
        }

        let u64_ty = ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"),
        );
        let mut added_vregs: Vec<VirtualRegister> = Vec::new();
        let ranges_overlap = |a: u32, alen: u32, b: u32, blen: u32| -> bool {
            let a_end = u64::from(a) + u64::from(alen);
            let b_end = u64::from(b) + u64::from(blen);
            u64::from(a) < b_end && u64::from(b) < a_end
        };

        let flag_units = environment
            .constraint(keys.compare_i64)
            .map(|row| row.implicit_defs.as_slice())
            .unwrap_or(&[]);
        let flags_scratch = &mut scratch.flags;
        let mut flags_live_on_entry: Option<Vec<bool>> = None;
        let obligation_read_insts = &mut scratch.obligation_read_insts;
        obligation_read_insts.clear();
        // Structural payload observations are proof anchors even for plain
        // reads. Keep their defining loads intact across split-store forwarding.
        for register in &function.virtual_registers {
            if let VirtualRegisterOrigin::StructuralObservation { instruction, .. } =
                register.origin
            {
                obligation_read_insts.insert(instruction.0);
            }
        }
        for access in &function.memory_accesses {
            if super::licm::is_obligation_read_role(&access.role) {
                obligation_read_insts.insert(access.instruction.0);
            }
        }
        let replacement_units_dead_after =
            |remaining: &[SelectedInstruction],
             terminator: &SelectedTerminator,
             original: &SelectedInstruction,
             replacement_rows: &[&RegisterInstructionConstraint],
             flags_scratch: &mut crate::selected_rewrites::vector_promotion::strength_reduce::FlagLivenessScratch,
             blocks: &selected_instructions::SelectedBlocks,
             flags_live_on_entry: &mut Option<Vec<bool>>| {
                for row in replacement_rows {
                    for unit in row.implicit_defs.iter().chain(row.clobbers.iter()) {
                        if original.implicit_defs.contains(unit) || original.clobbers.contains(unit)
                        {
                            continue;
                        }
                        let mut killed = false;
                        for after in remaining
                            .iter()
                            .chain(std::iter::once(terminator_instruction(terminator)))
                        {
                            if after.implicit_uses.contains(unit) {
                                return false;
                            }
                            if after.implicit_defs.contains(unit) || after.clobbers.contains(unit) {
                                killed = true;
                                break;
                            }
                        }
                        if !killed {
                            if !flag_units.contains(unit) {
                                return false;
                            }
                            let live = flags_live_on_entry.get_or_insert_with(|| {
                                flags_scratch.compute(blocks, flag_units).to_vec()
                            });
                            if !super::strength_reduce::flags_dead_into_successors(terminator, live)
                            {
                                return false;
                            }
                        }
                    }
                }
                true
            };

        let is_aarch64 = environment.target().architecture == target::Architecture::Aarch64;
        let zero_gpr_vregs = &mut scratch.zero_gpr_vregs;
        zero_gpr_vregs.clear();
        let zero_vec_vregs = &mut scratch.zero_vec_vregs;
        zero_vec_vregs.clear();
        let zero_high64_vec_vregs = &mut scratch.zero_high64_vec_vregs;
        zero_high64_vec_vregs.clear();
        let mut has_zero_init = false;
        for block in &function.blocks {
            for inst in &block.instructions {
                if let SelectedInstructionKind::MaterializeI64 {
                    value:
                        selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
                        | selected_instructions::SelectedInt64Immediate::SIGNED_ZERO,
                } = inst.kind
                    && inst.operands.len() == 1
                    && !is_multi_def(inst.operands[0].virtual_register)
                {
                    zero_gpr_vregs.insert(inst.operands[0].virtual_register.0);
                    has_zero_init = true;
                } else if let SelectedInstructionKind::PackedMaterializeZero = inst.kind
                    && inst.operands.len() == 1
                    && !is_multi_def(inst.operands[0].virtual_register)
                {
                    let destination_register = inst.operands[0].virtual_register;
                    zero_vec_vregs.insert(destination_register.0);
                    zero_high64_vec_vregs.insert(destination_register.0);
                    has_zero_init = true;
                } else if let SelectedInstructionKind::PackedFromGpr64ZeroExtend
                | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
                | SelectedInstructionKind::PackedLoad64ZeroExtend { .. } = inst.kind
                    && inst.operands.len() == 2
                    && !is_multi_def(inst.operands[1].virtual_register)
                {
                    zero_high64_vec_vregs.insert(inst.operands[1].virtual_register.0);
                } else if let SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
                | SelectedInstructionKind::PackedLoad32ScaledIndexed { .. }
                | SelectedInstructionKind::PackedLoad64ZeroExtendIndexed { .. } =
                    inst.kind
                    && inst.operands.len() == 3
                    && !is_multi_def(inst.operands[2].virtual_register)
                {
                    zero_high64_vec_vregs.insert(inst.operands[2].virtual_register.0);
                } else if let SelectedInstructionKind::PackedBroadcastGpr {
                    half_width: true, ..
                } = inst.kind
                    && is_aarch64
                    && inst.operands.len() == 2
                    && !is_multi_def(inst.operands[1].virtual_register)
                {
                    // AArch64 `dup.{8b,4h,2s}` (Q=0) clears bits 64..127.
                    zero_high64_vec_vregs.insert(inst.operands[1].virtual_register.0);
                }
            }
        }
        let (has_settlements, settled_blocks) = collect_settled_blocks(function);
        let block_count = function.blocks.len();
        let has_any_jump = block_count > 1
            && function
                .blocks
                .iter()
                .any(|block| matches!(block.terminator, SelectedTerminator::Jump { .. }));
        let mut pred_count: Vec<usize> = if has_any_jump {
            vec![0; block_count]
        } else {
            Vec::new()
        };
        let mut single_pred_jump: Vec<Option<usize>> = if has_any_jump {
            vec![None; block_count]
        } else {
            Vec::new()
        };
        let mut has_any_single_pred_jump = false;
        let block_idx_by_id = &mut scratch.block_idx_by_id;
        block_idx_by_id.clear();
        if has_any_jump {
            for (idx, block) in function.blocks.iter().enumerate() {
                block_idx_by_id.insert(block.id.0, idx);
            }
            for block in &function.blocks {
                for succ in terminator_successors(&block.terminator) {
                    if let Some(&target_idx) = block_idx_by_id.get(succ.block.0) {
                        pred_count[target_idx] += 1;
                    }
                }
            }
            for (pred_idx, block) in function.blocks.iter().enumerate() {
                if let SelectedTerminator::Jump {
                    instruction: jump_inst,
                    successor,
                } = &block.terminator
                    && !jump_inst.kind.is_call_or_barrier()
                    && let Some(&target_idx) = block_idx_by_id.get(successor.block.0)
                    && target_idx != 0
                    && target_idx != pred_idx
                    && pred_count[target_idx] == 1
                {
                    single_pred_jump[target_idx] = Some(pred_idx);
                    has_any_single_pred_jump = true;
                }
            }
        }
        if !has_any_single_pred_jump && scratch.candidate_blocks.as_slice().is_empty() {
            return forwarded_slots;
        }
        let mut visit_order: Vec<usize> = Vec::new();
        if has_any_single_pred_jump && block_count > 0 {
            visit_order.reserve(block_count);
            let mut visited: Vec<bool> = vec![false; block_count];
            let mut queue: Vec<usize> = Vec::with_capacity(block_count);
            visited[0] = true;
            queue.push(0);
            let mut head = 0usize;
            while head < queue.len() {
                let current_block = queue[head];
                head += 1;
                visit_order.push(current_block);
                for succ in terminator_successors(&function.blocks[current_block].terminator) {
                    if let Some(&next) = block_idx_by_id.get(succ.block.0)
                        && !visited[next]
                    {
                        visited[next] = true;
                        queue.push(next);
                    }
                }
            }
            for (idx, &was_visited) in visited.iter().enumerate() {
                if !was_visited {
                    visit_order.push(idx);
                }
            }
        } else {
            visit_order.extend_from_slice(scratch.candidate_blocks.as_slice());
        }
        let mut exit_stores32: Vec<Vec<((LocalStorageSlotId, u32), SplitStore32Val)>> =
            if has_any_single_pred_jump {
                vec![Vec::new(); block_count]
            } else {
                Vec::new()
            };
        let mut is_jump_target_with_single_pred: Vec<bool> = if has_any_single_pred_jump {
            vec![false; block_count]
        } else {
            Vec::new()
        };
        if has_any_single_pred_jump {
            for (target_idx, pred_opt) in single_pred_jump.iter().enumerate() {
                if pred_opt.is_some() {
                    is_jump_target_with_single_pred[target_idx] = true;
                }
            }
        }
        let stores32 = &mut scratch.stores32;
        let stores64_vec = &mut scratch.stores64_vec;
        let edge_defs = &mut scratch.edge_defs;
        for block_idx in visit_order {
            if has_settlements && settled_blocks.contains(function.blocks[block_idx].id.0) {
                continue;
            }
            stores32.clear();
            stores64_vec.clear();
            if has_any_single_pred_jump && let Some(pred_idx) = single_pred_jump[block_idx] {
                let carried = std::mem::take(&mut exit_stores32[pred_idx]);
                if !carried.is_empty() {
                    edge_defs.clear();
                    let mut has_edge_defs = false;
                    if let SelectedTerminator::Jump { successor, .. } =
                        &function.blocks[pred_idx].terminator
                    {
                        successor_registers(successor, |role, r| {
                            if matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter)
                            {
                                edge_defs.insert(r.0);
                                has_edge_defs = true;
                            }
                        });
                    }
                    for (key, val) in carried {
                        let keep = match val {
                            SplitStore32Val::Zero => true,
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                !is_multi_def(r) && !(has_edge_defs && edge_defs.contains(r.0))
                            }
                        };
                        if keep {
                            stores32.insert(key, val);
                        }
                    }
                }
            }
            let block_len = function.blocks[block_idx].instructions.len();
            let mut out: Option<Vec<SelectedInstruction>> = None;
            let mut inst_idx = 0usize;
            while inst_idx < block_len {
                let inst_ref = &function.blocks[block_idx].instructions[inst_idx];
                let inst = inst_ref;
                let remaining = &function.blocks[block_idx].instructions[inst_idx + 1..];
                let terminator = &function.blocks[block_idx].terminator;
                // 0. Forward `Store { byte_size: 4 }` / `Store32Frame` directly into
                //    a matching same-block `Load32` / `Load32Frame` on a non-escaping
                //    local slot (eliminating 4-byte stack STLF stalls such as
                //    `PackedReduceIntReg` -> `Store32` -> `Load32`).
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full SelectedInstructionKind ISA catalog"
                )]
                let load32_target = match inst.kind {
                    SelectedInstructionKind::Load32 { byte_offset }
                        if inst.operands.len() == 2
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none()
                            && inst.operands[1].class == gpr64_class
                            && !inst.operands[1].early_clobber =>
                    {
                        frame_ptr.get(inst.operands[0].virtual_register.0).and_then(
                            |&(slot, base_off)| {
                                Some((
                                    slot,
                                    base_off.checked_add(byte_offset)?,
                                    inst.operands[1].virtual_register,
                                ))
                            },
                        )
                    }
                    SelectedInstructionKind::Load32Frame {
                        slot: packed_slot,
                        byte_offset,
                    } if let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                        && inst.operands.len() == 1
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[0].class == gpr64_class
                        && !inst.operands[0].early_clobber =>
                    {
                        Some((slot, byte_offset, inst.operands[0].virtual_register))
                    }
                    _ => None,
                };
                if let Some((slot, off, destination_register)) = load32_target
                    && inst.implicit_uses.is_empty()
                    && inst.implicit_defs.is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.edges_slice().is_empty()
                    && !obligation_read_insts.contains(inst.id.0)
                    && !escaped_local.contains(&slot)
                    && let Some(&stored) = stores32.get(&(slot, off))
                {
                    match stored {
                        SplitStore32Val::Gpr(g_val)
                            if gpr_combine_ok
                                && replacement_units_dead_after(
                                    remaining,
                                    terminator,
                                    inst,
                                    &[copy_row],
                                    flags_scratch,
                                    &function.blocks,
                                    &mut flags_live_on_entry,
                                ) =>
                        {
                            let buf = out.get_or_insert_with(|| {
                                let mut buffer = Vec::with_capacity(block_len);
                                buffer.extend(
                                    function.blocks[block_idx].instructions[..inst_idx]
                                        .iter()
                                        .cloned(),
                                );
                                buffer
                            });
                            buf.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::ZeroExtendU32,
                                constraint: keys.copy_i64,
                                operands: make_operands(copy_row, &[g_val, destination_register])
                                    .into(),
                                implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                                clobbers: (copy_row.clobbers.as_slice()).into(),
                                provenance: inst.provenance.clone(),
                            });
                            on_delete_mem(inst.id);
                            if !forwarded_slots.contains(&slot) {
                                forwarded_slots.push(slot);
                            }
                            stores32.retain(|_, v| match *v {
                                SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                    r != destination_register
                                }
                                SplitStore32Val::Zero => true,
                            });
                            inst_idx += 1;
                            continue;
                        }
                        SplitStore32Val::Zero
                            if let Some(zero_row) = mat_row
                                && replacement_units_dead_after(
                                    remaining,
                                    terminator,
                                    inst,
                                    &[zero_row],
                                    flags_scratch,
                                    &function.blocks,
                                    &mut flags_live_on_entry,
                                ) =>
                        {
                            let buf = out.get_or_insert_with(|| {
                                let mut buffer = Vec::with_capacity(block_len);
                                buffer.extend(
                                    function.blocks[block_idx].instructions[..inst_idx]
                                        .iter()
                                        .cloned(),
                                );
                                buffer
                            });
                            buf.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::MaterializeI64 {
                                    value: selected_instructions::SelectedInt64Immediate::unsigned(
                                        0,
                                    ),
                                },
                                constraint: keys.materialize_i64,
                                operands: make_operands(zero_row, &[destination_register]).into(),
                                implicit_uses: (zero_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (zero_row.implicit_defs.as_slice()).into(),
                                clobbers: (zero_row.clobbers.as_slice()).into(),
                                provenance: inst.provenance.clone(),
                            });
                            on_delete_mem(inst.id);
                            if !forwarded_slots.contains(&slot) {
                                forwarded_slots.push(slot);
                            }
                            stores32.retain(|_, v| match *v {
                                SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                    r != destination_register
                                }
                                SplitStore32Val::Zero => true,
                            });
                            inst_idx += 1;
                            continue;
                        }
                        SplitStore32Val::Xmm(x_val)
                            if let Some((f2b_key, f2b_row)) = vec_to_gpr32
                                && replacement_units_dead_after(
                                    remaining,
                                    terminator,
                                    inst,
                                    &[f2b_row],
                                    flags_scratch,
                                    &function.blocks,
                                    &mut flags_live_on_entry,
                                ) =>
                        {
                            let buf = out.get_or_insert_with(|| {
                                let mut buffer = Vec::with_capacity(block_len);
                                buffer.extend(
                                    function.blocks[block_idx].instructions[..inst_idx]
                                        .iter()
                                        .cloned(),
                                );
                                buffer
                            });
                            buf.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::Float32ToBits,
                                constraint: f2b_key,
                                operands: make_operands(f2b_row, &[x_val, destination_register])
                                    .into(),
                                implicit_uses: (f2b_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (f2b_row.implicit_defs.as_slice()).into(),
                                clobbers: (f2b_row.clobbers.as_slice()).into(),
                                provenance: inst.provenance.clone(),
                            });
                            on_delete_mem(inst.id);
                            if !forwarded_slots.contains(&slot) {
                                forwarded_slots.push(slot);
                            }
                            stores32.retain(|_, v| match *v {
                                SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                    r != destination_register
                                }
                                SplitStore32Val::Zero => true,
                            });
                            inst_idx += 1;
                            continue;
                        }
                        SplitStore32Val::Xmm(x_val)
                            if gpr_combine_ok
                                && let Some((f2b_kind, f2b_key, f2b_row)) = vec_to_gpr64
                                && replacement_units_dead_after(
                                    remaining,
                                    terminator,
                                    inst,
                                    &[f2b_row, copy_row],
                                    flags_scratch,
                                    &function.blocks,
                                    &mut flags_live_on_entry,
                                ) =>
                        {
                            let raw_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let raw_reg = VirtualRegisterId(*next_vreg_id);
                            *next_vreg_id += 1;
                            added_vregs.push(VirtualRegister {
                                id: raw_reg,
                                scalar_type: u64_ty,
                                class: gpr64_class,
                                origin: VirtualRegisterOrigin::InstructionScratch {
                                    instruction: raw_id,
                                    operand: 1,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            });
                            let buf = out.get_or_insert_with(|| {
                                let mut buffer = Vec::with_capacity(block_len + 1);
                                buffer.extend(
                                    function.blocks[block_idx].instructions[..inst_idx]
                                        .iter()
                                        .cloned(),
                                );
                                buffer
                            });
                            buf.push(SelectedInstruction {
                                id: raw_id,
                                kind: f2b_kind,
                                constraint: f2b_key,
                                operands: make_operands(f2b_row, &[x_val, raw_reg]).into(),
                                implicit_uses: (f2b_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (f2b_row.implicit_defs.as_slice()).into(),
                                clobbers: (f2b_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            });
                            buf.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::ZeroExtendU32,
                                constraint: keys.copy_i64,
                                operands: make_operands(copy_row, &[raw_reg, destination_register])
                                    .into(),
                                implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                                clobbers: (copy_row.clobbers.as_slice()).into(),
                                provenance: inst.provenance.clone(),
                            });
                            on_delete_mem(inst.id);
                            if !forwarded_slots.contains(&slot) {
                                forwarded_slots.push(slot);
                            }
                            stores32.retain(|_, v| match *v {
                                SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                    r != destination_register
                                }
                                SplitStore32Val::Zero => true,
                            });
                            inst_idx += 1;
                            continue;
                        }
                        SplitStore32Val::Gpr(_)
                        | SplitStore32Val::Xmm(_)
                        | SplitStore32Val::Zero => {}
                    }
                }

                // 0b. Forward `PackedStore64` / `PackedStore128` directly into
                //     `PackedLoad64ZeroExtend` when the stored vector is already
                //     zero-extended in bits 64..127 (for example AArch64 `dup.8b`).
                if let SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset } = inst.kind
                    && let Some((copy_key, copy_row)) = vec_copy128
                    && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && inst.operands[1].class == vec128_class
                    && !inst.operands[1].early_clobber
                    && inst.implicit_uses.is_empty()
                    && inst.implicit_defs.is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.edges_slice().is_empty()
                    && !obligation_read_insts.contains(inst.id.0)
                    && let Some(&(slot, base_off)) =
                        frame_ptr.get(inst.operands[0].virtual_register.0)
                    && !escaped_local.contains(&slot)
                    && let Some(off) = base_off.checked_add(byte_offset)
                    && let Some(&StoredVec64::Low(v_src)) = stores64_vec.get(&(slot, off))
                    && zero_high64_vec_vregs.contains(v_src.0)
                    && replacement_units_dead_after(
                        remaining,
                        terminator,
                        inst,
                        &[copy_row],
                        flags_scratch,
                        &function.blocks,
                        &mut flags_live_on_entry,
                    )
                {
                    let destination_register = inst.operands[1].virtual_register;
                    let buf = out.get_or_insert_with(|| {
                        let mut buffer = Vec::with_capacity(block_len);
                        buffer.extend(
                            function.blocks[block_idx].instructions[..inst_idx]
                                .iter()
                                .cloned(),
                        );
                        buffer
                    });
                    buf.push(SelectedInstruction {
                        id: inst.id,
                        kind: SelectedInstructionKind::PackedCopy128Reg,
                        constraint: copy_key,
                        operands: make_operands(copy_row, &[v_src, destination_register]).into(),
                        implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                        clobbers: (copy_row.clobbers.as_slice()).into(),
                        provenance: inst.provenance.clone(),
                    });
                    on_delete_mem(inst.id);
                    if !edge_only_escaped.contains(&slot) && !forwarded_slots.contains(&slot) {
                        forwarded_slots.push(slot);
                    }
                    stores32.retain(|_, v| match *v {
                        SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                            r != destination_register
                        }
                        SplitStore32Val::Zero => true,
                    });
                    stores64_vec.retain(|_, v| match *v {
                        StoredVec64::Low(r) | StoredVec64::High(r) => r != destination_register,
                    });
                    inst_idx += 1;
                    continue;
                }

                // 1. Check `Load64 { byte_offset }` / `Load64Frame { slot, byte_offset }`
                //    against two adjacent 32-bit halves (including zero-init halves).
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full SelectedInstructionKind ISA catalog"
                )]
                let load64_target = match inst.kind {
                    SelectedInstructionKind::Load64 { byte_offset }
                        if inst.operands.len() == 2
                            && inst.operands[0].fixed_view.is_none()
                            && inst.operands[0].tied_to.is_none()
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none()
                            && inst.operands[1].class == gpr64_class
                            && !inst.operands[1].early_clobber =>
                    {
                        frame_ptr.get(inst.operands[0].virtual_register.0).and_then(
                            |&(slot, base_off)| {
                                Some((
                                    slot,
                                    base_off.checked_add(byte_offset)?,
                                    inst.operands[1].virtual_register,
                                ))
                            },
                        )
                    }
                    SelectedInstructionKind::Load64Frame {
                        slot: packed_slot,
                        byte_offset,
                    } if let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                        && inst.operands.len() == 1
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[0].class == gpr64_class
                        && !inst.operands[0].early_clobber =>
                    {
                        Some((slot, byte_offset, inst.operands[0].virtual_register))
                    }
                    _ => None,
                };
                if let Some((slot, off, destination_register)) = load64_target
                    && inst.implicit_uses.is_empty()
                    && inst.implicit_defs.is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.edges_slice().is_empty()
                    && !obligation_read_insts.contains(inst.id.0)
                    && !escaped_local.contains(&slot)
                {
                    // 1a. Forward `PackedStore64` / `PackedStore128` directly into `Load64`
                    //     via `Float64ToBits` (low 64b) or `PackedHighToGpr64` (high 64b).
                    if let Some(&vec_val) = stores64_vec.get(&(slot, off)) {
                        let direct_move = match vec_val {
                            StoredVec64::Low(v_src) => {
                                vec_to_gpr64.map(|(kind, k, r)| (kind, k, r, v_src))
                            }
                            StoredVec64::High(v_src) => vec_hi_to_gpr64.map(|(k, r)| {
                                (SelectedInstructionKind::PackedHighToGpr64, k, r, v_src)
                            }),
                        };
                        if let Some((kind, move_key, move_row, v_src)) = direct_move
                            && replacement_units_dead_after(
                                remaining,
                                terminator,
                                inst,
                                &[move_row],
                                flags_scratch,
                                &function.blocks,
                                &mut flags_live_on_entry,
                            )
                        {
                            let buf = out.get_or_insert_with(|| {
                                let mut buffer = Vec::with_capacity(block_len);
                                buffer.extend(
                                    function.blocks[block_idx].instructions[..inst_idx]
                                        .iter()
                                        .cloned(),
                                );
                                buffer
                            });
                            buf.push(SelectedInstruction {
                                id: inst.id,
                                kind,
                                constraint: move_key,
                                operands: make_operands(move_row, &[v_src, destination_register])
                                    .into(),
                                implicit_uses: (move_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (move_row.implicit_defs.as_slice()).into(),
                                clobbers: (move_row.clobbers.as_slice()).into(),
                                provenance: inst.provenance.clone(),
                            });
                            on_delete_mem(inst.id);
                            if !forwarded_slots.contains(&slot) {
                                forwarded_slots.push(slot);
                            }
                            stores32.retain(|_, v| match *v {
                                SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                    r != destination_register
                                }
                                SplitStore32Val::Zero => true,
                            });
                            inst_idx += 1;
                            continue;
                        }
                    }
                }
                if let Some((slot, off, destination_register)) = load64_target
                    && inst.implicit_uses.is_empty()
                    && inst.implicit_defs.is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.edges_slice().is_empty()
                    && !obligation_read_insts.contains(inst.id.0)
                    && !escaped_local.contains(&slot)
                    && let Some(off_hi) = off.checked_add(4)
                    && let (Some(&lo), Some(&hi)) =
                        (stores32.get(&(slot, off)), stores32.get(&(slot, off_hi)))
                {
                    match (lo, hi) {
                        (SplitStore32Val::Zero, SplitStore32Val::Zero)
                            if let Some(zero_row) = mat_row
                                && replacement_units_dead_after(
                                    remaining,
                                    terminator,
                                    inst,
                                    &[zero_row],
                                    flags_scratch,
                                    &function.blocks,
                                    &mut flags_live_on_entry,
                                ) =>
                        {
                            let buf = out.get_or_insert_with(|| {
                                let mut buffer = Vec::with_capacity(block_len);
                                buffer.extend(
                                    function.blocks[block_idx].instructions[..inst_idx]
                                        .iter()
                                        .cloned(),
                                );
                                buffer
                            });
                            buf.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::MaterializeI64 {
                                    value: selected_instructions::SelectedInt64Immediate::unsigned(
                                        0,
                                    ),
                                },
                                constraint: keys.materialize_i64,
                                operands: make_operands(zero_row, &[destination_register]).into(),
                                implicit_uses: (zero_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (zero_row.implicit_defs.as_slice()).into(),
                                clobbers: (zero_row.clobbers.as_slice()).into(),
                                provenance: inst.provenance.clone(),
                            });
                            on_delete_mem(inst.id);
                            if !edge_only_escaped.contains(&slot)
                                && !forwarded_slots.contains(&slot)
                            {
                                forwarded_slots.push(slot);
                            }
                            stores32.retain(|_, v| match *v {
                                SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                    r != destination_register
                                }
                                SplitStore32Val::Zero => true,
                            });
                            inst_idx += 1;
                            continue;
                        }
                        (SplitStore32Val::Gpr(g_lo), SplitStore32Val::Zero)
                            if gpr_combine_ok
                                && replacement_units_dead_after(
                                    remaining,
                                    terminator,
                                    inst,
                                    &[copy_row],
                                    flags_scratch,
                                    &function.blocks,
                                    &mut flags_live_on_entry,
                                ) =>
                        {
                            let buf = out.get_or_insert_with(|| {
                                let mut buffer = Vec::with_capacity(block_len);
                                buffer.extend(
                                    function.blocks[block_idx].instructions[..inst_idx]
                                        .iter()
                                        .cloned(),
                                );
                                buffer
                            });
                            buf.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::ZeroExtendU32,
                                constraint: keys.copy_i64,
                                operands: make_operands(copy_row, &[g_lo, destination_register])
                                    .into(),
                                implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                                clobbers: (copy_row.clobbers.as_slice()).into(),
                                provenance: inst.provenance.clone(),
                            });
                            on_delete_mem(inst.id);
                            if !edge_only_escaped.contains(&slot)
                                && !forwarded_slots.contains(&slot)
                            {
                                forwarded_slots.push(slot);
                            }
                            stores32.retain(|_, v| match *v {
                                SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                    r != destination_register
                                }
                                SplitStore32Val::Zero => true,
                            });
                            inst_idx += 1;
                            continue;
                        }
                        (SplitStore32Val::Zero, SplitStore32Val::Gpr(g_hi))
                            if gpr_combine_ok
                                && replacement_units_dead_after(
                                    remaining,
                                    terminator,
                                    inst,
                                    &[ext_row],
                                    flags_scratch,
                                    &function.blocks,
                                    &mut flags_live_on_entry,
                                ) =>
                        {
                            let buf = out.get_or_insert_with(|| {
                                let mut buffer = Vec::with_capacity(block_len);
                                buffer.extend(
                                    function.blocks[block_idx].instructions[..inst_idx]
                                        .iter()
                                        .cloned(),
                                );
                                buffer
                            });
                            buf.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 32 },
                                constraint: keys.extend_integer_word,
                                operands: make_operands(ext_row, &[g_hi, destination_register])
                                    .into(),
                                implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
                                clobbers: (ext_row.clobbers.as_slice()).into(),
                                provenance: inst.provenance.clone(),
                            });
                            on_delete_mem(inst.id);
                            if !edge_only_escaped.contains(&slot)
                                && !forwarded_slots.contains(&slot)
                            {
                                forwarded_slots.push(slot);
                            }
                            stores32.retain(|_, v| match *v {
                                SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                    r != destination_register
                                }
                                SplitStore32Val::Zero => true,
                            });
                            inst_idx += 1;
                            continue;
                        }
                        (SplitStore32Val::Xmm(x_lo), SplitStore32Val::Xmm(x_hi))
                            if let Some((shuf_key, shuf_row, f2b_kind, f2b_key, f2b_row)) =
                                xmm_combine
                                && replacement_units_dead_after(
                                    remaining,
                                    terminator,
                                    inst,
                                    &[shuf_row, f2b_row],
                                    flags_scratch,
                                    &function.blocks,
                                    &mut flags_live_on_entry,
                                ) =>
                        {
                            let shuf_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let v_pair = VirtualRegisterId(*next_vreg_id);
                            *next_vreg_id += 1;
                            added_vregs.push(VirtualRegister {
                                id: v_pair,
                                scalar_type: packed_vector_scalar_type(),
                                class: vec128_class,
                                origin: VirtualRegisterOrigin::InstructionScratch {
                                    instruction: shuf_id,
                                    operand: 2,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            });
                            let buf = out.get_or_insert_with(|| {
                                let mut buffer = Vec::with_capacity(block_len + 1);
                                buffer.extend(
                                    function.blocks[block_idx].instructions[..inst_idx]
                                        .iter()
                                        .cloned(),
                                );
                                buffer
                            });
                            buf.push(SelectedInstruction {
                                id: shuf_id,
                                kind: SelectedInstructionKind::PackedShuffleI16x8Reg {
                                    lanes: [0, 1, 8, 9, 2, 3, 10, 11],
                                },
                                constraint: shuf_key,
                                operands: make_operands(shuf_row, &[x_lo, x_hi, v_pair]).into(),
                                implicit_uses: (shuf_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (shuf_row.implicit_defs.as_slice()).into(),
                                clobbers: (shuf_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            });
                            buf.push(SelectedInstruction {
                                id: inst.id,
                                kind: f2b_kind,
                                constraint: f2b_key,
                                operands: make_operands(f2b_row, &[v_pair, destination_register])
                                    .into(),
                                implicit_uses: (f2b_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (f2b_row.implicit_defs.as_slice()).into(),
                                clobbers: (f2b_row.clobbers.as_slice()).into(),
                                provenance: inst.provenance.clone(),
                            });
                            on_delete_mem(inst.id);
                            if !edge_only_escaped.contains(&slot)
                                && !forwarded_slots.contains(&slot)
                            {
                                forwarded_slots.push(slot);
                            }
                            stores32.retain(|_, v| match *v {
                                SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                    r != destination_register
                                }
                                SplitStore32Val::Zero => true,
                            });
                            inst_idx += 1;
                            continue;
                        }
                        (SplitStore32Val::Gpr(g_lo), SplitStore32Val::Gpr(g_hi))
                            if gpr_combine_ok
                                && replacement_units_dead_after(
                                    remaining,
                                    terminator,
                                    inst,
                                    &[copy_row, ext_row, or_row],
                                    flags_scratch,
                                    &function.blocks,
                                    &mut flags_live_on_entry,
                                ) =>
                        {
                            let zext_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let t_lo = VirtualRegisterId(*next_vreg_id);
                            *next_vreg_id += 1;
                            added_vregs.push(VirtualRegister {
                                id: t_lo,
                                scalar_type: u64_ty,
                                class: gpr64_class,
                                origin: VirtualRegisterOrigin::InstructionScratch {
                                    instruction: zext_id,
                                    operand: 1,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            });
                            let shl_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id += 1;
                            let t_hi = VirtualRegisterId(*next_vreg_id);
                            *next_vreg_id += 1;
                            added_vregs.push(VirtualRegister {
                                id: t_hi,
                                scalar_type: u64_ty,
                                class: gpr64_class,
                                origin: VirtualRegisterOrigin::InstructionScratch {
                                    instruction: shl_id,
                                    operand: 1,
                                },
                                definition_site: None,
                                entry_fixed_view: None,
                            });
                            let buf = out.get_or_insert_with(|| {
                                let mut buffer = Vec::with_capacity(block_len + 2);
                                buffer.extend(
                                    function.blocks[block_idx].instructions[..inst_idx]
                                        .iter()
                                        .cloned(),
                                );
                                buffer
                            });
                            buf.push(SelectedInstruction {
                                id: zext_id,
                                kind: SelectedInstructionKind::ZeroExtendU32,
                                constraint: keys.copy_i64,
                                operands: make_operands(copy_row, &[g_lo, t_lo]).into(),
                                implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                                clobbers: (copy_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            });
                            buf.push(SelectedInstruction {
                                id: shl_id,
                                kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 32 },
                                constraint: keys.extend_integer_word,
                                operands: make_operands(ext_row, &[g_hi, t_hi]).into(),
                                implicit_uses: (ext_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (ext_row.implicit_defs.as_slice()).into(),
                                clobbers: (ext_row.clobbers.as_slice()).into(),
                                provenance: SelectedInstructionProvenance::default(),
                            });
                            buf.push(SelectedInstruction {
                                id: inst.id,
                                kind: SelectedInstructionKind::BitwiseOrI64,
                                constraint: keys.subtract_i64,
                                operands: make_operands(
                                    or_row,
                                    &[t_lo, t_hi, destination_register],
                                )
                                .into(),
                                implicit_uses: (or_row.implicit_uses.as_slice()).into(),
                                implicit_defs: (or_row.implicit_defs.as_slice()).into(),
                                clobbers: (or_row.clobbers.as_slice()).into(),
                                provenance: inst.provenance.clone(),
                            });
                            on_delete_mem(inst.id);
                            if !edge_only_escaped.contains(&slot)
                                && !forwarded_slots.contains(&slot)
                            {
                                forwarded_slots.push(slot);
                            }
                            stores32.retain(|_, v| match *v {
                                SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => {
                                    r != destination_register
                                }
                                SplitStore32Val::Zero => true,
                            });
                            inst_idx += 1;
                            continue;
                        }
                        (SplitStore32Val::Xmm(_), _)
                        | (_, SplitStore32Val::Xmm(_))
                        | (SplitStore32Val::Zero, _)
                        | (_, SplitStore32Val::Zero)
                        | (SplitStore32Val::Gpr(_), SplitStore32Val::Gpr(_)) => {}
                    }
                }

                // 2. Update tracked 32-bit local stores on memory writes and register defs.
                if let Some((true, byte_offset, width)) = pointer_access(&inst.kind) {
                    if let Some(&(slot, base_off)) = inst
                        .operands
                        .first()
                        .and_then(|operand| frame_ptr.get(operand.virtual_register.0))
                    {
                        if let Some(off) = base_off.checked_add(byte_offset) {
                            stores32.retain(|&(s, s_off), _| {
                                s != slot || !ranges_overlap(s_off, 4, off, width as u32)
                            });
                            stores64_vec.retain(|&(s, s_off), _| {
                                s != slot || !ranges_overlap(s_off, 8, off, width as u32)
                            });
                            if !escaped_local.contains(&slot)
                                && inst.operands.len() == 2
                                && inst.operands[0].fixed_view.is_none()
                                && inst.operands[1].fixed_view.is_none()
                            {
                                let val_reg = inst.operands[1].virtual_register;
                                if !is_multi_def(val_reg) {
                                    // Only 32-bit GPR and XMM pointer stores populate stores32/stores64_vec; overlapping writes were already invalidated above.
                                    if let SelectedInstructionKind::Store { byte_size: 4, .. } =
                                        inst.kind
                                        && inst.operands[1].class == gpr64_class
                                    {
                                        stores32.insert((slot, off), SplitStore32Val::Gpr(val_reg));
                                    } else if let SelectedInstructionKind::PackedStore32 { .. } =
                                        inst.kind
                                        && inst.operands[1].class == vec128_class
                                    {
                                        stores32.insert((slot, off), SplitStore32Val::Xmm(val_reg));
                                    } else if let SelectedInstructionKind::PackedStore64 { .. } =
                                        inst.kind
                                        && inst.operands[1].class == vec128_class
                                    {
                                        stores64_vec.insert((slot, off), StoredVec64::Low(val_reg));
                                    } else if let SelectedInstructionKind::Store {
                                        byte_size: 8,
                                        ..
                                    } = inst.kind
                                        && has_zero_init
                                        && zero_gpr_vregs.contains(val_reg.0)
                                    {
                                        stores32.insert((slot, off), SplitStore32Val::Zero);
                                        if let Some(off_hi) = off.checked_add(4) {
                                            stores32.insert((slot, off_hi), SplitStore32Val::Zero);
                                        }
                                    } else if let SelectedInstructionKind::PackedStore128 {
                                        ..
                                    } = inst.kind
                                    {
                                        if inst.operands[1].class == vec128_class {
                                            stores64_vec
                                                .insert((slot, off), StoredVec64::Low(val_reg));
                                            if let Some(off_hi) = off.checked_add(8) {
                                                stores64_vec.insert(
                                                    (slot, off_hi),
                                                    StoredVec64::High(val_reg),
                                                );
                                            }
                                        }
                                        if has_zero_init && zero_vec_vregs.contains(val_reg.0) {
                                            for delta in [0u32, 4, 8, 12] {
                                                if let Some(half_off) = off.checked_add(delta) {
                                                    stores32.insert(
                                                        (slot, half_off),
                                                        SplitStore32Val::Zero,
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        } else {
                            stores32.retain(|&(s, _), _| s != slot);
                            stores64_vec.retain(|&(s, _), _| s != slot);
                        }
                    } else if !edge_only_escaped.is_empty() {
                        stores32.retain(|&(s, _), _| !edge_only_escaped.contains(&s));
                    }
                } else if let SelectedInstructionKind::Store64 {
                    slot: packed_slot,
                    byte_offset,
                } = inst.kind
                    && let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                {
                    stores32.retain(|&(s, s_off), _| {
                        s != slot || !ranges_overlap(s_off, 4, byte_offset, 8)
                    });
                    stores64_vec.retain(|&(s, s_off), _| {
                        s != slot || !ranges_overlap(s_off, 8, byte_offset, 8)
                    });
                    if has_zero_init
                        && !escaped_local.contains(&slot)
                        && inst.operands.len() == 1
                        && inst.operands[0].fixed_view.is_none()
                        && zero_gpr_vregs.contains(inst.operands[0].virtual_register.0)
                    {
                        stores32.insert((slot, byte_offset), SplitStore32Val::Zero);
                        if let Some(off_hi) = byte_offset.checked_add(4) {
                            stores32.insert((slot, off_hi), SplitStore32Val::Zero);
                        }
                    }
                } else if let SelectedInstructionKind::Store32Frame {
                    slot: packed_slot,
                    byte_offset,
                } = inst.kind
                    && let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                {
                    stores32.retain(|&(s, s_off), _| {
                        s != slot || !ranges_overlap(s_off, 4, byte_offset, 4)
                    });
                    stores64_vec.retain(|&(s, s_off), _| {
                        s != slot || !ranges_overlap(s_off, 8, byte_offset, 4)
                    });
                    if !escaped_local.contains(&slot)
                        && inst.operands.len() == 1
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].class == gpr64_class
                        && !is_multi_def(inst.operands[0].virtual_register)
                    {
                        stores32.insert(
                            (slot, byte_offset),
                            SplitStore32Val::Gpr(inst.operands[0].virtual_register),
                        );
                    }
                } else if let SelectedInstructionKind::PackedStore128Frame {
                    slot: packed_slot,
                    byte_offset,
                } = inst.kind
                    && let FrameStorageSlotId::Local(slot) = packed_slot.expand()
                {
                    stores32.retain(|&(s, s_off), _| {
                        s != slot || !ranges_overlap(s_off, 4, byte_offset, 16)
                    });
                    stores64_vec.retain(|&(s, s_off), _| {
                        s != slot || !ranges_overlap(s_off, 8, byte_offset, 16)
                    });
                    if has_zero_init
                        && !escaped_local.contains(&slot)
                        && inst.operands.len() == 1
                        && inst.operands[0].fixed_view.is_none()
                        && zero_vec_vregs.contains(inst.operands[0].virtual_register.0)
                    {
                        for delta in [0u32, 4, 8, 12] {
                            if let Some(half_off) = byte_offset.checked_add(delta) {
                                stores32.insert((slot, half_off), SplitStore32Val::Zero);
                            }
                        }
                    }
                    if !escaped_local.contains(&slot)
                        && inst.operands.len() == 1
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].class == vec128_class
                        && !is_multi_def(inst.operands[0].virtual_register)
                    {
                        let val_reg = inst.operands[0].virtual_register;
                        stores64_vec.insert((slot, byte_offset), StoredVec64::Low(val_reg));
                        if let Some(off_hi) = byte_offset.checked_add(8) {
                            stores64_vec.insert((slot, off_hi), StoredVec64::High(val_reg));
                        }
                    }
                } else if let Some(FrameStorageSlotId::Local(slot)) = inst.kind.writes_frame_slot()
                {
                    stores32.retain(|&(s, _), _| s != slot);
                    stores64_vec.retain(|&(s, _), _| s != slot);
                } else if matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyBytes
                        | SelectedInstructionKind::VectorCopyBytes
                        | SelectedInstructionKind::ZeroBytes
                        | SelectedInstructionKind::VectorZeroBytes
                ) {
                    let dst_idx = usize::from(matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyBytes
                            | SelectedInstructionKind::VectorCopyBytes
                    ));
                    if let Some(&(slot, _)) = inst
                        .operands
                        .get(dst_idx)
                        .and_then(|operand| frame_ptr.get(operand.virtual_register.0))
                    {
                        stores32.retain(|&(s, _), _| s != slot);
                        stores64_vec.retain(|&(s, _), _| s != slot);
                    }
                } else if let Some(spec) = packed_op_spec(&inst.kind) {
                    if let Some(&(slot, _)) = inst
                        .operands
                        .get(spec.in_count)
                        .and_then(|operand| frame_ptr.get(operand.virtual_register.0))
                    {
                        stores32.retain(|&(s, _), _| s != slot);
                        stores64_vec.retain(|&(s, _), _| s != slot);
                    }
                } else if register_op_purity(&inst.kind).is_none()
                    && !pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
                {
                    stores32.clear();
                    stores64_vec.clear();
                }

                // Invalidate any stored value whose virtual register is redefined.
                for operand in &inst.operands {
                    if matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        let def_reg = operand.virtual_register;
                        stores32.retain(|_, v| match *v {
                            SplitStore32Val::Gpr(r) | SplitStore32Val::Xmm(r) => r != def_reg,
                            SplitStore32Val::Zero => true,
                        });
                        stores64_vec.retain(|_, v| match *v {
                            StoredVec64::Low(r) | StoredVec64::High(r) => r != def_reg,
                        });
                    }
                }
                if let Some(buf) = out.as_mut() {
                    buf.push(inst.clone());
                }
                inst_idx += 1;
            }

            if let Some(buf) = out {
                function.blocks[block_idx].instructions = buf;
            }
            if has_any_single_pred_jump
                && !stores32.is_empty()
                && let SelectedTerminator::Jump { successor, .. } =
                    &function.blocks[block_idx].terminator
                && let Some(&target_idx) = block_idx_by_id.get(successor.block.0)
                && is_jump_target_with_single_pred[target_idx]
                && single_pred_jump[target_idx] == Some(block_idx)
            {
                exit_stores32[block_idx] = stores32.iter().map(|(&k, &v)| (k, v)).collect();
            }
        }
        function.virtual_registers.append(&mut added_vregs);
        forwarded_slots
    }
}
