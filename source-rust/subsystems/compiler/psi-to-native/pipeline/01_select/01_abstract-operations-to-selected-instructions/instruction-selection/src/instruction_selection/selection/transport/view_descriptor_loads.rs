/*
We clean up redundant Stage 05 descriptor loads, local-slot reloads, and pure
SSA subexpressions right after `tail_call::promote`:

1. Entry-block hoisting for immutable entry `StructuralParameter` view
   descriptors: when the entry block has no incoming edges and the function
   contains no opaque write or `WritePlace` to the descriptor's own place, any
   descriptor word (`offset 0` or `offset 8`) loaded inside a loop or at least
   twice across the function (and not already loaded in the entry block) is
   pre-loaded once at the top of the entry block using the entry parameter.
   Writes to function-local slots (`WriteLocal`) and `CopyBytes` instructions
   with explicit destination write roles do not mutate caller-owned entry
   descriptors.
2. Dominator-tree and within-block descriptor word reuse: walking the dominator
   tree in preorder, once a pure `Load64` reads word 0 (`.ptr`) or word 8
   (`.len`) of a borrowed view descriptor into an SSA register, subsequent pure
   `Load64`s of the same `(place, slot, offset)` reuse that register across
   dominated blocks (when the descriptor is function-wide immutable) and within
   the same block (until an instruction that could overwrite the descriptor or
   call external code executes).
3. Dead pure view-descriptor load cleanup: any `Load64` reading word 0 or 8 of
   a borrowed view descriptor whose single result register has zero uses across
   the function (and carries no work, obligation, or edge provenance) is removed
   together with its `ReadPlace` metadata and any `CopyI64` that becomes unused
   as a result. `FrameAddress` instructions and their `AddressLocal` evidence
   rows are left untouched for Stage 09 `established_views`.
4. Same-block local-slot 64-bit store-to-load forwarding: forwards
   `Store64(Local(slot), off, val)` into later same-block `Load64` reads through
   an SSA `FrameAddress(Local(slot))` when no overlapping store, call, or opaque
   write intervenes, merging the removed load's work and operation provenance
   onto the block's terminator.
5. Call-free pure SSA expression reuse: reuses identical pure SSA integer and
   addressing expressions across dominator-tree paths that contain no calls on
   any intermediate path from the immediate dominator (avoiding live-range
   extension across calls and extra callee-saved registers), and reuses constant
   and scalar-float materializations within each call-free basic-block segment,
   merging removed instructions' work and obligation provenance onto the block's
   terminator.
*/

use register_model::RegisterOperandAccess;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedAddressBase, SelectedBlockId,
    SelectedCaseDispatchSource, SelectedCasePayloadTransport, SelectedFunction,
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedOperand, SelectedStructuralTransport, SelectedValueTransport,
    VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
    terminator_instruction_mut, terminator_successors, terminator_successors_mut,
};
use semantic_vocabulary::{PlaceId, StructuralPlaceKind};
use terminal_psi::{ByteSequenceCarrier, StructuralTypeShape};

type DescriptorWordKey = (PlaceId, Option<LocalStorageSlotId>, u32);

pub(crate) fn cleanup(function: &mut SelectedFunction) {
    if function.blocks.is_empty() {
        return;
    }
    let view_places = collect_borrowed_view_places(function);
    let mut any_changed = false;

    if !view_places.is_empty() {
        let mut inst_accesses = InstructionAccessIndex::new(function);
        let mut usage = RegisterUsage::new(function);
        let mut base_view = compute_base_views(function, &inst_accesses, &usage, &view_places);
        let cfg = CfgDominators::compute(function);
        let mutability = DescriptorMutability::analyze(function, &inst_accesses);

        // 1. Hoist loop-used or repeated immutable entry-parameter view-descriptor
        //    loads to the top of the entry block when the entry block has no
        //    predecessors.
        let hoisted_vregs = hoist_entry_parameter_descriptor_loads(
            function,
            &inst_accesses,
            &usage,
            &base_view,
            &view_places,
            &cfg,
            &mutability,
        );
        let any_hoisted = !hoisted_vregs.is_empty();
        if any_hoisted {
            any_changed = true;
            inst_accesses = InstructionAccessIndex::new(function);
            usage = RegisterUsage::new(function);
            base_view = compute_base_views(function, &inst_accesses, &usage, &view_places);
        }

        // 2. Reuse loaded descriptor words across the dominator tree (for
        //    function-wide immutable descriptors) and within each basic block.
        let vreg_count = function.virtual_registers.len();
        let mut is_hoisted_vreg = vec![false; vreg_count];
        for &reg in &hoisted_vregs {
            if let Some(slot) = is_hoisted_vreg.get_mut(reg.0 as usize) {
                *slot = true;
            }
        }

        let mut substitutions: Vec<Option<VirtualRegisterId>> = vec![None; vreg_count];
        let mut any_substituted = false;
        let mut visited = vec![false; function.blocks.len()];
        if let Some(entry_idx) = cfg.entry_idx {
            let mut available_words: Vec<(DescriptorWordKey, VirtualRegisterId)> = Vec::new();
            reuse_in_dom_tree(
                entry_idx,
                function,
                &inst_accesses,
                &usage,
                &base_view,
                &cfg,
                &mutability,
                &is_hoisted_vreg,
                &mut available_words,
                &mut visited,
                &mut substitutions,
                &mut any_substituted,
            );
        }
        for (block_idx, &was_visited) in visited.iter().enumerate() {
            if was_visited {
                continue;
            }
            let mut available_words: Vec<(DescriptorWordKey, VirtualRegisterId)> = Vec::new();
            reuse_in_block(
                block_idx,
                function,
                &inst_accesses,
                &usage,
                &base_view,
                &mutability,
                &is_hoisted_vreg,
                &mut available_words,
                &mut substitutions,
                &mut any_substituted,
            );
        }

        if any_substituted {
            apply_substitutions(function, &substitutions);
            usage = RegisterUsage::new(function);
        }

        // 3. Delete dead pure view-descriptor `Load64`s (offset 0 or 8) and any
        //    dead pure `CopyI64` (such as unused subslice length copies or copies
        //    freed when a view-descriptor load is deleted).
        let max_inst_id = function
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .map(|i| i.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut deleted = vec![false; max_inst_id];
        let mut any_deleted = false;

        for block in &function.blocks {
            for inst in block.instructions.iter().rev() {
                if !inst.clobbers.is_empty()
                    || !inst.implicit_defs.is_empty()
                    || !inst.implicit_uses.is_empty()
                {
                    continue;
                }
                let Some(def_reg) = single_unpinned_def(inst) else {
                    continue;
                };
                if is_entry_fixed(function, def_reg) || usage.uses_of(def_reg) != 0 {
                    continue;
                }
                let can_delete = match inst.kind {
                    SelectedInstructionKind::Load64 {
                        byte_offset: offset @ (0 | 8),
                    } => is_any_view_descriptor_read(
                        &function.memory_accesses,
                        inst_accesses.of(inst.id),
                        &view_places,
                        offset,
                    ),
                    SelectedInstructionKind::CopyI64 => {
                        inst_accesses.of(inst.id).is_empty()
                            && inst.provenance.work.is_empty()
                            && inst.provenance.obligations.is_empty()
                            && inst.provenance.edges.is_empty()
                    }
                    _ => false,
                };
                if can_delete {
                    deleted[inst.id.0 as usize] = true;
                    any_deleted = true;
                    for op in &inst.operands {
                        if op.access == RegisterOperandAccess::Use {
                            usage.decrement_use(op.virtual_register);
                        }
                    }
                }
            }
        }

        if any_deleted {
            remove_deleted_instructions(function, &deleted);
            any_changed = true;
        }
    }

    // 4. Same-block 64-bit local-slot store-to-load forwarding (breaks
    //    store-to-load forwarding stalls on local reference/address slots).
    if forward_local_slot_loads(function) {
        any_changed = true;
    }

    // 5. Dominator-tree & within-block pure SSA expression reuse (within
    //    call-free regions so live ranges never stretch across calls).
    if reuse_pure_expressions(function) {
        any_changed = true;
    }

    if !any_changed {
        return;
    }

    selected_instructions::compaction::prune_dead_metadata(function);
    selected_instructions::compaction::renumber_function(function);
}

fn remove_deleted_instructions(function: &mut SelectedFunction, deleted: &[bool]) {
    let is_deleted =
        |id: SelectedInstructionId| deleted.get(id.0 as usize).copied().unwrap_or(false);

    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    contracts
        .memory_accesses
        .retain(|access| !is_deleted(access.instruction));
    let has_settlements = !contracts.boundary_settlements.is_empty();

    let mut settlement_remaps: Vec<(SelectedBlockId, Vec<u32>)> = Vec::new();
    for block in function.blocks.iter_mut() {
        let block_has_deleted = block.instructions.iter().any(|i| is_deleted(i.id));
        if !block_has_deleted {
            continue;
        }
        if has_settlements {
            let mut prefix = Vec::with_capacity(block.instructions.len() + 1);
            let mut kept = 0u32;
            for inst in &block.instructions {
                prefix.push(kept);
                if !is_deleted(inst.id) {
                    kept += 1;
                }
            }
            prefix.push(kept);
            settlement_remaps.push((block.id, prefix));
        }
        block.instructions.retain(|inst| !is_deleted(inst.id));
    }

    if !settlement_remaps.is_empty() {
        let contracts = std::sync::Arc::make_mut(&mut function.contracts);
        for settlement in &mut contracts.boundary_settlements {
            if let Some((_, prefix)) = settlement_remaps
                .iter()
                .find(|(block_id, _)| *block_id == settlement.block)
                && let Some(&mapped) = prefix.get(settlement.instruction_index as usize)
            {
                settlement.instruction_index = mapped;
            }
        }
    }
}

struct CfgDominators {
    entry_idx: Option<usize>,
    entry_has_preds: bool,
    dom_children: Vec<Vec<usize>>,
    in_loop: Vec<bool>,
}

impl CfgDominators {
    fn compute(function: &SelectedFunction) -> Self {
        let n = function.blocks.len();
        let max_block_id = function
            .blocks
            .iter()
            .map(|b| b.id.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut id_to_idx = vec![usize::MAX; max_block_id];
        let mut entry_idx = None;
        for (idx, block) in function.blocks.iter().enumerate() {
            id_to_idx[block.id.0 as usize] = idx;
            if block.id == function.entry_block {
                entry_idx = Some(idx);
            }
        }

        let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
        for (idx, block) in function.blocks.iter().enumerate() {
            for succ in terminator_successors(&block.terminator) {
                let s_idx = id_to_idx
                    .get(succ.block.0 as usize)
                    .copied()
                    .unwrap_or(usize::MAX);
                if s_idx < n && !succs[idx].contains(&s_idx) {
                    succs[idx].push(s_idx);
                    preds[s_idx].push(idx);
                }
            }
        }

        let Some(entry) = entry_idx else {
            return Self {
                entry_idx: None,
                entry_has_preds: false,
                dom_children: vec![Vec::new(); n],
                in_loop: vec![false; n],
            };
        };
        let entry_has_preds = !preds[entry].is_empty();

        // Iterative postorder DFS from entry to build RPO without deep recursion.
        let mut visited = vec![false; n];
        let mut postorder = Vec::with_capacity(n);
        let mut stack: Vec<(usize, usize)> = vec![(entry, 0)];
        visited[entry] = true;
        while let Some((node, next_edge)) = stack.pop() {
            if next_edge < succs[node].len() {
                stack.push((node, next_edge + 1));
                let target = succs[node][next_edge];
                if !visited[target] {
                    visited[target] = true;
                    stack.push((target, 0));
                }
            } else {
                postorder.push(node);
            }
        }
        postorder.reverse();
        let rpo = postorder;
        let mut rpo_num = vec![usize::MAX; n];
        for (order, &node) in rpo.iter().enumerate() {
            rpo_num[node] = order;
        }

        // Cooper-Harvey-Kennedy iterative immediate dominators.
        let mut idom = vec![usize::MAX; n];
        idom[entry] = entry;
        let intersect = |mut a: usize, mut b: usize, idom: &[usize]| -> usize {
            while a != b {
                while rpo_num[a] > rpo_num[b] {
                    a = idom[a];
                }
                while rpo_num[b] > rpo_num[a] {
                    b = idom[b];
                }
            }
            a
        };

        let mut changed = true;
        while changed {
            changed = false;
            for &b in rpo.iter().skip(1) {
                let mut new_idom = usize::MAX;
                for &p in &preds[b] {
                    if idom[p] != usize::MAX {
                        new_idom = if new_idom == usize::MAX {
                            p
                        } else {
                            intersect(p, new_idom, &idom)
                        };
                    }
                }
                if new_idom != usize::MAX && idom[b] != new_idom {
                    idom[b] = new_idom;
                    changed = true;
                }
            }
        }

        let mut dom_children = vec![Vec::new(); n];
        for (idx, &dom) in idom.iter().enumerate() {
            if idx != entry && dom != usize::MAX {
                dom_children[dom].push(idx);
            }
        }

        // Mark blocks belonging to any natural loop (edge `u -> h` where `h` dominates `u`).
        let dominates = |ancestor: usize, mut node: usize| -> bool {
            if idom[node] == usize::MAX {
                return false;
            }
            loop {
                if node == ancestor {
                    return true;
                }
                if node == entry {
                    return false;
                }
                node = idom[node];
            }
        };

        let mut in_loop = vec![false; n];
        let mut worklist = Vec::new();
        for (u, edges) in succs.iter().enumerate() {
            if idom[u] == usize::MAX {
                continue;
            }
            for &h in edges {
                if dominates(h, u) {
                    in_loop[h] = true;
                    if !in_loop[u] {
                        in_loop[u] = true;
                        worklist.push(u);
                    }
                    while let Some(curr) = worklist.pop() {
                        for &p in &preds[curr] {
                            if idom[p] != usize::MAX && !in_loop[p] {
                                in_loop[p] = true;
                                worklist.push(p);
                            }
                        }
                    }
                }
            }
        }

        Self {
            entry_idx: Some(entry),
            entry_has_preds,
            dom_children,
            in_loop,
        }
    }
}

struct DescriptorMutability {
    has_opaque_write: bool,
    has_any_call: bool,
    written_places: Vec<PlaceId>,
    written_slots: Vec<LocalStorageSlotId>,
}

impl DescriptorMutability {
    fn analyze(function: &SelectedFunction, inst_accesses: &InstructionAccessIndex) -> Self {
        let mut result = Self {
            has_opaque_write: false,
            has_any_call: false,
            written_places: Vec::new(),
            written_slots: Vec::new(),
        };

        for block in &function.blocks {
            for inst in &block.instructions {
                result.record_instruction(
                    inst,
                    &function.memory_accesses,
                    inst_accesses.of(inst.id),
                );
            }
            let term = terminator_instruction(&block.terminator);
            if term.kind.call_target().is_some() {
                result.has_any_call = true;
                if !is_internal_omega_call(term.kind) {
                    result.has_opaque_write = true;
                }
            }
        }
        result.written_places.sort_unstable();
        result.written_places.dedup();
        result.written_slots.sort_unstable();
        result.written_slots.dedup();
        result
    }

    fn record_instruction(
        &mut self,
        inst: &SelectedInstruction,
        all_accesses: &[SelectedMemoryAccess],
        indices: &[usize],
    ) {
        if is_non_writing_instruction(inst.kind) {
            return;
        }
        if is_internal_omega_call(inst.kind) {
            self.has_any_call = true;
            return;
        }
        if !is_plain_store_with_explicit_writes(inst.kind, all_accesses, indices) {
            self.has_opaque_write = true;
            if inst.kind.call_target().is_some()
                || matches!(
                    inst.kind,
                    SelectedInstructionKind::NormalizedForeignCall { .. }
                )
            {
                self.has_any_call = true;
            }
            return;
        }
        for &idx in indices {
            let access = &all_accesses[idx];
            match access.role {
                SelectedMemoryAccessRole::WriteByteSequence { .. }
                | SelectedMemoryAccessRole::WriteElementView { .. }
                | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
                SelectedMemoryAccessRole::WritePlace => {
                    self.written_places.push(access.place);
                }
                SelectedMemoryAccessRole::WriteLocal { slot } => {
                    // Writing to a function-local stack slot can only mutate
                    // that slot, never a caller-owned `StructuralParameter`
                    // descriptor (`slot_opt == None`).
                    self.written_slots.push(slot);
                }
                _ => {
                    self.has_opaque_write = true;
                }
            }
        }
    }

    fn is_function_immutable(&self, place: PlaceId, slot_opt: Option<LocalStorageSlotId>) -> bool {
        if self.has_opaque_write || self.written_places.binary_search(&place).is_ok() {
            return false;
        }
        match slot_opt {
            None => true,
            Some(slot) => !self.has_any_call && self.written_slots.binary_search(&slot).is_err(),
        }
    }
}

fn is_internal_omega_call(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CallUnit { .. }
            | SelectedInstructionKind::CallScalar { .. }
            | SelectedInstructionKind::TailCall { .. }
            | SelectedInstructionKind::InvokeNoNormal { .. }
    )
}

fn is_plain_store_instruction(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::Store { .. }
            | SelectedInstructionKind::Store64 { .. }
            | SelectedInstructionKind::StoreEncodedScalar
            | SelectedInstructionKind::StorePacked { .. }
            | SelectedInstructionKind::PackedStore32 { .. }
            | SelectedInstructionKind::PackedStore64 { .. }
            | SelectedInstructionKind::PackedStore128 { .. }
            | SelectedInstructionKind::PackedStore256 { .. }
            | SelectedInstructionKind::ZeroBytes
    )
}

fn is_plain_store_with_explicit_writes(
    kind: SelectedInstructionKind,
    all_accesses: &[SelectedMemoryAccess],
    indices: &[usize],
) -> bool {
    if indices.is_empty() {
        return false;
    }
    if is_plain_store_instruction(kind) {
        return true;
    }
    if kind == SelectedInstructionKind::CopyBytes {
        return indices.iter().any(|&idx| {
            matches!(
                all_accesses[idx].role,
                SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::WriteLocal { .. }
            )
        });
    }
    false
}

#[derive(Clone)]
struct HoistCandidate {
    already_in_entry: bool,
    distinct_blocks: usize,
    last_block_idx: Option<usize>,
    in_loop: bool,
    constraint: register_model::RegisterConstraintKey,
    dst_vreg: VirtualRegister,
}

fn hoist_entry_parameter_descriptor_loads(
    function: &mut SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    view_places: &[PlaceId],
    cfg: &CfgDominators,
    mutability: &DescriptorMutability,
) -> Vec<VirtualRegisterId> {
    let Some(entry_idx) = cfg.entry_idx else {
        return Vec::new();
    };
    if cfg.entry_has_preds {
        return Vec::new();
    }

    // Collect immutable entry `StructuralParameter` borrowed view descriptors.
    let mut entry_params: Vec<(PlaceId, VirtualRegisterId)> = Vec::new();
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::StructuralParameter { place, .. } = vreg.origin
            && view_places.binary_search(&place).is_ok()
            && usage.is_ssa_value(vreg.id)
            && mutability.is_function_immutable(place, None)
            && !entry_params.iter().any(|&(p, _)| p == place)
        {
            entry_params.push((place, vreg.id));
        }
    }
    if entry_params.is_empty() {
        return Vec::new();
    }
    entry_params.sort_unstable_by_key(|&(place, _)| place);

    // Parallel table indexed by `(param_idx * 2 + word_slot)` where `word_slot` is 0 for offset 0 and 1 for offset 8.
    let mut candidates: Vec<Option<HoistCandidate>> = vec![None; entry_params.len() * 2];
    for (block_idx, block) in function.blocks.iter().enumerate() {
        let is_entry = block_idx == entry_idx;
        let is_loop = cfg.in_loop[block_idx];
        for inst in &block.instructions {
            if let SelectedInstructionKind::Load64 {
                byte_offset: offset @ (0 | 8),
            } = inst.kind
                && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && inst.implicit_uses.is_empty()
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && inst.operands[1].access == RegisterOperandAccess::Def
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[1].fixed_view.is_none()
            {
                let base = inst.operands[0].virtual_register;
                let dst = inst.operands[1].virtual_register;
                if !is_entry_fixed(function, dst)
                    && usage.is_ssa_value(dst)
                    && !usage.has_tied_use(dst)
                    && !usage.has_fixed_operand(dst)
                    && usage.uses_of(dst) > 0
                    && let Some((place, None)) = base_view.get(base.0 as usize).copied().flatten()
                    && let Ok(param_idx) = entry_params.binary_search_by_key(&place, |&(p, _)| p)
                    && is_pure_descriptor_read(
                        &function.memory_accesses,
                        inst_accesses.of(inst.id),
                        place,
                        offset,
                    )
                    && let Some(dst_vreg) = function.virtual_registers.get(dst.0 as usize)
                {
                    let word_slot = usize::from(offset == 8);
                    let slot_idx = param_idx * 2 + word_slot;
                    let entry = candidates[slot_idx].get_or_insert_with(|| HoistCandidate {
                        already_in_entry: false,
                        distinct_blocks: 0,
                        last_block_idx: None,
                        in_loop: false,
                        constraint: inst.constraint,
                        dst_vreg: dst_vreg.clone(),
                    });
                    if is_entry {
                        entry.already_in_entry = true;
                    }
                    if entry.last_block_idx != Some(block_idx) {
                        entry.distinct_blocks += 1;
                        entry.last_block_idx = Some(block_idx);
                    }
                    entry.in_loop |= is_loop;
                }
            }
        }
    }

    let mut to_hoist: Vec<(PlaceId, u32, VirtualRegisterId, HoistCandidate)> = Vec::new();
    for (param_idx, &(place, param_reg)) in entry_params.iter().enumerate() {
        for (word_slot, offset) in [(0usize, 0u32), (1usize, 8u32)] {
            if let Some(candidate) = candidates[param_idx * 2 + word_slot].take()
                && !candidate.already_in_entry
                && (candidate.in_loop || candidate.distinct_blocks >= 2)
            {
                to_hoist.push((place, offset, param_reg, candidate));
            }
        }
    }
    if to_hoist.is_empty() {
        return Vec::new();
    }

    let mut next_inst_id = function
        .instructions_and_terminators()
        .map(|inst| inst.id.0)
        .max()
        .map_or(0, |max_id| max_id.saturating_add(1));
    let entry_block_id = function.blocks[entry_idx].id;
    let entry_source_block = function.blocks[entry_idx].source_block();
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    let mut hoisted_insts = Vec::with_capacity(to_hoist.len());
    let mut hoisted_vregs = Vec::with_capacity(to_hoist.len());

    for (place, offset, param_reg, candidate) in to_hoist {
        let Some(param_vreg) = contracts.virtual_registers.get(param_reg.0 as usize) else {
            continue;
        };
        let param_class = param_vreg.class;
        let Ok(vreg_idx) = u32::try_from(contracts.virtual_registers.len()) else {
            break;
        };
        let inst_id = SelectedInstructionId(next_inst_id);
        let Some(next_id) = next_inst_id.checked_add(1) else {
            break;
        };
        next_inst_id = next_id;

        let hoisted_reg = VirtualRegisterId(vreg_idx);
        contracts.virtual_registers.push(VirtualRegister {
            id: hoisted_reg,
            scalar_type: candidate.dst_vreg.scalar_type,
            class: candidate.dst_vreg.class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_id,
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        hoisted_insts.push(SelectedInstruction {
            id: inst_id,
            kind: SelectedInstructionKind::Load64 {
                byte_offset: offset,
            },
            constraint: candidate.constraint,
            operands: vec![
                SelectedOperand {
                    operand: 0,
                    virtual_register: param_reg,
                    class: param_class,
                    access: RegisterOperandAccess::Use,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 1,
                    virtual_register: hoisted_reg,
                    class: candidate.dst_vreg.class,
                    access: RegisterOperandAccess::Def,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
            ],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        });
        contracts.memory_accesses.push(SelectedMemoryAccess {
            instruction: inst_id,
            origin: SelectedMemoryAccessOrigin::Block(entry_source_block),
            place,
            byte_offset: offset,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        });
        hoisted_vregs.push(hoisted_reg);
    }

    if hoisted_insts.is_empty() {
        return Vec::new();
    }

    let shift = hoisted_insts.len() as u32;
    for settlement in &mut contracts.boundary_settlements {
        if settlement.block == entry_block_id {
            settlement.instruction_index = settlement.instruction_index.saturating_add(shift);
        }
    }
    let entry_block = &mut function.blocks[entry_idx];
    hoisted_insts.append(&mut entry_block.instructions);
    entry_block.instructions = hoisted_insts;
    hoisted_vregs
}

#[allow(clippy::too_many_arguments)]
fn reuse_in_dom_tree(
    block_idx: usize,
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    cfg: &CfgDominators,
    mutability: &DescriptorMutability,
    is_hoisted_vreg: &[bool],
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    visited: &mut [bool],
    substitutions: &mut [Option<VirtualRegisterId>],
    any_substituted: &mut bool,
) {
    visited[block_idx] = true;
    reuse_in_block(
        block_idx,
        function,
        inst_accesses,
        usage,
        base_view,
        mutability,
        is_hoisted_vreg,
        available_words,
        substitutions,
        any_substituted,
    );

    if cfg.dom_children[block_idx].is_empty() {
        return;
    }

    // Only function-wide immutable descriptor words survive across arbitrary
    // CFG paths between a dominator and its dominated children.
    let propagated: Vec<(DescriptorWordKey, VirtualRegisterId)> = available_words
        .iter()
        .copied()
        .filter(|&((place, slot_opt, _), _)| mutability.is_function_immutable(place, slot_opt))
        .collect();

    for &child_idx in &cfg.dom_children[block_idx] {
        let mut child_available = propagated.clone();
        reuse_in_dom_tree(
            child_idx,
            function,
            inst_accesses,
            usage,
            base_view,
            cfg,
            mutability,
            is_hoisted_vreg,
            &mut child_available,
            visited,
            substitutions,
            any_substituted,
        );
    }
}

#[allow(clippy::too_many_arguments)]
fn reuse_in_block(
    block_idx: usize,
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    mutability: &DescriptorMutability,
    is_hoisted_vreg: &[bool],
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
    substitutions: &mut [Option<VirtualRegisterId>],
    any_substituted: &mut bool,
) {
    let block = &function.blocks[block_idx];
    for inst in &block.instructions {
        if let SelectedInstructionKind::Load64 {
            byte_offset: offset @ (0 | 8),
        } = inst.kind
            && inst.clobbers.is_empty()
            && inst.implicit_defs.is_empty()
            && inst.implicit_uses.is_empty()
            && inst.operands.len() == 2
            && inst.operands[0].access == RegisterOperandAccess::Use
            && inst.operands[1].access == RegisterOperandAccess::Def
            && inst.operands[0].fixed_view.is_none()
            && inst.operands[1].fixed_view.is_none()
        {
            let base = inst.operands[0].virtual_register;
            let dst = inst.operands[1].virtual_register;
            let hoisted = is_hoisted_vreg
                .get(dst.0 as usize)
                .copied()
                .unwrap_or(false);
            if !is_entry_fixed(function, dst)
                && usage.is_ssa_value(dst)
                && !usage.has_tied_use(dst)
                && !usage.has_fixed_operand(dst)
                && (usage.uses_of(dst) > 0 || hoisted)
                && let Some((place, slot_opt)) = base_view.get(base.0 as usize).copied().flatten()
                && is_pure_descriptor_read(
                    &function.memory_accesses,
                    inst_accesses.of(inst.id),
                    place,
                    offset,
                )
            {
                let key = (place, slot_opt, offset);
                if let Some(&(_, existing)) = available_words.iter().find(|&&(k, _)| k == key)
                    && same_register_class(function, existing, dst)
                {
                    substitutions[dst.0 as usize] = Some(existing);
                    *any_substituted = true;
                } else if let Some((_, slot)) = available_words.iter_mut().find(|(k, _)| *k == key)
                {
                    *slot = dst;
                } else {
                    available_words.push((key, dst));
                }
            }
            continue;
        }

        if !available_words.is_empty() {
            invalidate_available_for_instruction(
                inst,
                &function.memory_accesses,
                inst_accesses.of(inst.id),
                mutability,
                available_words,
            );
        }
    }
}

fn collect_borrowed_view_places(function: &SelectedFunction) -> Vec<PlaceId> {
    let mut places = Vec::new();
    let Some(structural) = function.structural.as_ref() else {
        return places;
    };
    let types = &structural.structural_types;
    let is_borrowed_descriptor_type = |ty_id| {
        types.iter().any(|decl| {
            decl.id == ty_id
                && matches!(
                    decl.shape,
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
                        | StructuralTypeShape::ElementView {
                            access: Some(_),
                            ..
                        }
                )
        })
    };

    for param in &structural.parameters {
        if terminal_semantics::descriptor_parameter_access(&param.semantic, types.iter()).is_some()
        {
            places.push(param.semantic.place);
        }
    }
    for (_, params) in &function.structural_block_parameters {
        for param in params.iter() {
            if terminal_semantics::descriptor_parameter_access(param, types.iter()).is_some() {
                places.push(param.place);
            }
        }
    }
    for decl in &structural.structural_places {
        match decl.kind {
            StructuralPlaceKind::OperationResult {
                structural_type, ..
            }
            | StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } if is_borrowed_descriptor_type(structural_type) => {
                places.push(decl.id);
            }
            _ => {}
        }
    }
    places.sort_unstable();
    places.dedup();
    places
}

struct InstructionAccessIndex {
    offsets: Vec<u32>,
    access_indices: Vec<usize>,
}

impl InstructionAccessIndex {
    fn new(function: &SelectedFunction) -> Self {
        let max_id = function
            .memory_accesses
            .iter()
            .map(|a| a.instruction.0 as usize + 1)
            .max()
            .unwrap_or(0);
        let mut counts = vec![0u32; max_id];
        for access in &function.memory_accesses {
            counts[access.instruction.0 as usize] += 1;
        }
        let mut offsets = vec![0u32; max_id + 1];
        for i in 0..max_id {
            offsets[i + 1] = offsets[i] + counts[i];
        }
        let mut cursors = offsets.clone();
        let total = offsets[max_id] as usize;
        let mut access_indices = vec![0usize; total];
        for (access_idx, access) in function.memory_accesses.iter().enumerate() {
            let idx = access.instruction.0 as usize;
            let pos = cursors[idx] as usize;
            access_indices[pos] = access_idx;
            cursors[idx] += 1;
        }
        Self {
            offsets,
            access_indices,
        }
    }

    fn of(&self, id: SelectedInstructionId) -> &[usize] {
        let idx = id.0 as usize;
        if idx + 1 >= self.offsets.len() {
            return &[];
        }
        let start = self.offsets[idx] as usize;
        let end = self.offsets[idx + 1] as usize;
        &self.access_indices[start..end]
    }
}

fn compute_base_views(
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    usage: &RegisterUsage,
    view_places: &[PlaceId],
) -> Vec<Option<(PlaceId, Option<LocalStorageSlotId>)>> {
    let vreg_count = function.virtual_registers.len();
    let mut base_view: Vec<Option<(PlaceId, Option<LocalStorageSlotId>)>> = vec![None; vreg_count];

    // Seed entry structural parameters pointing to borrowed view descriptors.
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::StructuralParameter { place, .. } = vreg.origin
            && view_places.binary_search(&place).is_ok()
            && usage.is_ssa_value(vreg.id)
            && let Some(slot) = base_view.get_mut(vreg.id.0 as usize)
        {
            *slot = Some((place, None));
        }
    }

    // Seed SSA FrameAddress definitions and collect SSA CopyI64 edges.
    let mut copy_edges: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    let mut edge_bindings: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                } if inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none() =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if usage.is_ssa_value(dst)
                        && let Some(place) = address_local_view_place(
                            &function.memory_accesses,
                            inst_accesses.of(inst.id),
                            slot,
                            view_places,
                        )
                        && let Some(entry) = base_view.get_mut(dst.0 as usize)
                    {
                        *entry = Some((place, Some(slot)));
                    }
                }
                SelectedInstructionKind::CopyI64
                    if inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty()
                        && inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) && !usage.has_use_def(src) {
                        copy_edges.push((src, dst));
                    }
                }
                _ => {}
            }
        }
        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                    && usage.is_edge_only_parameter(parameter)
                {
                    edge_bindings.push((parameter, argument));
                }
            }
        }
    }
    edge_bindings.sort_unstable_by_key(|&(param, _)| param);

    // Propagate immutable view bases through SSA copies and uniform block parameters.
    loop {
        let mut changed = false;
        for &(src, dst) in &copy_edges {
            let dst_idx = dst.0 as usize;
            if dst_idx < base_view.len()
                && base_view[dst_idx].is_none()
                && let Some(view) = base_view.get(src.0 as usize).copied().flatten()
            {
                base_view[dst_idx] = Some(view);
                changed = true;
            }
        }
        for chunk in edge_bindings.chunk_by(|a, b| a.0 == b.0) {
            let param = chunk[0].0;
            let param_idx = param.0 as usize;
            if param_idx >= base_view.len() || base_view[param_idx].is_some() {
                continue;
            }
            let mut agreed: Option<(PlaceId, Option<LocalStorageSlotId>)> = None;
            let mut uniform = true;
            for &(_, arg) in chunk {
                if arg == param {
                    continue;
                }
                let Some(view) = base_view.get(arg.0 as usize).copied().flatten() else {
                    uniform = false;
                    break;
                };
                match agreed {
                    None => agreed = Some(view),
                    Some(prev) if prev == view => {}
                    Some(_) => {
                        uniform = false;
                        break;
                    }
                }
            }
            if uniform && let Some(view) = agreed {
                base_view[param_idx] = Some(view);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    base_view
}

struct RegisterUsage {
    defs: Vec<u32>,
    inst_defs: Vec<u32>,
    uses: Vec<u32>,
    use_def: Vec<bool>,
    tied_use: Vec<bool>,
    fixed_operand: Vec<bool>,
}

impl RegisterUsage {
    fn record_inst(&mut self, operands: &[selected_instructions::SelectedOperand]) {
        for op in operands {
            self.record_op(op);
            if let Some(tied_idx) = op.tied_to
                && let Some(target) = operands.iter().find(|other| other.operand == tied_idx)
            {
                let idx = target.virtual_register.0 as usize;
                if idx < self.tied_use.len() {
                    self.tied_use[idx] = true;
                }
            }
        }
    }

    fn record_op(&mut self, op: &selected_instructions::SelectedOperand) {
        let idx = op.virtual_register.0 as usize;
        if idx >= self.defs.len() {
            return;
        }
        if op.fixed_view.is_some() {
            self.fixed_operand[idx] = true;
        }
        match op.access {
            RegisterOperandAccess::Use => {
                self.uses[idx] = self.uses[idx].saturating_add(1);
            }
            RegisterOperandAccess::Def => {
                self.defs[idx] = self.defs[idx].saturating_add(1);
                self.inst_defs[idx] = self.inst_defs[idx].saturating_add(1);
            }
            RegisterOperandAccess::UseDef => {
                self.defs[idx] = self.defs[idx].saturating_add(1);
                self.inst_defs[idx] = self.inst_defs[idx].saturating_add(1);
                self.uses[idx] = self.uses[idx].saturating_add(1);
                self.use_def[idx] = true;
            }
        }
    }

    fn new(function: &SelectedFunction) -> Self {
        let n = function.virtual_registers.len();
        let mut usage = Self {
            defs: vec![0u32; n],
            inst_defs: vec![0u32; n],
            uses: vec![0u32; n],
            use_def: vec![false; n],
            tied_use: vec![false; n],
            fixed_operand: vec![false; n],
        };
        for block in &function.blocks {
            for inst in &block.instructions {
                usage.record_inst(&inst.operands);
            }
            usage.record_inst(&terminator_instruction(&block.terminator).operands);
            for succ in terminator_successors(&block.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        if (argument.0 as usize) < n {
                            usage.uses[argument.0 as usize] =
                                usage.uses[argument.0 as usize].saturating_add(1);
                        }
                        if (parameter.0 as usize) < n {
                            usage.defs[parameter.0 as usize] =
                                usage.defs[parameter.0 as usize].saturating_add(1);
                        }
                    }
                }
                for binding in &succ.structural_bindings {
                    match binding.transport {
                        SelectedStructuralTransport::WholeValue { argument, .. }
                            if (argument.0 as usize) < n =>
                        {
                            usage.uses[argument.0 as usize] =
                                usage.uses[argument.0 as usize].saturating_add(1);
                        }
                        SelectedStructuralTransport::Address {
                            base: SelectedAddressBase::Register(reg),
                            ..
                        }
                        | SelectedStructuralTransport::ScalarReference {
                            base: SelectedAddressBase::Register(reg),
                            ..
                        } if (reg.0 as usize) < n => {
                            usage.uses[reg.0 as usize] =
                                usage.uses[reg.0 as usize].saturating_add(1);
                        }
                        _ => {}
                    }
                }
                if let Some(case) = &succ.structural_case {
                    if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source
                        && (pointer.0 as usize) < n
                    {
                        usage.uses[pointer.0 as usize] =
                            usage.uses[pointer.0 as usize].saturating_add(1);
                    }
                    for payload in &case.payloads {
                        match payload.transport {
                            SelectedCasePayloadTransport::Registers {
                                argument,
                                parameter,
                            } => {
                                if (argument.0 as usize) < n {
                                    usage.uses[argument.0 as usize] =
                                        usage.uses[argument.0 as usize].saturating_add(1);
                                }
                                if (parameter.0 as usize) < n {
                                    usage.defs[parameter.0 as usize] =
                                        usage.defs[parameter.0 as usize].saturating_add(1);
                                }
                            }
                            SelectedCasePayloadTransport::Unmaterialized { parameter }
                                if (parameter.0 as usize) < n =>
                            {
                                usage.defs[parameter.0 as usize] =
                                    usage.defs[parameter.0 as usize].saturating_add(1);
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
        usage
    }

    fn is_ssa_value(&self, reg: VirtualRegisterId) -> bool {
        let idx = reg.0 as usize;
        idx < self.defs.len() && self.defs[idx] <= 1 && !self.use_def[idx]
    }

    fn is_edge_only_parameter(&self, reg: VirtualRegisterId) -> bool {
        let idx = reg.0 as usize;
        idx < self.defs.len()
            && self.inst_defs[idx] == 0
            && self.defs[idx] > 0
            && !self.use_def[idx]
    }

    fn has_use_def(&self, reg: VirtualRegisterId) -> bool {
        self.use_def.get(reg.0 as usize).copied().unwrap_or(true)
    }

    fn has_tied_use(&self, reg: VirtualRegisterId) -> bool {
        self.tied_use.get(reg.0 as usize).copied().unwrap_or(false)
    }

    fn has_fixed_operand(&self, reg: VirtualRegisterId) -> bool {
        self.fixed_operand
            .get(reg.0 as usize)
            .copied()
            .unwrap_or(true)
    }

    fn uses_of(&self, reg: VirtualRegisterId) -> u32 {
        self.uses.get(reg.0 as usize).copied().unwrap_or(0)
    }

    fn decrement_use(&mut self, reg: VirtualRegisterId) {
        if let Some(slot) = self.uses.get_mut(reg.0 as usize) {
            *slot = slot.saturating_sub(1);
        }
    }
}

fn address_local_view_place(
    all_accesses: &[SelectedMemoryAccess],
    indices: &[usize],
    slot: LocalStorageSlotId,
    view_places: &[PlaceId],
) -> Option<PlaceId> {
    let mut found = None;
    for &idx in indices {
        let access = &all_accesses[idx];
        if let SelectedMemoryAccessRole::AddressLocal { slot: s } = access.role
            && s == slot
            && access.byte_offset == 0
            && view_places.binary_search(&access.place).is_ok()
        {
            match found {
                None => found = Some(access.place),
                Some(prev) if prev == access.place => {}
                Some(_) => return None,
            }
        }
    }
    found
}

fn is_pure_descriptor_read(
    all_accesses: &[SelectedMemoryAccess],
    indices: &[usize],
    place: PlaceId,
    byte_offset: u32,
) -> bool {
    !indices.is_empty()
        && indices.iter().all(|&idx| {
            let access = &all_accesses[idx];
            matches!(access.role, SelectedMemoryAccessRole::ReadPlace)
                && access.place == place
                && access.byte_offset == byte_offset
                && access.byte_count == 8
        })
}

fn is_any_view_descriptor_read(
    all_accesses: &[SelectedMemoryAccess],
    indices: &[usize],
    view_places: &[PlaceId],
    byte_offset: u32,
) -> bool {
    !indices.is_empty()
        && indices.iter().all(|&idx| {
            let access = &all_accesses[idx];
            matches!(access.role, SelectedMemoryAccessRole::ReadPlace)
                && view_places.binary_search(&access.place).is_ok()
                && access.byte_offset == byte_offset
                && access.byte_count == 8
        })
}

fn is_entry_fixed(function: &SelectedFunction, reg: VirtualRegisterId) -> bool {
    function
        .virtual_registers
        .get(reg.0 as usize)
        .is_some_and(|vreg| vreg.entry_fixed_view.is_some())
}

fn same_register_class(
    function: &SelectedFunction,
    a: VirtualRegisterId,
    b: VirtualRegisterId,
) -> bool {
    let Some(va) = function.virtual_registers.get(a.0 as usize) else {
        return false;
    };
    let Some(vb) = function.virtual_registers.get(b.0 as usize) else {
        return false;
    };
    va.class == vb.class
}

fn single_unpinned_def(inst: &SelectedInstruction) -> Option<VirtualRegisterId> {
    let mut found = None;
    for op in &inst.operands {
        match op.access {
            RegisterOperandAccess::Def => {
                if found.is_some() || op.fixed_view.is_some() || op.tied_to.is_some() {
                    return None;
                }
                found = Some(op.virtual_register);
            }
            RegisterOperandAccess::UseDef => return None,
            RegisterOperandAccess::Use => {}
        }
    }
    found
}

fn is_non_writing_instruction(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::FrameAddress { .. }
            | SelectedInstructionKind::ImageAddress { .. }
            | SelectedInstructionKind::AddressOffset { .. }
            | SelectedInstructionKind::ByteViewAddress
            | SelectedInstructionKind::MaterializeI64 { .. }
            | SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::Load8 { .. }
            | SelectedInstructionKind::Load16 { .. }
            | SelectedInstructionKind::Load32 { .. }
            | SelectedInstructionKind::Load64 { .. }
            | SelectedInstructionKind::Load8Indexed
            | SelectedInstructionKind::Load16Indexed
            | SelectedInstructionKind::Load32Indexed
            | SelectedInstructionKind::Load64Indexed
            | SelectedInstructionKind::LoadEncodedScalar
            | SelectedInstructionKind::LoadPacked { .. }
            | SelectedInstructionKind::PackedLoad128 { .. }
            | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
            | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
            | SelectedInstructionKind::PackedLoad256 { .. }
            | SelectedInstructionKind::PackedMaterializeZero
            | SelectedInstructionKind::PackedFromGpr64ZeroExtend
            | SelectedInstructionKind::PackedToGpr64
            | SelectedInstructionKind::PackedHighToGpr64
            | SelectedInstructionKind::Float64ToVector128
            | SelectedInstructionKind::Vector128ToFloat64
            | SelectedInstructionKind::MaterializeScalarFloatImmediate { .. }
            | SelectedInstructionKind::PackedFromGpr64Pair
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::PackedCopy256Reg
            | SelectedInstructionKind::CompareI64Zero
            | SelectedInstructionKind::CompareI64
            | SelectedInstructionKind::CompareI64Immediate { .. }
            | SelectedInstructionKind::MaterializeBooleanEqual
            | SelectedInstructionKind::MaterializeBooleanU64LessThan
            | SelectedInstructionKind::MaterializeBooleanI64LessThan
            | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
            | SelectedInstructionKind::ExactAddI64 { .. }
            | SelectedInstructionKind::ExactSubtractI64 { .. }
            | SelectedInstructionKind::ExactMultiplyI64 { .. }
            | SelectedInstructionKind::ExactAddI64Immediate { .. }
            | SelectedInstructionKind::ExactSubtractI64Immediate { .. }
            | SelectedInstructionKind::ExactDivideU64 { .. }
            | SelectedInstructionKind::ExactRemainderU64 { .. }
            | SelectedInstructionKind::ExactDivideI64 { .. }
            | SelectedInstructionKind::ExactRemainderI64 { .. }
            | SelectedInstructionKind::ExactShiftLeftI64 { .. }
            | SelectedInstructionKind::ExactShiftRightI64 { .. }
            | SelectedInstructionKind::ExactShiftRightU64 { .. }
            | SelectedInstructionKind::WrappingAddI64
            | SelectedInstructionKind::WrappingSubtractI64
            | SelectedInstructionKind::WrappingMultiplyI64
            | SelectedInstructionKind::WrappingDivideI64 { .. }
            | SelectedInstructionKind::WrappingRemainderI64 { .. }
            | SelectedInstructionKind::WrappingShiftLeftI64
            | SelectedInstructionKind::WrappingShiftRightI64
            | SelectedInstructionKind::WrappingShiftRightU64
            | SelectedInstructionKind::SaturatingAdd { .. }
            | SelectedInstructionKind::SaturatingSubtract { .. }
            | SelectedInstructionKind::SaturatingDivide { .. }
            | SelectedInstructionKind::SaturatingRemainder { .. }
            | SelectedInstructionKind::SaturatingMultiply { .. }
            | SelectedInstructionKind::TrappingInteger { .. }
            | SelectedInstructionKind::BitwiseAndI64
            | SelectedInstructionKind::BitwiseOrI64
            | SelectedInstructionKind::BitwiseXorI64
            | SelectedInstructionKind::BitwiseNotI64
            | SelectedInstructionKind::TrailingZerosU64
            | SelectedInstructionKind::TrailingZerosU32
            | SelectedInstructionKind::LeadingZerosU64
            | SelectedInstructionKind::LeadingZerosU32
            | SelectedInstructionKind::SwapBytesU64
            | SelectedInstructionKind::SwapBytesU32
            | SelectedInstructionKind::BitwiseAndI64Mask { .. }
            | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::SignExtendI8
            | SelectedInstructionKind::SignExtendI16
            | SelectedInstructionKind::SignExtendI32
            | SelectedInstructionKind::ExtendIntegerWord(_)
            | SelectedInstructionKind::Float32ToBits
            | SelectedInstructionKind::Float64ToBits
            | SelectedInstructionKind::BitsToFloat32
            | SelectedInstructionKind::BitsToFloat64
            | SelectedInstructionKind::NearestIeeeFloatArithmetic { .. }
            | SelectedInstructionKind::ScalarFloatBinaryReg { .. }
            | SelectedInstructionKind::ScalarFloatUnaryReg { .. }
            | SelectedInstructionKind::ScalarFloatCompareReg { .. }
            | SelectedInstructionKind::ScalarFloatCompareFlags { .. }
            | SelectedInstructionKind::CopyFloat64
            | SelectedInstructionKind::FloatResultPolicy { .. }
            | SelectedInstructionKind::ScanByteSequence { .. }
            | SelectedInstructionKind::CompareByteSequences
    )
}

fn invalidate_available_for_instruction(
    inst: &SelectedInstruction,
    all_accesses: &[SelectedMemoryAccess],
    indices: &[usize],
    mutability: &DescriptorMutability,
    available_words: &mut Vec<(DescriptorWordKey, VirtualRegisterId)>,
) {
    // Evict any available value whose register is redefined.
    for op in &inst.operands {
        if matches!(
            op.access,
            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
        ) {
            available_words.retain(|&(_, reg)| reg != op.virtual_register);
        }
    }
    if available_words.is_empty() || is_non_writing_instruction(inst.kind) {
        return;
    }
    if is_internal_omega_call(inst.kind) {
        // Internal Omega calls cannot mutate a caller-owned borrowed view
        // descriptor parameter (`slot_opt == None`), though we still evict
        // local descriptor slots (`slot_opt == Some(_)`).
        available_words.retain(|&((place, slot_opt, _), _)| {
            slot_opt.is_none() && mutability.is_function_immutable(place, None)
        });
        return;
    }
    if !is_plain_store_with_explicit_writes(inst.kind, all_accesses, indices) {
        available_words.clear();
        return;
    }
    // Plain stores with explicit memory accesses can only overwrite an
    // available descriptor if an access writes to that descriptor's own place
    // or slot. Backing-element writes (`WriteByteSequence`, `WriteElementView`,
    // `WriteIndexed*`) and outgoing argument stores never mutate a descriptor.
    for &idx in indices {
        let access = &all_accesses[idx];
        match access.role {
            SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::ReadPlace
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::AddressLocal { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
            SelectedMemoryAccessRole::WritePlace => {
                available_words.retain(|&((place, _, _), _)| place != access.place);
            }
            SelectedMemoryAccessRole::WriteLocal { slot } => {
                available_words.retain(|&((_, slot_opt, _), _)| slot_opt != Some(slot));
            }
            _ => {
                available_words.clear();
                return;
            }
        }
    }
}

fn apply_substitutions(
    function: &mut SelectedFunction,
    substitutions: &[Option<VirtualRegisterId>],
) {
    let subst = |reg: &mut VirtualRegisterId| {
        if let Some(replacement) = substitutions.get(reg.0 as usize).copied().flatten() {
            *reg = replacement;
        }
    };
    for block in function.blocks.iter_mut() {
        for inst in block.instructions.iter_mut() {
            for op in &mut inst.operands {
                if op.access == RegisterOperandAccess::Use {
                    subst(&mut op.virtual_register);
                }
            }
        }
        for op in &mut terminator_instruction_mut(&mut block.terminator).operands {
            if op.access == RegisterOperandAccess::Use {
                subst(&mut op.virtual_register);
            }
        }
        for successor in terminator_successors_mut(&mut block.terminator) {
            for binding in &mut successor.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport {
                    subst(argument);
                }
            }
            for binding in &mut successor.structural_bindings {
                match &mut binding.transport {
                    SelectedStructuralTransport::WholeValue { argument, .. } => subst(argument),
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(register),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(register),
                        ..
                    } => subst(register),
                    _ => {}
                }
            }
            if let Some(case) = &mut successor.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = &mut case.source {
                    subst(pointer);
                }
                for payload in &mut case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        &mut payload.transport
                    {
                        subst(argument);
                    }
                }
            }
        }
    }
}

/// Forward same-block 64-bit stores to a local stack slot (`Store64(Local(slot), off, val)`)
/// into later `Load64` reads of the same `(slot, offset)` when no intervening
/// call, opaque write, or overlapping store can alter that slot.
fn forward_local_slot_loads(function: &mut SelectedFunction) -> bool {
    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 {
        return false;
    }
    let has_local_store = function.blocks.iter().any(|block| {
        block.instructions.iter().any(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                }
            )
        })
    });
    if !has_local_store {
        return false;
    }

    let inst_accesses = InstructionAccessIndex::new(function);
    let usage = RegisterUsage::new(function);
    let edge_transported = collect_edge_transported_registers(function);

    // Map every SSA `FrameAddress { slot: Local(slot), byte_offset }` (and SSA
    // `CopyI64` copies of it) to `(slot, byte_offset)`.
    let mut local_addr: Vec<Option<(LocalStorageSlotId, u32)>> = vec![None; vreg_count];
    let mut copy_edges: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if inst.operands.len() == 1
                    && inst.operands[0].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none()
                    && inst.implicit_defs.is_empty() =>
                {
                    let dst = inst.operands[0].virtual_register;
                    if usage.is_ssa_value(dst) && (dst.0 as usize) < vreg_count {
                        local_addr[dst.0 as usize] = Some((slot, byte_offset));
                    }
                }
                SelectedInstructionKind::CopyI64
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) {
                        copy_edges.push((src, dst));
                    }
                }
                _ => {}
            }
        }
    }
    loop {
        let mut changed = false;
        for &(src, dst) in &copy_edges {
            let dst_idx = dst.0 as usize;
            if dst_idx < vreg_count
                && local_addr[dst_idx].is_none()
                && let Some(loc) = local_addr.get(src.0 as usize).copied().flatten()
            {
                local_addr[dst_idx] = Some(loc);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let max_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .map(|i| i.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut substitutions: Vec<Option<VirtualRegisterId>> = vec![None; vreg_count];
    let mut deleted = vec![false; max_inst_id];
    let mut merged_term_prov: Vec<
        Option<selected_instructions::SelectedInstructionProvenanceData>,
    > = vec![None; function.blocks.len()];
    let mut any_forwarded = false;

    for (block_idx, block) in function.blocks.iter().enumerate() {
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
        let mut stored: Vec<((LocalStorageSlotId, u32), VirtualRegisterId)> = Vec::new();
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } => {
                    stored.retain(|&((s, off), _)| {
                        !(s == slot
                            && off < byte_offset.saturating_add(8)
                            && byte_offset < off.saturating_add(8))
                    });
                    if !inst.operands.is_empty()
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.implicit_defs.is_empty()
                    {
                        let val =
                            resolve_substitution(inst.operands[0].virtual_register, &substitutions);
                        if (usage.is_ssa_value(val) || usage.is_edge_only_parameter(val))
                            && !is_entry_fixed(function, val)
                            && !usage.has_tied_use(val)
                            && !usage.has_fixed_operand(val)
                        {
                            stored.push(((slot, byte_offset), val));
                        }
                    }
                    continue;
                }
                SelectedInstructionKind::Load64 {
                    byte_offset: load_off,
                } if inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Def
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[0].tied_to.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && inst.clobbers.is_empty()
                    && inst.implicit_defs.is_empty()
                    && inst.implicit_uses.is_empty()
                    && inst.provenance.edges.is_empty()
                    && (term_accepts_prov
                        || (inst.provenance.work.is_empty()
                            && inst.provenance.obligations.is_empty())) =>
                {
                    let base =
                        resolve_substitution(inst.operands[0].virtual_register, &substitutions);
                    let dst = inst.operands[1].virtual_register;
                    if let Some((slot, addr_off)) =
                        local_addr.get(base.0 as usize).copied().flatten()
                        && let Some(total_off) = addr_off.checked_add(load_off)
                        && usage.is_ssa_value(dst)
                        && !is_entry_fixed(function, dst)
                        && !usage.has_tied_use(dst)
                        && !usage.has_fixed_operand(dst)
                        && !edge_transported
                            .get(dst.0 as usize)
                            .copied()
                            .unwrap_or(true)
                        && let Some(&(_, val)) =
                            stored.iter().find(|&&(k, _)| k == (slot, total_off))
                        && same_register_class_and_type(function, val, dst)
                    {
                        substitutions[dst.0 as usize] = Some(val);
                        deleted[inst.id.0 as usize] = true;
                        any_forwarded = true;
                        if term_accepts_prov {
                            append_merged_provenance(&mut merged_term_prov[block_idx], inst);
                        }
                        continue;
                    }
                }
                _ => {}
            }

            if stored.is_empty() {
                continue;
            }
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    stored.retain(|&(_, val)| val != op.virtual_register);
                }
            }
            if is_non_writing_instruction(inst.kind) {
                continue;
            }
            let indices = inst_accesses.of(inst.id);
            if !is_plain_store_with_explicit_writes(inst.kind, &function.memory_accesses, indices) {
                stored.clear();
                continue;
            }
            for &idx in indices {
                match function.memory_accesses[idx].role {
                    SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::ReadPlace
                    | SelectedMemoryAccessRole::ReadByteSequence { .. }
                    | SelectedMemoryAccessRole::ReadByteSpan { .. }
                    | SelectedMemoryAccessRole::ReadElementView { .. }
                    | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::AddressLocal { .. }
                    | SelectedMemoryAccessRole::AddressOutgoing { .. } => {}
                    SelectedMemoryAccessRole::WriteLocal { slot } => {
                        stored.retain(|&((s, _), _)| s != slot);
                    }
                    _ => {
                        stored.clear();
                        break;
                    }
                }
            }
        }
    }

    if !any_forwarded {
        return false;
    }

    // Resolve transitive substitution chains before rewriting uses.
    for i in 0..vreg_count {
        if let Some(target) = substitutions[i] {
            substitutions[i] = Some(resolve_substitution(target, &substitutions));
        }
    }
    apply_substitutions(function, &substitutions);
    flush_merged_terminator_provenance(function, merged_term_prov);
    remove_deleted_instructions(function, &deleted);
    true
}

fn terminator_accepts_merged_provenance(
    terminator: &selected_instructions::SelectedTerminator,
) -> bool {
    matches!(
        terminator,
        selected_instructions::SelectedTerminator::Jump { .. }
            | selected_instructions::SelectedTerminator::Return { .. }
            | selected_instructions::SelectedTerminator::TailCall { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranch { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchZero { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
    )
}

fn append_merged_provenance(
    slot: &mut Option<selected_instructions::SelectedInstructionProvenanceData>,
    inst: &SelectedInstruction,
) {
    if inst.provenance.operations.is_empty()
        && inst.provenance.values.is_empty()
        && inst.provenance.obligations.is_empty()
        && inst.provenance.work.is_empty()
    {
        return;
    }
    let extra = inst.provenance.clone().into_data();
    let entry = slot.get_or_insert_with(Default::default);
    entry.operations.extend(extra.operations);
    entry.values.extend(extra.values);
    entry.obligations.extend(extra.obligations);
    entry.work.extend(extra.work);
}

fn flush_merged_terminator_provenance(
    function: &mut SelectedFunction,
    merged_term_prov: Vec<Option<selected_instructions::SelectedInstructionProvenanceData>>,
) {
    for (block_idx, extra_opt) in merged_term_prov.into_iter().enumerate() {
        let Some(extra) = extra_opt else {
            continue;
        };
        let term = terminator_instruction_mut(&mut function.blocks[block_idx].terminator);
        let mut data = term.provenance.clone().into_data();
        data.operations.extend(extra.operations);
        data.values.extend(extra.values);
        data.obligations.extend(extra.obligations);
        data.work.extend(extra.work);
        data.operations.sort();
        data.operations.dedup();
        data.values.sort();
        data.values.dedup();
        data.obligations.sort();
        data.obligations.dedup();
        term.provenance = SelectedInstructionProvenance::from_data(data);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PureExpr {
    // Dominator-tree pure integer/address expressions (cleared at calls/clobbers):
    AddI64(VirtualRegisterId, VirtualRegisterId),
    AddI64Imm(VirtualRegisterId, u64),
    SubI64(VirtualRegisterId, VirtualRegisterId),
    SubI64Imm(VirtualRegisterId, u64),
    MulI64(VirtualRegisterId, VirtualRegisterId),
    ShlImm(VirtualRegisterId, u8),
    ShrUImm(VirtualRegisterId, u8),
    ShrIImm(VirtualRegisterId, u8),
    BitAnd(VirtualRegisterId, VirtualRegisterId),
    BitOr(VirtualRegisterId, VirtualRegisterId),
    BitXor(VirtualRegisterId, VirtualRegisterId),
    BitAndMask(VirtualRegisterId, u8),
    ZeroExtendU8(VirtualRegisterId),
    ZeroExtendU16(VirtualRegisterId),
    ZeroExtendU32(VirtualRegisterId),
    SignExtendI8(VirtualRegisterId),
    SignExtendI16(VirtualRegisterId),
    SignExtendI32(VirtualRegisterId),
    // Same-block-only pure expressions (never extend constant live ranges across blocks):
    MaterializeI64(u64),
    PackedFromGpr64ZeroExtend(VirtualRegisterId),
    BitsToFloat64(VirtualRegisterId),
    BitsToFloat32(VirtualRegisterId),
    MaterializeScalarFloatImm(u8, u64),
}

impl PureExpr {
    fn is_same_block_only(self) -> bool {
        matches!(
            self,
            Self::MaterializeI64(_)
                | Self::PackedFromGpr64ZeroExtend(_)
                | Self::BitsToFloat64(_)
                | Self::BitsToFloat32(_)
                | Self::MaterializeScalarFloatImm(_, _)
        )
    }
}

fn integer_value_u64_bits(value: semantic_vocabulary::IntegerValue) -> Option<u64> {
    match value {
        semantic_vocabulary::IntegerValue::Unsigned(v) => u64::try_from(v).ok(),
        semantic_vocabulary::IntegerValue::Signed(v) => i64::try_from(v).ok().map(|s| s as u64),
    }
}

fn pure_expr_of(
    inst: &SelectedInstruction,
    usage: &RegisterUsage,
    substitutions: &[Option<VirtualRegisterId>],
) -> Option<(PureExpr, VirtualRegisterId)> {
    if !inst.implicit_defs.is_empty() || !inst.implicit_uses.is_empty() {
        return None;
    }
    let ordered =
        |a: VirtualRegisterId, b: VirtualRegisterId| -> (VirtualRegisterId, VirtualRegisterId) {
            if a <= b { (a, b) } else { (b, a) }
        };
    let resolve = |op: &SelectedOperand| -> Option<VirtualRegisterId> {
        if op.access == RegisterOperandAccess::Use
            && op.fixed_view.is_none()
            && op.tied_to.is_none()
        {
            let reg = resolve_substitution(op.virtual_register, substitutions);
            if usage.is_ssa_value(reg) || usage.is_edge_only_parameter(reg) {
                Some(reg)
            } else {
                None
            }
        } else {
            None
        }
    };
    let def = |op: &SelectedOperand| -> Option<VirtualRegisterId> {
        if op.access == RegisterOperandAccess::Def
            && op.fixed_view.is_none()
            && op.tied_to.is_none()
        {
            Some(op.virtual_register)
        } else {
            None
        }
    };

    match inst.kind {
        SelectedInstructionKind::MaterializeI64 { value } => {
            if inst.operands.len() != 1 {
                return None;
            }
            let dst = def(&inst.operands[0])?;
            let bits = integer_value_u64_bits(value)?;
            Some((PureExpr::MaterializeI64(bits), dst))
        }
        SelectedInstructionKind::MaterializeScalarFloatImmediate { format, bits } => {
            if inst.operands.len() != 1 {
                return None;
            }
            let dst = def(&inst.operands[0])?;
            let fmt_tag = match format {
                semantic_vocabulary::IeeeFloatFormat::Binary32 => 0,
                semantic_vocabulary::IeeeFloatFormat::Binary64 => 1,
            };
            Some((PureExpr::MaterializeScalarFloatImm(fmt_tag, bits), dst))
        }
        SelectedInstructionKind::PackedFromGpr64ZeroExtend => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::PackedFromGpr64ZeroExtend(src), dst))
        }
        SelectedInstructionKind::BitsToFloat64 => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitsToFloat64(src), dst))
        }
        SelectedInstructionKind::BitsToFloat32 => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitsToFloat32(src), dst))
        }
        SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::ByteViewAddress => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::AddI64(lo, hi), dst))
        }
        SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            let bits = integer_value_u64_bits(immediate)?;
            Some((PureExpr::AddI64Imm(src, bits), dst))
        }
        SelectedInstructionKind::AddressOffset { byte_offset } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::AddI64Imm(src, u64::from(byte_offset)), dst))
        }
        SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::WrappingSubtractI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            Some((PureExpr::SubI64(a, b), dst))
        }
        SelectedInstructionKind::ExactSubtractI64Immediate { immediate, .. } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            let bits = integer_value_u64_bits(immediate)?;
            Some((PureExpr::SubI64Imm(src, bits), dst))
        }
        SelectedInstructionKind::ExactMultiplyI64 { .. }
        | SelectedInstructionKind::WrappingMultiplyI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::MulI64(lo, hi), dst))
        }
        SelectedInstructionKind::ShiftLeftI64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::ShlImm(src, shift), dst))
        }
        SelectedInstructionKind::ShiftRightU64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::ShrUImm(src, shift), dst))
        }
        SelectedInstructionKind::ShiftRightI64Immediate { shift } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::ShrIImm(src, shift), dst))
        }
        SelectedInstructionKind::BitwiseAndI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitAnd(lo, hi), dst))
        }
        SelectedInstructionKind::BitwiseOrI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitOr(lo, hi), dst))
        }
        SelectedInstructionKind::BitwiseXorI64 => {
            if inst.operands.len() != 3 {
                return None;
            }
            let a = resolve(&inst.operands[0])?;
            let b = resolve(&inst.operands[1])?;
            let dst = def(&inst.operands[2])?;
            let (lo, hi) = ordered(a, b);
            Some((PureExpr::BitXor(lo, hi), dst))
        }
        SelectedInstructionKind::BitwiseAndI64Mask { width } => {
            if inst.operands.len() != 2 {
                return None;
            }
            let src = resolve(&inst.operands[0])?;
            let dst = def(&inst.operands[1])?;
            Some((PureExpr::BitAndMask(src, width), dst))
        }
        SelectedInstructionKind::ZeroExtendU8 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU8(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::ZeroExtendU16 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU16(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::ZeroExtendU32 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::ZeroExtendU32(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI8 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI8(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI16 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI16(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        SelectedInstructionKind::SignExtendI32 => {
            if inst.operands.len() != 2 {
                return None;
            }
            Some((
                PureExpr::SignExtendI32(resolve(&inst.operands[0])?),
                def(&inst.operands[1])?,
            ))
        }
        _ => None,
    }
}

fn is_cse_call_barrier(inst: &SelectedInstruction) -> bool {
    inst.kind.call_target().is_some()
        || matches!(
            inst.kind,
            SelectedInstructionKind::NormalizedForeignCall { .. }
                | SelectedInstructionKind::HostedReadByte { .. }
                | SelectedInstructionKind::HostedWriteByteI32 { .. }
                | SelectedInstructionKind::HostedExitProcessI32
        )
        || inst.clobbers.len() > 2
}

/// Reuse identical pure SSA expressions across call-free regions in the
/// dominator tree (for arithmetic/addressing) and within each call-free block
/// segment (for constants and scalar-float conversions).
fn reuse_pure_expressions(function: &mut SelectedFunction) -> bool {
    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 || function.blocks.is_empty() {
        return false;
    }

    let inst_accesses = InstructionAccessIndex::new(function);
    let usage = RegisterUsage::new(function);
    let edge_transported = collect_edge_transported_registers(function);
    let cfg = CfgDominators::compute(function);

    let block_count = function.blocks.len();
    let block_has_call: Vec<bool> = function
        .blocks
        .iter()
        .map(|block| block.instructions.iter().any(is_cse_call_barrier))
        .collect();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); block_count];
    for (block_idx, block) in function.blocks.iter().enumerate() {
        for succ in terminator_successors(&block.terminator) {
            let succ_idx = succ.block.0 as usize;
            if succ_idx < block_count {
                preds[succ_idx].push(block_idx);
            }
        }
    }

    let max_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter())
        .map(|i| i.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut substitutions: Vec<Option<VirtualRegisterId>> = vec![None; vreg_count];
    let mut deleted = vec![false; max_inst_id];
    let mut merged_term_prov: Vec<
        Option<selected_instructions::SelectedInstructionProvenanceData>,
    > = vec![None; block_count];
    let mut any_reused = false;
    let mut visited = vec![false; block_count];

    struct CseContext<'a> {
        function: &'a SelectedFunction,
        inst_accesses: &'a InstructionAccessIndex,
        usage: &'a RegisterUsage,
        edge_transported: &'a [bool],
        cfg: &'a CfgDominators,
        preds: &'a [Vec<usize>],
        block_has_call: &'a [bool],
        substitutions: &'a mut [Option<VirtualRegisterId>],
        deleted: &'a mut [bool],
        merged_term_prov:
            &'a mut [Option<selected_instructions::SelectedInstructionProvenanceData>],
        any_reused: &'a mut bool,
    }

    fn is_call_free_from_idom(
        parent: usize,
        child: usize,
        preds: &[Vec<usize>],
        block_has_call: &[bool],
    ) -> bool {
        let child_preds = &preds[child];
        if child_preds.len() == 1 && child_preds[0] == parent {
            return true;
        }
        // Walk backwards from `child`'s predecessors to `parent`; if any
        // intermediate block on any path from `parent` to `child` (including
        // loop backedges into `child`) contains a call, do not keep expressions
        // from `parent` live across that call into `child`.
        let mut seen = vec![false; preds.len()];
        seen[parent] = true;
        let mut stack = Vec::new();
        for &p in child_preds {
            if !seen[p] {
                seen[p] = true;
                stack.push(p);
            }
        }
        while let Some(b) = stack.pop() {
            if block_has_call[b] {
                return false;
            }
            for &p in &preds[b] {
                if !seen[p] {
                    seen[p] = true;
                    stack.push(p);
                }
            }
        }
        true
    }

    fn scan_block(
        block_idx: usize,
        ctx: &mut CseContext<'_>,
        dom_exprs: &mut Vec<(PureExpr, VirtualRegisterId)>,
    ) {
        let mut local_exprs: Vec<(PureExpr, VirtualRegisterId)> = Vec::new();
        let block = &ctx.function.blocks[block_idx];
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);

        for inst in &block.instructions {
            if is_cse_call_barrier(inst) {
                dom_exprs.clear();
                local_exprs.clear();
                continue;
            }

            if ctx.inst_accesses.of(inst.id).is_empty()
                && let Some((expr, dst)) = pure_expr_of(inst, ctx.usage, ctx.substitutions)
                && ctx.usage.is_ssa_value(dst)
                && !is_entry_fixed(ctx.function, dst)
                && !ctx.usage.has_tied_use(dst)
                && !ctx.usage.has_fixed_operand(dst)
            {
                let existing = if expr.is_same_block_only() {
                    local_exprs
                        .iter()
                        .find(|&&(k, _)| k == expr)
                        .map(|&(_, r)| r)
                } else {
                    dom_exprs.iter().find(|&&(k, _)| k == expr).map(|&(_, r)| r)
                };

                if let Some(prev_reg) = existing
                    && !ctx
                        .edge_transported
                        .get(dst.0 as usize)
                        .copied()
                        .unwrap_or(true)
                    && same_register_class_and_type(ctx.function, prev_reg, dst)
                    && inst.provenance.edges.is_empty()
                    && (term_accepts_prov
                        || (inst.provenance.work.is_empty()
                            && inst.provenance.obligations.is_empty()))
                {
                    ctx.substitutions[dst.0 as usize] = Some(prev_reg);
                    ctx.deleted[inst.id.0 as usize] = true;
                    *ctx.any_reused = true;
                    if term_accepts_prov {
                        append_merged_provenance(&mut ctx.merged_term_prov[block_idx], inst);
                    }
                    continue;
                }

                if expr.is_same_block_only() {
                    local_exprs.push((expr, dst));
                } else {
                    dom_exprs.push((expr, dst));
                }
            }
        }
    }

    fn walk_dom_tree(
        block_idx: usize,
        ctx: &mut CseContext<'_>,
        dom_exprs: &mut Vec<(PureExpr, VirtualRegisterId)>,
        visited: &mut [bool],
    ) {
        visited[block_idx] = true;
        let saved = dom_exprs.clone();
        scan_block(block_idx, ctx, dom_exprs);
        for &child in &ctx.cfg.dom_children[block_idx] {
            if is_call_free_from_idom(block_idx, child, ctx.preds, ctx.block_has_call) {
                walk_dom_tree(child, ctx, dom_exprs, visited);
            } else {
                let mut empty = Vec::new();
                walk_dom_tree(child, ctx, &mut empty, visited);
            }
        }
        *dom_exprs = saved;
    }

    let mut ctx = CseContext {
        function,
        inst_accesses: &inst_accesses,
        usage: &usage,
        edge_transported: &edge_transported,
        cfg: &cfg,
        preds: &preds,
        block_has_call: &block_has_call,
        substitutions: &mut substitutions,
        deleted: &mut deleted,
        merged_term_prov: &mut merged_term_prov,
        any_reused: &mut any_reused,
    };

    if let Some(entry_idx) = cfg.entry_idx {
        let mut dom_exprs = Vec::new();
        walk_dom_tree(entry_idx, &mut ctx, &mut dom_exprs, &mut visited);
    }
    for (block_idx, &was_visited) in visited.iter().enumerate() {
        if !was_visited {
            let mut dom_exprs = Vec::new();
            scan_block(block_idx, &mut ctx, &mut dom_exprs);
        }
    }

    if !any_reused {
        return false;
    }

    for i in 0..vreg_count {
        if let Some(target) = substitutions[i] {
            substitutions[i] = Some(resolve_substitution(target, &substitutions));
        }
    }
    apply_substitutions(function, &substitutions);
    flush_merged_terminator_provenance(function, merged_term_prov);
    remove_deleted_instructions(function, &deleted);
    true
}

fn resolve_substitution(
    mut reg: VirtualRegisterId,
    substitutions: &[Option<VirtualRegisterId>],
) -> VirtualRegisterId {
    let mut hops = 0usize;
    while let Some(next) = substitutions.get(reg.0 as usize).copied().flatten() {
        if next == reg || hops >= substitutions.len() {
            break;
        }
        reg = next;
        hops += 1;
    }
    reg
}

fn same_register_class_and_type(
    function: &SelectedFunction,
    a: VirtualRegisterId,
    b: VirtualRegisterId,
) -> bool {
    let Some(va) = function.virtual_registers.get(a.0 as usize) else {
        return false;
    };
    let Some(vb) = function.virtual_registers.get(b.0 as usize) else {
        return false;
    };
    va.class == vb.class && va.scalar_type == vb.scalar_type
}

fn collect_edge_transported_registers(function: &SelectedFunction) -> Vec<bool> {
    let n = function.virtual_registers.len();
    let mut transported = vec![false; n];
    let mut mark = |reg: VirtualRegisterId| {
        if let Some(slot) = transported.get_mut(reg.0 as usize) {
            *slot = true;
        }
    };
    for vreg in &function.virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            mark(register);
            mark(vreg.id);
        }
    }
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { argument, .. } = binding.transport {
                    mark(argument);
                }
            }
            for binding in &succ.structural_bindings {
                match binding.transport {
                    SelectedStructuralTransport::WholeValue { argument, .. } => mark(argument),
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    } => mark(reg),
                    _ => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    mark(pointer);
                }
                for payload in &case.payloads {
                    if let SelectedCasePayloadTransport::Registers { argument, .. } =
                        payload.transport
                    {
                        mark(argument);
                    }
                }
            }
        }
    }
    transported
}

#[cfg(test)]
mod tests {
    use super::cleanup;
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId,
        SelectedBlockOrigin, SelectedFunction, SelectedFunctionContracts, SelectedInstruction,
        SelectedInstructionId, SelectedInstructionKind, SelectedMemoryAccess,
        SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedOperand, SelectedTerminator,
        VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, OperationId, PlaceId, ScalarType,
        StructuralPlaceKind, StructuralTypeId, ValueId,
    };
    use std::sync::Arc;
    use target_vocabulary::LegalizedStructuralContract;
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity, StructuralPlaceDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    fn u64_ty() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn op(operand: u16, reg: u32, access: RegisterOperandAccess) -> SelectedOperand {
        SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            class: RegisterClassId(0),
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn vreg(id: u32, origin: VirtualRegisterOrigin) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty(),
            class: RegisterClassId(0),
            origin,
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    fn inst(
        id: u32,
        kind: SelectedInstructionKind,
        operands: Vec<SelectedOperand>,
    ) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands,
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: Default::default(),
        }
    }

    fn make_view_function(
        mut instructions: Vec<SelectedInstruction>,
        virtual_registers: Vec<VirtualRegister>,
        memory_accesses: Vec<SelectedMemoryAccess>,
        live_out_reg: u32,
    ) -> SelectedFunction {
        let place = PlaceId::new(1).unwrap();
        let view_ty = StructuralTypeId::new(1).unwrap();
        let keep_id = instructions.len() as u32;
        instructions.push(inst(
            keep_id,
            SelectedInstructionKind::CompareI64Zero,
            vec![op(0, live_out_reg, RegisterOperandAccess::Use)],
        ));
        let ret_id = SelectedInstructionId(instructions.len() as u32);
        let ret = SelectedInstruction {
            id: ret_id,
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: RegisterConstraintKey::instruction(0),
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: Default::default(),
        };
        let block = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                instruction: ret,
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: vec![StructuralTypeDeclaration {
                        declaration_identity: Default::default(),
                        requires: Vec::new(),
                        quotient_carrier: None,
                        id: view_ty,
                        identity: TerminalIdentityIndex(1),
                        owns_linear_claim: false,
                        no_code_affine_cleanup: false,
                        multiplicity: StructuralMultiplicity::Affine,
                        descriptor_cleanup: false,
                        has_erased_lifetimes: false,
                        nominal_cleanup: None,
                        scalar_restriction: None,
                        shape: StructuralTypeShape::ByteSequence(
                            ByteSequenceCarrier::BorrowedView {
                                access: Some(StructuralAccess::SharedBorrow),
                            },
                        ),
                    }]
                    .into(),
                    parameters: Vec::new(),
                    structural_places: vec![StructuralPlaceDeclaration {
                        id: place,
                        kind: StructuralPlaceKind::OperationResult {
                            producer: OperationId::new(1).unwrap(),
                            structural_type: view_ty,
                        },
                    }],
                    entry_claims: Vec::new(),
                    published_service_ceiling: Vec::new(),
                }),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses,
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block].into(),
        }
    }

    #[test]
    fn eliminates_dead_view_len_load_and_reuses_ptr_across_element_write() {
        let place = PlaceId::new(1).unwrap();
        let slot = LocalStorageSlotId::StructuralBlockParameter {
            block: BlockId::new(1).unwrap(),
            place,
        };
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::CopyI64,
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                6,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Use),
                    op(2, 5, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = [(0, 0), (1, 1), (2, 2), (3, 3), (4, 5), (5, 6)]
            .into_iter()
            .map(|(id, def_inst)| {
                vreg(
                    id,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(def_inst),
                        source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                    },
                )
            })
            .collect();
        let accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(0),
                origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
                place,
                role: SelectedMemoryAccessRole::AddressLocal { slot },
                byte_offset: 0,
                byte_count: 16,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(2),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 8,
                byte_count: 8,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(3),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(4),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
                place: PlaceId::new(2).unwrap(),
                role: SelectedMemoryAccessRole::WritePlace,
                byte_offset: 0,
                byte_count: 8,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(5),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(4).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
        ];
        let mut function = make_view_function(instructions, vregs, accesses, 5);
        cleanup(&mut function);

        let kinds: Vec<_> = function.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        assert_eq!(
            kinds
                .iter()
                .filter(|k| matches!(k, SelectedInstructionKind::FrameAddress { .. }))
                .count(),
            1,
            "FrameAddress (AddressLocal) must be preserved"
        );
        assert_eq!(
            kinds
                .iter()
                .filter(|k| matches!(k, SelectedInstructionKind::Load64 { byte_offset: 8 }))
                .count(),
            0,
            "dead .len Load64(+8) must be deleted"
        );
        assert_eq!(
            kinds
                .iter()
                .filter(|k| matches!(k, SelectedInstructionKind::CopyI64))
                .count(),
            0,
            "CopyI64 freed by dead .len Load64(+8) must be deleted"
        );
        assert_eq!(
            kinds
                .iter()
                .filter(|k| matches!(k, SelectedInstructionKind::Load64 { byte_offset: 0 }))
                .count(),
            1,
            "second .ptr Load64(+0) across disjoint place write must reuse first load"
        );
    }

    #[test]
    fn descriptor_write_and_call_invalidate_cached_view_ptr() {
        let place = PlaceId::new(1).unwrap();
        let slot = LocalStorageSlotId::StructuralBlockParameter {
            block: BlockId::new(1).unwrap(),
            place,
        };
        let build_with_barrier =
            |barrier: SelectedInstruction, barrier_access: Option<SelectedMemoryAccess>| {
                let instructions = vec![
                    inst(
                        0,
                        SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        vec![op(0, 0, RegisterOperandAccess::Def)],
                    ),
                    inst(
                        1,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        vec![
                            op(0, 0, RegisterOperandAccess::Use),
                            op(1, 1, RegisterOperandAccess::Def),
                        ],
                    ),
                    barrier,
                    inst(
                        3,
                        SelectedInstructionKind::Load64 { byte_offset: 0 },
                        vec![
                            op(0, 0, RegisterOperandAccess::Use),
                            op(1, 2, RegisterOperandAccess::Def),
                        ],
                    ),
                    inst(
                        4,
                        SelectedInstructionKind::WrappingAddI64,
                        vec![
                            op(0, 1, RegisterOperandAccess::Use),
                            op(1, 2, RegisterOperandAccess::Use),
                            op(2, 3, RegisterOperandAccess::Def),
                        ],
                    ),
                ];
                let vregs = (0..4)
                    .map(|id| {
                        vreg(
                            id,
                            VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(id),
                                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                            },
                        )
                    })
                    .collect();
                let mut accesses = vec![
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(0),
                        origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
                        place,
                        role: SelectedMemoryAccessRole::AddressLocal { slot },
                        byte_offset: 0,
                        byte_count: 16,
                    },
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(1),
                        origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                        place,
                        role: SelectedMemoryAccessRole::ReadPlace,
                        byte_offset: 0,
                        byte_count: 8,
                    },
                    SelectedMemoryAccess {
                        instruction: SelectedInstructionId(3),
                        origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
                        place,
                        role: SelectedMemoryAccessRole::ReadPlace,
                        byte_offset: 0,
                        byte_count: 8,
                    },
                ];
                if let Some(a) = barrier_access {
                    accesses.push(a);
                }
                make_view_function(instructions, vregs, accesses, 3)
            };

        // Negative 1: WriteLocal to the descriptor's own slot must invalidate the cache.
        let mut func_write = build_with_barrier(
            inst(
                2,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            Some(SelectedMemoryAccess {
                instruction: SelectedInstructionId(2),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                place,
                role: SelectedMemoryAccessRole::WriteLocal { slot },
                byte_offset: 0,
                byte_count: 8,
            }),
        );
        cleanup(&mut func_write);
        let ptr_loads_write = func_write.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
            .count();
        assert_eq!(
            ptr_loads_write, 2,
            "WriteLocal to the view descriptor slot must invalidate cached .ptr load"
        );

        // Negative 2: Call instruction must invalidate the cache.
        let mut func_call = build_with_barrier(
            inst(
                2,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(2).unwrap(),
                    ),
                },
                Vec::new(),
            ),
            None,
        );
        cleanup(&mut func_call);
        let ptr_loads_call = func_call.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
            .count();
        assert_eq!(
            ptr_loads_call, 2,
            "Call instruction must invalidate cached .ptr load"
        );
    }

    #[test]
    fn tied_use_prevents_view_descriptor_ptr_substitution() {
        let place = PlaceId::new(1).unwrap();
        let slot = LocalStorageSlotId::StructuralBlockParameter {
            block: BlockId::new(1).unwrap(),
            place,
        };
        let mut tied_def = op(2, 3, RegisterOperandAccess::Def);
        tied_def.tied_to = Some(1);
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                    tied_def,
                ],
            ),
        ];
        let vregs = (0..4)
            .map(|id| {
                vreg(
                    id,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(id),
                        source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                    },
                )
            })
            .collect();
        let accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(0),
                origin: SelectedMemoryAccessOrigin::Block(BlockId::new(1).unwrap()),
                place,
                role: SelectedMemoryAccessRole::AddressLocal { slot },
                byte_offset: 0,
                byte_count: 16,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(1),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(2),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
        ];
        let mut function = make_view_function(instructions, vregs, accesses, 3);
        cleanup(&mut function);
        let ptr_loads = function.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
            .count();
        assert_eq!(
            ptr_loads, 2,
            "second .ptr load consumed by a tied operand must not be substituted"
        );
    }

    #[test]
    fn reuses_view_ptr_in_successor_block_through_entry_copy() {
        let place = PlaceId::new(1).unwrap();
        let entry_instructions = vec![inst(
            0,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        )];
        let loop_instructions = vec![
            inst(
                2,
                SelectedInstructionKind::CopyI64,
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::CopyI64,
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 4, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                5,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 4, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                6,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 3, RegisterOperandAccess::Use),
                    op(1, 5, RegisterOperandAccess::Use),
                    op(2, 6, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let mut vregs = vec![vreg(
            0,
            VirtualRegisterOrigin::StructuralParameter {
                place,
                parameter_index: 0,
            },
        )];
        for id in 1..7u32 {
            vregs.push(vreg(
                id,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(id),
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                },
            ));
        }
        let accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(3),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(5),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
        ];
        let mut function = make_view_function(entry_instructions, vregs, accesses, 6);
        let entry_block = function.blocks[0].id;
        let loop_block = selected_instructions::SelectedBlockId(1);
        let ret_term = function.blocks[0].terminator.clone();
        function.blocks[0].terminator = selected_instructions::SelectedTerminator::Jump {
            instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
            successor: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: loop_block,
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
        function.blocks.push(SelectedBlock {
            id: loop_block,
            origin: selected_instructions::SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: loop_instructions,
            terminator: ret_term,
        });
        assert_eq!(function.entry_block, entry_block);
        cleanup(&mut function);

        let ptr_loads = function.blocks[1]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
            .count();
        assert_eq!(
            ptr_loads, 1,
            "second .ptr load in successor block must reuse the first through entry CopyI64"
        );
        let loop_copies = function.blocks[1]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::CopyI64))
            .count();
        assert_eq!(
            loop_copies, 1,
            "dead CopyI64 feeding the eliminated .ptr load must also be removed"
        );
    }

    #[test]
    fn hoists_loop_descriptor_loads_to_entry_block() {
        let place = PlaceId::new(1).unwrap();
        let entry_instructions = vec![inst(
            0,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        )];
        let loop_instructions = vec![
            inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                    op(2, 4, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let mut vregs = vec![vreg(
            0,
            VirtualRegisterOrigin::StructuralParameter {
                place,
                parameter_index: 0,
            },
        )];
        for id in 1..5u32 {
            vregs.push(vreg(
                id,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(id),
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                },
            ));
        }
        let accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(2),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(3),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 8,
                byte_count: 8,
            },
        ];
        let mut function = make_view_function(entry_instructions, vregs, accesses, 4);
        let loop_block = SelectedBlockId(1);
        let exit_block = SelectedBlockId(2);
        let ret_term = function.blocks[0].terminator.clone();
        function.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
            successor: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: loop_block,
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
        function.blocks.push(SelectedBlock {
            id: loop_block,
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: loop_instructions,
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: inst(
                    5,
                    SelectedInstructionKind::ConditionalBranchZero,
                    vec![op(0, 4, RegisterOperandAccess::Use)],
                ),
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: loop_block,
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: exit_block,
                    source_target: BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        });
        function.blocks.push(SelectedBlock {
            id: exit_block,
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term,
        });

        cleanup(&mut function);

        let entry_loads = function.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        let loop_loads = function.blocks[1]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        assert_eq!(entry_loads, 2, "entry block must hoist both .ptr and .len");
        assert_eq!(loop_loads, 0, "loop block must have zero descriptor loads");
    }

    #[test]
    fn does_not_hoist_when_descriptor_place_is_written() {
        let place = PlaceId::new(1).unwrap();
        let entry_instructions = vec![inst(
            0,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        )];
        let loop_instructions = vec![
            inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Use),
                ],
            ),
        ];
        let mut vregs = vec![vreg(
            0,
            VirtualRegisterOrigin::StructuralParameter {
                place,
                parameter_index: 0,
            },
        )];
        for id in 1..3u32 {
            vregs.push(vreg(
                id,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(id),
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                },
            ));
        }
        let accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(2),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(3),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                place,
                role: SelectedMemoryAccessRole::WritePlace,
                byte_offset: 0,
                byte_count: 8,
            },
        ];
        let mut function = make_view_function(entry_instructions, vregs, accesses, 2);
        let loop_block = SelectedBlockId(1);
        let exit_block = SelectedBlockId(2);
        let ret_term = function.blocks[0].terminator.clone();
        function.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
            successor: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: loop_block,
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
        function.blocks.push(SelectedBlock {
            id: loop_block,
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: loop_instructions,
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: inst(
                    4,
                    SelectedInstructionKind::ConditionalBranchZero,
                    vec![op(0, 2, RegisterOperandAccess::Use)],
                ),
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: loop_block,
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: exit_block,
                    source_target: BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        });
        function.blocks.push(SelectedBlock {
            id: exit_block,
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term,
        });

        cleanup(&mut function);

        let entry_loads = function.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        let loop_loads = function.blocks[1]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        assert_eq!(entry_loads, 0, "written descriptor must not be hoisted");
        assert_eq!(loop_loads, 1, "loop load must stay inside the loop");
    }

    #[test]
    fn write_local_and_explicit_copy_bytes_do_not_block_entry_descriptor_hoisting() {
        let place = PlaceId::new(1).unwrap();
        let local_slot = LocalStorageSlotId::StructuralBlockParameter {
            block: BlockId::new(1).unwrap(),
            place: PlaceId::new(9).unwrap(),
        };
        let entry_instructions = vec![inst(
            0,
            SelectedInstructionKind::CopyI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Def),
            ],
        )];
        let loop_instructions = vec![
            inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            // CopyBytes with an explicit WriteLocal destination writes only to
            // a function-local slot, never to the caller-owned entry descriptor.
            inst(
                3,
                SelectedInstructionKind::CopyBytes,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
        ];
        let mut vregs = vec![vreg(
            0,
            VirtualRegisterOrigin::StructuralParameter {
                place,
                parameter_index: 0,
            },
        )];
        for id in 1..3u32 {
            vregs.push(vreg(
                id,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(id),
                    source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                },
            ));
        }
        let accesses = vec![
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(2),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place,
                role: SelectedMemoryAccessRole::ReadPlace,
                byte_offset: 0,
                byte_count: 8,
            },
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(3),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(2).unwrap()),
                place,
                role: SelectedMemoryAccessRole::WriteLocal { slot: local_slot },
                byte_offset: 0,
                byte_count: 8,
            },
        ];
        let mut function = make_view_function(entry_instructions, vregs, accesses, 2);
        let loop_block = SelectedBlockId(1);
        let exit_block = SelectedBlockId(2);
        let ret_term = function.blocks[0].terminator.clone();
        function.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: inst(1, SelectedInstructionKind::Jump, Vec::new()),
            successor: selected_instructions::SelectedSuccessor {
                role: selected_instructions::SelectedSuccessorRole::Semantic,
                psi_edge: None,
                block: loop_block,
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
        function.blocks.push(SelectedBlock {
            id: loop_block,
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: loop_instructions,
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: inst(
                    4,
                    SelectedInstructionKind::ConditionalBranchZero,
                    vec![op(0, 2, RegisterOperandAccess::Use)],
                ),
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: loop_block,
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    psi_edge: None,
                    block: exit_block,
                    source_target: BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        });
        function.blocks.push(SelectedBlock {
            id: exit_block,
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: ret_term,
        });

        cleanup(&mut function);

        let entry_loads = function.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        let loop_loads = function.blocks[1]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        assert_eq!(entry_loads, 1, "entry descriptor should be hoisted");
        assert_eq!(loop_loads, 0, "loop load should reuse hoisted entry word");
    }

    #[test]
    fn forward_local_slot_loads_forwards_store64_and_respects_calls_and_work() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};

        let slot = LocalStorageSlotId::StructuralBlockParameter {
            block: BlockId::new(1).unwrap(),
            place: PlaceId::new(10).unwrap(),
        };
        let work_op = OperationId::new(77).unwrap();
        let make_load = |id: u32, addr_reg: u32, dst_reg: u32, with_work: bool| {
            let mut i = inst(
                id,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, addr_reg, RegisterOperandAccess::Use),
                    op(1, dst_reg, RegisterOperandAccess::Def),
                ],
            );
            if with_work {
                i.provenance = selected_instructions::SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        operations: vec![work_op],
                        values: Vec::new(),
                        edges: Vec::new(),
                        obligations: Vec::new(),
                        work: vec![WorkSettlement {
                            site: PsiProvenance::Operation(work_op),
                            units: 1,
                        }],
                    },
                );
            }
            i
        };

        // Positive: Store64 -> FrameAddress -> Load64 (with WorkSettlement) forwards
        // `v0` and preserves work on the block terminator.
        // Negative: a second Load64 after a CallUnit is NOT forwarded.
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(42),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Use)],
            ),
            inst(
                2,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            make_load(3, 1, 2, true),
            inst(
                4,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(2).unwrap(),
                    ),
                },
                Vec::new(),
            ),
            make_load(5, 1, 3, false),
            inst(
                6,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Use),
                    op(2, 4, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            vreg(
                1,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            vreg(
                3,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(5),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
            vreg(
                4,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
        ];
        let mut function = make_view_function(instructions, vregs, Vec::new(), 4);
        cleanup(&mut function);

        let loads = function.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
            .count();
        assert_eq!(
            loads, 1,
            "first Load64 should forward from Store64 while post-call Load64 stays"
        );
        let term = selected_instructions::terminator_instruction(&function.blocks[0].terminator);
        assert_eq!(
            term.provenance.work.len(),
            1,
            "forwarded load's WorkSettlement must be preserved on the terminator"
        );
    }

    #[test]
    fn reuse_pure_expressions_reuses_call_free_dom_exprs_and_blocks_cross_call_merge() {
        use operation_evidence::provenance::{PsiProvenance, WorkSettlement};

        let make_succ = |target: u32, src_block: u64| selected_instructions::SelectedSuccessor {
            role: selected_instructions::SelectedSuccessorRole::Semantic,
            psi_edge: None,
            block: SelectedBlockId(target),
            source_target: BlockId::new(src_block).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        // Block 0 (entry): v1 = v0 + 4; branch -> block 1 (call-free) or block 2 (has call).
        // Block 1: recomputes v2 = v0 + 4 (should reuse v1, preserving work on terminator) -> block 3.
        // Block 2: CallUnit -> block 3.
        // Block 3 (merge dominated by block 0, but reachable via call in block 2):
        //   recomputes v3 = v0 + 4 -> MUST NOT reuse v1 across the call in block 2.
        let mut b1_add = inst(
            3,
            SelectedInstructionKind::AddressOffset { byte_offset: 4 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        );
        b1_add.provenance = selected_instructions::SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![OperationId::new(3).unwrap()],
                values: Vec::new(),
                edges: Vec::new(),
                obligations: vec![semantic_vocabulary::ObligationId::new(1).unwrap()],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Operation(OperationId::new(3).unwrap()),
                    units: 1,
                }],
            },
        );

        let entry_insts = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(10),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::AddressOffset { byte_offset: 4 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            vreg(
                1,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            vreg(
                3,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(7),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
            vreg(
                4,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
        ];
        let mut function = make_view_function(entry_insts, vregs, Vec::new(), 3);
        let ret_term = function.blocks[0].terminator.clone();
        function.blocks[0].terminator = SelectedTerminator::ConditionalBranchZero {
            instruction: inst(
                2,
                SelectedInstructionKind::ConditionalBranchZero,
                vec![op(0, 1, RegisterOperandAccess::Use)],
            ),
            when_nonzero: make_succ(1, 2),
            when_zero: make_succ(2, 3),
        };
        function.blocks.push(SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![
                b1_add,
                inst(
                    4,
                    SelectedInstructionKind::WrappingAddI64,
                    vec![
                        op(0, 2, RegisterOperandAccess::Use),
                        op(1, 0, RegisterOperandAccess::Use),
                        op(2, 4, RegisterOperandAccess::Def),
                    ],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: inst(5, SelectedInstructionKind::Jump, Vec::new()),
                successor: make_succ(3, 4),
            },
        });
        function.blocks.push(SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![inst(
                6,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(2).unwrap(),
                    ),
                },
                Vec::new(),
            )],
            terminator: SelectedTerminator::Jump {
                instruction: inst(8, SelectedInstructionKind::Jump, Vec::new()),
                successor: make_succ(3, 4),
            },
        });
        function.blocks.push(SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![inst(
                7,
                SelectedInstructionKind::AddressOffset { byte_offset: 4 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 3, RegisterOperandAccess::Def),
                ],
            )],
            terminator: ret_term,
        });

        cleanup(&mut function);

        let b1_adds = function.blocks[1]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::AddressOffset { .. }))
            .count();
        let b3_adds = function.blocks[3]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::AddressOffset { .. }))
            .count();
        assert_eq!(
            b1_adds, 0,
            "call-free dominated block 1 must reuse entry's `v0 + 4`"
        );
        assert_eq!(
            selected_instructions::terminator_instruction(&function.blocks[1].terminator)
                .provenance
                .work
                .len(),
            1,
            "block 1 terminator must preserve removed add's WorkSettlement"
        );
        assert_eq!(
            b3_adds, 1,
            "merge block 3 reachable via call in block 2 must not reuse entry's `v0 + 4` across the call"
        );
    }

    #[test]
    fn reuse_pure_expressions_preserves_distinct_fixed_view_uses() {
        let f64_vreg = |id: u32, inst_id: u32, val_id: u64| -> VirtualRegister {
            let mut reg = vreg(
                id,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(inst_id),
                    source_value: ValueId::new(val_id).unwrap(),
                },
            );
            reg.scalar_type = ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64);
            reg.class = RegisterClassId(1);
            reg
        };

        let mut arg0 = op(0, 1, RegisterOperandAccess::Use);
        arg0.class = RegisterClassId(1);
        arg0.fixed_view = Some(register_model::RegisterViewId(71));
        let mut arg1 = op(1, 2, RegisterOperandAccess::Use);
        arg1.class = RegisterClassId(1);
        arg1.fixed_view = Some(register_model::RegisterViewId(72));

        let fp_def = |operand: u16, reg: u32| {
            let mut operand_desc = op(operand, reg, RegisterOperandAccess::Def);
            operand_desc.class = RegisterClassId(1);
            operand_desc
        };
        let fp_use = |operand: u16, reg: u32| {
            let mut operand_desc = op(operand, reg, RegisterOperandAccess::Use);
            operand_desc.class = RegisterClassId(1);
            operand_desc
        };

        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: semantic_vocabulary::IntegerValue::Unsigned(0x3ff0_0000_0000_0000),
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            // Two identical `BitsToFloat64` defs feeding distinct fixed call argument views.
            inst(
                1,
                SelectedInstructionKind::BitsToFloat64,
                vec![op(0, 0, RegisterOperandAccess::Use), fp_def(1, 1)],
            ),
            inst(
                2,
                SelectedInstructionKind::BitsToFloat64,
                vec![op(0, 0, RegisterOperandAccess::Use), fp_def(1, 2)],
            ),
            inst(
                3,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(2).unwrap(),
                    ),
                },
                vec![arg0, arg1],
            ),
            // Two identical unpinned `BitsToFloat64` defs after the call must still merge.
            inst(
                4,
                SelectedInstructionKind::BitsToFloat64,
                vec![op(0, 0, RegisterOperandAccess::Use), fp_def(1, 3)],
            ),
            inst(
                5,
                SelectedInstructionKind::BitsToFloat64,
                vec![op(0, 0, RegisterOperandAccess::Use), fp_def(1, 4)],
            ),
            inst(
                6,
                SelectedInstructionKind::Float64ToBits,
                vec![fp_use(0, 3), op(1, 5, RegisterOperandAccess::Def)],
            ),
            inst(
                7,
                SelectedInstructionKind::Float64ToBits,
                vec![fp_use(0, 4), op(1, 6, RegisterOperandAccess::Def)],
            ),
            inst(
                8,
                SelectedInstructionKind::WrappingAddI64,
                vec![
                    op(0, 5, RegisterOperandAccess::Use),
                    op(1, 6, RegisterOperandAccess::Use),
                    op(2, 7, RegisterOperandAccess::Def),
                ],
            ),
        ];

        let vregs = vec![
            vreg(
                0,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            f64_vreg(1, 1, 2),
            f64_vreg(2, 2, 3),
            f64_vreg(3, 4, 4),
            f64_vreg(4, 5, 5),
            vreg(
                5,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: ValueId::new(6).unwrap(),
                },
            ),
            vreg(
                6,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(7),
                    source_value: ValueId::new(7).unwrap(),
                },
            ),
            vreg(
                7,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(8),
                    source_value: ValueId::new(8).unwrap(),
                },
            ),
        ];

        let mut function = make_view_function(instructions, vregs, Vec::new(), 7);
        cleanup(&mut function);

        let call = function.blocks[0]
            .instructions
            .iter()
            .find(|i| matches!(i.kind, SelectedInstructionKind::CallUnit { .. }))
            .expect("call must remain");
        assert_ne!(
            call.operands[0].virtual_register, call.operands[1].virtual_register,
            "CSE must not merge registers pinned to distinct fixed views on the same call"
        );
        let bitcasts = function.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::BitsToFloat64))
            .count();
        assert_eq!(
            bitcasts, 3,
            "the two fixed-view bitcasts must stay distinct while the two unpinned post-call bitcasts merge into one"
        );
    }
}
