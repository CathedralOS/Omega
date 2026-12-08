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
4. Local-slot 64-bit store-to-load forwarding: forwards
   `Store64(Local(slot), off, val)` and 8-byte `Store` writes through an SSA
   `FrameAddress(Local(slot))` (and `CopyI64` / `AddressOffset` derivations)
   into later `Load64` reads within the same block or across single-predecessor
   pure control-flow edges when no overlapping store, call, or opaque write
   intervenes, merging the removed load's work and operation provenance onto
   the block's terminator.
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
        let view_aliases = collect_view_aliases(function, &inst_accesses, &base_view, &view_places);
        let mutability = DescriptorMutability::analyze(function, &inst_accesses, view_aliases);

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
                &view_places,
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
                &view_places,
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
    /// Pairs `(access_place, root_place)` where a view descriptor read through
    /// `root_place`'s register carries `ReadPlace { place: access_place }` (for
    /// example after `shared_parameters` dissolves a block parameter onto an
    /// entry `StructuralParameter`).
    aliases: Vec<(PlaceId, PlaceId)>,
}

impl DescriptorMutability {
    fn analyze(
        function: &SelectedFunction,
        inst_accesses: &InstructionAccessIndex,
        aliases: Vec<(PlaceId, PlaceId)>,
    ) -> Self {
        let mut result = Self {
            has_opaque_write: false,
            has_any_call: false,
            written_places: Vec::new(),
            written_slots: Vec::new(),
            aliases,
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
        if !result.aliases.is_empty() && !result.written_places.is_empty() {
            let mut extra = Vec::new();
            for &(access_place, root_place) in &result.aliases {
                if result.written_places.binary_search(&access_place).is_ok() {
                    extra.push(root_place);
                }
                if result.written_places.binary_search(&root_place).is_ok() {
                    extra.push(access_place);
                }
            }
            if !extra.is_empty() {
                result.written_places.extend(extra);
                result.written_places.sort_unstable();
                result.written_places.dedup();
            }
        }
        result.written_slots.sort_unstable();
        result.written_slots.dedup();
        result
    }

    fn aliases_place(&self, written: PlaceId, root: PlaceId) -> bool {
        self.aliases.binary_search(&(written, root)).is_ok()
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
            | SelectedInstructionKind::CallAggregate { .. }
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
                    && is_any_view_descriptor_read(
                        &function.memory_accesses,
                        inst_accesses.of(inst.id),
                        view_places,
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
    view_places: &[PlaceId],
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
        view_places,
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
            view_places,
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
    view_places: &[PlaceId],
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
                && is_any_view_descriptor_read(
                    &function.memory_accesses,
                    inst_accesses.of(inst.id),
                    view_places,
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

fn collect_view_aliases(
    function: &SelectedFunction,
    inst_accesses: &InstructionAccessIndex,
    base_view: &[Option<(PlaceId, Option<LocalStorageSlotId>)>],
    view_places: &[PlaceId],
) -> Vec<(PlaceId, PlaceId)> {
    let mut aliases = Vec::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            if let SelectedInstructionKind::Load64 {
                byte_offset: offset @ (0 | 8),
            } = inst.kind
                && inst.operands.len() == 2
                && inst.operands[0].access == RegisterOperandAccess::Use
                && let Some((root_place, _)) = base_view
                    .get(inst.operands[0].virtual_register.0 as usize)
                    .copied()
                    .flatten()
            {
                let indices = inst_accesses.of(inst.id);
                if is_any_view_descriptor_read(
                    &function.memory_accesses,
                    indices,
                    view_places,
                    offset,
                ) {
                    for &idx in indices {
                        let access_place = function.memory_accesses[idx].place;
                        if access_place != root_place {
                            aliases.push((access_place, root_place));
                        }
                    }
                }
            }
        }
    }
    aliases.sort_unstable();
    aliases.dedup();
    aliases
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
                available_words.retain(|&((place, _, _), _)| {
                    place != access.place && !mutability.aliases_place(access.place, place)
                });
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

/// Forward 64-bit stores to a local stack slot (`Store64(Local(slot), off, val)`
/// and 8-byte `Store` writes through a local-slot `FrameAddress` / `AddressOffset`)
/// into later `Load64` reads of the same `(slot, offset)` within the same block
/// or across single-predecessor pure control-flow edges when no intervening
/// call, opaque write, or overlapping store can alter that slot.
fn forward_local_slot_loads(function: &mut SelectedFunction) -> bool {
    let vreg_count = function.virtual_registers.len();
    if vreg_count == 0 {
        return false;
    }
    let mut has_local_addr = false;
    let mut has_load64 = false;
    for block in &function.blocks {
        for inst in &block.instructions {
            match inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(_),
                    ..
                } => has_local_addr = true,
                SelectedInstructionKind::Load64 { .. } => has_load64 = true,
                _ => {}
            }
            if has_local_addr && has_load64 {
                break;
            }
        }
        if has_local_addr && has_load64 {
            break;
        }
    }
    if !has_local_addr || !has_load64 {
        return false;
    }

    let inst_accesses = InstructionAccessIndex::new(function);
    let usage = RegisterUsage::new(function);
    let edge_transported = collect_edge_transported_registers(function);

    // Map every SSA `FrameAddress { slot: Local(slot), byte_offset }` (and SSA
    // `CopyI64` / `AddressOffset` derivations of it) to `(slot, byte_offset)`,
    // and track SSA pointers derived from entry `StructuralParameter`s (which
    // point to caller-owned storage and cannot alias any function-local slot).
    let mut local_addr: Vec<Option<(LocalStorageSlotId, u32)>> = vec![None; vreg_count];
    let mut param_ptr: Vec<bool> = vec![false; vreg_count];
    for vreg in &function.virtual_registers {
        if matches!(
            vreg.origin,
            VirtualRegisterOrigin::StructuralParameter { .. }
        ) && usage.is_ssa_value(vreg.id)
            && (vreg.id.0 as usize) < vreg_count
        {
            param_ptr[vreg.id.0 as usize] = true;
        }
    }
    let mut addr_edges: Vec<(VirtualRegisterId, VirtualRegisterId, u32)> = Vec::new();
    let mut param_edges: Vec<(VirtualRegisterId, VirtualRegisterId)> = Vec::new();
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
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) {
                        addr_edges.push((src, dst, 0));
                        param_edges.push((src, dst));
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[1].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if usage.is_ssa_value(dst) {
                        addr_edges.push((src, dst, byte_offset));
                        param_edges.push((src, dst));
                    }
                }
                SelectedInstructionKind::ByteViewAddress
                    if inst.operands.len() == 3
                        && inst.operands[0].access == RegisterOperandAccess::Use
                        && inst.operands[2].access == RegisterOperandAccess::Def
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[2].fixed_view.is_none()
                        && inst.operands[0].tied_to.is_none()
                        && inst.operands[2].tied_to.is_none()
                        && inst.clobbers.is_empty()
                        && inst.implicit_defs.is_empty()
                        && inst.implicit_uses.is_empty() =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[2].virtual_register;
                    if usage.is_ssa_value(dst) {
                        param_edges.push((src, dst));
                    }
                }
                _ => {}
            }
        }
    }
    loop {
        let mut changed = false;
        for &(src, dst, delta) in &addr_edges {
            let dst_idx = dst.0 as usize;
            if dst_idx < vreg_count
                && local_addr[dst_idx].is_none()
                && let Some((slot, off)) = local_addr.get(src.0 as usize).copied().flatten()
                && let Some(new_off) = off.checked_add(delta)
            {
                local_addr[dst_idx] = Some((slot, new_off));
                changed = true;
            }
        }
        for &(src, dst) in &param_edges {
            let dst_idx = dst.0 as usize;
            if dst_idx < vreg_count
                && !param_ptr[dst_idx]
                && param_ptr.get(src.0 as usize).copied().unwrap_or(false)
            {
                param_ptr[dst_idx] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let cfg = CfgDominators::compute(function);
    let max_block_id = function
        .blocks
        .iter()
        .map(|b| b.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut id_to_idx = vec![usize::MAX; max_block_id];
    for (idx, block) in function.blocks.iter().enumerate() {
        id_to_idx[block.id.0 as usize] = idx;
    }
    let mut edge_pred_counts = vec![0u32; function.blocks.len()];
    for block in &function.blocks {
        for succ in terminator_successors(&block.terminator) {
            let s_idx = id_to_idx
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(usize::MAX);
            if s_idx < edge_pred_counts.len() {
                edge_pred_counts[s_idx] = edge_pred_counts[s_idx].saturating_add(1);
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
    > = vec![None; function.blocks.len()];
    let mut any_forwarded = false;

    struct ForwardCtx<'a> {
        function: &'a SelectedFunction,
        inst_accesses: &'a InstructionAccessIndex,
        usage: &'a RegisterUsage,
        edge_transported: &'a [bool],
        local_addr: &'a [Option<(LocalStorageSlotId, u32)>],
        param_ptr: &'a [bool],
        cfg: &'a CfgDominators,
        edge_pred_counts: &'a [u32],
        substitutions: &'a mut [Option<VirtualRegisterId>],
        deleted: &'a mut [bool],
        merged_term_prov:
            &'a mut [Option<selected_instructions::SelectedInstructionProvenanceData>],
        any_forwarded: &'a mut bool,
    }

    fn scan_block(
        block_idx: usize,
        stored: &mut Vec<((LocalStorageSlotId, u32), VirtualRegisterId)>,
        ctx: &mut ForwardCtx<'_>,
    ) {
        let block = &ctx.function.blocks[block_idx];
        let term_accepts_prov = terminator_accepts_merged_provenance(&block.terminator);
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
                        let val = resolve_substitution(
                            inst.operands[0].virtual_register,
                            ctx.substitutions,
                        );
                        if (ctx.usage.is_ssa_value(val) || ctx.usage.is_edge_only_parameter(val))
                            && !is_entry_fixed(ctx.function, val)
                            && !ctx.usage.has_tied_use(val)
                            && !ctx.usage.has_fixed_operand(val)
                        {
                            stored.push(((slot, byte_offset), val));
                        }
                    }
                    continue;
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } if inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[1].access == RegisterOperandAccess::Use
                    && inst.clobbers.is_empty()
                    && inst.implicit_defs.is_empty() =>
                {
                    let ptr =
                        resolve_substitution(inst.operands[0].virtual_register, ctx.substitutions);
                    if let Some((slot, addr_off)) =
                        ctx.local_addr.get(ptr.0 as usize).copied().flatten()
                        && let Some(total_off) = addr_off.checked_add(byte_offset)
                    {
                        let store_end = total_off.saturating_add(u32::from(byte_size));
                        stored.retain(|&((s, off), _)| {
                            !(s == slot && off < store_end && total_off < off.saturating_add(8))
                        });
                        if byte_size == 8
                            && inst.operands[1].fixed_view.is_none()
                            && inst.operands[1].tied_to.is_none()
                        {
                            let val = resolve_substitution(
                                inst.operands[1].virtual_register,
                                ctx.substitutions,
                            );
                            if (ctx.usage.is_ssa_value(val)
                                || ctx.usage.is_edge_only_parameter(val))
                                && !is_entry_fixed(ctx.function, val)
                                && !ctx.usage.has_tied_use(val)
                                && !ctx.usage.has_fixed_operand(val)
                            {
                                stored.push(((slot, total_off), val));
                            }
                        }
                        continue;
                    }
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
                        resolve_substitution(inst.operands[0].virtual_register, ctx.substitutions);
                    let dst = inst.operands[1].virtual_register;
                    if let Some((slot, addr_off)) =
                        ctx.local_addr.get(base.0 as usize).copied().flatten()
                        && let Some(total_off) = addr_off.checked_add(load_off)
                        && ctx.usage.is_ssa_value(dst)
                        && !is_entry_fixed(ctx.function, dst)
                        && !ctx.usage.has_tied_use(dst)
                        && !ctx.usage.has_fixed_operand(dst)
                        && !ctx
                            .edge_transported
                            .get(dst.0 as usize)
                            .copied()
                            .unwrap_or(true)
                        && let Some(&(_, val)) =
                            stored.iter().find(|&&(k, _)| k == (slot, total_off))
                        && same_register_class_and_type(ctx.function, val, dst)
                    {
                        ctx.substitutions[dst.0 as usize] = Some(val);
                        ctx.deleted[inst.id.0 as usize] = true;
                        *ctx.any_forwarded = true;
                        if term_accepts_prov {
                            append_merged_provenance(&mut ctx.merged_term_prov[block_idx], inst);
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
            if matches!(
                inst.kind,
                SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::StoreEncodedScalar
                    | SelectedInstructionKind::StorePacked { .. }
                    | SelectedInstructionKind::PackedStore32 { .. }
                    | SelectedInstructionKind::PackedStore64 { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedStore256 { .. }
            ) && inst.clobbers.is_empty()
                && inst.implicit_defs.is_empty()
                && let Some(ptr_op) = inst.operands.first()
                && ptr_op.access == RegisterOperandAccess::Use
            {
                let ptr = resolve_substitution(ptr_op.virtual_register, ctx.substitutions);
                if ctx.param_ptr.get(ptr.0 as usize).copied().unwrap_or(false) {
                    continue;
                }
            }
            let indices = ctx.inst_accesses.of(inst.id);
            if !is_plain_store_with_explicit_writes(
                inst.kind,
                &ctx.function.memory_accesses,
                indices,
            ) {
                stored.clear();
                continue;
            }
            for &idx in indices {
                match ctx.function.memory_accesses[idx].role {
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

    fn walk_dom_tree(
        block_idx: usize,
        mut stored: Vec<((LocalStorageSlotId, u32), VirtualRegisterId)>,
        ctx: &mut ForwardCtx<'_>,
        visited: &mut [bool],
    ) {
        visited[block_idx] = true;
        scan_block(block_idx, &mut stored, ctx);
        if ctx.cfg.dom_children[block_idx].is_empty() {
            return;
        }
        let block = &ctx.function.blocks[block_idx];
        let term = terminator_instruction(&block.terminator);
        let can_propagate = !stored.is_empty()
            && terminator_is_pure_transfer(&block.terminator)
            && term.clobbers.is_empty()
            && term.implicit_defs.is_empty()
            && ctx.inst_accesses.of(term.id).is_empty();
        if can_propagate {
            for op in &term.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    stored.retain(|&(_, val)| val != op.virtual_register);
                }
            }
        }
        let succs = if can_propagate && !stored.is_empty() {
            terminator_successors(&block.terminator)
        } else {
            Vec::new()
        };
        let entry_idx = ctx.cfg.entry_idx;
        let children = ctx.cfg.dom_children[block_idx].clone();
        for child_idx in children {
            let child_block_id = ctx.function.blocks[child_idx].id;
            let child_stored = if can_propagate
                && !stored.is_empty()
                && Some(child_idx) != entry_idx
                && ctx.edge_pred_counts[child_idx] == 1
                && let Some(succ) = succs.iter().find(|s| s.block == child_block_id)
            {
                let mut next = stored.clone();
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers { parameter, .. } = binding.transport {
                        next.retain(|&(_, val)| val != parameter);
                    }
                }
                if let Some(case) = &succ.structural_case {
                    for payload in &case.payloads {
                        match payload.transport {
                            SelectedCasePayloadTransport::Registers { parameter, .. }
                            | SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                next.retain(|&(_, val)| val != parameter);
                            }
                            _ => {}
                        }
                    }
                }
                next
            } else {
                Vec::new()
            };
            walk_dom_tree(child_idx, child_stored, ctx, visited);
        }
    }

    let mut ctx = ForwardCtx {
        function,
        inst_accesses: &inst_accesses,
        usage: &usage,
        edge_transported: &edge_transported,
        local_addr: &local_addr,
        param_ptr: &param_ptr,
        cfg: &cfg,
        edge_pred_counts: &edge_pred_counts,
        substitutions: &mut substitutions,
        deleted: &mut deleted,
        merged_term_prov: &mut merged_term_prov,
        any_forwarded: &mut any_forwarded,
    };

    let mut visited = vec![false; function.blocks.len()];
    if let Some(entry_idx) = cfg.entry_idx {
        walk_dom_tree(entry_idx, Vec::new(), &mut ctx, &mut visited);
    }
    for (block_idx, &was_visited) in visited.iter().enumerate() {
        if !was_visited {
            let mut stored = Vec::new();
            scan_block(block_idx, &mut stored, &mut ctx);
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

fn terminator_is_pure_transfer(terminator: &selected_instructions::SelectedTerminator) -> bool {
    matches!(
        terminator,
        selected_instructions::SelectedTerminator::Jump { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranch { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchZero { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64LessThan { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | selected_instructions::SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
    )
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
mod tests;
