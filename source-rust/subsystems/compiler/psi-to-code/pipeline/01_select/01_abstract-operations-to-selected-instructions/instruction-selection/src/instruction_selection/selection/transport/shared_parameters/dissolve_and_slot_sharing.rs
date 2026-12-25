// Register usage stats, dominator computation, parameter dissolution, and slot renaming
// for `shared_parameters`. Mirrors Omega `shared_parameters/dissolve_and_slot_sharing.omg`.

use super::*;

impl RegisterUsageStats {
    pub(super) fn record_op(
        &mut self,
        operand: &selected_instructions::SelectedOperand,
        in_entry: bool,
    ) {
        let reg_index = operand.virtual_register.0 as usize;
        if reg_index >= self.defs.len() {
            return;
        }
        match operand.access {
            RegisterOperandAccess::Use => {
                self.uses[reg_index] = self.uses[reg_index].saturating_add(1);
            }
            RegisterOperandAccess::Def => {
                self.defs[reg_index] = self.defs[reg_index].saturating_add(1);
                let mut mask = 0u8;
                if in_entry {
                    mask |= REG_FLAG_DEF_IN_ENTRY;
                }
                if operand.fixed_view.is_some() {
                    mask |= REG_FLAG_FIXED_DEF;
                }
                self.flags[reg_index] |= mask;
            }
            RegisterOperandAccess::UseDef => {
                self.defs[reg_index] = self.defs[reg_index].saturating_add(1);
                self.uses[reg_index] = self.uses[reg_index].saturating_add(1);
                let mut mask = REG_FLAG_USE_DEF;
                if operand.fixed_view.is_some() {
                    mask |= REG_FLAG_FIXED_DEF;
                }
                self.flags[reg_index] |= mask;
            }
        }
    }

    pub(super) fn new(function: &SelectedFunction, entry_idx: usize) -> Self {
        let register_count = function.virtual_registers.len();
        let mut stats = Self {
            defs: vec![0u32; register_count],
            uses: vec![0u32; register_count],
            flags: vec![0u8; register_count],
        };

        for (b_idx, block) in function.blocks.iter().enumerate() {
            let in_entry = b_idx == entry_idx;
            for inst in &block.instructions {
                for operand in &inst.operands {
                    stats.record_op(operand, in_entry);
                }
            }
            for operand in &terminator_instruction(&block.terminator).operands {
                stats.record_op(operand, in_entry);
            }
            for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
                for binding in &succ.bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        if (argument.0 as usize) < register_count {
                            stats.uses[argument.0 as usize] =
                                stats.uses[argument.0 as usize].saturating_add(1);
                        }
                        if (parameter.0 as usize) < register_count {
                            stats.defs[parameter.0 as usize] =
                                stats.defs[parameter.0 as usize].saturating_add(1);
                        }
                    }
                }
                for binding in &succ.structural_bindings {
                    match binding.transport {
                        SelectedStructuralTransport::WholeValue { argument, .. }
                            if (argument.0 as usize) < register_count =>
                        {
                            stats.uses[argument.0 as usize] =
                                stats.uses[argument.0 as usize].saturating_add(1);
                        }
                        SelectedStructuralTransport::Address {
                            base: SelectedAddressBase::Register(reg),
                            ..
                        }
                        | SelectedStructuralTransport::ScalarReference {
                            base: SelectedAddressBase::Register(reg),
                            ..
                        } if (reg.0 as usize) < register_count => {
                            stats.uses[reg.0 as usize] =
                                stats.uses[reg.0 as usize].saturating_add(1);
                        }
                        SelectedStructuralTransport::Unused
                        | SelectedStructuralTransport::ScalarReference { .. }
                        | SelectedStructuralTransport::WholeValue { .. }
                        | SelectedStructuralTransport::Address { .. } => {}
                    }
                }
                if let Some(case) = &succ.structural_case {
                    if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source
                        && (pointer.0 as usize) < register_count
                    {
                        stats.uses[pointer.0 as usize] =
                            stats.uses[pointer.0 as usize].saturating_add(1);
                    }
                    for payload in &case.payloads {
                        match payload.transport {
                            SelectedCasePayloadTransport::Registers {
                                argument,
                                parameter,
                            } => {
                                if (argument.0 as usize) < register_count {
                                    stats.uses[argument.0 as usize] =
                                        stats.uses[argument.0 as usize].saturating_add(1);
                                }
                                if (parameter.0 as usize) < register_count {
                                    stats.defs[parameter.0 as usize] =
                                        stats.defs[parameter.0 as usize].saturating_add(1);
                                }
                            }
                            SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                                if (parameter.0 as usize) < register_count {
                                    stats.defs[parameter.0 as usize] =
                                        stats.defs[parameter.0 as usize].saturating_add(1);
                                }
                            }
                            SelectedCasePayloadTransport::Unused => {}
                        }
                    }
                }
            }
        }

        stats
    }

    pub(super) fn def_count(&self, reg: VirtualRegisterId) -> u32 {
        self.defs.get(reg.0 as usize).copied().unwrap_or(0)
    }

    pub(super) fn total_uses(&self, reg: VirtualRegisterId) -> u32 {
        self.uses.get(reg.0 as usize).copied().unwrap_or(0)
    }

    pub(super) fn is_used_as_use_def(&self, reg: VirtualRegisterId) -> bool {
        self.flags
            .get(reg.0 as usize)
            .is_none_or(|&flags| (flags & REG_FLAG_USE_DEF) != 0)
    }

    pub(super) fn is_entry_invariant(
        &self,
        function: &SelectedFunction,
        reg: VirtualRegisterId,
    ) -> bool {
        let reg_index = reg.0 as usize;
        let Some(vreg) = function.virtual_registers.get(reg_index) else {
            return false;
        };
        if self.defs[reg_index] == 0 {
            return matches!(
                vreg.origin,
                VirtualRegisterOrigin::StructuralParameter { .. }
                    | VirtualRegisterOrigin::EntryParameter { .. }
            );
        }
        self.defs[reg_index] == 1
            && (self.flags[reg_index]
                & (REG_FLAG_DEF_IN_ENTRY | REG_FLAG_FIXED_DEF | REG_FLAG_USE_DEF))
                == REG_FLAG_DEF_IN_ENTRY
    }
}

pub(super) fn same_register_class(
    function: &SelectedFunction,
    first_reg: VirtualRegisterId,
    second_reg: VirtualRegisterId,
) -> bool {
    let Some(va) = function.virtual_registers.get(first_reg.0 as usize) else {
        return false;
    };
    let Some(vb) = function.virtual_registers.get(second_reg.0 as usize) else {
        return false;
    };
    va.class == vb.class
}

pub(super) fn local_slots_written_outside_entry(
    function: &SelectedFunction,
    entry_idx: usize,
) -> Vec<LocalStorageSlotId> {
    let max_entry_inst = function
        .blocks
        .get(entry_idx)
        .into_iter()
        .flat_map(|block| block.instructions.iter())
        .map(|inst| inst.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut entry_insts = vec![false; max_entry_inst];
    if let Some(entry_block) = function.blocks.get(entry_idx) {
        for inst in &entry_block.instructions {
            entry_insts[inst.id.0 as usize] = true;
        }
    }
    let mut written: Vec<LocalStorageSlotId> = Vec::new();
    for (b_idx, block) in function.blocks.iter().enumerate() {
        if b_idx == entry_idx {
            continue;
        }
        for inst in &block.instructions {
            if let SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                ..
            } = inst.kind
            {
                written.push(slot);
            }
        }
    }
    for access in &function.memory_accesses {
        if entry_insts
            .get(access.instruction.0 as usize)
            .copied()
            .unwrap_or(false)
        {
            continue;
        }
        if let SelectedMemoryAccessRole::WriteLocal { slot } = access.role {
            written.push(slot);
        }
    }
    if !written.is_sorted() {
        written.sort_unstable();
    }
    written.dedup();
    written
}

pub(super) fn is_whole_value_invariant_source(
    function: &SelectedFunction,
    reg: VirtualRegisterId,
    access: StructuralAccess,
    addresses: &WholeSlotAddresses,
    reg_stats: &RegisterUsageStats,
    written_outside_entry: &[LocalStorageSlotId],
) -> bool {
    // Only borrowed views (whose descriptor bytes are immutable after establishment)
    // qualify as function-invariant WholeValue sources without dominance checking.
    if !matches!(
        access,
        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
    ) {
        return false;
    }
    if !reg_stats.is_entry_invariant(function, reg) {
        return false;
    }
    if let Some(local_slot) = addresses.of(function, reg) {
        return !matches!(
            local_slot,
            LocalStorageSlotId::StructuralBlockParameter { .. }
        ) && written_outside_entry.binary_search(&local_slot).is_err();
    }
    let Some(vreg) = function.virtual_registers.get(reg.0 as usize) else {
        return false;
    };
    matches!(
        vreg.origin,
        VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
    )
}

impl Dominators {
    pub(super) fn dominates(&self, dominator: usize, node: usize) -> bool {
        if dominator >= self.dom_tin.len() || node >= self.dom_tin.len() {
            return false;
        }
        let dom_in = self.dom_tin[dominator];
        let node_in = self.dom_tin[node];
        dom_in != 0
            && node_in != 0
            && dom_in <= node_in
            && self.dom_tout[node] <= self.dom_tout[dominator]
    }
}

pub(super) fn compute_dominators_from_csr(
    block_count: usize,
    entry_idx: usize,
    succ_offsets: &[u32],
    succ_targets: &[u32],
    pred_offsets: &[u32],
    pred_targets: &[u32],
) -> Dominators {
    const NONE_BLOCK: u32 = u32::MAX;
    if block_count == 0 || entry_idx >= block_count || block_count >= NONE_BLOCK as usize {
        return Dominators {
            dom_tin: vec![0u32; block_count],
            dom_tout: vec![0u32; block_count],
        };
    }

    // Iterative postorder DFS from entry to build RPO without deep recursion.
    let mut visited = vec![false; block_count];
    let mut postorder: Vec<u32> = Vec::with_capacity(block_count);
    let mut dfs_stack: Vec<(u32, u32)> = Vec::with_capacity(block_count.min(64));
    visited[entry_idx] = true;
    dfs_stack.push((entry_idx as u32, 0));
    while let Some((node_u32, next_edge)) = dfs_stack.pop() {
        let node = node_u32 as usize;
        let succ_start = succ_offsets[node];
        let succ_end = succ_offsets[node + 1];
        let edge_pos = succ_start + next_edge;
        if edge_pos < succ_end {
            dfs_stack.push((node_u32, next_edge + 1));
            let target_u32 = succ_targets[edge_pos as usize];
            let target = target_u32 as usize;
            if !visited[target] {
                visited[target] = true;
                dfs_stack.push((target_u32, 0));
            }
        } else {
            postorder.push(node_u32);
        }
    }
    postorder.reverse();
    let rpo = postorder;
    if rpo.len() <= 1 {
        let mut dom_tin = vec![0u32; block_count];
        let mut dom_tout = vec![0u32; block_count];
        dom_tin[entry_idx] = 1;
        dom_tout[entry_idx] = 1;
        return Dominators { dom_tin, dom_tout };
    }

    let mut rpo_num = vec![NONE_BLOCK; block_count];
    for (order, &node) in rpo.iter().enumerate() {
        rpo_num[node as usize] = order as u32;
    }

    // Cooper-Harvey-Kennedy iterative immediate dominators in O(B) space.
    let mut idom = vec![NONE_BLOCK; block_count];
    idom[entry_idx] = entry_idx as u32;
    let intersect = |mut first_node: u32, mut second_node: u32, idom: &[u32]| -> u32 {
        while first_node != second_node {
            while rpo_num[first_node as usize] > rpo_num[second_node as usize] {
                first_node = idom[first_node as usize];
            }
            while rpo_num[second_node as usize] > rpo_num[first_node as usize] {
                second_node = idom[second_node as usize];
            }
        }
        first_node
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &block_u32 in rpo.iter().skip(1) {
            let block = block_u32 as usize;
            let mut new_idom = NONE_BLOCK;
            let p_start = pred_offsets[block] as usize;
            let p_end = pred_offsets[block + 1] as usize;
            for &pred in &pred_targets[p_start..p_end] {
                if idom[pred as usize] != NONE_BLOCK {
                    new_idom = if new_idom == NONE_BLOCK {
                        pred
                    } else {
                        intersect(pred, new_idom, &idom)
                    };
                }
            }
            if new_idom != NONE_BLOCK && idom[block] != new_idom {
                idom[block] = new_idom;
                changed = true;
            }
        }
    }

    // Build flat CSR dominator-tree children and compute Euler-tour intervals for O(1) queries.
    let mut child_counts = vec![0u32; block_count];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry_idx && dom != NONE_BLOCK {
            child_counts[dom as usize] += 1;
        }
    }
    let mut child_offsets = vec![0u32; block_count + 1];
    for block_index in 0..block_count {
        child_offsets[block_index + 1] = child_offsets[block_index] + child_counts[block_index];
    }
    child_counts.copy_from_slice(&child_offsets[..block_count]);
    let mut child_targets = vec![0u32; child_offsets[block_count] as usize];
    for (block_index, &dom) in idom.iter().enumerate() {
        if block_index != entry_idx && dom != NONE_BLOCK {
            let dom_idx = dom as usize;
            let write_pos = child_counts[dom_idx] as usize;
            child_targets[write_pos] = block_index as u32;
            child_counts[dom_idx] += 1;
        }
    }

    let mut dom_tin = vec![0u32; block_count];
    let mut dom_tout = vec![0u32; block_count];
    let mut timer = 0u32;
    dfs_stack.clear();
    dfs_stack.push((entry_idx as u32, 0));
    while let Some((node_u32, next_child)) = dfs_stack.pop() {
        let node = node_u32 as usize;
        if next_child == 0 {
            timer += 1;
            dom_tin[node] = timer;
        }
        let child_start = child_offsets[node];
        let child_end = child_offsets[node + 1];
        let child_pos = child_start + next_child;
        if child_pos < child_end {
            dfs_stack.push((node_u32, next_child + 1));
            dfs_stack.push((child_targets[child_pos as usize], 0));
        } else {
            dom_tout[node] = timer;
        }
    }

    Dominators { dom_tin, dom_tout }
}

pub(super) fn compute_dominators(function: &SelectedFunction) -> Dominators {
    const NONE_BLOCK: u32 = u32::MAX;
    let block_count = function.blocks.len();
    if block_count == 0 || block_count >= NONE_BLOCK as usize {
        return Dominators {
            dom_tin: Vec::new(),
            dom_tout: Vec::new(),
        };
    }
    let max_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut id_to_idx: Vec<u32> = vec![NONE_BLOCK; max_id];
    for (block_index, block) in function.blocks.iter().enumerate() {
        id_to_idx[block.id.0 as usize] = block_index as u32;
    }
    let entry_idx_u32 = id_to_idx
        .get(function.entry_block.0 as usize)
        .copied()
        .unwrap_or(NONE_BLOCK);
    let entry_idx = if entry_idx_u32 == NONE_BLOCK {
        0
    } else {
        entry_idx_u32 as usize
    };

    // Build flat u32 CSR successor and predecessor lists (4 flat Vecs instead of 2 * N Vecs).
    let mut succ_offsets: Vec<u32> = Vec::with_capacity(block_count + 1);
    let mut succ_targets: Vec<u32> = Vec::with_capacity(block_count.saturating_mul(2));
    let mut pred_counts = vec![0u32; block_count];
    for block in &function.blocks {
        let Ok(offset) = u32::try_from(succ_targets.len()) else {
            return Dominators {
                dom_tin: Vec::new(),
                dom_tout: Vec::new(),
            };
        };
        succ_offsets.push(offset);
        for succ in crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(&block.terminator) {
            let dst_u32 = id_to_idx
                .get(succ.block.0 as usize)
                .copied()
                .unwrap_or(NONE_BLOCK);
            if dst_u32 != NONE_BLOCK {
                succ_targets.push(dst_u32);
                pred_counts[dst_u32 as usize] += 1;
            }
        }
    }
    let Ok(total_edges) = u32::try_from(succ_targets.len()) else {
        return Dominators {
            dom_tin: Vec::new(),
            dom_tout: Vec::new(),
        };
    };
    succ_offsets.push(total_edges);

    let mut pred_offsets: Vec<u32> = Vec::with_capacity(block_count + 1);
    let mut running_edges = 0u32;
    for &count in &pred_counts {
        pred_offsets.push(running_edges);
        running_edges += count;
    }
    pred_offsets.push(running_edges);
    let mut pred_targets = vec![0u32; running_edges as usize];
    pred_counts.copy_from_slice(&pred_offsets[..block_count]);
    for source_index in 0..block_count {
        let start = succ_offsets[source_index] as usize;
        let end = succ_offsets[source_index + 1] as usize;
        for &dst_u32 in &succ_targets[start..end] {
            let target_index = dst_u32 as usize;
            let cursor = pred_counts[target_index] as usize;
            pred_targets[cursor] = source_index as u32;
            pred_counts[target_index] += 1;
        }
    }

    compute_dominators_from_csr(
        block_count,
        entry_idx,
        &succ_offsets,
        &succ_targets,
        &pred_offsets,
        &pred_targets,
    )
}

pub(super) fn pending_edge_instructions(
    edge_work: &[EdgeWork],
) -> impl Iterator<Item = &selected_instructions::SelectedInstruction> {
    edge_work
        .iter()
        .flat_map(|work| work.preparation.iter().chain(&work.cleanup))
}

/// Dissolves each owned copy whose source parameter and result are never
/// written: the result moves into the parameter's slot, and its loads and
/// stores are left for `drop_copies`.
pub(super) fn dissolve(
    function: &mut SelectedFunction,
    copies: &[OwnedCopy],
    reg_stats: &RegisterUsageStats,
    edge_work: &[EdgeWork],
) -> Dissolved {
    if copies.is_empty() {
        return Dissolved::default();
    }
    let mut renames: Vec<(LocalStorageSlotId, LocalStorageSlotId)> = Vec::new();
    let mut dissolved = Dissolved::default();
    // Nothing renames a slot until the loop ends, so one table serves it.
    let addresses = WholeSlotAddresses::new(function);
    let block_parameter_lookup = BlockParameterDeclarationIndex::new(function);
    let local_slot_sizes = LocalSlotByteSizeLookup::new(&function.local_storage_slots);
    // Edge preparation and cleanup are still detached at this point. Slot
    // renaming cannot reach their frame references or derived addresses.
    let mut pending_slots = Vec::new();
    for row in pending_edge_instructions(edge_work) {
        if let SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(slot),
            ..
        }
        | SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(slot),
            ..
        } = row.kind
        {
            pending_slots.push(slot);
        }
        pending_slots.extend(
            row.vreg_uses()
                .filter_map(|register| addresses.of(function, register)),
        );
    }
    pending_slots.sort_unstable();
    pending_slots.dedup();
    for copy in copies {
        let Some(
            from @ LocalStorageSlotId::StructuralBlockParameter {
                block,
                place: from_place,
            },
        ) = addresses.of(function, copy.source)
        else {
            continue;
        };
        let owned = block_parameter_lookup
            .find(block, from_place)
            .is_some_and(|row| row.access == StructuralAccess::Owned);
        let Some(byte_size) = local_slot_sizes.byte_size(from) else {
            continue;
        };
        if !owned
            || Some(byte_size) != local_slot_sizes.byte_size(copy.slot)
            || pending_slots.binary_search(&copy.slot).is_ok()
            || pending_slots.binary_search(&from).is_ok()
            || !copying_only(function, copy, byte_size, &addresses, reg_stats)
            || !copy_unwritten(function, copy, &addresses)
            || !unwritten(
                function,
                from,
                from_place,
                StructuralAccess::Owned,
                &dissolved.operations,
            )
        {
            continue;
        }
        renames.push((copy.slot, from));
        dissolved.instructions.push(copy.instructions.clone());
        dissolved.operations.push(copy.operation);
    }
    rename(function, &renames);
    dissolved
}

/// `leaf_copy::copy` records only the fresh instructions emitted by one
/// whole-parameter transfer. They must still form one complete sequence in
/// the block. A missing instruction may have moved into separate edge work.
pub(super) fn copying_only(
    function: &SelectedFunction,
    copy: &OwnedCopy,
    byte_size: u32,
    addresses: &WholeSlotAddresses,
    reg_stats: &RegisterUsageStats,
) -> bool {
    let range = &copy.instructions;
    if range.is_empty() {
        return false;
    }
    let Some(rows) = function.blocks.iter().find_map(|block| {
        let start = block
            .instructions
            .iter()
            .position(|row| row.id.0 == range.start)?;
        block.instructions[start..].get(..range.len())
    }) else {
        return false;
    };
    if !rows.iter().map(|row| row.id.0).eq(range.clone()) {
        return false;
    }
    // byte_copy::bulk emits a fresh count register followed immediately by
    // its only use. The count, source and destination must describe this
    // exact copy before either instruction can disappear.
    if let [count, transfer] = rows
        && let SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(extent),
        } = count.kind
        && let [definition] = count.operands.as_slice()
        && let [source, destination, length, _, _] = transfer.operands.as_slice()
    {
        return matches!(transfer.kind, SelectedInstructionKind::CopyBytes)
            && extent == u128::from(byte_size)
            && definition.access == RegisterOperandAccess::Def
            && length.access == RegisterOperandAccess::Use
            && definition.virtual_register == length.virtual_register
            && reg_stats.def_count(length.virtual_register) == 1
            && reg_stats.total_uses(length.virtual_register) == 1
            && source.virtual_register == copy.source
            && addresses.of(function, destination.virtual_register) == Some(copy.slot);
    }
    rows.iter().all(|row| {
        matches!(
            row.kind,
            SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedStore128 { .. }
                | SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedStore256 { .. }
                | SelectedInstructionKind::PackedLoad512 { .. }
                | SelectedInstructionKind::PackedStore512 { .. }
                | SelectedInstructionKind::AddressOffset { .. }
        )
    })
}

/// Only the copy writes its slot or place, and only the copy and edges take
/// the slot's address.
pub(super) fn copy_unwritten(
    function: &SelectedFunction,
    copy: &OwnedCopy,
    addresses: &WholeSlotAddresses,
) -> bool {
    let slot = copy.slot;
    let own = SelectedMemoryAccessOrigin::Operation(copy.operation);
    // A cached frame address can escape to a call without a second
    // AddressLocal. Only the transfer itself may use that address directly.
    // Whole-value edge bindings are separate from instruction operands.
    let exposed = function.instructions_and_terminators().any(|row| {
        matches!(row.kind,
            SelectedInstructionKind::Store64 { slot: FrameStorageSlotId::Local(local), .. }
                if local == slot)
            || (!copy.instructions.contains(&row.id.0)
                && row
                    .vreg_uses()
                    .any(|register| addresses.of(function, register) == Some(slot)))
    });
    let dispatched = function.blocks.iter().any(|row| {
        crate::instruction_selection::selection::transport::TerminatorSuccessors::from_terminator(
            &row.terminator,
        )
        .iter()
        .any(|successor| {
            successor
                .structural_case
                .as_ref()
                .is_some_and(|case| match case.source {
                    SelectedCaseDispatchSource::Local { slot: local } => local == slot,
                    SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
                        addresses.of(function, pointer) == Some(slot)
                    }
                })
                || successor.structural_bindings.iter().any(|binding| {
                    let base = match binding.transport {
                        SelectedStructuralTransport::Address { base, .. }
                        | SelectedStructuralTransport::ScalarReference { base, .. } => base,
                        SelectedStructuralTransport::Unused
                        | SelectedStructuralTransport::WholeValue { .. } => return false,
                    };
                    match base {
                        SelectedAddressBase::Local(local) => local == slot,
                        SelectedAddressBase::Register(register) => {
                            addresses.of(function, register) == Some(slot)
                        }
                    }
                })
        })
    });
    !exposed
        && !dispatched
        && function
            .memory_accesses
            .iter()
            .all(|access| match access.role {
                SelectedMemoryAccessRole::AddressLocal { slot: local }
                | SelectedMemoryAccessRole::ReadLocal { slot: local }
                    if local == slot =>
                {
                    access.origin == own
                        || matches!(access.origin, SelectedMemoryAccessOrigin::Edge(_))
                }
                SelectedMemoryAccessRole::WriteLocal { slot: local } => local != slot,
                SelectedMemoryAccessRole::WritePlace
                | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                | SelectedMemoryAccessRole::WriteByteSpan { .. }
                | SelectedMemoryAccessRole::WriteByteSequence { .. }
                | SelectedMemoryAccessRole::WriteElementView { .. }
                | SelectedMemoryAccessRole::WriteBacking
                | SelectedMemoryAccessRole::WriteBackingSpan => {
                    access.place != copy.place || copy.instructions.contains(&access.instruction.0)
                }
                SelectedMemoryAccessRole::ReadReturnedView { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::ReadLocal { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. }
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => true,
            })
}

pub(super) fn rename(
    function: &mut SelectedFunction,
    shared: &[(LocalStorageSlotId, LocalStorageSlotId)],
) {
    if shared.is_empty() {
        return;
    }
    let sorted_shared: Vec<(LocalStorageSlotId, LocalStorageSlotId)> = if shared.len() > 8 {
        let mut sorted = shared.to_vec();
        sorted.sort_by_key(|(from, _)| *from);
        sorted.dedup_by_key(|(from, _)| *from);
        sorted
    } else {
        Vec::new()
    };
    let lookup_target = |slot: LocalStorageSlotId| -> Option<LocalStorageSlotId> {
        if !sorted_shared.is_empty() {
            sorted_shared
                .binary_search_by_key(&slot, |(from, _)| *from)
                .ok()
                .map(|position| sorted_shared[position].1)
        } else {
            shared
                .iter()
                .find(|(from, _)| *from == slot)
                .map(|&(_, to)| to)
        }
    };
    let map = |slot: &mut LocalStorageSlotId| {
        if let Some(to) = lookup_target(*slot) {
            *slot = to;
        }
    };
    let contracts = std::sync::Arc::make_mut(&mut function.contracts);
    contracts
        .local_storage_slots
        .retain(|slot| lookup_target(slot.id).is_none());
    for access in &mut contracts.memory_accesses {
        if let SelectedMemoryAccessRole::ReadLocal { slot }
        | SelectedMemoryAccessRole::WriteLocal { slot }
        | SelectedMemoryAccessRole::AddressLocal { slot } = &mut access.role
        {
            map(slot);
        }
    }
    for block in function.blocks.iter_mut() {
        for instruction in block.instructions.iter_mut() {
            if let SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(local),
                ..
            }
            | SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local),
                ..
            } = &mut instruction.kind
            {
                map(local);
            }
        }
        for successor in terminator_successors_mut(&mut block.terminator) {
            for binding in &mut successor.structural_bindings {
                match &mut binding.transport {
                    SelectedStructuralTransport::Address { destination, .. }
                    | SelectedStructuralTransport::WholeValue { destination, .. }
                    | SelectedStructuralTransport::ScalarReference { destination, .. } => {
                        map(destination)
                    }
                    SelectedStructuralTransport::Unused => {}
                }
            }
        }
    }
}

/// Only the parameter's own block entry, or a dissolved copy now living in
/// the slot, takes the slot's address, nothing stores to it directly, and an
/// owned value's place is never written.
pub(super) fn unwritten(
    function: &SelectedFunction,
    slot: LocalStorageSlotId,
    place: PlaceId,
    access: StructuralAccess,
    dissolved: &[OperationId],
) -> bool {
    let LocalStorageSlotId::StructuralBlockParameter { block, .. } = slot else {
        return false;
    };
    let descriptor = matches!(
        access,
        StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
    );
    let stored = function.instructions_and_terminators().any(|row| {
        matches!(row.kind,
            SelectedInstructionKind::Store64 { slot: FrameStorageSlotId::Local(local), .. }
                if local == slot)
    });
    !stored
        && function
            .memory_accesses
            .iter()
            .all(|access| match access.role {
                SelectedMemoryAccessRole::AddressLocal { slot: local }
                | SelectedMemoryAccessRole::ReadLocal { slot: local }
                    if local == slot =>
                {
                    access.origin == SelectedMemoryAccessOrigin::Block(block)
                        || matches!(access.origin,
                            SelectedMemoryAccessOrigin::Operation(operation)
                                if dissolved.contains(&operation))
                }
                SelectedMemoryAccessRole::WriteLocal { slot: local } => local != slot,
                SelectedMemoryAccessRole::WritePlace
                | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                | SelectedMemoryAccessRole::WriteByteSpan { .. }
                | SelectedMemoryAccessRole::WriteByteSequence { .. }
                | SelectedMemoryAccessRole::WriteElementView { .. }
                | SelectedMemoryAccessRole::WriteBacking
                | SelectedMemoryAccessRole::WriteBackingSpan => descriptor || access.place != place,
                SelectedMemoryAccessRole::ReadReturnedView { .. }
                | SelectedMemoryAccessRole::ReadByteSpan { .. }
                | SelectedMemoryAccessRole::ReadByteSequence { .. }
                | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
                | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
                | SelectedMemoryAccessRole::ReadElementView { .. }
                | SelectedMemoryAccessRole::ReadPlace
                | SelectedMemoryAccessRole::ReadBacking
                | SelectedMemoryAccessRole::ReadBackingSpan
                | SelectedMemoryAccessRole::ReadLocal { .. }
                | SelectedMemoryAccessRole::AddressLocal { .. }
                | SelectedMemoryAccessRole::WriteOutgoing { .. }
                | SelectedMemoryAccessRole::AddressOutgoing { .. } => true,
            })
}
