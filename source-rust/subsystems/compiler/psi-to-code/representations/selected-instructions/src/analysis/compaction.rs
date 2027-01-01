// Post-rewrite metadata pruning, origin rebinding, and dense ID renumbering for `SelectedFunction`.

use crate::{
    LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedCaseDispatchSource,
    SelectedCasePayloadTransport, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedMemoryAccessRole, SelectedValueRanges, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_instruction, terminator_instruction_mut,
    terminator_successors, terminator_successors_mut,
};

/// The place where a virtual register was referenced in selected code.
#[derive(Clone, Copy)]
pub enum RegisterReference {
    Instruction(register_model::RegisterOperandAccess),
    Terminator(register_model::RegisterOperandAccess),
    Edge(EdgeRegister),
}

/// Visit every register reference, including definitions, in code order.
pub fn register_references(
    function: &SelectedFunction,
    mut visit: impl FnMut(VirtualRegisterId, RegisterReference),
) {
    for block in &function.blocks {
        for instruction in &block.instructions {
            for operand in &instruction.operands {
                visit(
                    operand.virtual_register,
                    RegisterReference::Instruction(operand.access),
                );
            }
        }
        for operand in &terminator_instruction(&block.terminator).operands {
            visit(
                operand.virtual_register,
                RegisterReference::Terminator(operand.access),
            );
        }
        for successor in terminator_successors(&block.terminator) {
            successor_registers(successor, |role, register| {
                visit(register, RegisterReference::Edge(role));
            });
        }
    }
}

#[derive(Debug, Clone, Copy)]
struct OriginEntry {
    register: VirtualRegisterId,
    next: Option<std::num::NonZeroU32>,
}

/// Rewrites must preserve every instruction anchoring a referenced register.
/// Keep the first register directly at the instruction ID. Only instructions
/// anchoring multiple registers need additional rows.
#[derive(Debug, Clone, Default)]
pub struct OriginInstructionIndex {
    heads: crate::scratch::StampMap<OriginEntry>,
    additional: Vec<OriginEntry>,
    referenced: DenseIdSet,
}

impl OriginInstructionIndex {
    pub fn from_function(function: &SelectedFunction) -> Self {
        let mut index = Self::default();
        let (limit, has_spill_address, max_origin_inst) =
            scan_vreg_limits_and_origins(&function.virtual_registers);
        if max_origin_inst == 0 {
            return index;
        }
        index.heads.prepare_len(max_origin_inst.min(65_536));
        index.referenced.reset(limit);
        register_references(function, |register, _| {
            index.referenced.insert(register.0);
        });
        index.index_references(function, has_spill_address, max_origin_inst);
        index
    }

    /// Reuse worker storage and collect the caller's register facts during
    /// the same visit as origin liveness. Spill targets are added afterwards
    /// because they are metadata references, not instruction operands.
    pub fn rebuild_with(
        &mut self,
        function: &SelectedFunction,
        mut visit: impl FnMut(VirtualRegisterId, RegisterReference),
    ) {
        let (has_spill_address, max_origin_inst) = self.reset(function);
        if max_origin_inst == 0 {
            register_references(function, visit);
            return;
        }
        register_references(function, |register, reference| {
            self.referenced.insert(register.0);
            visit(register, reference);
        });
        self.index_references(function, has_spill_address, max_origin_inst);
    }

    /// Build from registers already observed by a code walk. The input includes
    /// definitions, terminators and edge transports. Spill targets are added here,
    /// exactly as for a walk through `register_references`.
    pub fn rebuild_from_references(
        &mut self,
        function: &SelectedFunction,
        references: impl Iterator<Item = VirtualRegisterId>,
    ) {
        let (has_spill_address, max_origin_inst) = self.reset(function);
        if max_origin_inst == 0 {
            return;
        }
        for register in references {
            self.referenced.insert(register.0);
        }
        self.index_references(function, has_spill_address, max_origin_inst);
    }

    fn reset(&mut self, function: &SelectedFunction) -> (bool, usize) {
        self.heads.clear();
        self.additional.clear();
        let (limit, has_spill_address, max_origin_inst) =
            scan_vreg_limits_and_origins(&function.virtual_registers);
        if max_origin_inst > 0 {
            self.heads.prepare_len(max_origin_inst.min(65_536));
            self.referenced.reset(limit);
        }
        (has_spill_address, max_origin_inst)
    }

    fn index_references(
        &mut self,
        function: &SelectedFunction,
        has_spill_address: bool,
        max_origin_inst: usize,
    ) {
        if max_origin_inst == 0 {
            return;
        }
        if has_spill_address {
            include_spill_address_targets(
                &function.virtual_registers,
                &mut self.referenced,
                &mut Vec::new(),
            );
        }

        // Prepend in reverse declaration order so parallel callers see the
        // same stable register order even for shared instruction origins.
        for register in function.virtual_registers.iter().rev() {
            if self.referenced.contains(register.id.0)
                && let Some(instruction) = register.origin.origin_instruction()
            {
                let entry = OriginEntry {
                    register: register.id,
                    next: None,
                };
                if let Some(head) = self.heads.get_mut(instruction.0) {
                    self.additional.push(*head);
                    let link = u32::try_from(self.additional.len())
                        .expect("additional origins fit the virtual-register domain");
                    *head = OriginEntry {
                        next: std::num::NonZeroU32::new(link),
                        ..entry
                    };
                } else {
                    self.heads.insert(instruction.0, entry);
                }
            }
        }
    }

    pub fn has_any(&self, instruction: SelectedInstructionId) -> bool {
        self.heads.contains_key(instruction.0)
    }

    pub fn has_other(
        &self,
        instruction: SelectedInstructionId,
        excluded: VirtualRegisterId,
    ) -> bool {
        self.has_matching(instruction, |register| register != excluded)
    }

    pub fn has_matching(
        &self,
        instruction: SelectedInstructionId,
        mut predicate: impl FnMut(VirtualRegisterId) -> bool,
    ) -> bool {
        let mut current = self.heads.get(instruction.0);
        while let Some(entry) = current {
            if predicate(entry.register) {
                return true;
            }
            current = entry
                .next
                .map(|link| &self.additional[link.get() as usize - 1]);
        }
        false
    }
}

/// Remaps any instruction-anchored `VirtualRegisterOrigin` pointing to a
/// removed instruction in `remaps` (`(removed_id, kept_id)`) to `kept_id`.
pub fn rebind_origin_instructions(
    virtual_registers: &mut [VirtualRegister],
    remaps: &[(SelectedInstructionId, SelectedInstructionId)],
) {
    if remaps.is_empty() {
        return;
    }
    if remaps.len() <= 8 {
        for register in virtual_registers {
            if let Some(instruction) = register.origin.origin_instruction_mut()
                && let Some(&(_, kept)) =
                    remaps.iter().find(|&&(removed, _)| removed == *instruction)
            {
                *instruction = kept;
            }
        }
        return;
    }
    let mut owned_sorted;
    let sorted = if remaps.is_sorted_by_key(|&(removed, _)| removed) {
        remaps
    } else {
        owned_sorted = remaps.to_vec();
        owned_sorted.sort_unstable_by_key(|&(removed, _)| removed);
        &owned_sorted
    };
    for register in virtual_registers {
        if let Some(instruction) = register.origin.origin_instruction_mut()
            && let Ok(index) = sorted.binary_search_by_key(instruction, |&(removed, _)| removed)
        {
            *instruction = sorted[index].1;
        }
    }
}

/// Hoisted per-worker scratch buffers reused across `prune_dead_metadata_with_scratch`
/// and `renumber_function_with_scratch` calls so repeated compaction passes avoid
/// reallocating bitsets, slot lists, and renumbering arrays.
#[derive(Default)]
pub struct CompactionScratch {
    live_blocks: DenseIdSet,
    live_vregs: DenseIdSet,
    live_non_tail_insts: DenseIdSet,
    prunable_slots: PrunableSlotTracker,
    live_outgoing_slots: Vec<crate::OutgoingArgumentSlotId>,
    live_non_tail_sites: Vec<semantic_vocabulary::InvocationSite>,
    extra_vregs: Vec<u32>,
    vreg_numbers: DenseRenumbering,
    block_numbers: DenseRenumbering,
    instruction_numbers: DenseRenumbering,
}

#[derive(Default)]
struct PrunableSlotTracker {
    active_count: usize,
    inline_slots: [Option<LocalStorageSlotId>; 8],
    inline_live_mask: u8,
    unique_slots: Vec<LocalStorageSlotId>,
    table_entries: Vec<u32>,
    table_mask: usize,
    live_bits: DenseIdSet,
}

impl PrunableSlotTracker {
    #[inline]
    fn hash_slot(slot: LocalStorageSlotId) -> usize {
        let (tag, first, second): (u64, u64, u64) = match slot {
            LocalStorageSlotId::InvocationResult { edge } => (1, edge.get(), 0),
            LocalStorageSlotId::InvocationArgument {
                edge,
                argument_index,
            } => (2, edge.get(), u64::from(argument_index)),
            LocalStorageSlotId::StructuralParameter { place } => (3, place.get(), 0),
            LocalStorageSlotId::StructuralBlockParameter { block, place } => {
                (4, block.get(), place.get())
            }
            LocalStorageSlotId::Spill { register } => (5, u64::from(register.0), 0),
            LocalStorageSlotId::Structural { operation, place } => {
                (6, operation.get(), place.get())
            }
            LocalStorageSlotId::StructuralCallArgument {
                operation,
                argument_index,
            } => (7, operation.get(), u64::from(argument_index)),
            LocalStorageSlotId::EdgeSnapshot {
                edge,
                binding_index,
            } => (8, edge.get(), u64::from(binding_index)),
            LocalStorageSlotId::Boundary { operation } => (9, operation.get(), 0),
            LocalStorageSlotId::BoundaryResult { operation } => (10, operation.get(), 0),
            LocalStorageSlotId::Inlined {
                call_site,
                slot_index,
            } => (11, u64::from(call_site), u64::from(slot_index)),
            LocalStorageSlotId::WideScalar { value } => (12, value.get(), 0),
            LocalStorageSlotId::WideScratch { operation, slot } => {
                (13, operation.get(), u64::from(slot))
            }
        };
        let mixed = tag
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .wrapping_add(first.wrapping_mul(0xbf58_476d_1ce4_e5b9))
            .wrapping_add(second.wrapping_mul(0x94d0_49bb_1331_11eb));
        (mixed ^ (mixed >> 32)) as usize
    }

    fn prepare(
        &mut self,
        slots: &[crate::SelectedLocalStorageSlot],
        is_prunable: impl Fn(LocalStorageSlotId) -> bool,
    ) -> bool {
        self.active_count = 0;
        self.inline_live_mask = 0;
        let mut prunable_total = 0usize;
        for slot in slots {
            if is_prunable(slot.id) {
                prunable_total += 1;
            }
        }
        if prunable_total == 0 {
            return false;
        }
        if prunable_total <= 8 {
            for slot in slots {
                if is_prunable(slot.id)
                    && !self.inline_slots[..self.active_count].contains(&Some(slot.id))
                {
                    self.inline_slots[self.active_count] = Some(slot.id);
                    self.active_count += 1;
                }
            }
            return true;
        }
        self.unique_slots.clear();
        let table_len = (prunable_total.saturating_mul(2))
            .next_power_of_two()
            .max(16);
        self.table_entries.clear();
        self.table_entries.resize(table_len, u32::MAX);
        self.table_mask = table_len - 1;
        for slot in slots {
            if !is_prunable(slot.id) {
                continue;
            }
            let mut bucket = Self::hash_slot(slot.id) & self.table_mask;
            loop {
                let entry = self.table_entries[bucket];
                if entry == u32::MAX {
                    let ordinal = self.unique_slots.len() as u32;
                    self.unique_slots.push(slot.id);
                    self.table_entries[bucket] = ordinal;
                    break;
                }
                if self.unique_slots[entry as usize] == slot.id {
                    break;
                }
                bucket = (bucket + 1) & self.table_mask;
            }
        }
        self.active_count = self.unique_slots.len();
        self.live_bits.reset(self.active_count);
        true
    }

    #[inline]
    fn mark_live(&mut self, slot: LocalStorageSlotId) {
        if self.active_count <= 8 {
            for index in 0..self.active_count {
                if self.inline_slots[index] == Some(slot) {
                    self.inline_live_mask |= 1u8 << index;
                    return;
                }
            }
            return;
        }
        let mut bucket = Self::hash_slot(slot) & self.table_mask;
        loop {
            let entry = self.table_entries[bucket];
            if entry == u32::MAX {
                return;
            }
            if self.unique_slots[entry as usize] == slot {
                self.live_bits.insert(entry);
                return;
            }
            bucket = (bucket + 1) & self.table_mask;
        }
    }

    #[inline]
    fn is_live(&self, slot: LocalStorageSlotId) -> bool {
        if self.active_count <= 8 {
            for index in 0..self.active_count {
                if self.inline_slots[index] == Some(slot) {
                    return (self.inline_live_mask & (1u8 << index)) != 0;
                }
            }
            return false;
        }
        let mut bucket = Self::hash_slot(slot) & self.table_mask;
        loop {
            let entry = self.table_entries[bucket];
            if entry == u32::MAX {
                return false;
            }
            if self.unique_slots[entry as usize] == slot {
                return self.live_bits.contains(entry);
            }
            bucket = (bucket + 1) & self.table_mask;
        }
    }
}

pub fn prune_dead_metadata(function: &mut SelectedFunction) {
    let mut scratch = CompactionScratch::default();
    prune_dead_metadata_inner(function, None, None, &mut scratch);
}

pub fn prune_dead_metadata_with_scratch(
    function: &mut SelectedFunction,
    scratch: &mut CompactionScratch,
) {
    prune_dead_metadata_inner(function, None, None, scratch);
}

pub fn prune_dead_metadata_with_register_flags(
    function: &mut SelectedFunction,
    register_flags: &mut Vec<bool>,
) {
    let mut scratch = CompactionScratch::default();
    prune_dead_metadata_inner(function, Some(register_flags), None, &mut scratch);
}

pub fn prune_dead_metadata_with_register_flags_and_scratch(
    function: &mut SelectedFunction,
    register_flags: &mut Vec<bool>,
    scratch: &mut CompactionScratch,
) {
    prune_dead_metadata_inner(function, Some(register_flags), None, scratch);
}

/// Prune and redensify a rewritten function and its proved facts together.
pub fn compact_with_ranges(
    function: &mut SelectedFunction,
    ranges: Option<&mut SelectedValueRanges>,
) {
    CompactionScratch::default().compact(function, ranges);
}

impl CompactionScratch {
    pub fn compact(
        &mut self,
        function: &mut SelectedFunction,
        mut ranges: Option<&mut SelectedValueRanges>,
    ) {
        let order = prune_dead_metadata_inner(function, None, ranges.as_deref_mut(), self);
        renumber_function_inner(function, ranges, self, order);
    }

    pub fn prune(
        &mut self,
        function: &mut SelectedFunction,
        ranges: Option<&mut SelectedValueRanges>,
    ) {
        prune_dead_metadata_inner(function, None, ranges, self);
    }

    pub fn renumber(
        &mut self,
        function: &mut SelectedFunction,
        ranges: Option<&mut SelectedValueRanges>,
    ) {
        let order = FunctionOrder::scan(function);
        renumber_function_inner(function, ranges, self, order);
    }
}

// Pruning never changes block or instruction IDs. Collect their bounds
// and density in the liveness walk so compaction can renumber immediately.
#[derive(Default)]
struct IdOrder {
    count: usize,
    limit: usize,
    displaced: bool,
}

impl IdOrder {
    fn observe(&mut self, id: u32) {
        let index = id as usize;
        self.displaced |= index != self.count;
        self.count += 1;
        self.limit = self.limit.max(index + 1);
    }
}

#[derive(Default)]
struct FunctionOrder {
    blocks: IdOrder,
    instructions: IdOrder,
}

impl FunctionOrder {
    fn scan(function: &SelectedFunction) -> Self {
        let mut order = Self::default();
        for block in &function.blocks {
            order.blocks.observe(block.id.0);
            for instruction in block_instructions(block) {
                order.instructions.observe(instruction.id.0);
            }
        }
        order
    }
}

fn prune_dead_metadata_inner(
    function: &mut SelectedFunction,
    register_flags: Option<&mut Vec<bool>>,
    ranges: Option<&mut SelectedValueRanges>,
    scratch: &mut CompactionScratch,
) -> FunctionOrder {
    let mut order = FunctionOrder::default();
    let live_blocks = &mut scratch.live_blocks;
    live_blocks.reset(function.blocks.len());
    let (max_vreg_id, has_spill_address) = scan_vreg_limits(&function.virtual_registers);
    let live_vregs = &mut scratch.live_vregs;
    live_vregs.reset(max_vreg_id);
    let is_prunable_slot = |slot: LocalStorageSlotId| {
        matches!(
            slot,
            LocalStorageSlotId::Structural { .. }
                | LocalStorageSlotId::StructuralParameter { .. }
                | LocalStorageSlotId::StructuralBlockParameter { .. }
                | LocalStorageSlotId::EdgeSnapshot { .. }
                | LocalStorageSlotId::Inlined { .. }
        )
    };
    let prunable_slots = &mut scratch.prunable_slots;
    let has_prunable_slots =
        prunable_slots.prepare(&function.local_storage_slots, is_prunable_slot);
    let has_outgoing_slots = !function.outgoing_arguments.is_empty();
    let live_outgoing_slots = &mut scratch.live_outgoing_slots;
    live_outgoing_slots.clear();
    let live_non_tail_insts = &mut scratch.live_non_tail_insts;
    live_non_tail_insts.reset(if has_outgoing_slots {
        function
            .calls
            .iter()
            .map(|call| call.instruction.0 as usize + 1)
            .chain(
                function
                    .normalized_foreign_calls
                    .iter()
                    .map(|call| call.instruction.0 as usize + 1),
            )
            .max()
            .unwrap_or(0)
    } else {
        0
    });

    for block in &function.blocks {
        live_blocks.insert(block.id.0);
        order.blocks.observe(block.id.0);
        for inst in block_instructions(block) {
            order.instructions.observe(inst.id.0);
            for operand in &inst.operands {
                live_vregs.insert(operand.virtual_register.0);
            }
            if has_prunable_slots
                && let Some(slot) = inst.kind.local_slot()
                && is_prunable_slot(slot)
            {
                prunable_slots.mark_live(slot);
            }
            if has_outgoing_slots {
                if let Some(crate::InstructionSlotRef::Frame(crate::FrameSlotAccess {
                    slot: crate::FrameStorageSlotId::Outgoing(outgoing),
                    ..
                })) = inst.kind.slot_ref()
                    && live_outgoing_slots.last() != Some(&outgoing)
                {
                    live_outgoing_slots.push(outgoing);
                }
                if !matches!(inst.kind, crate::SelectedInstructionKind::TailCall { .. }) {
                    live_non_tail_insts.insert(inst.id.0);
                }
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |_, register| {
                live_vregs.insert(register.0);
            });
            if has_prunable_slots {
                for sb in &succ.structural_bindings {
                    match sb.transport {
                        crate::SelectedStructuralTransport::Address {
                            base, destination, ..
                        }
                        | crate::SelectedStructuralTransport::ScalarReference {
                            base,
                            destination,
                            ..
                        } => {
                            if is_prunable_slot(destination) {
                                prunable_slots.mark_live(destination);
                            }
                            if let crate::SelectedAddressBase::Local(slot) = base
                                && is_prunable_slot(slot)
                            {
                                prunable_slots.mark_live(slot);
                            }
                        }
                        crate::SelectedStructuralTransport::WholeValue { destination, .. } => {
                            if is_prunable_slot(destination) {
                                prunable_slots.mark_live(destination);
                            }
                        }
                        crate::SelectedStructuralTransport::Unused => {}
                    }
                }
                if let Some(case) = &succ.structural_case
                    && let SelectedCaseDispatchSource::Local { slot } = case.source
                    && is_prunable_slot(slot)
                {
                    prunable_slots.mark_live(slot);
                }
            }
        }
    }

    if has_prunable_slots {
        for access in &function.memory_accesses {
            if let SelectedMemoryAccessRole::ReadLocal { slot }
            | SelectedMemoryAccessRole::WriteLocal { slot }
            | SelectedMemoryAccessRole::AddressLocal { slot } = access.role
                && is_prunable_slot(slot)
            {
                prunable_slots.mark_live(slot);
            }
        }
        function
            .local_storage_slots
            .retain(|slot| !is_prunable_slot(slot.id) || prunable_slots.is_live(slot.id));
    }

    // Drop outgoing argument slots whose call and writes were eliminated (for example
    // when branch folding and unreachable-block pruning delete the only call site);
    // frame layout rejects outgoing slots in a function with no surviving non-tail call.
    if has_outgoing_slots {
        for access in &function.memory_accesses {
            if let SelectedMemoryAccessRole::WriteOutgoing { slot }
            | SelectedMemoryAccessRole::AddressOutgoing { slot } = access.role
            {
                live_outgoing_slots.push(slot);
            }
        }
        let live_non_tail_sites = &mut scratch.live_non_tail_sites;
        live_non_tail_sites.clear();
        for call in &function.calls {
            if !live_non_tail_insts.contains(call.instruction.0) {
                continue;
            }
            let site = match call.owner {
                target_vocabulary::CallSiteOwner::Operation(operation)
                | target_vocabulary::CallSiteOwner::Installation { operation, .. } => {
                    semantic_vocabulary::InvocationSite::Operation(operation)
                }
                target_vocabulary::CallSiteOwner::InvokeNoNormal(edge) => {
                    semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
                }
                target_vocabulary::CallSiteOwner::ExternalCompletion(edge) => {
                    semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
                }
                target_vocabulary::CallSiteOwner::CleanupAction {
                    edge,
                    action_ordinal,
                } => semantic_vocabulary::InvocationSite::Cleanup {
                    edge,
                    action_ordinal,
                },
            };
            live_non_tail_sites.push(site);
        }
        for foreign in &function.normalized_foreign_calls {
            if live_non_tail_insts.contains(foreign.instruction.0) {
                live_non_tail_sites.push(foreign.invocation_site);
            }
        }
        let sorted_slots = sort_dedup_if_large(live_outgoing_slots);
        let sorted_sites = sort_dedup_if_large(live_non_tail_sites);
        function.outgoing_arguments.retain(|slot| {
            contains_small_or_sorted(live_outgoing_slots, sorted_slots, &slot.id)
                || contains_small_or_sorted(
                    live_non_tail_sites,
                    sorted_sites,
                    &slot.id.invocation_site,
                )
        });
    }

    // Also retain any register referenced by a surviving SpillAddress origin.
    if has_spill_address {
        include_spill_address_targets(
            &function.virtual_registers,
            live_vregs,
            &mut scratch.extra_vregs,
        );
    }

    // Retain every live virtual register even if a pass left its origin
    // dangling so invariant verification diagnoses `DanglingVirtualRegisterOrigin`
    // rather than silently dropping a live declaration or panicking on remap.
    // Drop unreferenced `BlockParameter` entries whose owning block was removed
    // so `renumber_function` never panics on unreachable parameter tombstones.
    let mut registers = IdOrder::default();
    let mut can_compact_in_place = true;
    function.virtual_registers.retain(|reg| {
        let keep = match reg.origin {
            VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. } => true,
            VirtualRegisterOrigin::BlockParameter { block, .. } => {
                live_blocks.contains(block.0) || live_vregs.contains(reg.id.0)
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. }
            | VirtualRegisterOrigin::InstructionResult { .. } => live_vregs.contains(reg.id.0),
        };
        if keep {
            can_compact_in_place &= reg.id.0 as usize >= registers.count;
            registers.observe(reg.id.0);
        }
        keep
    });
    let kept_len = registers.count;
    let all_identity = !registers.displaced;

    if let Some(flags) = register_flags {
        // When every surviving register's old ID is at or after its new dense
        // position, reading `flags[old_id]` while writing `flags[idx]` left to
        // right never overwrites an unread entry, so we compact in place.
        if can_compact_in_place {
            if !all_identity || flags.len() != kept_len {
                if flags.len() < kept_len {
                    flags.resize(kept_len, false);
                }
                for (register_index, register) in function.virtual_registers.iter().enumerate() {
                    flags[register_index] =
                        flags.get(register.id.0 as usize).copied().unwrap_or(false);
                }
                flags.truncate(kept_len);
            }
        } else {
            let remapped: Vec<bool> = function
                .virtual_registers
                .iter()
                .map(|register| flags.get(register.id.0 as usize).copied().unwrap_or(false))
                .collect();
            *flags = remapped;
        }
    }

    // Renumber virtual registers densely to 0..len so `ids_are_positions()` holds.
    if all_identity {
        // Even identity numbering can have lost a suffix.
        function
            .payloads
            .remap_secret_registers(|old| ((old.0 as usize) < kept_len).then_some(old));
        if let Some(ranges) = ranges {
            ranges.remap_registers(|old| ((old.0 as usize) < kept_len).then_some(old));
        }
        return order;
    }
    let vreg_numbers = &mut scratch.vreg_numbers;
    vreg_numbers.reset(registers.limit);
    for (register_index, reg) in function.virtual_registers.iter_mut().enumerate() {
        let new_raw = register_index as u32;
        vreg_numbers.assign(reg.id.0, new_raw);
        reg.id = VirtualRegisterId(new_raw);
    }
    function
        .payloads
        .remap_secret_registers(|old| vreg_numbers.lookup(old.0).map(VirtualRegisterId));
    if let Some(ranges) = ranges {
        ranges.remap_registers(|old| vreg_numbers.lookup(old.0).map(VirtualRegisterId));
    }
    let remap_vreg = |old: VirtualRegisterId| VirtualRegisterId(vreg_numbers.get(old.0));
    if has_spill_address {
        for reg in &mut function.virtual_registers {
            if let VirtualRegisterOrigin::SpillAddress { register, .. } = &mut reg.origin {
                *register = remap_vreg(*register);
            }
        }
    }
    for block in &mut function.blocks {
        for inst in &mut block.instructions {
            for operand in &mut inst.operands {
                operand.virtual_register = remap_vreg(operand.virtual_register);
            }
        }
        let term = terminator_instruction_mut(&mut block.terminator);
        for operand in &mut term.operands {
            operand.virtual_register = remap_vreg(operand.virtual_register);
        }
        for succ in terminator_successors_mut(&mut block.terminator) {
            for binding in &mut succ.bindings {
                if let crate::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = &mut binding.transport
                {
                    *argument = remap_vreg(*argument);
                    *parameter = remap_vreg(*parameter);
                }
            }
            for sb in &mut succ.structural_bindings {
                match &mut sb.transport {
                    crate::SelectedStructuralTransport::Address {
                        base: crate::SelectedAddressBase::Register(register),
                        ..
                    }
                    | crate::SelectedStructuralTransport::ScalarReference {
                        base: crate::SelectedAddressBase::Register(register),
                        ..
                    }
                    | crate::SelectedStructuralTransport::WholeValue {
                        argument: register, ..
                    } => {
                        *register = remap_vreg(*register);
                    }
                    crate::SelectedStructuralTransport::Unused
                    | crate::SelectedStructuralTransport::ScalarReference { .. }
                    | crate::SelectedStructuralTransport::Address { .. } => {}
                }
            }
            if let Some(case) = &mut succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = &mut case.source {
                    *pointer = remap_vreg(*pointer);
                }
                for payload in &mut case.payloads {
                    match &mut payload.transport {
                        SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                            *parameter = remap_vreg(*parameter);
                        }
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            *argument = remap_vreg(*argument);
                            *parameter = remap_vreg(*parameter);
                        }
                        SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
    }
    order
}

/// A block's instructions followed by its terminator instruction.
pub fn block_instructions(block: &SelectedBlock) -> impl Iterator<Item = &SelectedInstruction> {
    block
        .instructions
        .iter()
        .chain(std::iter::once(terminator_instruction(&block.terminator)))
}

/// Where on a successor edge a register appears. A value binding reads its
/// `Argument` in this block and defines its `Parameter` in the successor.
/// `Structural` covers transport bases and whole-value arguments. `Case` covers
/// the borrowed dispatch pointer, payload arguments and unmaterialized payload
/// parameters; `CaseParameter` is a materialized payload's parameter.
#[derive(Clone, Copy)]
pub enum EdgeRegister {
    Argument,
    Parameter,
    Structural,
    Case,
    CaseParameter,
}

/// Visit every virtual register a successor edge names. Each pass filters
/// the roles it needs instead of walking the edge itself.
pub fn successor_registers(
    succ: &crate::SelectedSuccessor,
    mut visit: impl FnMut(EdgeRegister, VirtualRegisterId),
) {
    for binding in &succ.bindings {
        if let crate::SelectedValueTransport::Registers {
            argument,
            parameter,
        } = binding.transport
        {
            visit(EdgeRegister::Argument, argument);
            visit(EdgeRegister::Parameter, parameter);
        }
    }
    for sb in &succ.structural_bindings {
        match sb.transport {
            crate::SelectedStructuralTransport::Address {
                base: crate::SelectedAddressBase::Register(register),
                ..
            }
            | crate::SelectedStructuralTransport::ScalarReference {
                base: crate::SelectedAddressBase::Register(register),
                ..
            }
            | crate::SelectedStructuralTransport::WholeValue {
                argument: register, ..
            } => visit(EdgeRegister::Structural, register),
            crate::SelectedStructuralTransport::Unused
            | crate::SelectedStructuralTransport::ScalarReference { .. }
            | crate::SelectedStructuralTransport::Address { .. } => {}
        }
    }
    if let Some(case) = &succ.structural_case {
        if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
            visit(EdgeRegister::Case, pointer);
        }
        for payload in &case.payloads {
            match payload.transport {
                SelectedCasePayloadTransport::Registers {
                    argument,
                    parameter,
                } => {
                    visit(EdgeRegister::Case, argument);
                    visit(EdgeRegister::CaseParameter, parameter);
                }
                SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                    visit(EdgeRegister::Case, parameter)
                }
                SelectedCasePayloadTransport::Unused => {}
            }
        }
    }
}

pub fn renumber_function(function: &mut SelectedFunction) {
    let mut scratch = CompactionScratch::default();
    renumber_function_with_scratch(function, &mut scratch);
}

pub fn renumber_function_with_scratch(
    function: &mut SelectedFunction,
    scratch: &mut CompactionScratch,
) {
    scratch.renumber(function, None);
}

fn renumber_function_inner(
    function: &mut SelectedFunction,
    mut ranges: Option<&mut SelectedValueRanges>,
    scratch: &mut CompactionScratch,
    order: FunctionOrder,
) {
    let blocks_dense = !order.blocks.displaced;
    let insts_dense = !order.instructions.displaced;
    if blocks_dense
        && let Some(ranges) = ranges.as_deref_mut()
        && ranges
            .block_count()
            .is_some_and(|count| count != function.blocks.len())
    {
        let count = function.blocks.len();
        ranges.remap_blocks(
            count,
            |old| ((old.0 as usize) < count).then_some(old),
            |_| false,
        );
    }
    if blocks_dense && insts_dense {
        debug_assert!(function.ids_are_positions());
        return;
    }

    let block_numbers = if !blocks_dense {
        scratch.block_numbers.reset(order.blocks.limit);
        for (block_index, block) in function.blocks.iter().enumerate() {
            scratch.block_numbers.assign(block.id.0, block_index as u32);
        }
        Some(&scratch.block_numbers)
    } else {
        None
    };
    if let Some(numbers) = block_numbers {
        if let Some(ranges) = ranges {
            ranges.remap_blocks(
                function.blocks.len(),
                |old| numbers.lookup(old.0).map(SelectedBlockId),
                |_| false,
            );
        }
        function.entry_block = SelectedBlockId(numbers.get(function.entry_block.0));
    }

    let instruction_numbers = if !insts_dense {
        scratch.instruction_numbers.reset(order.instructions.limit);
        Some(&mut scratch.instruction_numbers)
    } else {
        None
    };
    let mut next_inst_id = 0u32;

    if let Some(numbers) = instruction_numbers {
        for (block_index, block) in function.blocks.iter_mut().enumerate() {
            if let Some(block_map) = block_numbers {
                block.id = SelectedBlockId(block_index as u32);
                for succ in terminator_successors_mut(&mut block.terminator) {
                    succ.block = SelectedBlockId(block_map.get(succ.block.0));
                }
            }
            for inst in &mut block.instructions {
                numbers.assign(inst.id.0, next_inst_id);
                inst.id = SelectedInstructionId(next_inst_id);
                next_inst_id += 1;
            }
            let term_instruction = terminator_instruction_mut(&mut block.terminator);
            numbers.assign(term_instruction.id.0, next_inst_id);
            term_instruction.id = SelectedInstructionId(next_inst_id);
            next_inst_id += 1;
        }
    } else if let Some(block_map) = block_numbers {
        for (block_index, block) in function.blocks.iter_mut().enumerate() {
            block.id = SelectedBlockId(block_index as u32);
            for succ in terminator_successors_mut(&mut block.terminator) {
                succ.block = SelectedBlockId(block_map.get(succ.block.0));
            }
        }
    }

    for reg in &mut function.virtual_registers {
        if let Some(instruction) = reg.origin.origin_instruction_mut() {
            if !insts_dense {
                *instruction =
                    SelectedInstructionId(scratch.instruction_numbers.get(instruction.0));
            }
        } else if let VirtualRegisterOrigin::BlockParameter { block, .. } = &mut reg.origin
            && let Some(numbers) = block_numbers
        {
            *block = SelectedBlockId(numbers.get(block.0));
        }
    }

    if !insts_dense {
        let numbers = &scratch.instruction_numbers;
        for call in &mut function.calls {
            call.instruction = SelectedInstructionId(numbers.get(call.instruction.0));
        }
        for foreign in &mut function.normalized_foreign_calls {
            for id in std::iter::once(&mut foreign.instruction)
                .chain(foreign.transport.instructions_mut())
            {
                *id = SelectedInstructionId(numbers.get(id.0));
            }
        }
        for access in &mut function.memory_accesses {
            access.instruction = SelectedInstructionId(numbers.get(access.instruction.0));
        }
    }
    if let Some(numbers) = block_numbers {
        for settlement in &mut function.boundary_settlements {
            settlement.block = SelectedBlockId(numbers.get(settlement.block.0));
        }
    }

    debug_assert!(function.ids_are_positions());
}

fn scan_vreg_limits(virtual_registers: &[VirtualRegister]) -> (usize, bool) {
    let (max_vreg_id, has_spill_address, _) = scan_vreg_limits_and_origins(virtual_registers);
    (max_vreg_id, has_spill_address)
}

fn scan_vreg_limits_and_origins(virtual_registers: &[VirtualRegister]) -> (usize, bool, usize) {
    let mut max_vreg_id = 0usize;
    let mut has_spill_address = false;
    let mut max_origin_inst = 0usize;
    for register in virtual_registers {
        max_vreg_id = max_vreg_id.max(register.id.0 as usize + 1);
        if matches!(register.origin, VirtualRegisterOrigin::SpillAddress { .. }) {
            has_spill_address = true;
        }
        if let Some(instruction) = register.origin.origin_instruction() {
            max_origin_inst = max_origin_inst.max(instruction.0 as usize + 1);
        }
    }
    (max_vreg_id, has_spill_address, max_origin_inst)
}

fn include_spill_address_targets(
    virtual_registers: &[VirtualRegister],
    set: &mut DenseIdSet,
    extra_vregs: &mut Vec<u32>,
) {
    extra_vregs.clear();
    for register in virtual_registers {
        if let VirtualRegisterOrigin::SpillAddress {
            register: target, ..
        } = register.origin
            && set.contains(register.id.0)
        {
            extra_vregs.push(target.0);
        }
    }
    for &target in extra_vregs.iter() {
        set.insert(target);
    }
}

fn sort_dedup_if_large<T: Ord>(items: &mut Vec<T>) -> bool {
    if items.len() <= 8 {
        return false;
    }
    if !items.windows(2).all(|pair| pair[0] < pair[1]) {
        if !items.is_sorted() {
            items.sort_unstable();
        }
        items.dedup();
    }
    true
}

fn contains_small_or_sorted<T: Ord>(items: &[T], sorted: bool, needle: &T) -> bool {
    if sorted {
        items.binary_search(needle).is_ok()
    } else {
        items.contains(needle)
    }
}

/// Compact bitset for dense `u32` instruction, block, and virtual-register ids.
/// Uses an inline `[u64; 4]` (256 bits) to avoid heap allocations for typical
/// functions, promoting seamlessly to `Heap(Vec<u64>)` for larger id ranges.
#[derive(Debug, Clone)]
enum DenseIdSet {
    Inline([u64; 4]),
    Heap(Vec<u64>),
}

impl Default for DenseIdSet {
    fn default() -> Self {
        Self::Inline([0; Self::INLINE_WORDS])
    }
}

impl DenseIdSet {
    const INLINE_WORDS: usize = 4;

    #[cfg(test)]
    fn with_capacity(id_limit: usize) -> Self {
        if id_limit <= Self::INLINE_WORDS * 64 {
            Self::Inline([0; Self::INLINE_WORDS])
        } else {
            Self::Heap(vec![0; id_limit.div_ceil(64)])
        }
    }

    fn reset(&mut self, id_limit: usize) {
        let needed_words = id_limit.div_ceil(64);
        match self {
            Self::Inline(words) => {
                if needed_words <= Self::INLINE_WORDS {
                    *words = [0; Self::INLINE_WORDS];
                } else {
                    *self = Self::Heap(vec![0; needed_words]);
                }
            }
            Self::Heap(words) => {
                words.clear();
                words.resize(needed_words, 0);
            }
        }
    }

    #[inline]
    fn insert(&mut self, id: u32) {
        let index = id as usize;
        let word = index >> 6;
        let bit = 1u64 << (index & 63);
        match self {
            Self::Inline(words) => {
                if word < Self::INLINE_WORDS {
                    words[word] |= bit;
                } else {
                    let mut heap = vec![0u64; word + 1];
                    heap[..Self::INLINE_WORDS].copy_from_slice(words);
                    heap[word] |= bit;
                    *self = Self::Heap(heap);
                }
            }
            Self::Heap(words) => {
                if word >= words.len() {
                    words.resize(word + 1, 0);
                }
                words[word] |= bit;
            }
        }
    }

    #[inline]
    fn contains(&self, id: u32) -> bool {
        let index = id as usize;
        let word = index >> 6;
        let bit = 1u64 << (index & 63);
        match self {
            Self::Inline(words) => word < Self::INLINE_WORDS && (words[word] & bit) != 0,
            Self::Heap(words) => words.get(word).is_some_and(|bits| (bits & bit) != 0),
        }
    }
}

/// New numbers for old block, instruction, or virtual-register ids, indexed by
/// the old id. Uses inline storage for small functions (`<= 64` ids) to avoid
/// heap allocations, falling back to `Heap(Vec<u32>)` for larger id spans.
/// A reference to an id the function no longer defines is a broken function,
/// so `get` panics on it as the map lookup it replaces did.
enum DenseRenumbering {
    Inline {
        slots: [u32; 64], // Indexed by old ID; `ABSENT` marks undefined slots.
        len: usize,       // Active prefix of `slots` (`<= INLINE_CAP`).
    },
    Heap(Vec<u32>), // Indexed by old ID for functions with > 64 IDs; `ABSENT` marks undefined slots.
}

impl Default for DenseRenumbering {
    fn default() -> Self {
        Self::Inline {
            slots: [Self::ABSENT; Self::INLINE_CAP],
            len: 0,
        }
    }
}

impl DenseRenumbering {
    const ABSENT: u32 = u32::MAX;
    const INLINE_CAP: usize = 64;

    #[cfg(test)]
    fn with_limit(length: usize) -> Self {
        if length <= Self::INLINE_CAP {
            Self::Inline {
                slots: [Self::ABSENT; Self::INLINE_CAP],
                len: length,
            }
        } else {
            Self::Heap(vec![Self::ABSENT; length])
        }
    }

    #[cfg(test)]
    fn sized(old_ids: impl Iterator<Item = u32>) -> Self {
        let length = old_ids.max().map_or(0, |largest| largest as usize + 1);
        Self::with_limit(length)
    }

    fn reset(&mut self, length: usize) {
        match self {
            Self::Inline { slots, len } => {
                if length <= Self::INLINE_CAP {
                    slots[..length].fill(Self::ABSENT);
                    *len = length;
                } else {
                    *self = Self::Heap(vec![Self::ABSENT; length]);
                }
            }
            Self::Heap(slots) => {
                slots.clear();
                slots.resize(length, Self::ABSENT);
            }
        }
    }

    #[inline]
    fn assign(&mut self, old: u32, new: u32) {
        debug_assert_ne!(new, Self::ABSENT);
        match self {
            Self::Inline { slots, .. } => slots[old as usize] = new,
            Self::Heap(slots) => slots[old as usize] = new,
        }
    }

    #[inline]
    fn lookup(&self, old: u32) -> Option<u32> {
        let slot_index = old as usize;
        let mapped = match self {
            Self::Inline { slots, len } => {
                if slot_index < *len {
                    slots[slot_index]
                } else {
                    Self::ABSENT
                }
            }
            Self::Heap(slots) => slots.get(slot_index).copied().unwrap_or(Self::ABSENT),
        };
        (mapped != Self::ABSENT).then_some(mapped)
    }

    #[inline]
    fn get(&self, old: u32) -> u32 {
        self.lookup(old)
            .expect("renumbering reaches an id the function defines")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedOperand, SelectedTerminator, VirtualRegister,
    };
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use semantic_vocabulary::{BlockId, EdgeId, MachineId};
    use std::sync::Arc;
    use target_vocabulary::TerminalPsiProvenance;

    fn test_operand(
        operand: u16,
        virtual_register: VirtualRegisterId,
        class: RegisterClassId,
    ) -> SelectedOperand {
        SelectedOperand {
            operand,
            virtual_register,
            access: RegisterOperandAccess::Use,
            class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }

    fn test_vreg(
        id: u32,
        scalar_type: semantic_vocabulary::ScalarType,
        class: RegisterClassId,
        origin: VirtualRegisterOrigin,
    ) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type,
            class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    fn test_outgoing_slot(op_id: u64) -> crate::SelectedOutgoingArgumentSlot {
        crate::SelectedOutgoingArgumentSlot {
            id: crate::OutgoingArgumentSlotId {
                invocation_site: semantic_vocabulary::InvocationSite::Operation(
                    semantic_vocabulary::OperationId::new(op_id).unwrap(),
                ),
                argument_index: 0,
                role: crate::OutgoingArgumentSlotRole::Argument,
            },
            abi_stack_byte_offset: 0,
            byte_size: 8,
            alignment: 8,
        }
    }

    fn sample_instruction(id: u32, vreg: Option<VirtualRegisterId>) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: if vreg.is_some() {
                SelectedInstructionKind::CopyI64
            } else {
                SelectedInstructionKind::ReturnUnit
            },
            constraint: RegisterConstraintKey::instruction(1),
            operands: vreg
                .map(|virtual_register| test_operand(0, virtual_register, RegisterClassId(0)))
                .into_iter()
                .collect(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn sample_function(block_id: u32, instruction_id: u32, term_id: u32) -> SelectedFunction {
        let block = SelectedBlock {
            id: SelectedBlockId(block_id),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![sample_instruction(
                instruction_id,
                Some(VirtualRegisterId(0)),
            )],
            terminator: SelectedTerminator::Return {
                instruction: sample_instruction(term_id, None),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        };
        let contracts = SelectedFunctionContracts {
            payloads: Default::default(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![test_vreg(
                0,
                semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
                RegisterClassId(0),
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(instruction_id),
                    operand: 0,
                },
            )],
        };
        SelectedFunction {
            contracts: Arc::new(contracts),
            entry_block: SelectedBlockId(block_id),
            blocks: SelectedBlocks::from(vec![block]),
        }
    }

    #[test]
    fn renumber_function_handles_all_four_block_and_instruction_density_regimes() {
        // 1. Both dense -> zero-work no-op preserving Arc storage
        let mut both_dense = sample_function(0, 0, 1);
        let before = both_dense.clone();
        renumber_function(&mut both_dense);
        assert!(both_dense.blocks.shares_block_storage(&before.blocks, 0));
        assert!(Arc::ptr_eq(&both_dense.contracts, &before.contracts));

        // 2. Blocks dense, instructions sparse
        let mut sparse_insts = sample_function(0, 10, 20);
        renumber_function(&mut sparse_insts);
        assert_eq!(sparse_insts.entry_block, SelectedBlockId(0));
        assert_eq!(
            sparse_insts.blocks[0].instructions[0].id,
            SelectedInstructionId(0)
        );
        assert_eq!(
            terminator_instruction(&sparse_insts.blocks[0].terminator).id,
            SelectedInstructionId(1)
        );
        assert_eq!(
            sparse_insts.virtual_registers[0].origin,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            }
        );

        // 3. Blocks sparse, instructions dense
        let mut sparse_blocks = sample_function(7, 0, 1);
        renumber_function(&mut sparse_blocks);
        assert_eq!(sparse_blocks.entry_block, SelectedBlockId(0));
        assert_eq!(sparse_blocks.blocks[0].id, SelectedBlockId(0));
        assert_eq!(
            sparse_blocks.blocks[0].instructions[0].id,
            SelectedInstructionId(0)
        );

        // 4. Both sparse + prune_dead_metadata dense fast path
        let mut both_sparse = sample_function(5, 11, 22);
        renumber_function(&mut both_sparse);
        prune_dead_metadata(&mut both_sparse);
        assert!(both_sparse.ids_are_positions());
        assert_eq!(both_sparse.virtual_registers.len(), 1);
    }

    #[test]
    fn compaction_projects_both_domains_and_drops_even_trailing_tombstones() {
        use operation_evidence::value_ranges::ValueRange;
        for live in [0u32, 1] {
            let mut function = sample_function(live, 4, 5);
            let mut dead = function.virtual_registers[0].clone();
            dead.id = VirtualRegisterId(1 - live);
            function.virtual_registers[0].id = VirtualRegisterId(live);
            function.virtual_registers.push(dead);
            function.blocks[0].instructions[0].operands[0].virtual_register =
                VirtualRegisterId(live);
            let base = ValueRange::new(0, 1).unwrap();
            let exact = ValueRange::new(1, 1).unwrap();
            let mut ranges = SelectedValueRanges {
                register_ranges: Arc::from([
                    (VirtualRegisterId(0), base),
                    (VirtualRegisterId(1), base),
                ]),
                block_offsets: Arc::from([0, 1, 2]),
                block_entries: Arc::from([
                    (VirtualRegisterId(0), exact),
                    (VirtualRegisterId(1), exact),
                ]),
            };
            compact_with_ranges(&mut function, Some(&mut ranges));
            crate::verify_selected_function_value_ranges(&function, &ranges).unwrap();
            assert_eq!(&*ranges.register_ranges, &[(VirtualRegisterId(0), base)]);
            assert_eq!(&*ranges.block_offsets, &[0, 1]);
            assert_eq!(
                ranges.range_at_block(VirtualRegisterId(0), SelectedBlockId(0)),
                Some(exact)
            );
        }
    }

    #[test]
    fn compaction_projects_scoped_orders_and_removes_orphaned_endpoints() {
        use crate::value_ranges::{SelectedValueOrder, ValueOrder};
        let mut function = sample_function(2, 4, 5);
        let mut right = function.virtual_registers[0].clone();
        right.id = VirtualRegisterId(2);
        let mut dead = right.clone();
        dead.id = VirtualRegisterId(1);
        function.virtual_registers.extend([dead, right]);
        function.blocks[0]
            .instructions
            .push(sample_instruction(7, Some(VirtualRegisterId(2))));
        let first = VirtualRegisterId(0);
        let second = VirtualRegisterId(1);
        let last = VirtualRegisterId(2);
        let original = SelectedBlockId(2);
        let entry = SelectedBlockId(0);
        let mut ranges = SelectedValueRanges {
            register_ranges: [].into(),
            block_offsets: [0, 0, 0, 0].into(),
            block_entries: [].into(),
        };
        ranges.set_order(SelectedValueOrder::from_entries([
            (original, first, last, ValueOrder::LESS),
            (original, first, second, ValueOrder::EQUAL),
            (entry, first, last, ValueOrder::EQUAL),
        ]));
        compact_with_ranges(&mut function, Some(&mut ranges));
        ranges.verify_for_function(&function).unwrap();
        assert_eq!(ranges.block_count(), Some(1));
        assert_eq!(
            ranges.order_at_block(first, second, entry),
            Some(ValueOrder::LESS)
        );
        assert_eq!(
            ranges.order_at_block(second, first, entry),
            Some(ValueOrder::LESS.reversed())
        );
        assert_eq!(ranges.order_at_block(first, last, original), None);
        ranges.remap_registers(|old| (old != first).then_some(old));
        assert!(ranges.is_empty());
    }

    #[test]
    fn dense_id_set_and_renumbering_handle_growth_and_lookups() {
        let mut set = DenseIdSet::with_capacity(8);
        set.insert(0);
        set.insert(130);
        assert!(set.contains(0) && set.contains(130));
        assert!(!set.contains(64) && !set.contains(500));

        let mut renum = DenseRenumbering::sized([5u32, 12].into_iter());
        renum.assign(5, 0);
        renum.assign(12, 1);
        assert_eq!((renum.get(5), renum.get(12)), (0, 1));
    }

    #[test]
    fn prune_dead_metadata_with_register_flags_remaps_surviving_flags() {
        let mut function = sample_function(0, 0, 1);
        let scalar_type = function.virtual_registers[0].scalar_type;
        let class = function.virtual_registers[0].class;
        let contracts = Arc::make_mut(&mut function.contracts);
        // Add a dead intermediate register at index 0 and move the live register to index 1.
        contracts.virtual_registers[0].id = VirtualRegisterId(1);
        contracts.virtual_registers.insert(
            0,
            test_vreg(
                0,
                scalar_type,
                class,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(99),
                    operand: 0,
                },
            ),
        );
        function.blocks[0].instructions[0].operands[0].virtual_register = VirtualRegisterId(1);

        let mut flags = vec![false, true];
        prune_dead_metadata_with_register_flags(&mut function, &mut flags);
        assert_eq!(function.virtual_registers.len(), 1);
        assert_eq!(function.virtual_registers[0].id, VirtualRegisterId(0));
        assert_eq!(flags, vec![true]);
    }

    #[test]
    fn prune_dead_metadata_preserves_live_dangling_origin_and_drops_dead_block_param() {
        let mut function = sample_function(0, 0, 1);
        let scalar_type = function.virtual_registers[0].scalar_type;
        let class = function.virtual_registers[0].class;
        let contracts = Arc::make_mut(&mut function.contracts);
        // Live entry-fixed AbiTransport register pointing to a deleted instruction (99),
        // plus an unreferenced dead block parameter pointing to a removed block (7),
        // plus a block parameter for surviving block 0.
        let mut live_dangling = test_vreg(
            0,
            scalar_type,
            class,
            VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(99),
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                byte_offset: 0,
            },
        );
        live_dangling.entry_fixed_view = Some(register_model::RegisterViewId(0));
        contracts.virtual_registers = vec![
            live_dangling,
            test_vreg(
                1,
                scalar_type,
                class,
                VirtualRegisterOrigin::BlockParameter {
                    source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
                    block: SelectedBlockId(7),
                    parameter_index: 0,
                },
            ),
            test_vreg(
                2,
                scalar_type,
                class,
                VirtualRegisterOrigin::BlockParameter {
                    source_value: semantic_vocabulary::ValueId::new(2).unwrap(),
                    block: SelectedBlockId(0),
                    parameter_index: 0,
                },
            ),
        ];

        // `prune_dead_metadata` must keep live vreg 0 (never silently dropping it or
        // panicking on remap), drop the unreferenced dead-block parameter (vreg 1),
        // and retain the live-block parameter (vreg 2 -> renumbered to 1).
        prune_dead_metadata(&mut function);
        assert_eq!(function.virtual_registers.len(), 2);
        assert_eq!(
            function.virtual_registers[0].origin,
            VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(99),
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                byte_offset: 0,
            }
        );
        assert_eq!(
            function.virtual_registers[1].origin,
            VirtualRegisterOrigin::BlockParameter {
                source_value: semantic_vocabulary::ValueId::new(2).unwrap(),
                block: SelectedBlockId(0),
                parameter_index: 0,
            }
        );

        // Invariant verification fails closed with `DanglingVirtualRegisterOrigin`
        // rather than `UndeclaredVirtualRegister`.
        let err = crate::verify_selected_function_invariants(&function).unwrap_err();
        assert!(
            matches!(
                err,
                crate::SelectedFunctionInvariantError::DanglingVirtualRegisterOrigin {
                    register: VirtualRegisterId(0),
                    origin_instruction: SelectedInstructionId(99),
                    ..
                }
            ),
            "expected DanglingVirtualRegisterOrigin, got {err:?}"
        );

        // Re-anchoring vreg 0 to the surviving instruction makes renumbering and
        // invariant verification succeed cleanly (proving the dead BlockParameter
        // for block 7 was dropped before renumbering).
        rebind_origin_instructions(
            &mut Arc::make_mut(&mut function.contracts).virtual_registers,
            &[(SelectedInstructionId(99), SelectedInstructionId(0))],
        );
        renumber_function(&mut function);
        crate::verify_selected_function_invariants(&function).unwrap();
    }

    #[test]
    fn origin_index_and_rebind_cover_all_instruction_anchored_variants() {
        let mut function = sample_function(0, 10, 20);
        let scalar_type = function.virtual_registers[0].scalar_type;
        let class = function.virtual_registers[0].class;
        let place = semantic_vocabulary::PlaceId::new(1).unwrap();
        let value = semantic_vocabulary::ValueId::new(1).unwrap();
        let mk_reg = |id: u32, origin| test_vreg(id, scalar_type, class, origin);
        let inst10 = SelectedInstructionId(10);
        let inst20 = SelectedInstructionId(20);
        Arc::make_mut(&mut function.contracts).virtual_registers = vec![
            mk_reg(
                0,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: inst10,
                    operand: 0,
                },
            ),
            mk_reg(
                1,
                VirtualRegisterOrigin::StructuralObservation {
                    instruction: inst10,
                    place,
                    byte_offset: 0,
                },
            ),
            mk_reg(
                2,
                VirtualRegisterOrigin::ScalarAbiAddress {
                    instruction: inst10,
                    source_value: value,
                },
            ),
            mk_reg(
                3,
                VirtualRegisterOrigin::SpillAddress {
                    instruction: inst10,
                    register: VirtualRegisterId(4),
                },
            ),
            mk_reg(
                4,
                VirtualRegisterOrigin::AbiTransport {
                    instruction: inst10,
                    place,
                    byte_offset: 8,
                },
            ),
            mk_reg(
                5,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: inst10,
                    source_value: value,
                },
            ),
            // Unreferenced tombstone anchored to inst 20 should be ignored by index.
            mk_reg(
                6,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: inst20,
                    source_value: value,
                },
            ),
        ];
        // Reference vregs 0, 1, 2, 3, 5 in inst 10 (vreg 4 is pulled in via SpillAddress vreg 3).
        function.blocks[0].instructions[0].operands = [0u32, 1, 2, 3, 5]
            .into_iter()
            .enumerate()
            .map(|(operand, vreg)| test_operand(operand as u16, VirtualRegisterId(vreg), class))
            .collect();

        let mut index = OriginInstructionIndex::from_function(&function);
        assert!(index.has_any(inst10));
        assert!(index.has_other(inst10, VirtualRegisterId(0)));
        assert!(!index.has_any(inst20));
        assert!(index.has_matching(inst10, |reg| reg == VirtualRegisterId(4)));

        // A new census must forget both the old head and the spill target.
        function.blocks[0].instructions[0].operands.truncate(1);
        index.rebuild_with(&function, |_, _| {});
        assert!(index.has_any(inst10));
        assert!(!index.has_other(inst10, VirtualRegisterId(0)));

        rebind_origin_instructions(
            &mut Arc::make_mut(&mut function.contracts).virtual_registers,
            &[(inst10, inst20)],
        );
        for reg in &function.virtual_registers[..6] {
            assert_eq!(reg.origin.origin_instruction(), Some(inst20));
        }
    }

    #[test]
    fn rebind_origin_instructions_large_sorted_and_unsorted_remaps() {
        let mut function = sample_function(0, 0, 1);
        let scalar_type = function.virtual_registers[0].scalar_type;
        let class = function.virtual_registers[0].class;
        let value = semantic_vocabulary::ValueId::new(1).unwrap();
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts.virtual_registers = (0u32..16)
            .map(|i| {
                test_vreg(
                    i,
                    scalar_type,
                    class,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(100 + i * 2),
                        source_value: value,
                    },
                )
            })
            .collect();

        // Pre-sorted >8 remaps (zero-copy binary-search path).
        let sorted_remaps: Vec<_> = (0u32..12)
            .map(|i| {
                (
                    SelectedInstructionId(100 + i * 2),
                    SelectedInstructionId(500 + i),
                )
            })
            .collect();
        rebind_origin_instructions(&mut contracts.virtual_registers, &sorted_remaps);
        for i in 0u32..12 {
            assert_eq!(
                contracts.virtual_registers[i as usize]
                    .origin
                    .origin_instruction(),
                Some(SelectedInstructionId(500 + i))
            );
        }
        for i in 12u32..16 {
            assert_eq!(
                contracts.virtual_registers[i as usize]
                    .origin
                    .origin_instruction(),
                Some(SelectedInstructionId(100 + i * 2))
            );
        }

        // Unsorted >8 remaps (sort-then-binary-search path).
        let mut unsorted_remaps: Vec<_> = (0u32..12)
            .map(|i| {
                (
                    SelectedInstructionId(500 + i),
                    SelectedInstructionId(900 + i),
                )
            })
            .collect();
        unsorted_remaps.reverse();
        rebind_origin_instructions(&mut contracts.virtual_registers, &unsorted_remaps);
        for i in 0u32..12 {
            assert_eq!(
                contracts.virtual_registers[i as usize]
                    .origin
                    .origin_instruction(),
                Some(SelectedInstructionId(900 + i))
            );
        }
    }

    #[test]
    fn prune_dead_metadata_with_register_flags_exceeds_64_and_handles_out_of_order_ids() {
        let mut function = sample_function(0, 0, 1);
        let scalar_type = function.virtual_registers[0].scalar_type;
        let class = function.virtual_registers[0].class;
        let value = semantic_vocabulary::ValueId::new(1).unwrap();
        let contracts = Arc::make_mut(&mut function.contracts);
        // 80 virtual registers (>64 single-word bitset); keep odd ids (40 survivors).
        contracts.virtual_registers = (0u32..80)
            .map(|id| {
                test_vreg(
                    id,
                    scalar_type,
                    class,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: value,
                    },
                )
            })
            .collect();
        function.blocks[0].instructions[0].operands = (0u32..80)
            .filter(|id| id % 2 == 1)
            .enumerate()
            .map(|(operand, id)| test_operand(operand as u16, VirtualRegisterId(id), class))
            .collect();
        let mut flags: Vec<bool> = (0u32..80).map(|id| (id % 6) == 1).collect();
        prune_dead_metadata_with_register_flags(&mut function, &mut flags);
        assert_eq!(function.virtual_registers.len(), 40);
        let expected: Vec<bool> = (0u32..80)
            .filter(|id| id % 2 == 1)
            .map(|id| (id % 6) == 1)
            .collect();
        assert_eq!(flags, expected);

        // Out-of-order register ids exercise the fallback remap path when id < idx.
        let contracts = Arc::make_mut(&mut function.contracts);
        contracts.virtual_registers[0].id = VirtualRegisterId(10);
        contracts.virtual_registers[10].id = VirtualRegisterId(0);
        let mut ooo_flags = vec![false; 40];
        ooo_flags[10] = true;
        ooo_flags[0] = false;
        prune_dead_metadata_with_register_flags(&mut function, &mut ooo_flags);
        assert_eq!(ooo_flags.len(), 40);
        assert!(ooo_flags[0]);
        assert!(!ooo_flags[10]);
    }

    #[test]
    fn inline_and_heap_dense_id_set_and_renumbering_modes() {
        // DenseIdSet inline (<= 256) and seamless promotion to heap on >= 256.
        let mut set = DenseIdSet::with_capacity(64);
        assert!(matches!(set, DenseIdSet::Inline(_)));
        for id in [0, 63, 255] {
            set.insert(id);
        }
        assert!(matches!(set, DenseIdSet::Inline(_)));
        assert!(set.contains(0) && set.contains(63) && set.contains(255));
        assert!(!set.contains(1) && !set.contains(256));

        set.insert(300);
        assert!(matches!(set, DenseIdSet::Heap(_)));
        assert!(set.contains(0) && set.contains(63) && set.contains(255) && set.contains(300));
        assert!(!set.contains(299) && !set.contains(512));

        let mut big_set = DenseIdSet::with_capacity(400);
        assert!(matches!(big_set, DenseIdSet::Heap(_)));
        big_set.insert(399);
        assert!(big_set.contains(399) && !big_set.contains(398));

        // DenseRenumbering inline (<= 64) and heap (> 64).
        let mut small_renum = DenseRenumbering::sized([0u32, 63u32].into_iter());
        assert!(matches!(small_renum, DenseRenumbering::Inline { .. }));
        small_renum.assign(0, 1);
        small_renum.assign(63, 0);
        assert_eq!((small_renum.get(0), small_renum.get(63)), (1, 0));

        let mut large_renum = DenseRenumbering::sized([10u32, 100u32].into_iter());
        assert!(matches!(large_renum, DenseRenumbering::Heap(_)));
        large_renum.assign(10, 0);
        large_renum.assign(100, 1);
        assert_eq!((large_renum.get(10), large_renum.get(100)), (0, 1));
    }

    #[test]
    fn prune_dead_metadata_drops_dead_outgoing_arguments_and_retains_live_ones() {
        let dead_slot = test_outgoing_slot(1);
        let live_slot = test_outgoing_slot(2);

        // Positive: dead outgoing slot with no surviving call or instruction is pruned.
        let mut dead_only = sample_function(0, 0, 1);
        Arc::make_mut(&mut dead_only.contracts)
            .outgoing_arguments
            .push(dead_slot.clone());
        prune_dead_metadata(&mut dead_only);
        assert!(
            dead_only.outgoing_arguments.is_empty(),
            "dead outgoing argument slot must be pruned when no call or reference survives"
        );

        // Negative twin: outgoing slot referenced by a live FrameAddress instruction is retained,
        // while a sibling dead outgoing slot is still pruned.
        let mut with_live_ref = sample_function(0, 0, 1);
        with_live_ref.blocks[0].instructions[0].kind = SelectedInstructionKind::FrameAddress {
            slot: crate::FrameStorageSlotId::Outgoing(live_slot.id).into(),
            byte_offset: 0,
        };
        let contracts = Arc::make_mut(&mut with_live_ref.contracts);
        contracts.outgoing_arguments.push(dead_slot);
        contracts.outgoing_arguments.push(live_slot.clone());
        prune_dead_metadata(&mut with_live_ref);
        assert_eq!(with_live_ref.outgoing_arguments.len(), 1);
        assert_eq!(with_live_ref.outgoing_arguments[0].id, live_slot.id);
    }

    #[test]
    fn dense_id_set_and_renumbering_shrink_reset_clears_stale_entries() {
        let mut set = DenseIdSet::default();
        set.reset(400);
        assert!(matches!(set, DenseIdSet::Heap(_)));
        set.insert(300);
        set.insert(5);
        assert!(set.contains(300) && set.contains(5));

        set.reset(64);
        assert!(!set.contains(300));
        assert!(!set.contains(5));
        set.insert(10);
        assert!(set.contains(10) && !set.contains(300));

        let mut renum = DenseRenumbering::default();
        renum.reset(128);
        assert!(matches!(renum, DenseRenumbering::Heap(_)));
        renum.assign(100, 7);
        renum.assign(10, 1);
        assert_eq!((renum.get(100), renum.get(10)), (7, 1));

        renum.reset(32);
        renum.assign(10, 2);
        assert_eq!(renum.get(10), 2);
        let stale_lookup = std::panic::catch_unwind(|| renum.get(100));
        assert!(
            stale_lookup.is_err(),
            "stale slot past shrunk length must not remain readable"
        );
    }
}
