// Support module for installation-admission::selected: resolves private 8-byte
// spill-slot reloads back to their unique dominating store instruction via a
// per-slot reaching-definition dataflow pass.

use selected_instructions::{
    BlockSlotEvent, LocalStorageSlotId, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind as Kind,
};

mod flow {
    use selected_instructions::SelectedInstructionId;

    // Flat 3-level lattice: `Unreachable` (bottom) < `Missing` / `Store(id)`
    // (incomparable) < `Different` (top), so any join of two distinct writers
    // or an uninitialized path collapses to `Different` and fails closed.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Writer {
        Unreachable,
        Missing,
        Store(SelectedInstructionId),
        Different,
    }
    impl Writer {
        fn merge(self, incoming: Self) -> Self {
            if self == incoming || incoming == Self::Unreachable {
                self
            } else if self == Self::Unreachable {
                incoming
            } else {
                Self::Different
            }
        }
    }
    pub fn entries(
        entry: usize,
        last: &[Option<SelectedInstructionId>],
        successor_offsets: &[usize],
        successor_targets: &[usize],
    ) -> Vec<Writer> {
        let mut entries = vec![Writer::Unreachable; last.len()];
        entries[entry] = Writer::Missing;
        let mut pending = std::collections::VecDeque::from([entry]);
        let mut queued = vec![false; entries.len()];
        queued[entry] = true;
        while let Some(block) = pending.pop_front() {
            queued[block] = false;
            let outgoing = last[block].map_or(entries[block], Writer::Store);
            let start = successor_offsets[block];
            let end = successor_offsets[block + 1];
            for &next in &successor_targets[start..end] {
                let merged = entries[next].merge(outgoing);
                if merged != entries[next] {
                    entries[next] = merged;
                    if !queued[next] {
                        queued[next] = true;
                        pending.push_back(next);
                    }
                }
            }
        }
        entries
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        const A: SelectedInstructionId = SelectedInstructionId(10);
        const B: SelectedInstructionId = SelectedInstructionId(20);

        fn csr(successors: &[Vec<usize>]) -> (Vec<usize>, Vec<usize>) {
            let mut offsets = Vec::with_capacity(successors.len() + 1);
            let mut targets = Vec::new();
            offsets.push(0);
            for edges in successors {
                targets.extend_from_slice(edges);
                offsets.push(targets.len());
            }
            (offsets, targets)
        }

        #[test]
        fn initialized_word_reaches_straight_line_and_loop_reads() {
            let (offsets, targets) = csr(&[vec![1], vec![2, 3], vec![1], vec![]]);
            let result = entries(0, &[Some(A), None, None, None], &offsets, &targets);
            assert_eq!(
                result,
                vec![
                    Writer::Missing,
                    Writer::Store(A),
                    Writer::Store(A),
                    Writer::Store(A)
                ]
            );
        }
        #[test]
        fn a_branch_without_initialization_does_not_inherit_its_sibling_store() {
            let (offsets, targets) = csr(&[vec![1, 2], vec![3], vec![3], vec![]]);
            let result = entries(0, &[None, Some(A), None, None], &offsets, &targets);
            assert_eq!(result[3], Writer::Different);
        }
        #[test]
        fn different_branch_writers_remain_distinct() {
            let (offsets, targets) = csr(&[vec![1, 2], vec![3], vec![3], vec![]]);
            let result = entries(0, &[None, Some(A), Some(B), None], &offsets, &targets);
            assert_eq!(result[3], Writer::Different);
        }
        #[test]
        fn a_backedge_store_does_not_initialize_the_first_iteration() {
            let (offsets, targets) = csr(&[vec![1], vec![2], vec![1]]);
            let result = entries(0, &[None, None, Some(A)], &offsets, &targets);
            assert_eq!(result[1], Writer::Different);
        }
        #[test]
        fn unreachable_stores_do_not_publish_values() {
            let (offsets, targets) = csr(&[vec![], vec![2], vec![]]);
            let result = entries(0, &[None, Some(A), None], &offsets, &targets);
            assert_eq!(result[1], Writer::Unreachable);
            assert_eq!(result[2], Writer::Unreachable);
        }
        #[test]
        fn reentered_definition_cannot_bypass_its_store_before_a_reload() {
            let (offsets, targets) = csr(&[vec![1], vec![2, 3], vec![1], vec![]]);
            let result = entries(0, &[None, None, Some(A), None], &offsets, &targets);
            assert_eq!(result[3], Writer::Different);
        }
    }
}

use flow::Writer;
struct Slot {
    valid: bool, // Cleared if the slot is not 8-byte aligned/sized, its address escapes or is redefined, or any access has incompatible operands.
    // Sparse `(block_index, instruction_position, instruction_id)` rows sorted
    // by `(block_index, instruction_position)`.
    stores: Vec<(usize, usize, SelectedInstructionId)>,
    entries: Option<Vec<Writer>>, // Lazily computed block-entry reaching-writer lattice on first `writer()` query.
}
pub struct SpillValues<'a> {
    function: &'a SelectedFunction,
    slots: Vec<Option<Slot>>, // Indexed by `VirtualRegisterId`; empty when the function has no spill slots (skipping CSR/instruction indexing).
    instructions: Vec<(SelectedInstructionId, usize, usize, &'a SelectedInstruction)>, // Sorted by ID for binary search in `writer()`.
    successor_offsets: Vec<usize>, // CSR block-successor offsets.
    successor_targets: Vec<usize>, // CSR block-successor targets.
}
impl<'a> SpillValues<'a> {
    pub fn new(function: &'a SelectedFunction) -> Result<Self, &'static str> {
        let has_spills = function
            .local_storage_slots
            .iter()
            .any(|home| matches!(home.id, LocalStorageSlotId::Spill { .. }));
        if !has_spills {
            let vreg_count = function.virtual_registers.len();
            let block_count = function.blocks.len();
            let mut prev_id: Option<SelectedInstructionId> = None;
            let mut unsorted_ids: Option<Vec<SelectedInstructionId>> = None;
            for (block_index, block) in function.blocks.iter().enumerate() {
                if block.id.0 as usize != block_index {
                    return Err("spill flow has noncanonical blocks");
                }
                for row in block.instructions.iter().chain(std::iter::once(
                    selected_instructions::terminator_instruction(&block.terminator),
                )) {
                    if let Some(ids) = &mut unsorted_ids {
                        ids.push(row.id);
                    } else if let Some(prev) = prev_id {
                        if row.id == prev {
                            return Err("spill flow has duplicate instruction identities");
                        }
                        if row.id < prev {
                            let mut ids = Vec::new();
                            for prior_block in function.blocks.iter().take(block_index) {
                                for prior in prior_block.instructions.iter().chain(std::iter::once(
                                    selected_instructions::terminator_instruction(
                                        &prior_block.terminator,
                                    ),
                                )) {
                                    ids.push(prior.id);
                                }
                            }
                            for prior in block.instructions.iter().chain(std::iter::once(
                                selected_instructions::terminator_instruction(&block.terminator),
                            )) {
                                ids.push(prior.id);
                                if std::ptr::eq(prior, row) {
                                    break;
                                }
                            }
                            unsorted_ids = Some(ids);
                        } else {
                            prev_id = Some(row.id);
                        }
                    } else {
                        prev_id = Some(row.id);
                    }
                    for operand in &row.operands {
                        if operand.access != register_model::RegisterOperandAccess::Use
                            && operand.virtual_register.0 as usize >= vreg_count
                        {
                            return Err("spill instruction defines a missing register");
                        }
                    }
                }
                for edge in selected_instructions::terminator_successors(&block.terminator) {
                    if edge.block.0 as usize >= block_count {
                        return Err("spill edge leaves its function");
                    }
                }
                let summary = function
                    .blocks
                    .block_slot_summary(block_index)
                    .ok_or("spill block has no access roster")?;
                for event in &summary.events {
                    if let BlockSlotEvent::FrameAddress {
                        slot: LocalStorageSlotId::Spill { .. },
                        register,
                    } = *event
                        && register.0 as usize >= vreg_count
                    {
                        return Err("spill address register is missing");
                    }
                }
            }
            if let Some(mut ids) = unsorted_ids {
                ids.sort_unstable();
                if ids.windows(2).any(|pair| pair[0] == pair[1]) {
                    return Err("spill flow has duplicate instruction identities");
                }
            }
            return Ok(Self {
                function,
                slots: Vec::new(),
                instructions: Vec::new(),
                successor_offsets: Vec::new(),
                successor_targets: Vec::new(),
            });
        }

        let mut slots: Vec<Option<Slot>> = (0..function.virtual_registers.len())
            .map(|_| None)
            .collect();
        for home in &function.local_storage_slots {
            let LocalStorageSlotId::Spill { register } = home.id else {
                continue;
            };
            let entry = slots
                .get_mut(register.0 as usize)
                .ok_or("spill slot names a missing register")?;
            if entry.is_some() {
                return Err("spill slot has multiple allocations");
            }
            *entry = Some(Slot {
                valid: home.byte_size == 8 && home.alignment >= 8,
                stores: Vec::new(),
                entries: None,
            });
        }
        let total_instructions: usize = function
            .blocks
            .iter()
            .map(|block| block.instructions.len() + 1)
            .sum();
        let mut instructions = Vec::with_capacity(total_instructions);
        let mut successor_offsets = Vec::with_capacity(function.blocks.len() + 1);
        successor_offsets.push(0);
        let mut successor_targets = Vec::with_capacity(function.blocks.len());
        let mut address_slots = vec![None; function.virtual_registers.len()];
        let mut definition_counts = vec![0usize; function.virtual_registers.len()];
        let mut non_load_bits: Vec<u64> = Vec::new();
        for (block_index, block) in function.blocks.iter().enumerate() {
            if block.id.0 as usize != block_index {
                return Err("spill flow has noncanonical blocks");
            }
            for (position, row) in block
                .instructions
                .iter()
                .chain(std::iter::once(
                    selected_instructions::terminator_instruction(&block.terminator),
                ))
                .enumerate()
            {
                instructions.push((row.id, block_index, position, row));
                for operand in &row.operands {
                    if operand.access != register_model::RegisterOperandAccess::Use {
                        let count = definition_counts
                            .get_mut(operand.virtual_register.0 as usize)
                            .ok_or("spill instruction defines a missing register")?;
                        *count += 1;
                    }
                }
                if let Kind::SaveFloatingControl { slot } | Kind::RestoreFloatingControl { slot } =
                    row.kind
                {
                    invalidate(&mut slots, slot);
                }
            }
            for edge in selected_instructions::terminator_successors(&block.terminator) {
                if edge.block.0 as usize >= function.blocks.len() {
                    return Err("spill edge leaves its function");
                }
                successor_targets.push(edge.block.0 as usize);
            }
            successor_offsets.push(successor_targets.len());
            let summary = function
                .blocks
                .block_slot_summary(block_index)
                .ok_or("spill block has no access roster")?;
            if let Some(&(last_word, _)) = summary.non_load_register_words().last() {
                let needed = last_word as usize + 1;
                if non_load_bits.len() < needed {
                    non_load_bits.resize(needed, 0);
                }
                for &(word, mask) in summary.non_load_register_words() {
                    non_load_bits[word as usize] |= mask;
                }
            }
            for event in &summary.events {
                match *event {
                    BlockSlotEvent::Invalidate { slot } => invalidate(&mut slots, slot),
                    BlockSlotEvent::Store {
                        slot: LocalStorageSlotId::Spill { register },
                        index,
                    } => {
                        if let Some(slot) =
                            slots.get_mut(register.0 as usize).and_then(Option::as_mut)
                        {
                            let row = block
                                .instructions
                                .get(index)
                                .ok_or("spill store is outside its block")?;
                            if row
                                .operands
                                .iter()
                                .filter(|operand| operand.operand == 0)
                                .count()
                                != 1
                                || row.operands.iter().any(|operand| {
                                    operand.access
                                        != if operand.operand == 0 {
                                            register_model::RegisterOperandAccess::Use
                                        } else {
                                            register_model::RegisterOperandAccess::Def
                                        }
                                })
                            {
                                slot.valid = false;
                            }
                            slot.stores.push((block_index, index, row.id));
                        }
                    }
                    BlockSlotEvent::Load {
                        slot: LocalStorageSlotId::Spill { register },
                        index,
                    } => {
                        if let Some(slot) =
                            slots.get_mut(register.0 as usize).and_then(Option::as_mut)
                        {
                            let row = block
                                .instructions
                                .get(index)
                                .ok_or("spill reload is outside its function")?;
                            if row.operands.len() != 1
                                || row.operands[0].operand != 0
                                || row.operands[0].access
                                    != register_model::RegisterOperandAccess::Def
                            {
                                slot.valid = false;
                            }
                        }
                    }
                    BlockSlotEvent::FrameAddress {
                        slot: LocalStorageSlotId::Spill { register: slot },
                        register,
                    } => {
                        let owner = address_slots
                            .get_mut(register.0 as usize)
                            .ok_or("spill address register is missing")?;
                        if let Some(prior) = owner.replace(slot) {
                            invalidate(&mut slots, LocalStorageSlotId::Spill { register: prior });
                            invalidate(&mut slots, LocalStorageSlotId::Spill { register: slot });
                        }
                    }
                    BlockSlotEvent::FrameAddress {
                        slot:
                            LocalStorageSlotId::InvocationResult { .. }
                            | LocalStorageSlotId::InvocationArgument { .. }
                            | LocalStorageSlotId::StructuralParameter { .. }
                            | LocalStorageSlotId::StructuralBlockParameter { .. }
                            | LocalStorageSlotId::Structural { .. }
                            | LocalStorageSlotId::StructuralCallArgument { .. }
                            | LocalStorageSlotId::EdgeSnapshot { .. }
                            | LocalStorageSlotId::Boundary { .. }
                            | LocalStorageSlotId::BoundaryResult { .. }
                            | LocalStorageSlotId::Inlined { .. }
                            | LocalStorageSlotId::WideScalar { .. }
                            | LocalStorageSlotId::WideScratch { .. },
                        ..
                    }
                    | BlockSlotEvent::Store { .. }
                    | BlockSlotEvent::Load { .. } => {}
                }
            }
        }
        for (register, owner) in address_slots.into_iter().enumerate() {
            let Some(slot) = owner else { continue };
            if definition_counts[register] != 1
                || non_load_bits
                    .get(register / 64)
                    .is_some_and(|bits| bits & (1u64 << (register % 64)) != 0)
            {
                invalidate(&mut slots, LocalStorageSlotId::Spill { register: slot });
            }
        }
        if instructions.len() > 1 {
            if !instructions.is_sorted_by_key(|row| row.0) {
                instructions.sort_unstable_by_key(|row| row.0);
            }
            if instructions.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err("spill flow has duplicate instruction identities");
            }
        }
        Ok(Self {
            function,
            slots,
            instructions,
            successor_offsets,
            successor_targets,
        })
    }
    pub fn writer(
        &mut self,
        load: SelectedInstructionId,
        home: LocalStorageSlotId,
    ) -> Result<&'a SelectedInstruction, &'static str> {
        let LocalStorageSlotId::Spill { register } = home else {
            return Err("word reload is not a private spill");
        };
        let (block, position, row) = if self.slots.is_empty() {
            let mut found = None;
            'find_load: for (block_index, block) in self.function.blocks.iter().enumerate() {
                for (position, row) in block
                    .instructions
                    .iter()
                    .chain(std::iter::once(
                        selected_instructions::terminator_instruction(&block.terminator),
                    ))
                    .enumerate()
                {
                    if row.id == load {
                        found = Some((block_index, position, row));
                        break 'find_load;
                    }
                }
            }
            found.ok_or("spill reload is outside its function")?
        } else {
            let at = self
                .instructions
                .binary_search_by_key(&load, |row| row.0)
                .map_err(|_| "spill reload is outside its function")?;
            let (_, block, position, row) = self.instructions[at];
            (block, position, row)
        };
        let is_valid_reload = row.kind == (Kind::Load64 { byte_offset: 0 })
            || row.kind
                == (Kind::Load64Frame {
                    slot: selected_instructions::FrameStorageSlotId::Local(home),
                    byte_offset: 0,
                });
        if !is_valid_reload {
            return Err("spill reload changes its width or offset");
        }
        let slot = self
            .slots
            .get_mut(register.0 as usize)
            .and_then(Option::as_mut)
            .filter(|slot| slot.valid)
            .ok_or("spill storage escapes or has incompatible accesses")?;
        let entry = self.function.entry_block.0 as usize;
        if entry >= self.function.blocks.len() {
            return Err("spill flow has no entry block");
        }
        if slot.stores.len() > 1 && !slot.stores.is_sorted_by_key(|&(b, p, _)| (b, p)) {
            slot.stores.sort_unstable_by_key(|&(b, p, _)| (b, p));
        }
        let entries = slot.entries.get_or_insert_with(|| {
            let mut last = vec![None; self.function.blocks.len()];
            for &(store_block, _, store_id) in &slot.stores {
                last[store_block] = Some(store_id);
            }
            flow::entries(
                entry,
                &last,
                &self.successor_offsets,
                &self.successor_targets,
            )
        });
        if entries[block] == Writer::Unreachable {
            return Err("spill reload is unreachable from function entry");
        }
        let before = slot.stores.partition_point(|&(store_block, store_pos, _)| {
            (store_block, store_pos) < (block, position)
        });
        let reaching = before
            .checked_sub(1)
            .filter(|&index| slot.stores[index].0 == block)
            .map_or(entries[block], |index| Writer::Store(slot.stores[index].2));
        let Writer::Store(store) = reaching else {
            return Err("spill reload has no single initialized writer on every path");
        };
        let index = self
            .instructions
            .binary_search_by_key(&store, |row| row.0)
            .map_err(|_| "spill writer is outside its function")?;
        Ok(self.instructions[index].3)
    }
}
fn invalidate(slots: &mut [Option<Slot>], home: LocalStorageSlotId) {
    if let LocalStorageSlotId::Spill { register } = home
        && let Some(slot) = slots.get_mut(register.0 as usize).and_then(Option::as_mut)
    {
        slot.valid = false;
    }
}
