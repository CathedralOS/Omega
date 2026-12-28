// Support module computing function-relative block/instruction byte spans, baseline trampoline resolution, fallthrough jump elision, and monotone AArch64 branch-widening fixpoints.

use super::OptimizedResolvedSelectedFormLayoutError as Error;
use machine_code::layout_requirements::*;
use machine_code::{
    DeferredControlEncodingReason, ResolvedConditionalBranchPredicate, SelectedFormEncodingRow,
    SelectedFormEncodingState, SelectedFormMachineDisposition, SelectedFunctionLayoutPolicy,
};
use selected_instructions::{
    MachineAlternativeFamily, MachineSizeKnowledge, SelectedBlockId, SelectedInstructionId,
};
use target::Architecture;

pub struct ConditionalBranchDescriptor<'a> {
    pub predicate: ResolvedConditionalBranchPredicate, // Branch predicate family encoded by the terminator.
    pub terminator: &'a EncodedLayoutRow, // Underlying conditional-branch instruction row.
    pub when_taken: &'a EncodedLayoutSuccessor, // Successor edge reached when the predicate holds.
    pub when_fallthrough: &'a EncodedLayoutSuccessor, // Successor edge that must sit immediately after the branch.
}

/// Resolved branch destinations and fallthrough-elided jumps for one function's
/// baseline block order.
///
/// After register coalescing, empty `EdgeTransfer` blocks consist of zero-byte
/// copies followed by a single `Jump`. Threading branches past those acyclic
/// trampolines removes double-hop jumps, and eliding any `Jump` whose resolved
/// destination already begins at the jump's own byte offset turns adjacent
/// transfers into straight-line fallthrough.
#[derive(Debug, Clone, Default)]
pub struct BaselineBranchTargets {
    resolved: Vec<(SelectedBlockId, SelectedBlockId)>, // Sorted map from trampoline block ID to its terminal non-trampoline target.
    elided_jumps: Vec<(SelectedInstructionId, SelectedBlockId)>, // Sorted map from zero-byte fallthrough jump instruction to its target block.
}

impl BaselineBranchTargets {
    pub fn resolve(&self, block: SelectedBlockId) -> SelectedBlockId {
        if self.resolved.is_empty() {
            return block;
        }
        self.resolved
            .binary_search_by_key(&block, |(id, _)| *id)
            .map_or(block, |resolved_block_lookup_index| {
                self.resolved[resolved_block_lookup_index].1
            })
    }

    pub fn elided_jump_target(
        &self,
        instruction: SelectedInstructionId,
    ) -> Option<SelectedBlockId> {
        if self.elided_jumps.is_empty() {
            return None;
        }
        self.elided_jumps
            .binary_search_by_key(&instruction, |(id, _)| *id)
            .ok()
            .map(|jump_lookup_index| self.elided_jumps[jump_lookup_index].1)
    }

    pub fn is_elided(&self, instruction: SelectedInstructionId) -> bool {
        self.elided_jump_target(instruction).is_some()
    }
}

/// Flat sorted table mapping function-local `SelectedBlockId`s to values.
/// Block identifiers are sparse, so storing one contiguous sorted slice per
/// function avoids per-node tree allocations while keeping `O(log B)` lookup.
#[derive(Debug, Clone)]
pub struct BlockTable<T> {
    entries: Vec<(SelectedBlockId, T)>,
}

impl<T> Default for BlockTable<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<T> BlockTable<T> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn from_entries(entries: impl IntoIterator<Item = (SelectedBlockId, T)>) -> Self {
        let mut entries: Vec<_> = entries.into_iter().collect();
        if !entries.is_sorted_by_key(|(block, _)| *block) {
            entries.sort_unstable_by_key(|(block, _)| *block);
        }
        Self { entries }
    }

    pub fn from_unique_entries(
        entries: impl IntoIterator<Item = (SelectedBlockId, T)>,
    ) -> Result<Self, SelectedBlockId> {
        let table = Self::from_entries(entries);
        if let Some(pair) = table.entries.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            return Err(pair[0].0);
        }
        Ok(table)
    }

    pub fn get(&self, block: SelectedBlockId) -> Option<&T> {
        let direct = block.0 as usize;
        if let Some((identity, value)) = self.entries.get(direct)
            && *identity == block
        {
            return Some(value);
        }
        self.entries
            .binary_search_by_key(&block, |(identity, _)| *identity)
            .ok()
            .map(|position| &self.entries[position].1)
    }
}

/// Flat sorted table mapping function-local `SelectedInstructionId`s to values.
#[derive(Debug, Clone)]
pub struct InstructionTable<T> {
    entries: Vec<(SelectedInstructionId, T)>,
}

impl<T> Default for InstructionTable<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<T> InstructionTable<T> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn from_entries(entries: impl IntoIterator<Item = (SelectedInstructionId, T)>) -> Self {
        let mut entries: Vec<_> = entries.into_iter().collect();
        if !entries.is_sorted_by_key(|(instruction, _)| *instruction) {
            entries.sort_unstable_by_key(|(instruction, _)| *instruction);
        }
        Self { entries }
    }

    pub fn get(&self, instruction: SelectedInstructionId) -> Option<&T> {
        let direct = instruction.0 as usize;
        if let Some((identity, value)) = self.entries.get(direct)
            && *identity == instruction
        {
            return Some(value);
        }
        self.entries
            .binary_search_by_key(&instruction, |(identity, _)| *identity)
            .ok()
            .map(|position| &self.entries[position].1)
    }
}

/// Inline 256-bit bitset plus open-addressed overflow set of AArch64
/// conditional branches widened to 8-byte skip+branch pairs.
/// All overflow keys satisfy `raw >= 256`, so `0u32` is an unambiguous empty sentinel.
#[derive(Debug, Clone, Default)]
pub struct WidenedBranches {
    inline_words: [u64; 4], // Direct bitset for instruction IDs `0..256`.
    overflow_slots: Option<std::sync::Arc<[u32]>>, // Power-of-two linear-probing table for IDs `>= 256`; `0` is empty.
    overflow_count: usize, // Populated entries in `overflow_slots`; grown at 75% load.
}

impl PartialEq for WidenedBranches {
    fn eq(&self, other: &Self) -> bool {
        if self.inline_words != other.inline_words || self.overflow_count != other.overflow_count {
            return false;
        }
        let Some(slots) = &self.overflow_slots else {
            return true;
        };
        slots
            .iter()
            .copied()
            .filter(|&raw| raw != 0)
            .all(|raw| other.contains_overflow(raw))
    }
}

impl Eq for WidenedBranches {}

impl WidenedBranches {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn contains(&self, instruction: SelectedInstructionId) -> bool {
        let raw = instruction.0;
        if raw < 256 {
            let word_index = (raw >> 6) as usize;
            let bit_mask = 1u64 << (raw & 63);
            return (self.inline_words[word_index] & bit_mask) != 0;
        }
        self.contains_overflow(raw)
    }

    pub fn insert(&mut self, instruction: SelectedInstructionId) {
        let raw = instruction.0;
        if raw < 256 {
            let word_index = (raw >> 6) as usize;
            let bit_mask = 1u64 << (raw & 63);
            self.inline_words[word_index] |= bit_mask;
            return;
        }
        self.insert_overflow(raw);
    }

    fn contains_overflow(&self, raw: u32) -> bool {
        debug_assert!(raw >= 256);
        let Some(slots) = &self.overflow_slots else {
            return false;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_instruction_raw(raw) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                return false;
            }
            if existing == raw {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn insert_overflow(&mut self, raw: u32) {
        debug_assert!(raw >= 256);
        let capacity = self.overflow_slots.as_ref().map_or(0, |slots| slots.len());
        if capacity == 0 {
            self.grow_overflow(32);
        } else if (self.overflow_count + 1) * 4 >= capacity * 3 {
            self.grow_overflow(capacity * 2);
        } else if self
            .overflow_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
            .is_none()
        {
            self.grow_overflow(capacity);
        }
        let slots = self
            .overflow_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
            .expect("overflow widened branches table initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_instruction_raw(raw) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                slots[slot_position] = raw;
                self.overflow_count += 1;
                return;
            }
            if existing == raw {
                return;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn grow_overflow(&mut self, next_capacity: usize) {
        let mut next_slots = vec![0u32; next_capacity];
        let slot_mask = next_capacity - 1;
        if let Some(previous_slots) = self.overflow_slots.take() {
            for existing in previous_slots.iter().copied().filter(|&raw| raw != 0) {
                let mut slot_position = (mix_instruction_raw(existing) as usize) & slot_mask;
                while next_slots[slot_position] != 0 {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                next_slots[slot_position] = existing;
            }
        }
        self.overflow_slots = Some(std::sync::Arc::from(next_slots));
    }
}

#[inline]
fn mix_instruction_raw(raw: u32) -> u64 {
    let mut state = u64::from(raw);
    state ^= state >> 30;
    state = state.wrapping_mul(0xbf58476d1ce4e5b9);
    state ^= state >> 27;
    state = state.wrapping_mul(0x94d049bb133111eb);
    state ^ (state >> 31)
}

pub struct LayoutPlan {
    pub block_offsets: BlockTable<u64>, // Function-relative start offset of each block.
    pub block_sizes: BlockTable<u64>,   // Total byte size of each block.
    pub instruction_offsets: InstructionTable<u64>, // Function-relative byte offset of each instruction.
    pub function_size: u64, // Total byte size of the function across all blocks.
    pub widened_branches: WidenedBranches, // AArch64 conditional branches widened to 8-byte skip+branch pairs.
    pub branches: BaselineBranchTargets, // Baseline trampoline resolutions and fallthrough-elided jumps.
}

/// One function's rows looked up by instruction. Instruction identifiers are
/// sparse, so the rows sit in one slice sorted by identifier and sized to the
/// function, not in a tree or a table spanning every identifier.
pub struct InstructionRows<'rows, Row> {
    rows: Vec<(SelectedInstructionId, &'rows Row)>,
}

impl<'rows, Row> InstructionRows<'rows, Row> {
    /// Refuses the rows when one instruction has two of them, naming it.
    pub fn new(
        rows: impl IntoIterator<Item = (SelectedInstructionId, &'rows Row)>,
    ) -> Result<Self, SelectedInstructionId> {
        let mut rows: Vec<_> = rows.into_iter().collect();
        if !rows.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            if !rows.is_sorted_by_key(|(instruction, _)| *instruction) {
                rows.sort_unstable_by_key(|(instruction, _)| *instruction);
            }
            if let Some(pair) = rows.windows(2).find(|pair| pair[0].0 == pair[1].0) {
                return Err(pair[0].0);
            }
        }
        Ok(Self { rows })
    }

    pub fn rows(&self) -> &[(SelectedInstructionId, &'rows Row)] {
        &self.rows
    }

    pub fn into_inner(self) -> Vec<(SelectedInstructionId, &'rows Row)> {
        self.rows
    }

    pub fn get(&self, instruction: SelectedInstructionId) -> Option<&'rows Row> {
        let direct = instruction.0 as usize;
        if let Some(&(identity, row)) = self.rows.get(direct)
            && identity == instruction
        {
            return Some(row);
        }
        self.rows
            .binary_search_by_key(&instruction, |(identity, _)| *identity)
            .ok()
            .map(|position| self.rows[position].1)
    }
}

/// Take one function's pre-layout rows from the program-wide row stream. The
/// stream lists each function's instructions block by block, so every row must
/// name the instruction at its position.
pub fn function_pre_rows<'rows>(
    function: &EncodedLayoutFunction,
    rows: &mut std::slice::Iter<'rows, SelectedFormEncodingRow>,
) -> Result<InstructionRows<'rows, SelectedFormEncodingRow>, Error> {
    let row_count = function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum();
    let mut collected = Vec::with_capacity(row_count);
    for block in &function.blocks {
        for instruction in instructions(block) {
            let row = rows
                .next()
                .filter(|row| row.instruction == instruction.id)
                .ok_or(Error::MissingInstruction(instruction.id))?;
            collected.push((instruction.id, row));
        }
    }
    InstructionRows::new(collected).map_err(Error::DuplicateInstruction)
}

pub fn select(functions: &[EncodedLayoutFunction]) -> Result<SelectedFunctionLayoutPolicy, Error> {
    let single_entry_count = functions
        .iter()
        .filter(|function| is_single_entry(function))
        .count();
    if single_entry_count == functions.len() {
        Ok(SelectedFunctionLayoutPolicy::SingleEntryBlockV1)
    } else if single_entry_count == 0
        && functions.iter().all(|function| {
            matches!(
                function.blocks.first().map(|block| &block.terminator),
                Some(EncodedLayoutTerminator::ConditionalBranch { .. })
            )
        })
    {
        Ok(SelectedFunctionLayoutPolicy::EntryThenZeroFallthroughThenNonzeroV1)
    } else if single_entry_count == 0
        && functions.iter().all(|function| {
            matches!(
                function.blocks.first().map(|block| &block.terminator),
                Some(
                    EncodedLayoutTerminator::ConditionalBranchU64LessThan { .. }
                        | EncodedLayoutTerminator::ConditionalBranchI64LessThan { .. }
                )
            )
        })
    {
        Ok(SelectedFunctionLayoutPolicy::EntryThenNotLessFallthroughThenLessV1)
    } else if let Some(function) = functions
        .iter()
        .find(|function| !is_admitted_canonical_shape(function))
    {
        // Name the function that has no canonical shape, not whichever
        // function happens to sit at a counted position.
        Err(Error::UnsupportedFunctionShape(function.machine))
    } else {
        Ok(SelectedFunctionLayoutPolicy::PerFunctionCanonicalShapeV1)
    }
}

pub fn resolve_baseline_branches(
    architecture: Architecture,
    blocks: &[&EncodedLayoutBlock],
    pre_rows: &InstructionRows<SelectedFormEncodingRow>,
) -> Result<BaselineBranchTargets, Error> {
    const NO_BLOCK_INDEX: u32 = u32::MAX;

    enum BlockPositions<'a> {
        Direct(&'a [&'a EncodedLayoutBlock]),
        Sorted(Vec<(SelectedBlockId, u32)>),
    }

    impl<'a> BlockPositions<'a> {
        fn new(blocks: &'a [&'a EncodedLayoutBlock]) -> Self {
            if blocks.is_sorted_by_key(|block| block.id) {
                return Self::Direct(blocks);
            }
            let mut positions: Vec<(SelectedBlockId, u32)> = blocks
                .iter()
                .enumerate()
                .map(|(block_index, block)| (block.id, block_index as u32))
                .collect();
            positions.sort_unstable_by_key(|(id, _)| *id);
            Self::Sorted(positions)
        }

        #[inline]
        fn find(&self, id: SelectedBlockId) -> Option<u32> {
            let direct_index = id.0 as usize;
            match self {
                Self::Direct(blocks) => {
                    if let Some(block) = blocks.get(direct_index)
                        && block.id == id
                    {
                        return Some(direct_index as u32);
                    }
                    blocks
                        .binary_search_by_key(&id, |block| block.id)
                        .ok()
                        .map(|index| index as u32)
                }
                Self::Sorted(positions) => {
                    if let Some(&(block_id, block_index)) = positions.get(direct_index)
                        && block_id == id
                    {
                        return Some(block_index);
                    }
                    positions
                        .binary_search_by_key(&id, |(block_id, _)| *block_id)
                        .ok()
                        .map(|lookup_index| positions[lookup_index].1)
                }
            }
        }
    }

    #[derive(Clone, Copy)]
    enum State {
        Forward(u32),
        Visiting,
        Cycle,
        End(u32, SelectedBlockId),
    }

    let count = blocks.len();
    let positions = BlockPositions::new(blocks);
    let empty_widened = WidenedBranches::new();
    let mut zero_body = vec![false; count];
    let mut deferred_jump: Vec<Option<(SelectedInstructionId, SelectedBlockId, u32)>> =
        vec![None; count];
    let mut states: Vec<State> = blocks
        .iter()
        .enumerate()
        .map(|(block_index, block)| State::End(block_index as u32, block.id))
        .collect();

    let mut has_forward = false;
    for (block_index, block) in blocks.iter().enumerate() {
        let mut body_is_zero = true;
        for instruction in &block.instructions {
            let pre = pre_rows
                .get(instruction.id)
                .ok_or(Error::MissingInstruction(instruction.id))?;
            if !matches!(pre.state, SelectedFormEncodingState::Encoded)
                || instruction_size(architecture, instruction, pre, &empty_widened)? != 0
            {
                body_is_zero = false;
                break;
            }
        }
        zero_body[block_index] = body_is_zero;
        if let EncodedLayoutTerminator::Jump {
            instruction: jump,
            successor,
        } = &block.terminator
        {
            let pre = pre_rows
                .get(jump.id)
                .ok_or(Error::MissingInstruction(jump.id))?;
            if matches!(
                pre.machine_disposition,
                SelectedFormMachineDisposition::RetainedV1
            ) && matches!(
                pre.state,
                SelectedFormEncodingState::DeferredControl {
                    reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                    ..
                }
            ) {
                let next_block_index = positions.find(successor.block).unwrap_or(NO_BLOCK_INDEX);
                deferred_jump[block_index] = Some((jump.id, successor.block, next_block_index));
                if body_is_zero
                    && successor.block != block.id
                    && next_block_index != NO_BLOCK_INDEX
                    && next_block_index as usize != block_index
                {
                    states[block_index] = State::Forward(next_block_index);
                    has_forward = true;
                }
            }
        }
    }
    if has_forward {
        let mut path: Vec<u32> = Vec::new();
        for start_block_index in 0..count {
            if !matches!(states[start_block_index], State::Forward(_)) {
                continue;
            }
            let mut current_block_index = start_block_index;
            let exit = loop {
                match states[current_block_index] {
                    State::Forward(next) => {
                        path.push(current_block_index as u32);
                        states[current_block_index] = State::Visiting;
                        current_block_index = next as usize;
                    }
                    State::Visiting => break State::Cycle,
                    known @ State::Cycle | known @ State::End(..) => break known,
                }
            };
            for visited_block_index in path.drain(..) {
                states[visited_block_index as usize] = exit;
            }
        }
    }

    let mut resolved: Vec<(SelectedBlockId, SelectedBlockId)> = Vec::new();
    if has_forward {
        for (block_index, block) in blocks.iter().enumerate() {
            if let State::End(_, target) = states[block_index]
                && target != block.id
            {
                resolved.push((block.id, target));
            }
        }
        if !resolved.is_sorted_by_key(|(id, _)| *id) {
            resolved.sort_unstable_by_key(|(id, _)| *id);
        }
    }

    // Walk backward in emission order: a deferred jump whose resolved destination
    // or immediate trampoline successor already starts at the jump's own byte
    // offset falls through with zero bytes. Falling through directly into an
    // adjacent non-elided trampoline avoids emitting two identical jumps back to
    // back (one for the predecessor and one for the trampoline itself).
    // The blocks currently sitting at the jump's own byte offset always form the
    // contiguous index range `(block_index + 1)..at_end_limit`.
    let mut elided_jumps: Vec<(SelectedInstructionId, SelectedBlockId)> = Vec::new();
    let mut at_end_limit: usize = count;
    for block_index in (0..count).rev() {
        let mut elided_target = None;
        if let Some((jump_id, successor, succ_index_u32)) = deferred_jump[block_index]
            && succ_index_u32 != NO_BLOCK_INDEX
        {
            let succ_index = succ_index_u32 as usize;
            if let State::End(resolved_index_u32, resolved_target) = states[succ_index]
                && (resolved_index_u32 as usize) > block_index
                && (resolved_index_u32 as usize) < at_end_limit
            {
                elided_target = Some((jump_id, resolved_target));
            } else if succ_index > block_index && succ_index < at_end_limit {
                elided_target = Some((jump_id, successor));
            }
        }
        if let Some((jump_id, target)) = elided_target {
            elided_jumps.push((jump_id, target));
            if !zero_body[block_index] {
                at_end_limit = block_index + 1;
            }
        } else {
            at_end_limit = block_index + 1;
        }
    }
    elided_jumps.reverse();
    if !elided_jumps.is_sorted_by_key(|(id, _)| *id) {
        elided_jumps.sort_unstable_by_key(|(id, _)| *id);
    }

    Ok(BaselineBranchTargets {
        resolved,
        elided_jumps,
    })
}

pub fn derive_plan(
    architecture: Architecture,
    blocks: &[&EncodedLayoutBlock],
    pre_rows: &InstructionRows<SelectedFormEncodingRow>,
) -> Result<LayoutPlan, Error> {
    let branches = resolve_baseline_branches(architecture, blocks, pre_rows)?;
    let mut widened = WidenedBranches::new();
    loop {
        let plan = derive_once(architecture, blocks, pre_rows, &widened, &branches)?;
        if architecture != Architecture::Aarch64 {
            return Ok(plan);
        }
        let mut grew = false;
        for block in blocks {
            let Some(descriptor) = conditional_branch_descriptor(block) else {
                continue;
            };
            if widened.contains(descriptor.terminator.id) {
                continue;
            }
            let missing = || Error::MissingInstruction(descriptor.terminator.id);
            let row = pre_rows.get(descriptor.terminator.id).ok_or_else(missing)?;
            if !widening_candidate(descriptor.terminator, row) {
                continue;
            }
            let taken_block = branches.resolve(descriptor.when_taken.block);
            let taken_offset = *plan.block_offsets.get(taken_block).ok_or_else(missing)?;
            let instruction_offset = *plan
                .instruction_offsets
                .get(descriptor.terminator.id)
                .ok_or_else(missing)?;
            let displacement = byte_displacement(taken_offset, instruction_offset)?;
            if !isa_aarch64::AARCH64_CONDITIONAL_BRANCH_BYTE_REACH.contains(&displacement) {
                widened.insert(descriptor.terminator.id);
                grew = true;
            }
        }
        if !grew {
            return Ok(plan);
        }
    }
}

fn derive_once(
    architecture: Architecture,
    blocks: &[&EncodedLayoutBlock],
    pre_rows: &InstructionRows<SelectedFormEncodingRow>,
    widened: &WidenedBranches,
    branches: &BaselineBranchTargets,
) -> Result<LayoutPlan, Error> {
    let instruction_count = blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum();
    let track_instruction_offsets = architecture == Architecture::Aarch64;
    let mut block_offsets = Vec::with_capacity(blocks.len());
    let mut block_sizes = Vec::with_capacity(blocks.len());
    let mut instruction_offsets = if track_instruction_offsets {
        Vec::with_capacity(instruction_count)
    } else {
        Vec::new()
    };
    let mut offset = 0_u64;
    for block in blocks {
        block_offsets.push((block.id, offset));
        let start = offset;
        for instruction in instructions(block) {
            if track_instruction_offsets {
                instruction_offsets.push((instruction.id, offset));
            }
            let pre = pre_rows
                .get(instruction.id)
                .ok_or(Error::MissingInstruction(instruction.id))?;
            let size = if branches.is_elided(instruction.id) {
                0
            } else {
                instruction_size(architecture, instruction, pre, widened)?
            };
            offset = offset.checked_add(size).ok_or(Error::OffsetOverflow)?;
        }
        block_sizes.push((block.id, offset - start));
    }
    Ok(LayoutPlan {
        block_offsets: BlockTable::from_entries(block_offsets),
        block_sizes: BlockTable::from_entries(block_sizes),
        instruction_offsets: if track_instruction_offsets {
            InstructionTable::from_entries(instruction_offsets)
        } else {
            InstructionTable::new()
        },
        function_size: offset,
        widened_branches: widened.clone(),
        branches: branches.clone(),
    })
}

fn widening_candidate(instruction: &EncodedLayoutRow, row: &SelectedFormEncodingRow) -> bool {
    matches!(
        instruction.kind,
        EncodedLayoutOperation::ConditionalBranchNonZero
            | EncodedLayoutOperation::ConditionalBranchZero
            | EncodedLayoutOperation::ConditionalBranchU64LessThan
            | EncodedLayoutOperation::ConditionalBranchI64LessThan
            | EncodedLayoutOperation::ConditionalBranchU64GreaterOrEqual
            | EncodedLayoutOperation::ConditionalBranchI64GreaterOrEqual
            | EncodedLayoutOperation::ConditionalBranchU64LessOrEqual
            | EncodedLayoutOperation::ConditionalBranchU64GreaterThan
    ) && matches!(
        row.machine_disposition,
        SelectedFormMachineDisposition::RetainedV1
    ) && matches!(
        row.state,
        SelectedFormEncodingState::DeferredControl {
            reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
            ..
        }
    )
}

pub fn byte_displacement(target: u64, base: u64) -> Result<i64, Error> {
    i64::try_from(i128::from(target) - i128::from(base)).map_err(|_| Error::OffsetOverflow)
}

pub fn instructions(block: &EncodedLayoutBlock) -> impl Iterator<Item = &EncodedLayoutRow> {
    block
        .instructions
        .iter()
        .chain(std::iter::once(block.terminator.instruction()))
}

fn instruction_size(
    architecture: Architecture,
    instruction: &EncodedLayoutRow,
    row: &SelectedFormEncodingRow,
    widened: &WidenedBranches,
) -> Result<u64, Error> {
    match &row.machine_disposition {
        SelectedFormMachineDisposition::Aarch64ElidedCompareI64ZeroV1 { .. } => {
            if architecture == Architecture::Aarch64
                && matches!(instruction.kind, EncodedLayoutOperation::CompareI64Zero)
                && matches!(row.state, SelectedFormEncodingState::Encoded)
            {
                return Ok(0);
            }
            return unexpected(instruction.id);
        }
        SelectedFormMachineDisposition::Aarch64FusedBranchNonZeroToCbnzV1 { .. } => {
            if architecture == Architecture::Aarch64
                && let SelectedFormEncodingState::DeferredControl { alternatives, .. } = &row.state
            {
                return u64::try_from(alternatives.baseline.bytes.len())
                    .map_err(|_| Error::OffsetOverflow);
            }
            return unexpected(instruction.id);
        }
        SelectedFormMachineDisposition::Aarch64ElidedSameViewCopyI64V1 { .. } => {
            if architecture == Architecture::Aarch64
                && matches!(instruction.kind, EncodedLayoutOperation::CopyI64)
                && matches!(row.state, SelectedFormEncodingState::Encoded)
            {
                return Ok(0);
            }
            return unexpected(instruction.id);
        }
        SelectedFormMachineDisposition::RetainedV1 => {}
    }
    match &row.state {
        SelectedFormEncodingState::Encoded => Ok(u64::from(row.code.byte_count)),
        SelectedFormEncodingState::UnresolvedInternalMachineCall { .. } => {
            if !matches!(instruction.kind, EncodedLayoutOperation::Call { .. }) {
                return unexpected(instruction.id);
            }
            Ok(u64::from(row.code.byte_count))
        }
        SelectedFormEncodingState::UnresolvedNormalizedForeignCall { .. } => {
            if !matches!(
                instruction.kind,
                EncodedLayoutOperation::NormalizedForeignCall { .. }
            ) {
                return unexpected(instruction.id);
            }
            Ok(u64::from(row.code.byte_count))
        }
        SelectedFormEncodingState::UnresolvedImageAddress { .. } => {
            if !matches!(
                instruction.kind,
                EncodedLayoutOperation::ImageAddress { .. }
            ) {
                return unexpected(instruction.id);
            }
            Ok(u64::from(row.code.byte_count))
        }
        SelectedFormEncodingState::DeferredControl {
            reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
            alternatives,
        } => {
            if row.instruction != instruction.id {
                return Err(Error::MissingInstruction(instruction.id));
            }
            let form = if widened.contains(instruction.id) {
                alternatives
                    .widened
                    .as_ref()
                    .ok_or(Error::UnexpectedEncodingState(instruction.id))?
            } else {
                &alternatives.baseline
            };
            u64::try_from(form.bytes.len()).map_err(|_| Error::OffsetOverflow)
        }
    }
}

pub const fn branch_size(architecture: Architecture) -> Option<u64> {
    match architecture {
        Architecture::X86_64 => Some(6),
        Architecture::Aarch64 => Some(4),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

pub fn unexpected<T>(instruction: SelectedInstructionId) -> Result<T, Error> {
    Err(Error::UnexpectedEncodingState(instruction))
}

pub fn conditional_branch_descriptor(
    block: &EncodedLayoutBlock,
) -> Option<ConditionalBranchDescriptor<'_>> {
    match &block.terminator {
        EncodedLayoutTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } => Some(ConditionalBranchDescriptor {
            predicate: if instruction.kind == EncodedLayoutOperation::BranchIfNonZeroI64 {
                ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
            } else {
                ResolvedConditionalBranchPredicate::NonZeroV1
            },
            terminator: instruction,
            when_taken: when_nonzero,
            when_fallthrough: when_zero,
        }),
        EncodedLayoutTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } => Some(ConditionalBranchDescriptor {
            predicate: if instruction.kind == EncodedLayoutOperation::BranchIfZeroI64 {
                ResolvedConditionalBranchPredicate::BranchIfZeroI64V1
            } else {
                ResolvedConditionalBranchPredicate::ZeroV1
            },
            terminator: instruction,
            when_taken: when_zero,
            when_fallthrough: when_nonzero,
        }),
        EncodedLayoutTerminator::ConditionalBranchU64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some(ConditionalBranchDescriptor {
            predicate: ResolvedConditionalBranchPredicate::U64LessThanV1,
            terminator: instruction,
            when_taken: when_less,
            when_fallthrough: when_not_less,
        }),
        EncodedLayoutTerminator::ConditionalBranchI64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some(ConditionalBranchDescriptor {
            predicate: ResolvedConditionalBranchPredicate::I64LessThanV1,
            terminator: instruction,
            when_taken: when_less,
            when_fallthrough: when_not_less,
        }),
        EncodedLayoutTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some(ConditionalBranchDescriptor {
            predicate: ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1,
            terminator: instruction,
            when_taken: when_not_less,
            when_fallthrough: when_less,
        }),
        EncodedLayoutTerminator::ConditionalBranchI64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some(ConditionalBranchDescriptor {
            predicate: ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1,
            terminator: instruction,
            when_taken: when_not_less,
            when_fallthrough: when_less,
        }),
        EncodedLayoutTerminator::ConditionalBranchU64LessOrEqual {
            instruction,
            when_less_or_equal,
            when_greater,
        } => Some(ConditionalBranchDescriptor {
            predicate: ResolvedConditionalBranchPredicate::U64LessOrEqualV1,
            terminator: instruction,
            when_taken: when_less_or_equal,
            when_fallthrough: when_greater,
        }),
        EncodedLayoutTerminator::ConditionalBranchU64GreaterThan {
            instruction,
            when_greater,
            when_less_or_equal,
        } => Some(ConditionalBranchDescriptor {
            predicate: ResolvedConditionalBranchPredicate::U64GreaterThanV1,
            terminator: instruction,
            when_taken: when_greater,
            when_fallthrough: when_less_or_equal,
        }),
        EncodedLayoutTerminator::Jump { .. }
        | EncodedLayoutTerminator::Stop { .. }
        | EncodedLayoutTerminator::Return { .. } => None,
    }
}

pub const fn conditional_branch_family(
    predicate: ResolvedConditionalBranchPredicate,
) -> MachineAlternativeFamily {
    match predicate {
        ResolvedConditionalBranchPredicate::NonZeroV1 => {
            MachineAlternativeFamily::ConditionalBranchNonZero
        }
        ResolvedConditionalBranchPredicate::ZeroV1 => {
            MachineAlternativeFamily::ConditionalBranchZero
        }
        ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1 => {
            MachineAlternativeFamily::BranchIfNonZeroI64
        }
        ResolvedConditionalBranchPredicate::BranchIfZeroI64V1 => {
            MachineAlternativeFamily::BranchIfZeroI64
        }
        ResolvedConditionalBranchPredicate::U64LessThanV1 => {
            MachineAlternativeFamily::ConditionalBranchU64LessThan
        }
        ResolvedConditionalBranchPredicate::I64LessThanV1 => {
            MachineAlternativeFamily::ConditionalBranchI64LessThan
        }
        ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1 => {
            MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual
        }
        ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1 => {
            MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual
        }
        ResolvedConditionalBranchPredicate::U64LessOrEqualV1 => {
            MachineAlternativeFamily::ConditionalBranchU64LessOrEqual
        }
        ResolvedConditionalBranchPredicate::U64GreaterThanV1 => {
            MachineAlternativeFamily::ConditionalBranchU64GreaterThan
        }
    }
}

pub fn declared_size_matches(knowledge: MachineSizeKnowledge, actual: u64) -> bool {
    match knowledge {
        MachineSizeKnowledge::ExactBytes(expected) => u64::from(expected) == actual,
        MachineSizeKnowledge::EncoderResolved {
            minimum_bytes,
            maximum_bytes,
        } => {
            actual >= u64::from(minimum_bytes)
                && maximum_bytes.is_none_or(|maximum| actual <= u64::from(maximum))
        }
    }
}

pub fn is_admitted_canonical_shape(
    function: &machine_code::layout_requirements::EncodedLayoutFunction,
) -> bool {
    !function.blocks.is_empty() && function.block(function.entry_block).is_some()
}

pub fn is_single_entry(
    function: &machine_code::layout_requirements::EncodedLayoutFunction,
) -> bool {
    let Some(block) = function
        .blocks
        .first()
        .filter(|_| function.blocks.len() == 1)
    else {
        return false;
    };
    function.entry_block == block.id
        && matches!(
            block.terminator,
            machine_code::layout_requirements::EncodedLayoutTerminator::Return { .. }
        )
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::MachineId;

    fn returning(machine: u64, block: u32) -> EncodedLayoutFunction {
        EncodedLayoutFunction {
            machine: MachineId::new(machine).unwrap(),
            entry_block: SelectedBlockId(block),
            blocks: vec![EncodedLayoutBlock {
                id: SelectedBlockId(block),
                instructions: Vec::new(),
                terminator: EncodedLayoutTerminator::Return {
                    instruction: EncodedLayoutRow {
                        id: SelectedInstructionId(block),
                        kind: EncodedLayoutOperation::Ordinary,
                    },
                },
            }],
        }
    }

    // A function with no blocks has no canonical shape. The refusal must name
    // that function, wherever it sits relative to admitted functions.
    #[test]
    fn unsupported_shape_names_the_function_without_a_canonical_shape() {
        let empty = EncodedLayoutFunction {
            machine: MachineId::new(7).unwrap(),
            entry_block: SelectedBlockId(9),
            blocks: Vec::new(),
        };
        for functions in [
            vec![empty.clone(), returning(1, 1)],
            vec![returning(1, 1), empty.clone()],
            vec![returning(1, 1), returning(2, 2), empty.clone()],
        ] {
            assert_eq!(
                select(&functions),
                Err(Error::UnsupportedFunctionShape(empty.machine))
            );
        }
        assert_eq!(
            select(&[returning(1, 1), returning(2, 2)]),
            Ok(SelectedFunctionLayoutPolicy::SingleEntryBlockV1)
        );
    }

    // Sparse identifiers given out of order still resolve to their own rows;
    // an identifier with two rows is refused by name.
    #[test]
    fn instruction_rows_find_sparse_rows_and_refuse_duplicates() {
        let (low, mid, high) = ("low", "mid", "high");
        let rows = InstructionRows::new([
            (SelectedInstructionId(900), &high),
            (SelectedInstructionId(3), &low),
            (SelectedInstructionId(40), &mid),
        ])
        .unwrap();
        assert_eq!(rows.get(SelectedInstructionId(3)), Some(&low));
        assert_eq!(rows.get(SelectedInstructionId(40)), Some(&mid));
        assert_eq!(rows.get(SelectedInstructionId(900)), Some(&high));
        assert_eq!(rows.get(SelectedInstructionId(41)), None);
        assert_eq!(
            InstructionRows::new([
                (SelectedInstructionId(5), &low),
                (SelectedInstructionId(5), &mid),
            ])
            .err(),
            Some(SelectedInstructionId(5))
        );
    }

    #[test]
    fn baseline_branches_elide_jump_into_adjacent_trampoline_without_breaking_threading() {
        use machine_code::{
            DeferredControlEncodingReason, SelectedFormEncodingRow, SelectedFormEncodingState,
            SelectedFormMachineDisposition,
        };
        use selected_instructions::{MachineAlternativeFamily, MachineAlternativeKey};
        use semantic_vocabulary::EdgeId;

        let encoded_row = |id: u32, byte_count: u32| SelectedFormEncodingRow {
            instruction: SelectedInstructionId(id),
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::WrappingAddI64,
                variant: 0,
            },
            machine_disposition: SelectedFormMachineDisposition::RetainedV1,
            state: SelectedFormEncodingState::Encoded,
            address: machine_code::SelectedFormAddressHandle::default(),
            code: machine_code::SelectedFormEncodedByteSpan {
                offset: 0,
                byte_count,
            },
            footprint: machine_code::SelectedFormDecodedFootprintHandle::default(),
        };
        let jump_row = |id: u32| SelectedFormEncodingRow {
            instruction: SelectedInstructionId(id),
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::Jump,
                variant: 0,
            },
            machine_disposition: SelectedFormMachineDisposition::RetainedV1,
            state: SelectedFormEncodingState::DeferredControl {
                reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                alternatives: std::sync::Arc::new(machine_code::EncodedControlAlternatives {
                    baseline: machine_code::EncodedBranchAlternative {
                        alternative: MachineAlternativeKey {
                            family: MachineAlternativeFamily::Jump,
                            variant: 0,
                        },
                        bytes: vec![0, 0, 0, 0],
                        field: machine_code::BranchDisplacementField::Aarch64Branch26,
                        field_offset: 0,
                        reference_offset: 0,
                        footprint: machine_code::SelectedFormDecodedFootprint {
                            register_reads: Vec::new(),
                            register_writes: Vec::new(),
                            implicit_defs: Vec::new(),
                            implicit_clobbers: Vec::new(),
                            encoded: selected_instructions::MachineEncodedEffects::fallthrough_v1(
                                Vec::new(),
                                Vec::new(),
                            ),
                        },
                    },
                    widened: None,
                    shortened: None,
                }),
            },
            address: machine_code::SelectedFormAddressHandle::default(),
            code: machine_code::SelectedFormEncodedByteSpan::default(),
            footprint: machine_code::SelectedFormDecodedFootprintHandle::default(),
        };

        // Block layout: Header(0) -> Body(1, jumps to Tramp(2)) -> Tramp(2, zero-body jump to Header(0)).
        let header = EncodedLayoutBlock {
            id: SelectedBlockId(0),
            instructions: vec![EncodedLayoutRow {
                id: SelectedInstructionId(10),
                kind: EncodedLayoutOperation::Ordinary,
            }],
            terminator: EncodedLayoutTerminator::Return {
                instruction: EncodedLayoutRow {
                    id: SelectedInstructionId(11),
                    kind: EncodedLayoutOperation::Ordinary,
                },
            },
        };
        let body = EncodedLayoutBlock {
            id: SelectedBlockId(1),
            instructions: vec![EncodedLayoutRow {
                id: SelectedInstructionId(20),
                kind: EncodedLayoutOperation::Ordinary,
            }],
            terminator: EncodedLayoutTerminator::Jump {
                instruction: EncodedLayoutRow {
                    id: SelectedInstructionId(21),
                    kind: EncodedLayoutOperation::Ordinary,
                },
                successor: EncodedLayoutSuccessor {
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(2),
                },
            },
        };
        let tramp = EncodedLayoutBlock {
            id: SelectedBlockId(2),
            instructions: vec![EncodedLayoutRow {
                id: SelectedInstructionId(30),
                kind: EncodedLayoutOperation::Ordinary,
            }],
            terminator: EncodedLayoutTerminator::Jump {
                instruction: EncodedLayoutRow {
                    id: SelectedInstructionId(31),
                    kind: EncodedLayoutOperation::Ordinary,
                },
                successor: EncodedLayoutSuccessor {
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(0),
                },
            },
        };

        let encoded_row_10 = encoded_row(10, 4);
        let encoded_row_11 = encoded_row(11, 4);
        let encoded_row_20 = encoded_row(20, 4);
        let jump_row_21 = jump_row(21);
        let encoded_row_30 = encoded_row(30, 0); // elided self-copy
        let jump_row_31 = jump_row(31);
        let pre_rows = InstructionRows::new([
            (SelectedInstructionId(10), &encoded_row_10),
            (SelectedInstructionId(11), &encoded_row_11),
            (SelectedInstructionId(20), &encoded_row_20),
            (SelectedInstructionId(21), &jump_row_21),
            (SelectedInstructionId(30), &encoded_row_30),
            (SelectedInstructionId(31), &jump_row_31),
        ])
        .unwrap();

        // Adjacent case: Body(1) immediately precedes Tramp(2) -> Body's jump elides into Tramp(2).
        let adjacent =
            resolve_baseline_branches(Architecture::Aarch64, &[&header, &body, &tramp], &pre_rows)
                .unwrap();
        assert_eq!(adjacent.resolve(SelectedBlockId(2)), SelectedBlockId(0));
        assert_eq!(
            adjacent.elided_jump_target(SelectedInstructionId(21)),
            Some(SelectedBlockId(2))
        );
        assert!(!adjacent.is_elided(SelectedInstructionId(31)));

        // Non-adjacent case: Header(0) sits between Body(1) and Tramp(2) -> Body's jump is NOT elided
        // and still threads through Tramp(2) to Header(0).
        let non_adjacent =
            resolve_baseline_branches(Architecture::Aarch64, &[&body, &header, &tramp], &pre_rows)
                .unwrap();
        assert_eq!(non_adjacent.resolve(SelectedBlockId(2)), SelectedBlockId(0));
        // Here Header(0) immediately follows Body(1), so Body(1) resolves Tramp(2) -> Header(0) and elides!
        assert_eq!(
            non_adjacent.elided_jump_target(SelectedInstructionId(21)),
            Some(SelectedBlockId(0))
        );

        // Truly separated case: another block sits between Body(1) and Tramp(2) and Header(0) is first.
        let other = EncodedLayoutBlock {
            id: SelectedBlockId(3),
            instructions: vec![EncodedLayoutRow {
                id: SelectedInstructionId(40),
                kind: EncodedLayoutOperation::Ordinary,
            }],
            terminator: EncodedLayoutTerminator::Return {
                instruction: EncodedLayoutRow {
                    id: SelectedInstructionId(41),
                    kind: EncodedLayoutOperation::Ordinary,
                },
            },
        };
        let encoded_row_40 = encoded_row(40, 4);
        let encoded_row_41 = encoded_row(41, 4);
        let pre_rows_sep = InstructionRows::new([
            (SelectedInstructionId(10), &encoded_row_10),
            (SelectedInstructionId(11), &encoded_row_11),
            (SelectedInstructionId(20), &encoded_row_20),
            (SelectedInstructionId(21), &jump_row_21),
            (SelectedInstructionId(30), &encoded_row_30),
            (SelectedInstructionId(31), &jump_row_31),
            (SelectedInstructionId(40), &encoded_row_40),
            (SelectedInstructionId(41), &encoded_row_41),
        ])
        .unwrap();
        let separated = resolve_baseline_branches(
            Architecture::Aarch64,
            &[&header, &body, &other, &tramp],
            &pre_rows_sep,
        )
        .unwrap();
        assert_eq!(separated.resolve(SelectedBlockId(2)), SelectedBlockId(0));
        assert!(!separated.is_elided(SelectedInstructionId(21)));
        assert!(!separated.is_elided(SelectedInstructionId(31)));
    }

    #[test]
    fn widened_branches_tracks_inline_overflow_and_canonical_equality() {
        let mut forward = WidenedBranches::new();
        let mut reverse = WidenedBranches::new();
        let ids: Vec<u32> = [0u32, 63, 64, 128, 255]
            .into_iter()
            .chain((0..40u32).map(|step| 1_000 + step * 11))
            .collect();
        for &raw in &ids {
            forward.insert(SelectedInstructionId(raw));
        }
        for &raw in ids.iter().rev() {
            reverse.insert(SelectedInstructionId(raw));
            reverse.insert(SelectedInstructionId(raw));
        }
        assert_eq!(forward, reverse);
        for &raw in &ids {
            assert!(forward.contains(SelectedInstructionId(raw)));
        }
        assert!(!forward.contains(SelectedInstructionId(99)));
        assert!(!forward.contains(SelectedInstructionId(9_999)));
        reverse.insert(SelectedInstructionId(9_999));
        assert_ne!(forward, reverse);
    }

    #[test]
    fn resolve_baseline_branches_handles_large_sorted_and_unsorted_trampoline_chains() {
        use machine_code::{
            DeferredControlEncodingReason, SelectedFormEncodingRow, SelectedFormEncodingState,
            SelectedFormMachineDisposition,
        };
        use selected_instructions::{MachineAlternativeFamily, MachineAlternativeKey};
        use semantic_vocabulary::EdgeId;

        let encoded_row = |id: u32, byte_count: u32| SelectedFormEncodingRow {
            instruction: SelectedInstructionId(id),
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::WrappingAddI64,
                variant: 0,
            },
            machine_disposition: SelectedFormMachineDisposition::RetainedV1,
            state: SelectedFormEncodingState::Encoded,
            address: machine_code::SelectedFormAddressHandle::default(),
            code: machine_code::SelectedFormEncodedByteSpan {
                offset: 0,
                byte_count,
            },
            footprint: machine_code::SelectedFormDecodedFootprintHandle::default(),
        };
        let jump_row = |id: u32| SelectedFormEncodingRow {
            instruction: SelectedInstructionId(id),
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::Jump,
                variant: 0,
            },
            machine_disposition: SelectedFormMachineDisposition::RetainedV1,
            state: SelectedFormEncodingState::DeferredControl {
                reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                alternatives: std::sync::Arc::new(machine_code::EncodedControlAlternatives {
                    baseline: machine_code::EncodedBranchAlternative {
                        alternative: MachineAlternativeKey {
                            family: MachineAlternativeFamily::Jump,
                            variant: 0,
                        },
                        bytes: vec![0, 0, 0, 0],
                        field: machine_code::BranchDisplacementField::Aarch64Branch26,
                        field_offset: 0,
                        reference_offset: 0,
                        footprint: machine_code::SelectedFormDecodedFootprint {
                            register_reads: Vec::new(),
                            register_writes: Vec::new(),
                            implicit_defs: Vec::new(),
                            implicit_clobbers: Vec::new(),
                            encoded: selected_instructions::MachineEncodedEffects::fallthrough_v1(
                                Vec::new(),
                                Vec::new(),
                            ),
                        },
                    },
                    widened: None,
                    shortened: None,
                }),
            },
            address: machine_code::SelectedFormAddressHandle::default(),
            code: machine_code::SelectedFormEncodedByteSpan::default(),
            footprint: machine_code::SelectedFormDecodedFootprintHandle::default(),
        };

        // 48 blocks (> 32): 0..40 form a 40-hop trampoline chain ending at 40 (work),
        // 41..42 form a 2-cycle of empty trampolines, 43..47 are non-trampoline returns.
        let mut owned_blocks = Vec::with_capacity(48);
        let mut rows = Vec::with_capacity(96);
        for index in 0..48u32 {
            let body_id = index * 2;
            let term_id = index * 2 + 1;
            let (body_size, terminator, term_row) = if index < 40 {
                (
                    0,
                    EncodedLayoutTerminator::Jump {
                        instruction: EncodedLayoutRow {
                            id: SelectedInstructionId(term_id),
                            kind: EncodedLayoutOperation::Ordinary,
                        },
                        successor: EncodedLayoutSuccessor {
                            psi_edge: Some(EdgeId::new(u64::from(index + 1)).unwrap()),
                            block: SelectedBlockId(index + 1),
                        },
                    },
                    jump_row(term_id),
                )
            } else if index == 41 || index == 42 {
                let target = if index == 41 { 42 } else { 41 };
                (
                    0,
                    EncodedLayoutTerminator::Jump {
                        instruction: EncodedLayoutRow {
                            id: SelectedInstructionId(term_id),
                            kind: EncodedLayoutOperation::Ordinary,
                        },
                        successor: EncodedLayoutSuccessor {
                            psi_edge: Some(EdgeId::new(u64::from(index + 1)).unwrap()),
                            block: SelectedBlockId(target),
                        },
                    },
                    jump_row(term_id),
                )
            } else {
                (
                    4,
                    EncodedLayoutTerminator::Return {
                        instruction: EncodedLayoutRow {
                            id: SelectedInstructionId(term_id),
                            kind: EncodedLayoutOperation::Ordinary,
                        },
                    },
                    encoded_row(term_id, 4),
                )
            };
            owned_blocks.push(EncodedLayoutBlock {
                id: SelectedBlockId(index),
                instructions: vec![EncodedLayoutRow {
                    id: SelectedInstructionId(body_id),
                    kind: EncodedLayoutOperation::Ordinary,
                }],
                terminator,
            });
            rows.push((
                SelectedInstructionId(body_id),
                encoded_row(body_id, body_size),
            ));
            rows.push((SelectedInstructionId(term_id), term_row));
        }
        let pre_rows = InstructionRows::new(rows.iter().map(|(id, row)| (*id, row))).unwrap();

        // Sorted order exercises BlockPositions::Direct (zero allocation).
        let sorted_refs: Vec<&EncodedLayoutBlock> = owned_blocks.iter().collect();
        let sorted =
            resolve_baseline_branches(Architecture::Aarch64, &sorted_refs, &pre_rows).unwrap();
        for index in 0..40u32 {
            assert_eq!(sorted.resolve(SelectedBlockId(index)), SelectedBlockId(40));
            assert_eq!(
                sorted.elided_jump_target(SelectedInstructionId(index * 2 + 1)),
                Some(SelectedBlockId(40))
            );
        }
        assert_eq!(sorted.resolve(SelectedBlockId(41)), SelectedBlockId(41));
        assert_eq!(sorted.resolve(SelectedBlockId(42)), SelectedBlockId(42));
        assert!(!sorted.is_elided(SelectedInstructionId(42 * 2 + 1)));

        // Reversed order exercises BlockPositions::Sorted (`u32` index table).
        let reversed_refs: Vec<&EncodedLayoutBlock> = owned_blocks.iter().rev().collect();
        let reversed =
            resolve_baseline_branches(Architecture::Aarch64, &reversed_refs, &pre_rows).unwrap();
        for index in 0..40u32 {
            assert_eq!(
                reversed.resolve(SelectedBlockId(index)),
                SelectedBlockId(40)
            );
        }
        assert_eq!(reversed.resolve(SelectedBlockId(41)), SelectedBlockId(41));
        assert_eq!(reversed.resolve(SelectedBlockId(42)), SelectedBlockId(42));
    }
}
