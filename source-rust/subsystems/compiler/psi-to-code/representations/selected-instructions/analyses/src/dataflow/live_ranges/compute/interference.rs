//! Sweep half-open live fragments into sparse upper-triangular bitsets.
use super::{
    BlockPointDomain, LiveRangeFragment, LiveRangePoint, RegisterOperandAccess, SelectedBlockId,
    VirtualFixedConstraint, VirtualFixedConstraintSite, VirtualInterference, VirtualInterferences,
    VirtualLiveRange, VirtualOccurrence,
};
use selected_instructions::{
    EdgeRegisterTransfer, SelectedCasePayloadTransport, SelectedFunction, SelectedInstructionKind,
    SelectedValueTransport, VirtualRegisterId, terminator_successors,
};

#[derive(Clone, Copy)]
struct CopyRowState {
    parent: u32,
    root: u32,
    param_start: u32,
    param_end: u32,
    is_copy_source: bool,
}

pub(super) struct CopyEquivalenceInputs<'a> {
    pub(super) selected: &'a SelectedFunction,
    pub(super) virtual_rows: &'a [VirtualLiveRange],
    pub(super) virtual_occurrences: &'a [VirtualOccurrence],
    pub(super) virtual_fixed_constraints: &'a [VirtualFixedConstraint],
    pub(super) virtual_fragments: &'a [LiveRangeFragment],
    pub(super) block_domains: &'a [BlockPointDomain],
    pub(super) edge_transfers: &'a [EdgeRegisterTransfer],
}

#[derive(Clone, Copy)]
struct Word {
    row: u32,
    base: u32,
    bits: u64,
}

/// Borrowed graph for placement. Published plans already own runs, while
/// streaming keeps the sweep's words alive until verification or recovery.
#[derive(Clone, Copy)]
pub struct InterferenceView<'a> {
    rows: &'a [VirtualLiveRange],
    words: &'a [Word],
    published: Option<&'a VirtualInterferences>,
}

impl<'a> InterferenceView<'a> {
    pub fn published(pairs: &'a VirtualInterferences) -> Self {
        Self {
            rows: &[],
            words: &[],
            published: Some(pairs),
        }
    }

    pub fn pair_count(self) -> usize {
        if let Some(pairs) = self.published {
            return pairs.len();
        }
        self.words
            .iter()
            .map(|word| word.bits.count_ones() as usize)
            .sum()
    }

    pub fn runs(
        self,
    ) -> impl Iterator<
        Item = (
            VirtualRegisterId,
            impl Iterator<Item = VirtualRegisterId> + 'a,
        ),
    > + 'a {
        let rows = self.rows;
        let packed = self
            .words
            .chunk_by(|left, right| left.row == right.row)
            .map(move |run| (rows[run[0].row as usize].virtual_register, run, &[][..]));
        let stored = self
            .published
            .into_iter()
            .flat_map(|pairs| pairs.runs())
            .map(|(lower, ids)| (lower, &[][..], ids));
        packed.chain(stored).map(move |(lower, run, ids)| {
            let higher = run.iter().flat_map(move |word| {
                let mut bits = word.bits;
                std::iter::from_fn(move || {
                    if bits == 0 {
                        return None;
                    }
                    let row = word.base + bits.trailing_zeros();
                    bits &= bits - 1;
                    Some(rows[row as usize].virtual_register)
                })
            });
            (lower, higher.chain(ids.iter().copied()))
        })
    }

    pub fn iter(self) -> impl Iterator<Item = VirtualInterference> + 'a {
        self.runs()
            .flat_map(|(lower, ids)| ids.map(move |higher| VirtualInterference { lower, higher }))
    }

    pub fn contains(self, pair: VirtualInterference) -> bool {
        if let Some(pairs) = self.published {
            return pairs.binary_search(&pair).is_ok();
        }
        let row_of = |id: VirtualRegisterId| {
            let index = id.0 as usize;
            if self
                .rows
                .get(index)
                .is_some_and(|row| row.virtual_register == id)
            {
                Some(index)
            } else {
                self.rows
                    .binary_search_by_key(&id, |row| row.virtual_register)
                    .ok()
            }
        };
        let (Some(lower), Some(higher)) = (row_of(pair.lower), row_of(pair.higher)) else {
            return false;
        };
        let key = (lower as u32, higher as u32 & !63);
        self.words
            .binary_search_by_key(&key, |word| (word.row, word.base))
            .is_ok_and(|index| self.words[index].bits & (1 << (higher & 63)) != 0)
    }

    pub fn materialize(self) -> VirtualInterferences {
        let mut pairs: VirtualInterferences = self.iter().collect();
        if !self
            .rows
            .windows(2)
            .all(|pair| pair[0].virtual_register < pair[1].virtual_register)
        {
            pairs.sort_unstable_and_dedup();
        }
        pairs
    }
}

#[derive(Default)]
pub(super) struct InterferenceScratch {
    blocks: Vec<u32>,
    row_scratch: Vec<u32>,
    copy_rows: Vec<CopyRowState>,
    param_write_pairs: Vec<(u32, LiveRangePoint)>,
    events: Vec<(u32, u32, bool, u32)>,
    depth: Vec<u32>,
    live: Vec<u64>,
    forward: Vec<u64>,
    reverse: Vec<u64>,
    equivalent: Vec<u64>,
    words: Vec<Word>,
}

// Exchange successively larger off-diagonal bit squares. This converts
// live lower rows at a higher row's definition into higher bits per lower
// row without enumerating the set bits of a dense tile.
fn transpose(tile: &mut [u64]) {
    for (shift, mask) in [
        (1, 0x5555_5555_5555_5555u64),
        (2, 0x3333_3333_3333_3333),
        (4, 0x0f0f_0f0f_0f0f_0f0f),
        (8, 0x00ff_00ff_00ff_00ff),
        (16, 0x0000_ffff_0000_ffff),
        (32, 0x0000_0000_ffff_ffff),
    ] {
        if shift >= tile.len() {
            break;
        }
        for square in tile.chunks_exact_mut(2 * shift) {
            let (top, bottom) = square.split_at_mut(shift);
            for (upper, lower) in top.iter_mut().zip(bottom) {
                let swap = ((*upper >> shift) ^ *lower) & mask;
                *upper ^= swap << shift;
                *lower ^= swap;
            }
        }
    }
}

impl InterferenceScratch {
    pub(crate) fn buffer_bytes(&self) -> usize {
        (self.blocks.capacity() + self.row_scratch.capacity() + self.depth.capacity())
            * size_of::<u32>()
            + self.copy_rows.capacity() * size_of::<CopyRowState>()
            + self.param_write_pairs.capacity() * size_of::<(u32, LiveRangePoint)>()
            + self.events.capacity() * size_of::<(u32, u32, bool, u32)>()
            + (self.live.capacity()
                + self.forward.capacity()
                + self.reverse.capacity()
                + self.equivalent.capacity())
                * size_of::<u64>()
            + self.words.capacity() * size_of::<Word>()
    }

    pub(super) fn view<'a>(&'a self, rows: &'a [VirtualLiveRange]) -> InterferenceView<'a> {
        InterferenceView {
            rows,
            words: &self.words,
            published: None,
        }
    }

    pub(super) fn build(&mut self, inputs: CopyEquivalenceInputs<'_>) {
        let rows = inputs.virtual_rows;
        let fragments = inputs.virtual_fragments;
        let copies = self.prepare_copy_roots(inputs);
        self.sweep(rows, fragments, copies);
    }

    pub(super) fn compute(
        &mut self,
        rows: &[VirtualLiveRange],
        fragments: &[LiveRangeFragment],
    ) -> VirtualInterferences {
        self.sweep(rows, fragments, false);
        self.view(rows).materialize()
    }

    // Each stripe owns 64 lower rows. A pair overlaps exactly when one
    // fragment starts while the other is live. Capture both orientations,
    // OR across all blocks, and retain only the strict upper triangle.
    // After sorting F fragments, processing costs O(F * words + V * words).
    // Workspace is linear in F + V plus nonempty output words. Popcount
    // visits at most V * words entries, independent of edge density.
    fn sweep(&mut self, rows: &[VirtualLiveRange], fragments: &[LiveRangeFragment], copies: bool) {
        self.words.clear();
        self.events.clear();
        if rows.len() < 2 {
            return;
        }
        for (index, row) in rows.iter().enumerate() {
            for fragment in &fragments[row.fragments.as_range()] {
                if fragment.start < fragment.end {
                    self.events
                        .push((fragment.block.0, fragment.start.0, true, index as u32));
                    self.events
                        .push((fragment.block.0, fragment.end.0, false, index as u32));
                }
            }
        }
        if self.events.is_empty() {
            return;
        }
        // Ends precede starts at a shared point. Depth also covers nested
        // fragments of the same register without removing it too early.
        self.events.sort_unstable();
        let width = rows.len().div_ceil(64);
        self.depth.clear();
        self.depth.resize(rows.len(), 0);
        self.live.clear();
        self.live.resize(width, 0);
        self.reverse.resize(width * 64, 0);
        self.forward.resize(width * 64, 0);
        if copies {
            self.equivalent.resize(rows.len(), 0);
        }
        for stripe in 0..width {
            let first = stripe * 64;
            let end = (first + 64).min(rows.len());
            let stride = width - stripe;
            self.forward[..(end - first) * stride].fill(0);
            self.reverse[first..].fill(0);
            for &(_, _, start, row) in &self.events {
                let row = row as usize;
                if row < first {
                    continue;
                }
                let bit = 1u64 << (row & 63);
                if !start {
                    self.depth[row] -= 1;
                    if self.depth[row] == 0 {
                        self.live[row >> 6] &= !bit;
                    }
                    continue;
                }
                self.depth[row] += 1;
                if row < end {
                    let offset = (row - first) * stride;
                    for (target, active) in self.forward[offset..offset + stride]
                        .iter_mut()
                        .zip(&self.live[stripe..])
                    {
                        *target |= active;
                    }
                }
                self.reverse[row] |= self.live[stripe];
                self.live[row >> 6] |= bit;
            }
            for column in stripe..width {
                let base = column * 64;
                // Only the last diagonal tile can be smaller than 64 in
                // both dimensions. Keep tiny functions off the full transpose.
                let side = if column == stripe {
                    (end - first).next_power_of_two()
                } else {
                    64
                };
                let tile = &mut self.reverse[base..base + side];
                if tile.iter().any(|&bits| bits != 0) {
                    transpose(tile);
                    for (offset, &bits) in tile[..end - first].iter().enumerate() {
                        self.forward[offset * stride + column - stripe] |= bits;
                    }
                }
                if copies {
                    // Each root is class homogeneous by construction. Clear
                    // the entire equivalence class before counting or emitting.
                    let group = &self.copy_rows[base..(base + 64).min(rows.len())];
                    for (bit, row) in group.iter().enumerate() {
                        self.equivalent[row.root as usize] |= 1 << bit;
                    }
                    for (offset, row) in self.copy_rows[first..end].iter().enumerate() {
                        self.forward[offset * stride + column - stripe] &=
                            !self.equivalent[row.root as usize];
                    }
                    for row in group {
                        self.equivalent[row.root as usize] = 0;
                    }
                }
            }
            for row in first..end {
                let offset = (row - first) * stride;
                let chunk = &mut self.forward[offset..offset + stride];
                // Keep only neighbors strictly above this row, including
                // the empty diagonal suffix at bit 63.
                chunk[0] &= (u64::MAX - 1) << (row - first);
                for (column, &bits) in chunk.iter().enumerate() {
                    if bits != 0 {
                        self.words.push(Word {
                            row: row as u32,
                            base: ((stripe + column) * 64) as u32,
                            bits,
                        });
                    }
                }
            }
        }
    }
}

#[cfg(test)]
fn interference(
    rows: &[VirtualLiveRange],
    fragments: &[LiveRangeFragment],
) -> VirtualInterferences {
    InterferenceScratch::default().compute(rows, fragments)
}

#[inline]
fn is_pure_same_class_copy(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::CopyFloat64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::PackedCopy256Reg
            | SelectedInstructionKind::PackedCopy512Reg
    )
}

#[inline]
fn register_live_at(fragments: &[LiveRangeFragment], point: LiveRangePoint) -> bool {
    if fragments.len() <= 8 {
        return fragments
            .iter()
            .any(|fragment| fragment.start <= point && point < fragment.end);
    }
    let position = fragments.partition_point(|fragment| fragment.start <= point);
    position > 0 && point < fragments[position - 1].end
}

impl InterferenceScratch {
    /// Filters out false interference edges between value-equivalent pure copies.
    ///
    /// Interval-overlap interference marks `dst = Copy(src)` as conflicting with
    /// `src` whenever `src` remains live after the copy (for example, base-pointer
    /// copies feeding `[base + offset]` loads/stores). When `dst` is defined solely
    /// by a pure same-class register copy from `src` and `src` is never written
    /// while `dst` is live, both registers hold the exact same value throughout
    /// their overlap and may safely share one physical register.
    fn prepare_copy_roots(&mut self, inputs: CopyEquivalenceInputs<'_>) -> bool {
        let scratch = self;
        let CopyEquivalenceInputs {
            selected,
            virtual_rows,
            virtual_occurrences,
            virtual_fixed_constraints,
            virtual_fragments,
            block_domains,
            edge_transfers,
        } = inputs;
        const NO_ROW: u32 = u32::MAX;
        const MULTI_COPY: u32 = u32::MAX - 1;
        let row_count = virtual_rows.len();
        if row_count <= 1 {
            return false;
        }

        let mut rows_identity = true;
        let mut max_reg_id = 0usize;
        for (row_index, range) in virtual_rows.iter().enumerate() {
            let reg_id = range.virtual_register.0 as usize;
            if reg_id != row_index {
                rows_identity = false;
            }
            if reg_id > max_reg_id {
                max_reg_id = reg_id;
            }
        }
        scratch.row_scratch.clear();
        if !rows_identity {
            scratch.row_scratch.resize(max_reg_id + 1, NO_ROW);
            for (row_index, range) in virtual_rows.iter().enumerate() {
                let slot = &mut scratch.row_scratch[range.virtual_register.0 as usize];
                if *slot == NO_ROW {
                    *slot = row_index as u32;
                }
            }
        }
        let register_to_row = &scratch.row_scratch;
        let lookup_row = |register: VirtualRegisterId| -> Option<usize> {
            let reg_id = register.0 as usize;
            if rows_identity {
                (reg_id < row_count).then_some(reg_id)
            } else {
                register_to_row
                    .get(reg_id)
                    .copied()
                    .filter(|&row| row != NO_ROW)
                    .map(|row| row as usize)
            }
        };

        // Collect candidate pure same-class copies first so eligibility checks and
        // parameter-write collection only touch registers that actually participate
        // in a copy chain.
        scratch.copy_rows.clear();
        scratch.copy_rows.resize(
            row_count,
            CopyRowState {
                parent: NO_ROW,
                root: 0,
                param_start: 0,
                param_end: 0,
                is_copy_source: false,
            },
        );
        let copy_rows = &mut scratch.copy_rows;
        let mut candidate_copy_count = 0usize;
        for (block_index, block) in selected.blocks.iter().enumerate() {
            if let Some((affinities, false)) = selected.blocks.block_copy_affinities(block_index)
                && affinities.is_empty()
            {
                continue;
            }
            let mut process_copy = |instruction: &selected_instructions::SelectedInstruction| {
                if !is_pure_same_class_copy(instruction.kind) {
                    return;
                }
                let [source_op, dest_op] = instruction.operands.as_slice() else {
                    return;
                };
                if source_op.access != RegisterOperandAccess::Use
                    || dest_op.access != RegisterOperandAccess::Def
                    || source_op.early_clobber
                    || dest_op.early_clobber
                    || source_op.virtual_register == dest_op.virtual_register
                {
                    return;
                }
                let (Some(source_row), Some(dest_row)) = (
                    lookup_row(source_op.virtual_register),
                    lookup_row(dest_op.virtual_register),
                ) else {
                    return;
                };
                if virtual_rows[source_row].class != virtual_rows[dest_row].class {
                    return;
                }
                let existing_parent = copy_rows[dest_row].parent;
                if existing_parent == NO_ROW {
                    copy_rows[dest_row].parent = source_row as u32;
                    candidate_copy_count += 1;
                } else if existing_parent != MULTI_COPY {
                    copy_rows[dest_row].parent = MULTI_COPY;
                    candidate_copy_count -= 1;
                }
            };
            if let Some(copy_indices) = selected.blocks.block_pure_copy_indices(block_index) {
                for &instruction_index in copy_indices {
                    process_copy(&block.instructions[instruction_index as usize]);
                }
            } else {
                for instruction in &block.instructions {
                    process_copy(instruction);
                }
            }
        }
        if candidate_copy_count == 0 {
            return false;
        }

        let max_block_id = block_domains
            .iter()
            .map(|domain| domain.block.0 as usize)
            .max()
            .unwrap_or(0);
        scratch.blocks.clear();
        scratch.blocks.resize(max_block_id + 1, u32::MAX);
        let blocks = &mut scratch.blocks;
        for domain in block_domains {
            blocks[domain.block.0 as usize] = domain.start.0;
        }
        let block_start_of = |block: SelectedBlockId| -> Option<LiveRangePoint> {
            blocks
                .get(block.0 as usize)
                .copied()
                .filter(|&point| point != u32::MAX)
                .map(LiveRangePoint)
        };
        let entry_block_start = block_start_of(selected.entry_block);

        for (row_index, row_state) in copy_rows.iter_mut().enumerate() {
            if row_state.parent >= MULTI_COPY {
                continue;
            }
            let range = &virtual_rows[row_index];
            let mut def_count = 0u32;
            let mut has_use_def = false;
            for occurrence in &virtual_occurrences[range.occurrences.as_range()] {
                match occurrence.access {
                    RegisterOperandAccess::Use => {}
                    RegisterOperandAccess::Def => def_count += 1,
                    RegisterOperandAccess::UseDef => has_use_def = true,
                }
            }
            let has_entry_constraint = virtual_fixed_constraints
                [range.fixed_constraints.as_range()]
            .iter()
            .any(|constraint| matches!(constraint.site, VirtualFixedConstraintSite::Entry));
            let live_at_entry = entry_block_start.is_some_and(|entry_start| {
                register_live_at(&virtual_fragments[range.fragments.as_range()], entry_start)
            });
            if def_count != 1 || has_use_def || has_entry_constraint || live_at_entry {
                row_state.parent = NO_ROW;
                candidate_copy_count -= 1;
            }
        }
        if candidate_copy_count == 0 {
            return false;
        }

        for row_index in 0..row_count {
            let parent = copy_rows[row_index].parent;
            if parent < MULTI_COPY {
                copy_rows[parent as usize].is_copy_source = true;
            }
        }

        scratch.param_write_pairs.clear();
        let parameter_write_pairs = &mut scratch.param_write_pairs;
        let mut record_param_write =
            |parameter: VirtualRegisterId, target_block: SelectedBlockId| {
                if let Some(param_row) = lookup_row(parameter) {
                    if copy_rows[param_row].parent < MULTI_COPY {
                        copy_rows[param_row].parent = NO_ROW;
                        candidate_copy_count -= 1;
                    }
                    if copy_rows[param_row].is_copy_source
                        && let Some(start_point) = block_start_of(target_block)
                    {
                        parameter_write_pairs.push((param_row as u32, start_point));
                    }
                }
            };
        for transfer in edge_transfers {
            record_param_write(transfer.parameter, transfer.target);
        }
        for block in &selected.blocks {
            for successor in terminator_successors(&block.terminator) {
                for binding in &successor.bindings {
                    if let SelectedValueTransport::Registers { parameter, .. } = binding.transport {
                        record_param_write(parameter, successor.block);
                    }
                }
                if let Some(case) = &successor.structural_case {
                    for payload in &case.payloads {
                        if let SelectedCasePayloadTransport::Registers { parameter, .. } =
                            payload.transport
                        {
                            record_param_write(parameter, successor.block);
                        }
                    }
                }
            }
        }
        if candidate_copy_count == 0 {
            return false;
        }

        if parameter_write_pairs.len() > 1 {
            parameter_write_pairs.sort_unstable();
            parameter_write_pairs.dedup();
        }
        for (pair_index, &(row_id, _)) in parameter_write_pairs.iter().enumerate() {
            let slot = &mut copy_rows[row_id as usize];
            let pos = pair_index as u32;
            if slot.param_start == slot.param_end {
                slot.param_start = pos;
            }
            slot.param_end = pos + 1;
        }

        let source_written_while_dest_live = |copy_rows: &[CopyRowState],
                                              source_row: usize,
                                              dest_row: usize|
         -> bool {
            let dest_fragments = &virtual_fragments[virtual_rows[dest_row].fragments.as_range()];
            if dest_fragments.is_empty() {
                return false;
            }
            for occurrence in &virtual_occurrences[virtual_rows[source_row].occurrences.as_range()]
            {
                if occurrence.access != RegisterOperandAccess::Use
                    && register_live_at(dest_fragments, occurrence.point)
                {
                    return true;
                }
            }
            let source = copy_rows[source_row];
            let start = source.param_start as usize;
            let end = source.param_end as usize;
            for &(_, entry_point) in &parameter_write_pairs[start..end] {
                if register_live_at(dest_fragments, entry_point) {
                    return true;
                }
            }
            false
        };

        let mut any_valid_copy = false;
        for dest_row in 0..row_count {
            let source_row = copy_rows[dest_row].parent;
            if source_row >= MULTI_COPY {
                continue;
            }
            if source_written_while_dest_live(copy_rows, source_row as usize, dest_row) {
                copy_rows[dest_row].parent = NO_ROW;
            } else {
                any_valid_copy = true;
            }
        }
        if !any_valid_copy {
            return false;
        }

        for (row_index, row_state) in copy_rows.iter_mut().enumerate() {
            row_state.root = row_index as u32;
        }
        for row_index in 0..row_count {
            let direct_parent = copy_rows[row_index].parent;
            if direct_parent >= MULTI_COPY {
                continue;
            }
            let mut root = direct_parent as usize;
            let mut steps = 0usize;
            while steps < row_count {
                let next = copy_rows[root].parent;
                if next >= MULTI_COPY {
                    break;
                }
                let next_row = next as usize;
                if next_row == row_index
                    || virtual_rows[next_row].class != virtual_rows[row_index].class
                    || source_written_while_dest_live(copy_rows, next_row, row_index)
                {
                    break;
                }
                root = next_row;
                steps += 1;
            }
            if root != row_index
                && (steps == 0 || !source_written_while_dest_live(copy_rows, root, row_index))
            {
                copy_rows[row_index].root = root as u32;
            }
        }

        true
    }
}

#[cfg(test)]
mod tests;
