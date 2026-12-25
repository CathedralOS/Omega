// Proposes per-machine `ReleaseReference` disposal candidates from descriptor liveness, fixed-index symmetry, and child-before-parent release ordering for the affine storage walk to verify.

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use super::fixed_index_symmetry::{
    FixedIndexSymmetry, FlatLocationMap, SlotSymmetryExpansion, SlotSymmetryGroup,
    group_symmetric_slots,
};
use crate::descriptor_lifetimes::{
    CompactLifetime, DeadTailCutoff, DescriptorLocation, DescriptorPosition, FlowPredecessors,
    StructuralTypeIndex, descriptor_continuation_locations_indexed,
    descriptor_entry_lifetime_compact_indexed, descriptor_location_lifetime_compact_indexed,
    descriptor_location_lifetime_with_contents_indexed,
};
use crate::descriptor_results::{
    DescriptorAnalysis, DescriptorCallOrigin, DescriptorSlotKind, DescriptorSourceOrigin,
    FlatIdMap, FlatIdSet,
};
use crate::descriptors::row_source::DescriptorRowSource;
use crate::module_analyses::DescriptorRows;
use arena::IdTable;
use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, PlaceId};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralArgument, TerminalModule, Terminator,
};

#[derive(Debug, PartialEq)]
pub struct Candidate {
    pub argument: StructuralArgument,
}

/// One packed release list per machine. Each sorted position stores the
/// exclusive end of its group, so adjacent positions share a boundary.
#[derive(Debug, Default, PartialEq)]
pub struct Candidates {
    entries: Vec<(DescriptorPosition, usize)>, // Sorted by `DescriptorPosition`; stores exclusive end offset into `releases`.
    releases: Vec<Candidate>, // Contiguous packed groups sliced by adjacent `entries` boundaries.
}

impl Candidates {
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
            releases: Vec::new(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    fn find_position(&self, position: DescriptorPosition) -> Result<usize, usize> {
        let Some(&(first_key, _)) = self.entries.first() else {
            return Err(0);
        };
        match position.cmp(&first_key) {
            std::cmp::Ordering::Less => return Err(0),
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Greater => {}
        }
        let last_index = self.entries.len() - 1;
        let last_key = self.entries[last_index].0;
        match position.cmp(&last_key) {
            std::cmp::Ordering::Greater => return Err(self.entries.len()),
            std::cmp::Ordering::Equal => return Ok(last_index),
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            return Err(1);
        }
        let index = 1 + self.entries[1..last_index].partition_point(|(key, _)| *key < position);
        if self.entries[index].0 == position {
            Ok(index)
        } else {
            Err(index)
        }
    }

    fn start(&self, index: usize) -> usize {
        self.entries[..index].last().map_or(0, |&(_, end)| end)
    }

    fn group(&self, index: usize) -> (&DescriptorPosition, &[Candidate]) {
        let (position, end) = &self.entries[index];
        (position, &self.releases[self.start(index)..*end])
    }

    pub fn get(&self, position: &DescriptorPosition) -> Option<&[Candidate]> {
        self.find_position(*position)
            .ok()
            .map(|index| self.group(index).1)
    }

    pub fn iter(&self) -> CandidateGroups<'_> {
        CandidateGroups {
            table: self,
            indices: 0..self.len(),
        }
    }

    pub fn keys(&self) -> impl Iterator<Item = &DescriptorPosition> {
        self.entries.iter().map(|(key, _)| key)
    }

    pub fn values(&self) -> impl Iterator<Item = &[Candidate]> {
        self.iter().map(|(_, group)| group)
    }

    // New positions start with an empty span. Emitters usually write in order.
    fn group_for_write(&mut self, position: DescriptorPosition) -> (usize, bool) {
        let lookup = match self.entries.last() {
            Some(&(last, _)) if position > last => Err(self.entries.len()),
            Some(&(last, _)) if position == last => Ok(self.entries.len() - 1),
            _ => self.find_position(position),
        };
        match lookup {
            Ok(index) => (index, true),
            Err(index) => {
                self.entries.insert(index, (position, self.start(index)));
                (index, false)
            }
        }
    }

    pub fn insert(
        &mut self,
        position: DescriptorPosition,
        mut candidates: Vec<Candidate>,
    ) -> Option<Vec<Candidate>> {
        let (index, replaced) = self.group_for_write(position);
        let start = self.start(index);
        let end = self.entries[index].1;
        let old_len = end - start;
        let new_len = candidates.len();

        // Return the old group in the incoming buffer. Only the difference in
        // lengths needs to cross the boundary with the following group.
        let common = old_len.min(new_len);
        self.releases[start..start + common].swap_with_slice(&mut candidates[..common]);
        match new_len.cmp(&old_len) {
            std::cmp::Ordering::Equal => return replaced.then_some(candidates),
            std::cmp::Ordering::Less => candidates.extend(self.releases.drain(start + common..end)),
            std::cmp::Ordering::Greater => {
                self.releases.splice(end..end, candidates.drain(common..));
            }
        }
        for (_, boundary) in &mut self.entries[index..] {
            *boundary = *boundary - old_len + new_len;
        }
        replaced.then_some(candidates)
    }

    /// Publish the releases just written to the tail. Only out-of-order
    /// appends move later groups. An empty append never creates a position.
    fn finish_append(&mut self, position: DescriptorPosition) {
        let previous_len = self.start(self.len());
        let added = self.releases.len() - previous_len;
        if added == 0 {
            return;
        }
        let (index, _) = self.group_for_write(position);
        let end = self.entries[index].1;
        if end < previous_len {
            self.releases[end..].rotate_right(added);
        }
        for (_, boundary) in &mut self.entries[index..] {
            *boundary += added;
        }
    }
}

impl FromIterator<(DescriptorPosition, Vec<Candidate>)> for Candidates {
    fn from_iter<T: IntoIterator<Item = (DescriptorPosition, Vec<Candidate>)>>(iter: T) -> Self {
        let mut table = Self::new();
        for (position, candidates) in iter {
            table.insert(position, candidates);
        }
        table
    }
}

impl<const N: usize> From<[(DescriptorPosition, Vec<Candidate>); N]> for Candidates {
    fn from(items: [(DescriptorPosition, Vec<Candidate>); N]) -> Self {
        items.into_iter().collect()
    }
}

/// Borrowed groups point directly into the machine's packed release list.
pub struct CandidateGroups<'a> {
    table: &'a Candidates,
    indices: std::ops::Range<usize>,
}

impl<'a> Iterator for CandidateGroups<'a> {
    type Item = (&'a DescriptorPosition, &'a [Candidate]);

    fn next(&mut self) -> Option<Self::Item> {
        self.indices.next().map(|index| self.table.group(index))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.indices.size_hint()
    }
}

impl DoubleEndedIterator for CandidateGroups<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        self.indices
            .next_back()
            .map(|index| self.table.group(index))
    }
}

impl ExactSizeIterator for CandidateGroups<'_> {}

impl<'a> IntoIterator for &'a Candidates {
    type Item = (&'a DescriptorPosition, &'a [Candidate]);
    type IntoIter = CandidateGroups<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Materialize owned groups only when a consumer takes ownership of them.
pub struct OwnedCandidateGroups {
    entries: std::vec::IntoIter<(DescriptorPosition, usize)>,
    releases: std::vec::IntoIter<Candidate>,
    start: usize,
}

impl Iterator for OwnedCandidateGroups {
    type Item = (DescriptorPosition, Vec<Candidate>);

    fn next(&mut self) -> Option<Self::Item> {
        let (position, end) = self.entries.next()?;
        let count = end - self.start;
        self.start = end;
        Some((position, self.releases.by_ref().take(count).collect()))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        self.entries.size_hint()
    }
}

impl DoubleEndedIterator for OwnedCandidateGroups {
    fn next_back(&mut self) -> Option<Self::Item> {
        let (position, end) = self.entries.next_back()?;
        let start = self
            .entries
            .as_slice()
            .last()
            .map_or(self.start, |&(_, end)| end);
        let mut group: Vec<_> = self.releases.by_ref().rev().take(end - start).collect();
        group.reverse();
        Some((position, group))
    }
}

impl ExactSizeIterator for OwnedCandidateGroups {}

impl IntoIterator for Candidates {
    type Item = (DescriptorPosition, Vec<Candidate>);
    type IntoIter = OwnedCandidateGroups;

    fn into_iter(self) -> Self::IntoIter {
        OwnedCandidateGroups {
            entries: self.entries.into_iter(),
            releases: self.releases.into_iter(),
            start: 0,
        }
    }
}

/// Semantic cause, independent of the rendered diagnostic and its location.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    InvalidIdentity,
    CyclicAncestry,
    NonFiniteInventory,
    InexactReferenceBacking,
}

impl ErrorKind {
    pub const fn is_analysis_limit(self) -> bool {
        match self {
            Self::CyclicAncestry | Self::NonFiniteInventory | Self::InexactReferenceBacking => true,
            Self::InvalidIdentity => false,
        }
    }
}

pub struct Error {
    pub kind: ErrorKind,
    pub machine: MachineId,
    pub operation: Option<OperationId>,
    pub edge: Option<EdgeId>,
    pub block: Option<BlockId>,
    pub detail: Box<str>,
}

impl Error {
    fn local(
        machine: MachineId,
        operation: Option<OperationId>,
        detail: impl Into<Box<str>>,
    ) -> Self {
        Self {
            machine,
            operation,
            edge: None,
            block: None,
            kind: ErrorKind::InvalidIdentity,
            detail: detail.into(),
        }
    }

    fn non_finite_inventory(machine: MachineId, operation: Option<OperationId>) -> Self {
        let detail = if operation.is_some() {
            "reference disposition has no finite owned slot inventory"
        } else {
            "incoming reference disposition has no finite owned slot inventory"
        };
        Self {
            kind: ErrorKind::NonFiniteInventory,
            ..Self::local(machine, operation, detail)
        }
    }

    /// Locates a reference-disposition failure at the operation or terminator
    /// edge corresponding to `position`, falling back to `fallback_operation`
    /// when `position` lands on a terminator.
    fn at_position(
        machine: &terminal_psi::TerminalMachine,
        position: DescriptorPosition,
        fallback_operation: Option<OperationId>,
        kind: ErrorKind,
        detail: impl Into<Box<str>>,
    ) -> Self {
        let block = machine.block(&position.0);
        if let Some(operation) = block
            .and_then(|block| {
                usize::try_from(position.1)
                    .ok()
                    .and_then(|operation_index| block.operations.get(operation_index))
            })
            .map(|operation| operation.id)
        {
            return Self {
                machine: machine.id,
                operation: Some(operation),
                edge: None,
                block: Some(position.0),
                kind,
                detail: detail.into(),
            };
        }
        let edge = block.and_then(|block| terminator_edge(&block.terminator));
        let operation = fallback_operation
            .or_else(|| block.and_then(|block| block.operations.last().map(|op| op.id)));
        Self {
            machine: machine.id,
            operation,
            edge,
            block: Some(position.0),
            kind,
            detail: detail.into(),
        }
    }

    fn from_graph(
        module: &TerminalModule,
        error: crate::descriptor_results::DescriptorGraphError,
    ) -> Self {
        Self {
            machine: error.machine(),
            operation: error.operation(module),
            edge: None,
            block: None,
            kind: match error {
                crate::descriptor_results::DescriptorGraphError::InexactReferenceBacking {
                    ..
                } => ErrorKind::InexactReferenceBacking,
                crate::descriptor_results::DescriptorGraphError::MissingOrAmbiguousMachine(_)
                | crate::descriptor_results::DescriptorGraphError::IncompleteMachine { .. } => {
                    ErrorKind::InvalidIdentity
                }
            },
            detail: error.in_module(module).into(),
        }
    }
}

fn terminator_edge(terminator: &Terminator) -> Option<EdgeId> {
    match terminator {
        Terminator::EliminateEmpty { edge, .. }
        | Terminator::InvokeNoNormal { edge, .. }
        | Terminator::ExternalCompletion { edge, .. }
        | Terminator::Jump { edge, .. }
        | Terminator::Return { edge, .. }
        | Terminator::ReturnUnit { edge, .. }
        | Terminator::ReturnStructural { edge, .. }
        | Terminator::Crash { edge, .. }
        | Terminator::PrivilegeExit { edge, .. } => Some(*edge),
        Terminator::Conditional { when_true, .. } => Some(when_true.edge),
        Terminator::StructuralCase { cases, .. } => cases.first().map(|case| case.edge),
    }
}

fn operation_at(
    machine: &terminal_psi::TerminalMachine,
    position: DescriptorPosition,
) -> Option<OperationId> {
    let index = usize::try_from(position.1).ok()?;
    machine
        .block(&position.0)?
        .operations
        .get(index)
        .map(|operation| operation.id)
}

fn contains_machine_id(sorted_ids: &[MachineId], target: MachineId) -> bool {
    let Some(&first) = sorted_ids.first() else {
        return false;
    };
    if target <= first {
        return target == first;
    }
    let last_index = sorted_ids.len() - 1;
    let last = sorted_ids[last_index];
    if target >= last {
        return target == last;
    }
    if last_index <= 1 {
        return false;
    }
    if let Some(slot) = target
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted_ids.get(slot) == Some(&target)
    {
        return true;
    }
    if let Some(offset) = target
        .get()
        .checked_sub(first.get())
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted_ids.get(offset) == Some(&target)
    {
        return true;
    }
    sorted_ids[1..last_index].binary_search(&target).is_ok()
}

#[inline]
fn mix_invocation_owner(owner: crate::descriptor_results::DescriptorInvocationOwner) -> usize {
    use crate::descriptor_results::DescriptorInvocationOwner;
    let (tag, primary, secondary) = match owner {
        DescriptorInvocationOwner::Operation(operation) => (1u64, operation.get(), 0u64),
        DescriptorInvocationOwner::InvokeNoNormal(edge) => (2u64, edge.get(), 0u64),
        DescriptorInvocationOwner::Cleanup {
            edge,
            action_ordinal,
        } => (3u64, edge.get(), action_ordinal as u64),
    };
    let mut mixed = primary.wrapping_mul(0x9e37_79b9_7f4a_7c15)
        ^ secondary.wrapping_mul(0xbf58_476d_1ce4_e5b9)
        ^ tag;
    mixed ^= mixed >> 30;
    mixed = mixed.wrapping_mul(0x94d0_49bb_1331_11eb);
    (mixed ^ (mixed >> 31)) as usize
}

enum SeenInvocationOwners {
    Empty,
    Small(Vec<crate::descriptor_results::DescriptorInvocationOwner>),
    Open(Vec<Option<crate::descriptor_results::DescriptorInvocationOwner>>),
}

impl SeenInvocationOwners {
    fn for_call_count(call_count: usize) -> Self {
        if call_count <= 1 {
            Self::Empty
        } else if call_count <= 8 {
            Self::Small(Vec::with_capacity(call_count))
        } else {
            let slot_count = (call_count * 2).next_power_of_two();
            Self::Open(vec![None; slot_count])
        }
    }

    fn insert(&mut self, owner: crate::descriptor_results::DescriptorInvocationOwner) -> bool {
        match self {
            Self::Empty => true,
            Self::Small(seen) => {
                if seen.contains(&owner) {
                    return false;
                }
                seen.push(owner);
                true
            }
            Self::Open(slots) => {
                let mask = slots.len() - 1;
                let mut slot_index = mix_invocation_owner(owner) & mask;
                loop {
                    match slots[slot_index] {
                        Some(existing) if existing == owner => return false,
                        Some(_) => slot_index = (slot_index + 1) & mask,
                        None => {
                            slots[slot_index] = Some(owner);
                            return true;
                        }
                    }
                }
            }
        }
    }
}

/// Identifies an operation that formed a retained-loan ancestry edge involving
/// the remaining cyclic descriptors in `selected`, falling back to any
/// retained-loan formation in the machine when ancestry passed through block
/// parameters. Only called on the cyclic-ancestry error path.
fn cyclic_birth_operation(
    machine: &terminal_psi::TerminalMachine,
    retained_inputs: &[(DescriptorPosition, Vec<(DescriptorLocation, usize)>)],
    selected: &[(DescriptorLocation, Option<Candidate>)],
) -> Option<OperationId> {
    let is_selected = |target: &DescriptorLocation| {
        let Some((first_loc, first_cand)) = selected.first() else {
            return false;
        };
        match target.cmp(first_loc) {
            std::cmp::Ordering::Less => return false,
            std::cmp::Ordering::Equal => return first_cand.is_some(),
            std::cmp::Ordering::Greater => {}
        }
        let last_index = selected.len() - 1;
        let (last_loc, last_cand) = &selected[last_index];
        match target.cmp(last_loc) {
            std::cmp::Ordering::Greater => return false,
            std::cmp::Ordering::Equal => return last_cand.is_some(),
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            return false;
        }
        selected[1..last_index]
            .binary_search_by(|(loc, _)| loc.cmp(target))
            .ok()
            .is_some_and(|offset| selected[1 + offset].1.is_some())
    };
    retained_inputs
        .iter()
        .find_map(|&(birth, ref inputs)| {
            inputs
                .iter()
                .any(|(parent, _)| is_selected(parent))
                .then(|| operation_at(machine, birth))
                .flatten()
        })
        .or_else(|| {
            retained_inputs
                .iter()
                .find_map(|&(birth, _)| operation_at(machine, birth))
        })
}

mod block_graph_and_cutoff;
mod dependencies_and_windows;
mod machine_candidates;
#[cfg(test)]
mod tests;

use block_graph_and_cutoff::*;
pub use block_graph_and_cutoff::{
    candidates, candidates_for_machines, candidates_for_machines_in, candidates_in,
    dead_tail_cutoff, dead_tail_cutoff_indexed,
};
use dependencies_and_windows::*;
use machine_candidates::*;

struct BlockGraphCycles {
    is_acyclic: bool,
    dense: bool,
    ids: Vec<BlockId>,
    /// True when the block can reach itself in the block graph (part of a loop).
    in_cycle: Vec<bool>,
    /// True when the block has an internal backward edge or an inter-block entry
    /// at ordinal > 0, disqualifying single-block dead-tail cutoffs in it.
    unsafe_block: Vec<bool>,
}

impl BlockGraphCycles {
    fn slot_of(&self, id: BlockId) -> Option<usize> {
        if self.dense {
            let slot = usize::try_from(id.get().checked_sub(1)?).ok()?;
            (slot < self.in_cycle.len()).then_some(slot)
        } else {
            let &first = self.ids.first()?;
            if id <= first {
                return (id == first).then_some(0);
            }
            let last_index = self.ids.len() - 1;
            let last = self.ids[last_index];
            if id >= last {
                return (id == last).then_some(last_index);
            }
            if last_index <= 1 {
                return None;
            }
            if let Some(offset) = id
                .get()
                .checked_sub(first.get())
                .and_then(|slot| usize::try_from(slot).ok())
                && self.ids.get(offset) == Some(&id)
            {
                return Some(offset);
            }
            self.ids[1..last_index]
                .binary_search(&id)
                .ok()
                .map(|slot| 1 + slot)
        }
    }
}

#[derive(Clone, Default)]
struct BlockVisit {
    successors: std::ops::Range<usize>,
    // One-based links thread both stacks through the visits. Zero ends a stack.
    parent: usize,
    previous: usize,
    discovery: usize,
    // Zero after the block leaves the component stack.
    lowlink: usize,
}

struct MachineCandidatesScratch {
    raw_dead_by_pos: Vec<(u32, DescriptorLocation)>,
    dead_or_dep: arena::EpochMarks,
    overflow_dead: Vec<(DescriptorPosition, DescriptorLocation)>,
    live: PositionMap<Vec<DescriptorLocation>>,
    dependencies: PositionMap<Vec<(DescriptorLocation, DescriptorLocation)>>,
    lifetimes: Vec<crate::descriptor_lifetimes::DescriptorLifetime>,
    shared_windows: Vec<(DescriptorPosition, DescriptorLocation, usize)>,
    compact_lifetimes: Vec<CompactLifetime>,
    retained_inputs: Vec<(DescriptorPosition, Vec<(DescriptorLocation, usize)>)>,
    deferred_live_retained: Vec<
        Vec<(
            DescriptorPosition,
            crate::descriptor_results::FlatIdSet<DescriptorLocation>,
        )>,
    >,
    overflow_dead_grouped: FlatLocationMap,
    dead_entries: Vec<(DescriptorPosition, Vec<DescriptorLocation>)>,
    selected: Vec<(DescriptorLocation, Option<Candidate>)>,
    retained_by_pos: Vec<u32>,
    retained_overflow: arena::FlatFnvMap<(u64, u64), u32>,
    matched_child: arena::EpochMarks,
    live_parents: LiveParents,
    release_order: ReleaseOrder,
}

impl Default for MachineCandidatesScratch {
    fn default() -> Self {
        Self {
            raw_dead_by_pos: Vec::new(),
            dead_or_dep: arena::EpochMarks::new(0),
            overflow_dead: Vec::new(),
            live: PositionMap::default(),
            dependencies: PositionMap::default(),
            lifetimes: Vec::new(),
            shared_windows: Vec::new(),
            compact_lifetimes: Vec::new(),
            retained_inputs: Vec::new(),
            deferred_live_retained: Vec::new(),
            overflow_dead_grouped: FlatLocationMap::default(),
            dead_entries: Vec::new(),
            selected: Vec::new(),
            retained_by_pos: Vec::new(),
            retained_overflow: arena::FlatFnvMap::new(),
            matched_child: arena::EpochMarks::new(0),
            live_parents: LiveParents::default(),
            release_order: ReleaseOrder::default(),
        }
    }
}

impl MachineCandidatesScratch {
    #[inline]
    fn reset(&mut self, pos_count: usize) {
        self.raw_dead_by_pos.clear();
        self.dead_or_dep.clear_and_resize(pos_count);
        self.overflow_dead.clear();
        self.live.reset(pos_count);
        self.dependencies.reset(pos_count);
        self.lifetimes.clear();
        self.shared_windows.clear();
        self.compact_lifetimes.clear();
        self.retained_inputs.clear();
        self.deferred_live_retained.clear();
        self.overflow_dead_grouped.clear();
        self.dead_entries.clear();
        self.selected.clear();
        self.retained_overflow.clear();
    }
}

#[derive(Clone, Copy, Default)]
struct ReleaseSlot {
    parent_end: usize,
    remaining_children: usize,
}

/// Scratch for one machine, reused across all its release positions.
#[derive(Default)]
struct ReleaseOrder {
    slots: Vec<ReleaseSlot>, // Parallel to `selected`; holds packed `parent_end` offsets and `remaining_children` counts.
    parents: Vec<usize>,     // Contiguous CSR adjacency list of parent slot indices per child.
    work: Vec<Reverse<usize>>, // Reused first for ancestor pruning, then heapified for lexicographic topological emission.
}

impl ReleaseOrder {
    fn parent_range(&self, child: usize) -> std::ops::Range<usize> {
        let start = child
            .checked_sub(1)
            .map_or(0, |previous| self.slots[previous].parent_end);
        start..self.slots[child].parent_end
    }

    /// On a cycle, leave the blocked candidates in place for the diagnostic.
    fn emit(
        &mut self,
        selected: &mut [(DescriptorLocation, Option<Candidate>)],
        dependencies: &[(DescriptorLocation, DescriptorLocation)],
        ordered: &mut Vec<Candidate>,
    ) -> bool {
        self.slots.clear();
        self.slots.resize(selected.len(), ReleaseSlot::default());
        self.parents.clear();
        self.parents.reserve(dependencies.len().min(selected.len()));
        self.work.clear();
        self.work.reserve(selected.len());

        // Both tables are sorted by location. Resolve each child once and
        // pack its parent slots contiguously, in dependency order.
        debug_assert!(selected.is_sorted_by(|left, right| left.0 < right.0));
        debug_assert!(dependencies.is_sorted());
        for group in dependencies.chunk_by(|left, right| left.0 == right.0) {
            let child = selected.binary_search_by(|(location, _)| location.cmp(&group[0].0));
            for (_, parent) in group {
                let Ok(parent_slot) =
                    selected.binary_search_by(|(location, _)| location.cmp(parent))
                else {
                    continue;
                };
                if let Ok(child_slot) = child {
                    self.parents.push(parent_slot);
                    self.slots[child_slot].parent_end += 1;
                    self.slots[parent_slot].remaining_children += 1;
                } else if selected[parent_slot].1.take().is_some() {
                    self.work.push(Reverse(parent_slot));
                }
            }
        }
        let mut end = 0;
        for slot in &mut self.slots {
            end += slot.parent_end;
            slot.parent_end = end;
        }

        // A surviving child keeps its entire ancestry alive. Remove each
        // ancestor once, including when a retained loan reaches a cycle.
        while let Some(Reverse(child)) = self.work.pop() {
            for &parent in &self.parents[self.parent_range(child)] {
                if selected[parent].1.take().is_some() {
                    self.work.push(Reverse(parent));
                }
            }
        }

        // Heapify the same work buffer. Always release the lexicographically
        // first ready location, even when a smaller parent just became ready.
        let mut remaining = 0;
        for (slot, (_, candidate)) in selected.iter().enumerate() {
            if candidate.is_some() {
                remaining += 1;
                if self.slots[slot].remaining_children == 0 {
                    self.work.push(Reverse(slot));
                }
            }
        }
        let mut ready = BinaryHeap::from(std::mem::take(&mut self.work));
        let start = ordered.len();
        ordered.reserve(remaining);
        while let Some(Reverse(child)) = ready.pop() {
            ordered.push(selected[child].1.take().expect("selected reference end"));
            for &parent in &self.parents[self.parent_range(child)] {
                if selected[parent].1.is_none() {
                    continue;
                }
                self.slots[parent].remaining_children -= 1;
                if self.slots[parent].remaining_children == 0 {
                    ready.push(Reverse(parent));
                }
            }
        }
        self.work = ready.into_vec();
        if ordered.len() - start != remaining {
            ordered.truncate(start);
            return false;
        }
        true
    }
}

/// Inline-first open-addressed lookup table mapping descriptor segment
/// sequences to their resolved structural segment sequences per root type.
#[derive(Default)]
struct ResolvedSegmentTable {
    entries: Vec<(
        u64,
        Vec<crate::descriptor_lifetimes::DescriptorPathSegment>,
        Option<Vec<terminal_psi::StructuralPathSegment>>,
    )>,
    slots: Option<Box<[u32]>>,
}

impl ResolvedSegmentTable {
    const INLINE_LIMIT: usize = 16;
    const EMPTY_SLOT: u32 = u32::MAX;

    fn encode_slot(entry_index: usize) -> u32 {
        u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != Self::EMPTY_SLOT)
            .expect("ResolvedSegmentTable entry index fits in u32 slot")
    }

    fn hash_segments(segments: &[crate::descriptor_lifetimes::DescriptorPathSegment]) -> u64 {
        use std::hash::BuildHasher as _;
        arena::BuildIndexHasher.hash_one(segments)
    }

    fn get_or_try_insert_with<E>(
        &mut self,
        segments: &[crate::descriptor_lifetimes::DescriptorPathSegment],
        build: impl FnOnce() -> Result<Option<Vec<terminal_psi::StructuralPathSegment>>, E>,
    ) -> Result<Option<&[terminal_psi::StructuralPathSegment]>, E> {
        let hash = Self::hash_segments(segments);
        if let Some(slots) = &self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (hash as usize) & mask;
            while slots[slot_position] != Self::EMPTY_SLOT {
                let entry_index = slots[slot_position] as usize;
                let (entry_hash, entry_segments, _) = &self.entries[entry_index];
                if *entry_hash == hash && entry_segments.as_slice() == segments {
                    return Ok(self.entries[entry_index].2.as_deref());
                }
                slot_position = (slot_position + 1) & mask;
            }
        } else if let Some(entry_index) =
            self.entries
                .iter()
                .position(|(entry_hash, entry_segments, _)| {
                    *entry_hash == hash && entry_segments.as_slice() == segments
                })
        {
            return Ok(self.entries[entry_index].2.as_deref());
        }

        let resolved = build()?;
        let entry_index = self.entries.len();
        self.entries.push((hash, segments.to_vec(), resolved));
        if self.slots.is_none() {
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild_slots((Self::INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
        } else if let Some(slots) = &self.slots
            && self.entries.len() * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        } else if let Some(slots) = &mut self.slots {
            let mask = slots.len() - 1;
            let mut slot_position = (hash as usize) & mask;
            while slots[slot_position] != Self::EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Self::encode_slot(entry_index);
        }
        Ok(self.entries[entry_index].2.as_deref())
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![Self::EMPTY_SLOT; capacity].into_boxed_slice();
        let mask = capacity - 1;
        for (entry_index, (entry_hash, _, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (*entry_hash as usize) & mask;
            while slots[slot_position] != Self::EMPTY_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Self::encode_slot(entry_index);
        }
        self.slots = Some(slots);
    }
}

/// Direct-indexed dense + open-addressed overflow table keyed by `StructuralTypeId`.
/// Dense IDs (`< 4096`) index directly into `dense` in O(1); sparse IDs spill
/// into a Structure-of-Arrays open-addressed table (`0` = empty sentinel since
/// `StructuralTypeId` wraps `NonZeroU64`).
struct StructuralTypeTable<V> {
    dense: Vec<Option<V>>,
    overflow_keys: Vec<u64>,
    overflow_values: Vec<Option<V>>,
    overflow_occupied: usize,
}

impl<V> StructuralTypeTable<V> {
    const MAX_DENSE_LEN: usize = 4096;
    const INITIAL_OVERFLOW_SLOTS: usize = 16;

    fn new() -> Self {
        Self {
            dense: Vec::new(),
            overflow_keys: Vec::new(),
            overflow_values: Vec::new(),
            overflow_occupied: 0,
        }
    }

    #[inline]
    fn mix_type_id(raw_id: u64) -> usize {
        let mut mixed = raw_id.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        (mixed ^ (mixed >> 27)) as usize
    }

    #[cold]
    fn grow_overflow(&mut self) {
        let next_slots = if self.overflow_keys.is_empty() {
            Self::INITIAL_OVERFLOW_SLOTS
        } else {
            self.overflow_keys.len() * 2
        };
        let mask = next_slots - 1;
        let mut next_keys = vec![0u64; next_slots];
        let mut next_values = Vec::with_capacity(next_slots);
        next_values.resize_with(next_slots, || None);
        for (existing_key, existing_value) in self
            .overflow_keys
            .drain(..)
            .zip(self.overflow_values.drain(..))
        {
            if existing_key == 0 {
                continue;
            }
            let mut slot_index = Self::mix_type_id(existing_key) & mask;
            while next_keys[slot_index] != 0 {
                slot_index = (slot_index + 1) & mask;
            }
            next_keys[slot_index] = existing_key;
            next_values[slot_index] = existing_value;
        }
        self.overflow_keys = next_keys;
        self.overflow_values = next_values;
    }

    fn get_or_insert_with(
        &mut self,
        type_id: semantic_vocabulary::StructuralTypeId,
        init: impl FnOnce() -> V,
    ) -> &mut V {
        let raw_id = type_id.get();
        let dense_index = raw_id as usize;
        if dense_index < Self::MAX_DENSE_LEN {
            if dense_index >= self.dense.len() {
                self.dense.resize_with(dense_index + 1, || None);
            }
            return self.dense[dense_index].get_or_insert_with(init);
        }
        if (self.overflow_occupied + 1) * 4 > self.overflow_keys.len() * 3 {
            self.grow_overflow();
        }
        let mask = self.overflow_keys.len() - 1;
        let mut slot_index = Self::mix_type_id(raw_id) & mask;
        loop {
            let existing = self.overflow_keys[slot_index];
            if existing == raw_id {
                return self.overflow_values[slot_index]
                    .as_mut()
                    .expect("structural type overflow slot initialized");
            }
            if existing == 0 {
                self.overflow_keys[slot_index] = raw_id;
                self.overflow_values[slot_index] = Some(init());
                self.overflow_occupied += 1;
                return self.overflow_values[slot_index]
                    .as_mut()
                    .expect("structural type overflow slot initialized");
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    fn get_or_try_insert_with<E>(
        &mut self,
        type_id: semantic_vocabulary::StructuralTypeId,
        init: impl FnOnce() -> Result<V, E>,
    ) -> Result<&V, E> {
        let raw_id = type_id.get();
        let dense_index = raw_id as usize;
        if dense_index < Self::MAX_DENSE_LEN {
            if dense_index >= self.dense.len() {
                self.dense.resize_with(dense_index + 1, || None);
            }
            if self.dense[dense_index].is_none() {
                self.dense[dense_index] = Some(init()?);
            }
            return Ok(self.dense[dense_index]
                .as_ref()
                .expect("structural type dense slot initialized"));
        }
        if (self.overflow_occupied + 1) * 4 > self.overflow_keys.len() * 3 {
            self.grow_overflow();
        }
        let mask = self.overflow_keys.len() - 1;
        let mut slot_index = Self::mix_type_id(raw_id) & mask;
        loop {
            let existing = self.overflow_keys[slot_index];
            if existing == raw_id {
                return Ok(self.overflow_values[slot_index]
                    .as_ref()
                    .expect("structural type overflow slot initialized"));
            }
            if existing == 0 {
                let value = init()?;
                self.overflow_keys[slot_index] = raw_id;
                self.overflow_values[slot_index] = Some(value);
                self.overflow_occupied += 1;
                return Ok(self.overflow_values[slot_index]
                    .as_ref()
                    .expect("structural type overflow slot initialized"));
            }
            slot_index = (slot_index + 1) & mask;
        }
    }
}

fn grouped_slots_for_type<'a, 't>(
    grouped_by_type: &'a mut StructuralTypeTable<Vec<SlotSymmetryGroup<'t>>>,
    structural_type: semantic_vocabulary::StructuralTypeId,
    index_symmetry: &FixedIndexSymmetry,
    resolve_slots: impl FnOnce() -> Result<
        &'t [Vec<crate::descriptor_lifetimes::DescriptorPathSegment>],
        Error,
    >,
) -> Result<&'a [SlotSymmetryGroup<'t>], Error> {
    grouped_by_type
        .get_or_try_insert_with(structural_type, || {
            let slots = resolve_slots()?;
            Ok(group_symmetric_slots(slots, index_symmetry))
        })
        .map(Vec::as_slice)
}

#[inline]
fn mix_descriptor_position(position: DescriptorPosition) -> usize {
    let mut mixed = position.0.get().wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(position.1);
    mixed ^= mixed >> 30;
    mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    (mixed ^ (mixed >> 27)) as usize
}

struct PositionMap<T> {
    by_pos: Vec<T>, // Direct-indexed by `FlowPredecessors::position_index` for known flow cuts.
    overflow_keys: Vec<Option<DescriptorPosition>>, // Open-addressed table for positions outside `predecessors`.
    overflow_values: Vec<T>,                        // Parallel to `overflow_keys`.
    overflow_occupied: usize, // Grows when load exceeds 75% (`(occupied + 1) * 4 > len * 3`).
}

impl<T: Default> PositionMap<T> {
    const INITIAL_OVERFLOW_SLOTS: usize = 16;

    #[cold]
    fn grow_overflow(&mut self) {
        let next_slots = if self.overflow_keys.is_empty() {
            Self::INITIAL_OVERFLOW_SLOTS
        } else {
            self.overflow_keys.len() * 2
        };
        let mask = next_slots - 1;
        let mut next_keys = vec![None; next_slots];
        let mut next_values = Vec::with_capacity(next_slots);
        next_values.resize_with(next_slots, T::default);
        for (existing_key, existing_value) in self
            .overflow_keys
            .drain(..)
            .zip(self.overflow_values.drain(..))
        {
            let Some(position) = existing_key else {
                continue;
            };
            let mut slot_index = mix_descriptor_position(position) & mask;
            while next_keys[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            next_keys[slot_index] = Some(position);
            next_values[slot_index] = existing_value;
        }
        self.overflow_keys = next_keys;
        self.overflow_values = next_values;
    }

    fn entry_mut(&mut self, at: DescriptorPosition, predecessors: &FlowPredecessors<'_>) -> &mut T {
        if let Some(idx) = predecessors.position_index(at) {
            &mut self.by_pos[idx as usize]
        } else {
            if (self.overflow_occupied + 1) * 4 > self.overflow_keys.len() * 3 {
                self.grow_overflow();
            }
            let mask = self.overflow_keys.len() - 1;
            let mut slot_index = mix_descriptor_position(at) & mask;
            loop {
                match self.overflow_keys[slot_index] {
                    Some(existing) if existing == at => {
                        return &mut self.overflow_values[slot_index];
                    }
                    Some(_) => slot_index = (slot_index + 1) & mask,
                    None => {
                        self.overflow_keys[slot_index] = Some(at);
                        self.overflow_occupied += 1;
                        return &mut self.overflow_values[slot_index];
                    }
                }
            }
        }
    }

    fn get(&self, at: DescriptorPosition, predecessors: &FlowPredecessors<'_>) -> Option<&T> {
        if let Some(idx) = predecessors.position_index(at) {
            Some(&self.by_pos[idx as usize])
        } else if self.overflow_occupied > 0 {
            let mask = self.overflow_keys.len() - 1;
            let mut slot_index = mix_descriptor_position(at) & mask;
            loop {
                match self.overflow_keys[slot_index] {
                    Some(existing) if existing == at => {
                        return Some(&self.overflow_values[slot_index]);
                    }
                    Some(_) => slot_index = (slot_index + 1) & mask,
                    None => return None,
                }
            }
        } else {
            None
        }
    }

    fn reset(&mut self, len: usize)
    where
        T: ClearBucket,
    {
        for bucket in &mut self.by_pos {
            bucket.clear_bucket();
        }
        if self.by_pos.len() < len {
            self.by_pos.resize_with(len, T::default);
        }
        if self.overflow_occupied > 0 {
            for (key, value) in self
                .overflow_keys
                .iter_mut()
                .zip(self.overflow_values.iter_mut())
            {
                if key.take().is_some() {
                    value.clear_bucket();
                }
            }
            self.overflow_occupied = 0;
        }
    }

    fn iter_overflow_mut(&mut self) -> impl Iterator<Item = (DescriptorPosition, &mut T)> {
        self.overflow_keys
            .iter()
            .zip(self.overflow_values.iter_mut())
            .filter_map(|(key, value)| key.map(|position| (position, value)))
    }
}

trait ClearBucket {
    fn clear_bucket(&mut self);
}

impl<T> ClearBucket for Vec<T> {
    #[inline]
    fn clear_bucket(&mut self) {
        self.clear();
    }
}

impl<T: Default> Default for PositionMap<T> {
    fn default() -> Self {
        Self {
            by_pos: Vec::new(),
            overflow_keys: Vec::new(),
            overflow_values: Vec::new(),
            overflow_occupied: 0,
        }
    }
}

fn push_retained_input(
    retained_inputs: &mut Vec<(DescriptorPosition, Vec<(DescriptorLocation, usize)>)>,
    birth: DescriptorPosition,
    entry: (DescriptorLocation, usize),
) {
    if let Some((last_birth, bucket)) = retained_inputs.last_mut()
        && *last_birth == birth
    {
        bucket.push(entry);
    } else {
        retained_inputs.push((birth, vec![entry]));
    }
}

/// Reused across positions. A queued edge identifies its parent without
/// copying the descriptor path. Only the first edge of a child needs a mark.
#[derive(Default)]
struct LiveParents {
    expanded: Vec<bool>, // Parallel to `dependencies`; marks the first edge of each child already expanded.
    edges: Vec<usize>, // Indices into `dependencies` for newly discovered live parents; reused across positions.
}

impl LiveParents {
    fn propagate(
        &mut self,
        dependencies: &[(DescriptorLocation, DescriptorLocation)],
        live: &mut Vec<DescriptorLocation>,
    ) {
        if live.is_empty() || dependencies.is_empty() {
            return;
        }
        self.expanded.clear();
        self.expanded.resize(dependencies.len(), false);
        self.edges.clear();

        // Keep the original, sorted live set stable throughout the walk.
        for child in live.iter() {
            self.expand(child, dependencies, live);
        }
        let mut cursor = 0;
        while cursor < self.edges.len() {
            let parent = &dependencies[self.edges[cursor]].1;
            self.expand(parent, dependencies, live);
            cursor += 1;
        }
        if self.edges.is_empty() {
            return;
        }

        // Several children can share a parent. Copy each new path once and
        // restore sorted order without shifting the live set per insertion.
        self.edges
            .sort_unstable_by_key(|&edge| &dependencies[edge].1);
        self.edges.dedup_by_key(|edge| &dependencies[*edge].1);
        live.extend(self.edges.iter().map(|&edge| dependencies[edge].1.clone()));
        if !live.is_sorted() {
            live.sort_unstable();
        }
    }

    fn expand(
        &mut self,
        child: &DescriptorLocation,
        dependencies: &[(DescriptorLocation, DescriptorLocation)],
        live: &[DescriptorLocation],
    ) {
        let first = dependencies.partition_point(|(source, _)| source < child);
        if first == dependencies.len() || dependencies[first].0 != *child || self.expanded[first] {
            return;
        }
        self.expanded[first] = true;
        for (edge, (source, parent)) in dependencies.iter().enumerate().skip(first) {
            if source != child {
                break;
            }
            if live.binary_search(parent).is_err() {
                self.edges.push(edge);
            }
        }
    }
}

#[derive(Clone, Copy)]
enum ParentHomes<'a> {
    FlatMap(&'a FlatIdMap<DescriptorPosition, FlatIdSet<DescriptorLocation>>),
    Flat(&'a [(DescriptorPosition, Vec<DescriptorLocation>)]),
    Compact {
        compact: &'a crate::descriptors::descriptor_lifetimes::CompactLocations,
        predecessors: &'a FlowPredecessors<'a>,
    },
}

#[derive(Clone, Copy)]
enum ParentEntries<'a> {
    Slice(&'a [DescriptorLocation]),
    Compact(
        &'a [DescriptorLocation],
        &'a crate::descriptors::descriptor_lifetimes::LocSet,
    ),
}

impl<'a> ParentEntries<'a> {
    #[inline]
    fn for_each(self, mut f: impl FnMut(&'a DescriptorLocation)) {
        match self {
            Self::Slice(names) => names.iter().for_each(f),
            Self::Compact(locs, set) => set.for_each_bit(|id| f(&locs[id as usize])),
        }
    }
}

impl<'a> ParentHomes<'a> {
    fn get(self, at: DescriptorPosition) -> Option<ParentEntries<'a>> {
        match self {
            Self::FlatMap(map) => map
                .get(&at)
                .map(FlatIdSet::as_slice)
                .filter(|names| !names.is_empty())
                .map(ParentEntries::Slice),
            Self::Flat(entries) => entries
                .binary_search_by_key(&at, |(pos, _)| *pos)
                .ok()
                .map(|idx| entries[idx].1.as_slice())
                .filter(|names| !names.is_empty())
                .map(ParentEntries::Slice),
            Self::Compact {
                compact,
                predecessors,
            } => {
                let set = match predecessors.position_index(at) {
                    Some(idx) => compact.set_at_pos(idx),
                    None => compact.set_at_overflow(at),
                }?;
                (!set.is_empty()).then_some(ParentEntries::Compact(&compact.locs, set))
            }
        }
    }
}

// Shared windows propagate the backing loan's authority to their own
// descriptors. When that loan is used to discover *indirect* parent homes,
// two windows can consequently appear to back each other. Only discount
// such a home if neither window could have supplied the other's input.
// Keep direct dependencies, may-only homes and recurrent definitions intact.
struct SharedWindow<'a> {
    birth: DescriptorPosition,
    input: &'a DescriptorLocation,
    loan: &'a crate::descriptor_lifetimes::DescriptorLifetime,
}

impl SharedWindow<'_> {
    fn supplies(&self, other: &Self) -> bool {
        [&self.loan.authorized, &self.loan.surviving]
            .iter()
            .any(|homes| {
                homes
                    .get(&other.birth)
                    .is_some_and(|names| names.contains(other.input))
            })
    }
}
