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
    pub detail: String,
}

impl Error {
    fn local(
        machine: MachineId,
        operation: Option<OperationId>,
        detail: impl Into<String>,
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
        detail: impl Into<String>,
    ) -> Self {
        let block = machine.block(&position.0);
        if let Some(operation) = block
            .and_then(|block| {
                usize::try_from(position.1)
                    .ok()
                    .and_then(|i| block.operations.get(i))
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
            detail: error.in_module(module),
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
    None,
    Small(Vec<crate::descriptor_results::DescriptorInvocationOwner>),
    Open(Vec<Option<crate::descriptor_results::DescriptorInvocationOwner>>),
}

impl SeenInvocationOwners {
    fn for_call_count(call_count: usize) -> Self {
        if call_count <= 1 {
            Self::None
        } else if call_count <= 8 {
            Self::Small(Vec::with_capacity(call_count))
        } else {
            let slot_count = (call_count * 2).next_power_of_two();
            Self::Open(vec![None; slot_count])
        }
    }

    fn insert(&mut self, owner: crate::descriptor_results::DescriptorInvocationOwner) -> bool {
        match self {
            Self::None => true,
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
            .is_some_and(|idx| selected[1 + idx].1.is_some())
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

pub fn candidates(module: &TerminalModule) -> Result<IdTable<MachineId, Candidates>, Error> {
    candidates_with(&DescriptorRowSource::new(module), None)
}

/// `candidates`, restricted to the machines named in `only_machines` when
/// `Some`. Unselected machines receive empty `Candidates` in the returned
/// dense `IdTable`.
pub fn candidates_for_machines(
    module: &TerminalModule,
    only_machines: Option<&[MachineId]>,
) -> Result<IdTable<MachineId, Candidates>, Error> {
    candidates_with(&DescriptorRowSource::new(module), only_machines)
}

/// `candidates`, reading the borrowed-storage rows from the module's shared
/// analyses instead of adapting them again. The replays take and publish
/// callee summaries through the bundle's table, which the bundle's affine
/// walks (`ModuleAnalyses::affine`) share: their graphs are the same rows,
/// so a summary from the table is the one their own replay would produce.
pub fn candidates_in(
    analyses: &crate::ModuleAnalyses<'_>,
) -> Result<IdTable<MachineId, Candidates>, Error> {
    candidates_with(&DescriptorRowSource::of(analyses), None)
}

/// `candidates_in`, restricted to the machines named in `only_machines` when
/// `Some`. Unselected machines receive empty `Candidates` in the returned
/// dense `IdTable`, avoiding redundant descriptor-flow and liveness walks on
/// machines whose bodies and callees have not changed since an earlier pass.
pub fn candidates_for_machines_in(
    analyses: &crate::ModuleAnalyses<'_>,
    only_machines: Option<&[MachineId]>,
) -> Result<IdTable<MachineId, Candidates>, Error> {
    candidates_with(&DescriptorRowSource::of(analyses), only_machines)
}

fn sort_dedup_if_needed<T: Ord>(items: &mut Vec<T>) {
    if items.len() <= 1 || items.windows(2).all(|pair| pair[0] < pair[1]) {
        return;
    }
    if !items.is_sorted() {
        items.sort_unstable();
    }
    items.dedup();
}

fn candidates_with(
    rows: &DescriptorRowSource<'_, '_>,
    only_machines: Option<&[MachineId]>,
) -> Result<IdTable<MachineId, Candidates>, Error> {
    let module = rows.module();
    let selected_filter: Option<Vec<MachineId>> = only_machines.map(|machines| {
        let mut sorted = machines.to_vec();
        sort_dedup_if_needed(&mut sorted);
        sorted
    });
    let type_index = rows.type_index();
    let has_borrowed_storage = |machine: &terminal_psi::TerminalMachine| {
        machine
            .structural_parameters
            .iter()
            .map(|parameter| parameter.structural_type)
            .chain(machine.blocks.iter().flat_map(|block| {
                block
                    .structural_parameters
                    .iter()
                    .map(|parameter| parameter.structural_type)
            }))
            .chain(machine.operations().filter_map(|operation| {
                operation
                    .result
                    .as_structural()
                    .map(|result| result.structural_type)
            }))
            .any(|ty| type_index.has_borrowed_storage(ty))
    };
    let needs_analysis: Vec<bool> = module
        .machines
        .iter()
        .map(|machine| {
            selected_filter
                .as_ref()
                .is_none_or(|allowed| contains_machine_id(allowed, machine.id))
                && !machine.blocks.is_empty()
                && has_borrowed_storage(machine)
        })
        .collect();
    let active_count = needs_analysis.iter().filter(|active| **active).count();
    if active_count == 0 {
        let mut result = IdTable::default();
        for machine in &module.machines {
            let owner = result.push(Candidates::new());
            if owner != machine.id {
                return Err(Error {
                    machine: machine.id,
                    operation: None,
                    edge: None,
                    block: None,
                    kind: ErrorKind::InvalidIdentity,
                    detail: "reference disposition machines are not dense".into(),
                });
            }
        }
        return Ok(result);
    }
    let mut graph = rows
        .closure(
            DescriptorSlotKind::BorrowedStorage,
            module
                .machines
                .iter()
                .zip(&needs_analysis)
                .filter(|&(_, &needed)| needed)
                .map(|(machine, _)| machine.id),
        )
        .map_err(|error| Error::from_graph(module, error))?;
    // The analysis reads rows in identity order. Shared rows come in module
    // order, which is identity order in the dense modules this check
    // accepts; rows adapted for this closure alone are sorted here.
    if let DescriptorRows::Owned(owned) = &mut graph
        && !owned.is_sorted_by_key(|machine| machine.id)
    {
        owned.sort_unstable_by_key(|machine| machine.id);
    }
    // The closure above built or read the bundle, so it exists here.
    let analyses = rows
        .analyses()
        .map_err(|error| Error::from_graph(module, error))?;
    let type_index = analyses.types();
    let n = module.machines.len();
    let mut slot_by_id = vec![None; n + 1];
    for (slot, machine) in module.machines.iter().enumerate() {
        if let Some(entry) = slot_by_id.get_mut(machine.id.get() as usize) {
            *entry = Some(slot);
        }
    }
    let mut has_caller = vec![false; n];
    {
        use crate::descriptor_results::DescriptorInvocationTarget;
        let mut mark_called = |target: MachineId| {
            if let Some(&Some(callee_slot)) = slot_by_id.get(target.get() as usize) {
                has_caller[callee_slot] = true;
            }
        };
        for machine in &module.machines {
            let Some(prepared) = graph.machine(machine.id) else {
                continue;
            };
            for (_, call) in prepared.known_invocations() {
                match &call.target {
                    DescriptorInvocationTarget::Machine(id) => mark_called(*id),
                    DescriptorInvocationTarget::PrepareWorker { worker, .. } => {
                        mark_called(*worker)
                    }
                    DescriptorInvocationTarget::Public {
                        effects_machine,
                        realizations,
                        ..
                    } => {
                        effects_machine
                            .iter()
                            .chain(realizations)
                            .copied()
                            .for_each(&mut mark_called);
                    }
                    DescriptorInvocationTarget::Provider { .. } => {}
                }
            }
        }
    }
    let fresh_analysis = || analyses.analysis(DescriptorSlotKind::BorrowedStorage, &graph);
    let compute_machine = |slot: usize,
                           machine: &terminal_psi::TerminalMachine,
                           analysis: &mut DescriptorAnalysis<'_>|
     -> Result<Candidates, Error> {
        let prepared = graph.machine(machine.id).ok_or_else(|| Error {
            machine: machine.id,
            operation: None,
            edge: None,
            block: None,
            kind: ErrorKind::InvalidIdentity,
            detail: "reference disposition lost its prepared descriptor graph".into(),
        })?;
        let flow = analysis
            .flow_arc(machine.id)
            .map_err(|error| Error::from_graph(module, error))?;
        if has_caller[slot] {
            analysis.publish_summary(machine.id);
        }
        machine_candidates(module, type_index, machine, prepared, &flow, analysis)
    };
    let per_machine: Vec<Result<Candidates, Error>> = if worker_budget::current_workers() > 1
        && active_count >= 2
    {
        use crate::descriptor_results::DescriptorInvocationTarget;

        // Condense the active call graph into Tarjan SCCs using flat CSR arrays
        // and schedule them through a lock-free `worker_budget::scope` DAG so
        // every SCC starts immediately when its last callee finishes.
        let mut callee_offsets: Vec<usize> = Vec::with_capacity(n + 1);
        let mut callee_slots: Vec<usize> = Vec::new();
        callee_offsets.push(0);
        for (slot, machine) in module.machines.iter().enumerate() {
            let row_start = callee_slots.len();
            if needs_analysis[slot]
                && let Some(prepared) = graph.machine(machine.id)
            {
                let mut add_callee = |target: MachineId| {
                    if let Some(&Some(callee_slot)) = slot_by_id.get(target.get() as usize)
                        && callee_slot != slot
                        && needs_analysis[callee_slot]
                    {
                        callee_slots.push(callee_slot);
                    }
                };
                for (_, call) in prepared.known_invocations() {
                    match &call.target {
                        DescriptorInvocationTarget::Machine(id) => add_callee(*id),
                        DescriptorInvocationTarget::Public {
                            effects_machine,
                            realizations,
                            ..
                        } => {
                            effects_machine
                                .iter()
                                .chain(realizations)
                                .copied()
                                .for_each(&mut add_callee);
                        }
                        DescriptorInvocationTarget::Provider { .. }
                        | DescriptorInvocationTarget::PrepareWorker { .. } => {}
                    }
                }
                let row_len = callee_slots.len() - row_start;
                if row_len > 1 {
                    let row_slice = &mut callee_slots[row_start..];
                    if !row_slice.is_sorted() {
                        row_slice.sort_unstable();
                    }
                    let mut write_offset = 1usize;
                    for read_offset in 1..row_slice.len() {
                        if row_slice[read_offset] != row_slice[write_offset - 1] {
                            row_slice[write_offset] = row_slice[read_offset];
                            write_offset += 1;
                        }
                    }
                    callee_slots.truncate(row_start + write_offset);
                }
            }
            callee_offsets.push(callee_slots.len());
        }

        let mut index_of = vec![u32::MAX; n];
        let mut lowlink = vec![0u32; n];
        let mut on_stack = vec![false; n];
        let mut tarjan_stack = Vec::new();
        let mut call_stack: Vec<(usize, usize)> = Vec::new();
        let mut scc_of = vec![usize::MAX; n];
        let mut scc_offsets: Vec<usize> = Vec::with_capacity(active_count + 1);
        let mut scc_members: Vec<usize> = Vec::with_capacity(active_count);
        scc_offsets.push(0);
        let mut next_index = 0u32;
        for start in 0..n {
            if !needs_analysis[start] || index_of[start] != u32::MAX {
                continue;
            }
            index_of[start] = next_index;
            lowlink[start] = next_index;
            next_index += 1;
            tarjan_stack.push(start);
            on_stack[start] = true;
            call_stack.push((start, callee_offsets[start]));
            while let Some((v, edge_cursor)) = call_stack.last_mut() {
                let v = *v;
                let edge_end = callee_offsets[v + 1];
                if *edge_cursor < edge_end {
                    let w = callee_slots[*edge_cursor];
                    *edge_cursor += 1;
                    if index_of[w] == u32::MAX {
                        index_of[w] = next_index;
                        lowlink[w] = next_index;
                        next_index += 1;
                        tarjan_stack.push(w);
                        on_stack[w] = true;
                        call_stack.push((w, callee_offsets[w]));
                    } else if on_stack[w] {
                        lowlink[v] = lowlink[v].min(index_of[w]);
                    }
                } else {
                    call_stack.pop();
                    if let Some(&(parent, _)) = call_stack.last() {
                        lowlink[parent] = lowlink[parent].min(lowlink[v]);
                    }
                    if lowlink[v] == index_of[v] {
                        let scc_id = scc_offsets.len() - 1;
                        let member_start = scc_members.len();
                        while let Some(member) = tarjan_stack.pop() {
                            on_stack[member] = false;
                            scc_of[member] = scc_id;
                            scc_members.push(member);
                            if member == v {
                                break;
                            }
                        }
                        if scc_members.len() - member_start > 1
                            && !scc_members[member_start..].is_sorted()
                        {
                            scc_members[member_start..].sort_unstable();
                        }
                        scc_offsets.push(scc_members.len());
                    }
                }
            }
        }

        let scc_count = scc_offsets.len() - 1;
        let mut scc_caller_counts = vec![0usize; scc_count];
        let mut raw_scc_edges: Vec<(usize, usize)> = Vec::new();
        let mut remaining_callees = vec![0usize; scc_count];
        let mut deps: Vec<usize> = Vec::new();
        for scc_id in 0..scc_count {
            deps.clear();
            for &slot in &scc_members[scc_offsets[scc_id]..scc_offsets[scc_id + 1]] {
                for &callee_slot in &callee_slots[callee_offsets[slot]..callee_offsets[slot + 1]] {
                    let dep_scc = scc_of[callee_slot];
                    if dep_scc != scc_id {
                        deps.push(dep_scc);
                    }
                }
            }
            sort_dedup_if_needed(&mut deps);
            remaining_callees[scc_id] = deps.len();
            for &dep_scc in &deps {
                scc_caller_counts[dep_scc] += 1;
                raw_scc_edges.push((dep_scc, scc_id));
            }
        }
        let mut scc_caller_offsets = Vec::with_capacity(scc_count + 1);
        let mut caller_cursor = 0usize;
        for &count in &scc_caller_counts {
            scc_caller_offsets.push(caller_cursor);
            caller_cursor += count;
        }
        scc_caller_offsets.push(caller_cursor);
        let mut scc_caller_ids = vec![0usize; caller_cursor];
        let mut caller_write = scc_caller_offsets[..scc_count].to_vec();
        for (dep_scc, scc_id) in raw_scc_edges {
            let dst = caller_write[dep_scc];
            scc_caller_ids[dst] = scc_id;
            caller_write[dep_scc] = dst + 1;
        }

        #[derive(Clone, Copy)]
        struct CsrSccDag<'scope> {
            scc_offsets: &'scope [usize],
            scc_members: &'scope [usize],
            caller_offsets: &'scope [usize],
            caller_ids: &'scope [usize],
        }

        type PreparedFlow = std::sync::Arc<
            FlatIdMap<DescriptorPosition, crate::descriptor_results::DescriptorFlowStep>,
        >;

        let initial_ready: Vec<usize> = (0..scc_count)
            .filter(|&scc_id| remaining_callees[scc_id] == 0)
            .collect();
        let remaining: Vec<std::sync::atomic::AtomicUsize> = remaining_callees
            .into_iter()
            .map(std::sync::atomic::AtomicUsize::new)
            .collect();
        let slot_flows: Vec<std::sync::OnceLock<Result<PreparedFlow, Error>>> =
            (0..n).map(|_| std::sync::OnceLock::new()).collect();

        // Phase 1: prepare descriptor flows and publish callee summaries in
        // callee-first SCC order without blocking callers on local candidate
        // liveness (`machine_candidates`), which only reads completed flows.
        fn run_flow_chain<'scope, 'a, F>(
            scope: &worker_budget::Scope<'scope>,
            start_scc: usize,
            module: &'scope TerminalModule,
            has_caller: &'scope [bool],
            fresh_analysis: &'scope F,
            dag: CsrSccDag<'scope>,
            remaining: &'scope [std::sync::atomic::AtomicUsize],
            slot_flows: &'scope [std::sync::OnceLock<Result<PreparedFlow, Error>>],
        ) where
            'a: 'scope,
            F: Fn() -> DescriptorAnalysis<'a> + Sync,
        {
            let mut analysis = fresh_analysis();
            let mut current = start_scc;
            loop {
                for &slot in
                    &dag.scc_members[dag.scc_offsets[current]..dag.scc_offsets[current + 1]]
                {
                    let machine = &module.machines[slot];
                    let res = analysis
                        .flow_arc(machine.id)
                        .map_err(|error| Error::from_graph(module, error));
                    if res.is_ok() && has_caller[slot] {
                        analysis.publish_summary(machine.id);
                    }
                    analysis.release_storage_snapshots();
                    analysis.clear_prepared_flows();
                    let _ = slot_flows[slot].set(res);
                }
                let mut next_inline = None;
                for &caller_scc in
                    &dag.caller_ids[dag.caller_offsets[current]..dag.caller_offsets[current + 1]]
                {
                    if remaining[caller_scc].fetch_sub(1, std::sync::atomic::Ordering::AcqRel) == 1
                    {
                        if next_inline.is_none() {
                            next_inline = Some(caller_scc);
                        } else {
                            scope.spawn(move |s| {
                                run_flow_chain(
                                    s,
                                    caller_scc,
                                    module,
                                    has_caller,
                                    fresh_analysis,
                                    dag,
                                    remaining,
                                    slot_flows,
                                );
                            });
                        }
                    }
                }
                match next_inline {
                    Some(next) => current = next,
                    None => break,
                }
            }
        }

        let has_caller_ref: &[_] = &has_caller;
        let fresh_ref = &fresh_analysis;
        let dag = CsrSccDag {
            scc_offsets: &scc_offsets,
            scc_members: &scc_members,
            caller_offsets: &scc_caller_offsets,
            caller_ids: &scc_caller_ids,
        };
        let remaining_ref: &[_] = &remaining;
        let slot_flows_ref: &[_] = &slot_flows;

        worker_budget::scope(|scope| {
            for scc_id in initial_ready {
                scope.spawn(move |s| {
                    run_flow_chain(
                        s,
                        scc_id,
                        module,
                        has_caller_ref,
                        fresh_ref,
                        dag,
                        remaining_ref,
                        slot_flows_ref,
                    );
                });
            }
        });

        // Phase 2: compute local disposal candidates in parallel across all
        // active machines, scheduling the largest bodies first (LPT) so
        // multi-hundred-block machines overlap across cores. Move each
        // machine's `PreparedFlow` into its job so its slab drops immediately
        // once `machine_candidates` completes instead of staying pinned across
        // the whole module.
        use worker_budget::prelude::*;
        let mut owned_flows: Vec<Option<Result<PreparedFlow, Error>>> = slot_flows
            .into_iter()
            .map(std::sync::OnceLock::into_inner)
            .collect();
        let mut active_jobs: Vec<(usize, Option<Result<PreparedFlow, Error>>)> = (0..n)
            .filter(|&slot| needs_analysis[slot])
            .map(|slot| (slot, owned_flows[slot].take()))
            .collect();
        drop(owned_flows);
        active_jobs.sort_unstable_by(|&(a, _), &(b, _)| {
            module.machines[b]
                .blocks
                .len()
                .cmp(&module.machines[a].blocks.len())
                .then_with(|| a.cmp(&b))
        });
        let computed: Vec<(usize, Result<Candidates, Error>)> = active_jobs
            .into_par_iter()
            .with_max_len(1)
            .map_init(fresh_analysis, |analysis, (slot, flow_entry)| {
                let machine = &module.machines[slot];
                let res = match flow_entry {
                    Some(Ok(flow)) => match graph.machine(machine.id) {
                        Some(prepared) => {
                            analysis
                                .install_prepared_flow(machine.id, std::sync::Arc::clone(&flow));
                            let res = machine_candidates(
                                module, type_index, machine, prepared, &flow, analysis,
                            );
                            analysis.release_storage_snapshots();
                            analysis.clear_prepared_flows();
                            drop(flow);
                            res
                        }
                        None => Err(Error {
                            machine: machine.id,
                            operation: None,
                            edge: None,
                            block: None,
                            kind: ErrorKind::InvalidIdentity,
                            detail: "reference disposition lost its prepared descriptor graph"
                                .into(),
                        }),
                    },
                    Some(Err(err)) => Err(err),
                    None => Ok(Candidates::new()),
                };
                (slot, res)
            })
            .collect();
        let mut results: Vec<Result<Candidates, Error>> =
            (0..n).map(|_| Ok(Candidates::new())).collect();
        for (slot, res) in computed {
            results[slot] = res;
        }
        results
    } else {
        let mut analysis = fresh_analysis();
        module
            .machines
            .iter()
            .enumerate()
            .zip(needs_analysis.iter())
            .map(|((slot, machine), &active)| {
                if !active {
                    Ok(Candidates::new())
                } else {
                    let res = compute_machine(slot, machine, &mut analysis);
                    analysis.release_storage_snapshots();
                    analysis.clear_prepared_flows();
                    res
                }
            })
            .collect()
    };
    let mut result = IdTable::default();
    for (machine, candidates) in module.machines.iter().zip(per_machine) {
        let owner = result.push(candidates?);
        if owner != machine.id {
            return Err(Error {
                machine: machine.id,
                operation: None,
                edge: None,
                block: None,
                kind: ErrorKind::InvalidIdentity,
                detail: "reference disposition machines are not dense".into(),
            });
        }
    }
    Ok(result)
}

// Liveness uses genuine source cuts. Edge cleanup keeps its own action owner
// at the terminator cut, so no candidate can be assigned a fabricated source
// operation or lose the selected edge on which its last observation occurs.
fn validate_call_owners(
    type_index: &StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
    prepared: &crate::descriptor_results::DescriptorMachine,
) -> Result<(), String> {
    use crate::descriptor_results::DescriptorInvocationOwner;
    for (&(block, ordinal), calls) in &prepared.calls {
        let body = machine
            .block(&block)
            .ok_or("reference call mapping lost its source block")?;
        let Some(calls) = calls else {
            continue;
        };
        let mut seen_owners = SeenInvocationOwners::for_call_count(calls.len());
        for call in calls {
            if !seen_owners.insert(call.owner) {
                return Err("reference call mapping repeats one executable owner".into());
            }
            match call.owner {
                DescriptorInvocationOwner::Operation(operation) => {
                    if body.operations.get(ordinal as usize).map(|row| row.id) != Some(operation) {
                        return Err("reference invocation has a different source operation".into());
                    }
                }
                DescriptorInvocationOwner::InvokeNoNormal(edge) => {
                    if usize::try_from(ordinal).ok() != Some(body.operations.len())
                        || !matches!(body.terminator, terminal_psi::Terminator::InvokeNoNormal { edge: actual, .. } if actual == edge)
                    {
                        return Err("reference invocation has a different source terminator".into());
                    }
                }
                DescriptorInvocationOwner::Cleanup {
                    edge,
                    action_ordinal,
                } => {
                    if usize::try_from(ordinal).ok() != Some(body.operations.len()) {
                        return Err(
                            "reference cleanup is not mapped to its source terminator".into()
                        );
                    }
                    let actions = body
                        .terminator
                        .cleanup_rosters()
                        .find(|(identity, _)| *identity == edge)
                        .map(|(_, actions)| actions)
                        .ok_or("reference cleanup lost its selected source edge")?;
                    let Some(terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup)) =
                        actions.get(action_ordinal as usize)
                    else {
                        return Err("reference cleanup lost its exact source action".into());
                    };
                    if call.callee() != Some(cleanup.cleanup_machine) || call.result.is_some() {
                        return Err("reference cleanup mapping changes its ordinary target".into());
                    }
                    let root = prepared
                        .place_types
                        .get(&cleanup.subject.place)
                        .ok_or("reference cleanup source has no declared type")?;
                    let expected = type_index
                        .descriptor_location(
                            cleanup.subject.place,
                            *root,
                            &cleanup.subject.path,
                            None,
                        )
                        .ok_or("reference cleanup source has no exact captured path")?;
                    if call.arguments.as_slice() != [Some(expected)] {
                        return Err("reference cleanup mapping changes its exact subject".into());
                    }
                }
            }
        }
    }
    Ok(())
}

fn required_contents(
    _module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
    prepared: &crate::descriptor_results::DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
) -> Result<Vec<(DescriptorPosition, DescriptorLocation)>, Error> {
    let mut contents = Vec::new();
    // A scalar actual can point to a cell holding a live descriptor. Read its
    // storage at exposure and retain the cell at the invocation, including calls
    // that leave through a terminator. A dynamic selector retains its enclosing array.
    for (&position, calls) in &prepared.calls {
        let observed = calls
            .iter()
            .flatten()
            .flat_map(|call| &call.native_address_arguments)
            .flat_map(|actual| &actual.sources);
        for actual in observed {
            if !actual.storage_address
                || !actual
                    .pointee
                    .is_some_and(|ty| type_index.has_borrowed_storage(ty))
            {
                continue;
            }
            let origins = analysis
                .observed_storage_family(machine, actual.at, &actual.location)
                .map_err(|detail| Error::local(machine.id, None, detail))?;
            for origin in origins.into_iter().flatten() {
                let DescriptorCallOrigin::Argument { source, projection } = origin else {
                    continue;
                };
                let root = prepared.place_types.get(&source).ok_or_else(|| {
                    Error::local(
                        machine.id,
                        None,
                        "addressed reference cell lost its root type",
                    )
                })?;
                let cell = projection
                    .captured_storage_path()
                    .and_then(|path| type_index.descriptor_location(source, *root, &path, None))
                    .unwrap_or_else(|| DescriptorLocation::whole(source));
                contents.push((position, cell));
            }
        }
    }
    for block in &machine.blocks {
        for (ordinal, operation) in block.operations.iter().enumerate() {
            let (OperationKind::StoreStructuralField {
                destination, path, ..
            }
            | OperationKind::StructuralByteViewFieldStore {
                destination, path, ..
            }) = &operation.kind
            else {
                continue;
            };
            if !prepared
                .place_definition(*destination)
                .is_some_and(|definition| definition.has_independent_storage())
            {
                continue;
            }
            let root_type = *prepared.place_types.get(destination).ok_or_else(|| {
                Error::local(
                    machine.id,
                    Some(operation.id),
                    "indexed store lost its destination type",
                )
            })?;
            let Some(array) =
                crate::plain_affine::runtime_array_region(type_index, root_type, path)
            else {
                continue;
            };
            if !crate::projection_stays_in_inline_storage(type_index, root_type, path) {
                continue;
            }
            let location = type_index
                .canonical_descriptor_location(*destination, root_type, &array)
                .ok_or_else(|| {
                    Error::local(
                        machine.id,
                        Some(operation.id),
                        "indexed store lost its inline array",
                    )
                })?;
            let ordinal = u32::try_from(ordinal).map_err(|_| {
                Error::local(
                    machine.id,
                    Some(operation.id),
                    "indexed store position overflows",
                )
            })?;
            contents.push(((block.id, ordinal), location));
        }
    }
    sort_dedup_if_needed(&mut contents);
    Ok(contents)
}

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

fn analyze_block_graph(
    machine: &terminal_psi::TerminalMachine,
    flow: &FlatIdMap<DescriptorPosition, crate::descriptor_lifetimes::DescriptorFlowStep>,
) -> BlockGraphCycles {
    let count = machine.blocks.len();
    let dense = machine
        .blocks
        .iter()
        .enumerate()
        .all(|(slot, block)| block.id.get() == (slot as u64) + 1);
    let ids = if dense {
        Vec::new()
    } else {
        let mut sorted: Vec<BlockId> = machine.blocks.iter().map(|block| block.id).collect();
        if !sorted.is_sorted() {
            sorted.sort_unstable();
        }
        sorted
    };
    let mut graph = BlockGraphCycles {
        is_acyclic: true,
        dense,
        ids,
        in_cycle: vec![false; count],
        unsafe_block: vec![false; count],
    };
    let mut visits = vec![BlockVisit::default(); count];
    let mut successors = Vec::with_capacity(count);
    // FlatIdMap orders positions by (block, ordinal), so all successors of
    // each source occupy one contiguous range, including for sparse IDs.
    for (&(source_id, source_ordinal), step) in flow {
        let Some(source) = graph.slot_of(source_id) else {
            graph.is_acyclic = false;
            continue;
        };
        let range = &mut visits[source].successors;
        if range.start == range.end {
            range.start = successors.len();
        }
        for edge in &step.successors {
            let (target_id, target_ordinal) = edge.target;
            if target_id == source_id {
                if target_ordinal <= source_ordinal {
                    graph.in_cycle[source] = true;
                    graph.unsafe_block[source] = true;
                }
                continue;
            }
            let Some(target) = graph.slot_of(target_id) else {
                graph.is_acyclic = false;
                continue;
            };
            if target_ordinal != 0 {
                graph.unsafe_block[target] = true;
            }
            successors.push(target);
        }
        range.end = successors.len();
    }
    if !successors.is_empty() {
        mark_block_cycles(&mut visits, &successors, &mut graph.in_cycle);
    }
    graph.is_acyclic &= !graph.in_cycle.iter().any(|&in_cycle| in_cycle);
    graph
}

// Iterative Tarjan traversal. A singleton retains its intra-block backedge
// flag. Every member of a larger component is necessarily on a cycle.
fn mark_block_cycles(visits: &mut [BlockVisit], successors: &[usize], in_cycle: &mut [bool]) {
    let mut discovery = 0;
    for start in 0..visits.len() {
        if visits[start].discovery != 0 {
            continue;
        }
        let mut current = start + 1;
        let mut component_head = 0;
        while current != 0 {
            let block = current - 1;
            if visits[block].discovery == 0 {
                discovery += 1;
                visits[block].discovery = discovery;
                visits[block].lowlink = discovery;
                visits[block].previous = component_head;
                component_head = current;
            }
            if let Some(edge) = visits[block].successors.next() {
                let target = successors[edge];
                if visits[target].discovery == 0 {
                    visits[target].parent = current;
                    current = target + 1;
                } else if visits[target].lowlink != 0 {
                    visits[block].lowlink = visits[block].lowlink.min(visits[target].discovery);
                }
                continue;
            }
            let lowlink = visits[block].lowlink;
            if lowlink == visits[block].discovery {
                let multiple = component_head != current;
                loop {
                    let member = component_head - 1;
                    component_head = visits[member].previous;
                    visits[member].lowlink = 0;
                    in_cycle[member] |= multiple;
                    if member == block {
                        break;
                    }
                }
            }
            current = visits[block].parent;
            if let Some(parent) = current.checked_sub(1) {
                visits[parent].lowlink = visits[parent].lowlink.min(lowlink);
            }
        }
    }
}

/// Build a dead-tail cutoff for machines whose descriptor queries do
/// not require additional content observations.
pub fn dead_tail_cutoff(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    flow: &FlatIdMap<DescriptorPosition, crate::descriptor_lifetimes::DescriptorFlowStep>,
    predecessors: &FlowPredecessors<'_>,
) -> DeadTailCutoff {
    build_dead_tail_cutoff(module, None, machine, flow, predecessors, &[])
}

/// Like [`dead_tail_cutoff`], reusing a prebuilt `StructuralTypeIndex`.
pub fn dead_tail_cutoff_indexed(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
    flow: &FlatIdMap<DescriptorPosition, crate::descriptor_lifetimes::DescriptorFlowStep>,
    predecessors: &FlowPredecessors<'_>,
) -> DeadTailCutoff {
    build_dead_tail_cutoff(module, Some(type_index), machine, flow, predecessors, &[])
}

fn build_dead_tail_cutoff(
    module: &TerminalModule,
    type_index: Option<&StructuralTypeIndex<'_>>,
    machine: &terminal_psi::TerminalMachine,
    flow: &FlatIdMap<DescriptorPosition, crate::descriptor_lifetimes::DescriptorFlowStep>,
    predecessors: &FlowPredecessors<'_>,
    contents: &[(DescriptorPosition, DescriptorLocation)],
) -> DeadTailCutoff {
    let graph = analyze_block_graph(machine, flow);
    #[derive(Default, Clone)]
    struct Touch {
        ineligible: bool,
        escapes_block: bool,
        block: Option<BlockId>,
        last_ordinal: u32,
        first_whole_def: Option<u32>,
        first_non_def_touch: Option<u32>,
    }
    let mut touches: Vec<Touch> = Vec::new();
    fn touch_slot(touches: &mut Vec<Touch>, place: PlaceId) -> &mut Touch {
        let idx = usize::try_from(place.get() - 1).unwrap_or(usize::MAX);
        if idx >= touches.len() {
            touches.resize_with(idx + 1, Touch::default);
        }
        &mut touches[idx]
    }
    let mark_ineligible = |touches: &mut Vec<Touch>, place: PlaceId| {
        touch_slot(touches, place).ineligible = true;
    };
    let mark_escapes = |touches: &mut Vec<Touch>, place: PlaceId| {
        let entry = touch_slot(touches, place);
        entry.ineligible = true;
        entry.escapes_block = true;
    };
    let record = |touches: &mut Vec<Touch>, place: PlaceId, block: BlockId, ordinal: u32| {
        let entry = touch_slot(touches, place);
        match entry.block {
            None => {
                entry.block = Some(block);
                entry.last_ordinal = ordinal;
            }
            Some(existing) if existing == block => {
                if ordinal > entry.last_ordinal {
                    entry.last_ordinal = ordinal;
                }
            }
            Some(_) => {
                entry.ineligible = true;
                entry.escapes_block = true;
            }
        }
    };
    for param in &machine.structural_parameters {
        mark_escapes(&mut touches, param.place);
    }
    for block in &machine.blocks {
        for param in &block.structural_parameters {
            mark_escapes(&mut touches, param.place);
        }
    }
    for (_, loc) in contents {
        mark_escapes(&mut touches, loc.root);
    }
    for block in &machine.blocks {
        for (ordinal, operation) in block.operations.iter().enumerate() {
            let Ok(ordinal) = u32::try_from(ordinal) else {
                continue;
            };
            if let Some(output) = operation.result.as_structural() {
                record(&mut touches, output.place, block.id, ordinal);
            }
            if let Some(source) = retained_loan_source(&operation.kind) {
                mark_ineligible(&mut touches, source.place);
            }
            for arg in operation.kind.structural_arguments() {
                record(&mut touches, arg.place, block.id, ordinal);
            }
            if (operation.declared_invocation().is_some()
                || operation.kind.callable_invocation().is_some())
                && operation.result.as_structural().is_some_and(|result| {
                    if let Some(index) = type_index {
                        index.has_borrowed_storage(result.structural_type)
                    } else {
                        terminal_psi::structural_type_has_borrowed_storage_by(
                            |id| module.structural_type(id),
                            result.structural_type,
                        )
                    }
                })
            {
                for arg in operation.kind.structural_arguments() {
                    mark_ineligible(&mut touches, arg.place);
                }
            }
        }
    }
    let is_constant_source = |place: PlaceId| {
        machine.structural_place(place).is_some_and(|decl| {
            matches!(
                decl.kind,
                semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral { .. }
                    | semantic_vocabulary::StructuralPlaceKind::ProviderAttachment { .. }
            )
        })
    };
    let mut derived_pairs: Vec<(PlaceId, PlaceId)> = Vec::new();
    for (&(block, ordinal), step) in flow {
        for input in step.observed_inputs() {
            record(&mut touches, input.root, block, ordinal);
            let entry = touch_slot(&mut touches, input.root);
            entry.first_non_def_touch = Some(
                entry
                    .first_non_def_touch
                    .map_or(ordinal, |prev| prev.min(ordinal)),
            );
            if step.may_escape {
                mark_escapes(&mut touches, input.root);
            }
        }
        for def in &step.definitions {
            record(&mut touches, def.root, block, ordinal);
            if def.path.is_empty() {
                let entry = touch_slot(&mut touches, def.root);
                entry.first_whole_def = Some(
                    entry
                        .first_whole_def
                        .map_or(ordinal, |prev| prev.min(ordinal)),
                );
            }
        }
        for (src, dst) in step.derivations.iter().chain(&step.authority_derivations) {
            record(&mut touches, src.root, block, ordinal);
            record(&mut touches, dst.root, block, ordinal);
            let src_entry = touch_slot(&mut touches, src.root);
            src_entry.first_non_def_touch = Some(
                src_entry
                    .first_non_def_touch
                    .map_or(ordinal, |prev| prev.min(ordinal)),
            );
            if src.root != dst.root && !is_constant_source(src.root) {
                derived_pairs.push((src.root, dst.root));
            }
        }
        for edge in &step.successors {
            for loc in &edge.parameters {
                mark_escapes(&mut touches, loc.root);
            }
            for loc in &edge.definitions {
                mark_ineligible(&mut touches, loc.root);
            }
            for (_, effect) in &edge.effects {
                for loc in &effect.definitions {
                    mark_ineligible(&mut touches, loc.root);
                }
                for (src, dst) in effect
                    .derivations
                    .iter()
                    .chain(&effect.authority_derivations)
                {
                    mark_escapes(&mut touches, src.root);
                    mark_escapes(&mut touches, dst.root);
                }
            }
            for binding in &edge.bindings {
                mark_escapes(&mut touches, binding.parameter.root);
                mark_escapes(&mut touches, binding.source.observation().root);
            }
        }
    }
    // A source must live through every place derived from it. Propagate
    // escape first, including edges between different blocks. Among the
    // remaining places, walk backward from the latest uses first. A marked
    // source already has its largest reachable use, even on a derivation cycle.
    let place_count = touches.len();
    let has_derivation = if derived_pairs.is_empty() {
        Vec::new()
    } else {
        let mut offsets = vec![0usize; place_count + 1];
        for &(_, destination) in &derived_pairs {
            offsets[destination.get() as usize] += 1;
        }
        for i in 1..offsets.len() {
            offsets[i] += offsets[i - 1];
        }
        let mut cursors = offsets[..place_count].to_vec();
        let mut sources = vec![0usize; derived_pairs.len()];
        let mut has_derivation = vec![false; place_count];
        for (source, destination) in derived_pairs {
            let src = (source.get() - 1) as usize;
            let dst = (destination.get() - 1) as usize;
            has_derivation[src] = true;
            has_derivation[dst] = true;
            sources[cursors[dst]] = src;
            cursors[dst] += 1;
            if touches[src].block != touches[dst].block {
                touches[src].escapes_block = true;
                touches[src].ineligible = true;
            }
        }
        let mut pending: Vec<_> = (0..place_count)
            .filter(|&i| touches[i].escapes_block)
            .collect();
        while let Some(dst) = pending.pop() {
            for &src in &sources[offsets[dst]..offsets[dst + 1]] {
                if !touches[src].escapes_block {
                    touches[src].escapes_block = true;
                    touches[src].ineligible = true;
                    pending.push(src);
                }
            }
        }

        // Within a block ordinals are dense. Bound the bucket allocation by
        // the actual flow size even when supplied an independently built graph.
        let max = touches.iter().map(|t| t.last_ordinal).max().unwrap_or(0) as usize;
        let mut latest_first: Vec<usize> = Vec::with_capacity(place_count);
        if max <= flow.len().saturating_add(machine.operations().count()) {
            let mut heads = vec![None; max + 1];
            let mut next = vec![None; place_count];
            for (i, touch) in touches.iter().enumerate() {
                next[i] = heads[touch.last_ordinal as usize].replace(i);
            }
            for mut head in heads.into_iter().rev() {
                while let Some(i) = head {
                    latest_first.push(i);
                    head = next[i];
                }
            }
        } else {
            latest_first.extend(0..place_count);
            if !latest_first.is_sorted_by_key(|&slot| Reverse(touches[slot].last_ordinal)) {
                latest_first.sort_unstable_by_key(|&slot| Reverse(touches[slot].last_ordinal));
            }
        }
        let mut settled = vec![false; place_count];
        for seed in latest_first {
            if touches[seed].escapes_block || std::mem::replace(&mut settled[seed], true) {
                continue;
            }
            let last = touches[seed].last_ordinal;
            pending.push(seed);
            while let Some(dst) = pending.pop() {
                for &src in &sources[offsets[dst]..offsets[dst + 1]] {
                    if !touches[src].escapes_block && !std::mem::replace(&mut settled[src], true) {
                        touches[src].last_ordinal = last;
                        pending.push(src);
                    }
                }
            }
        }
        has_derivation
    };
    let stops: Vec<Option<DescriptorPosition>> = touches
        .iter()
        .enumerate()
        .map(|(i, entry)| {
            if entry.ineligible {
                return None;
            }
            let block = entry.block?;
            let block_idx = graph.slot_of(block)?;
            if graph.unsafe_block[block_idx] {
                return None;
            }
            if graph.in_cycle[block_idx] {
                if has_derivation.get(i).copied().unwrap_or(false) {
                    return None;
                }
                let def_ord = entry.first_whole_def?;
                if entry
                    .first_non_def_touch
                    .is_some_and(|touch_ord| touch_ord <= def_ord)
                {
                    return None;
                }
            }
            let last_pos = (block, entry.last_ordinal);
            let next_pos = (block, entry.last_ordinal.checked_add(1)?);
            let step = flow.get(&last_pos)?;
            if step.successors.len() == 1
                && step.successors[0].is_plain_fallthrough()
                && step.successors[0].target == next_pos
                && predecessors.count(next_pos) == 1
            {
                Some(next_pos)
            } else {
                None
            }
        })
        .collect();
    DeadTailCutoff::new(graph.is_acyclic, stops)
}

fn machine_candidates(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &terminal_psi::TerminalMachine,
    prepared: &crate::descriptor_results::DescriptorMachine,
    flow: &FlatIdMap<DescriptorPosition, crate::descriptor_lifetimes::DescriptorFlowStep>,
    analysis: &mut DescriptorAnalysis<'_>,
) -> Result<Candidates, Error> {
    validate_call_owners(type_index, machine, prepared)
        .map_err(|detail| Error::local(machine.id, None, detail))?;
    // Compiler-inserted cleanup must leave the original descriptors available
    // at each indexed replacement or call that can observe their contents.
    let contents = required_contents(module, type_index, machine, prepared, analysis)?;
    let needs_contents = |at: DescriptorPosition, name: &DescriptorLocation| {
        let Some((first_pos, _)) = contents.first() else {
            return false;
        };
        if at < *first_pos {
            return false;
        }
        let last_index = contents.len() - 1;
        let last_pos = contents[last_index].0;
        if at > last_pos {
            return false;
        }
        let start = if at == *first_pos {
            0
        } else if last_index <= 1 {
            if at == last_pos { 1 } else { return false }
        } else {
            1 + contents[1..last_index].partition_point(|(position, _)| *position < at)
        };
        contents[start..]
            .iter()
            .take_while(|(position, _)| *position == at)
            .any(|(_, required)| required.contains(name))
    };
    let predecessors = FlowPredecessors::new(flow);
    let cutoff = build_dead_tail_cutoff(
        module,
        Some(type_index),
        machine,
        flow,
        &predecessors,
        &contents,
    );
    let index_symmetry = FixedIndexSymmetry::collect(flow, &contents);
    let mut grouped_by_type: StructuralTypeTable<Vec<SlotSymmetryGroup<'_>>> =
        StructuralTypeTable::new();
    let positions = predecessors.positions();
    let mut raw_dead_by_pos: Vec<(u32, DescriptorLocation)> = Vec::new();
    let mut has_dead_or_dep = vec![false; positions.len()];
    let mut any_dead_or_dep = false;
    let mut overflow_dead: Vec<(DescriptorPosition, DescriptorLocation)> = Vec::new();
    let mut live: PositionMap<Vec<DescriptorLocation>> = PositionMap::new(positions.len());
    let mut lifetimes = Vec::new();
    let mut shared_windows = Vec::new();
    let mut compact_lifetimes: Vec<CompactLifetime> = Vec::new();
    struct SymmetryLifetime<'t> {
        rep: CompactLifetime,
        expansion: SlotSymmetryExpansion<'t>,
    }
    let mut symmetry_lifetimes: Vec<SymmetryLifetime<'_>> = Vec::new();
    let mut retained_inputs: Vec<(DescriptorPosition, Vec<(DescriptorLocation, usize)>)> =
        Vec::new();
    let mut dependencies: PositionMap<Vec<(DescriptorLocation, DescriptorLocation)>> =
        PositionMap::new(positions.len());
    for parameter in machine
        .structural_parameters
        .iter()
        .filter(|parameter| parameter.access == StructuralAccess::Owned)
    {
        let groups = grouped_slots_for_type(
            &mut grouped_by_type,
            parameter.structural_type,
            &index_symmetry,
            || {
                DescriptorSlotKind::BorrowedStorage
                    .owned_inventory_template_indexed(type_index, parameter.structural_type)
                    .map(|template| template.slots.as_slice())
                    .ok_or_else(|| Error::non_finite_inventory(machine.id, None))
            },
        )?;
        // Only known descriptor leaves can receive an individual release.
        // Unknown contents stay with the whole carrier; its ownership walk
        // still owes every possible claim and contained loan.
        for group in groups {
            let slot = DescriptorLocation {
                root: parameter.place,
                path: group.rep_path.to_vec(),
            };
            let lifetime = descriptor_entry_lifetime_compact_indexed(
                flow,
                &predecessors,
                Some(&cutoff),
                (machine.entry, 0),
                &slot,
                true,
                needs_contents,
            );
            if group.expansion.is_empty() {
                compact_lifetimes.push(lifetime);
            } else {
                symmetry_lifetimes.push(SymmetryLifetime {
                    rep: lifetime,
                    expansion: group.expansion.clone(),
                });
            }
        }
    }
    for block in &machine.blocks {
        if flow.contains_key(&(block.id, 0)) {
            for parameter in block
                .structural_parameters
                .iter()
                .filter(|parameter| parameter.access == StructuralAccess::Owned)
            {
                let groups = grouped_slots_for_type(
                    &mut grouped_by_type,
                    parameter.structural_type,
                    &index_symmetry,
                    || {
                        DescriptorSlotKind::BorrowedStorage
                            .owned_inventory_template_indexed(type_index, parameter.structural_type)
                            .map(|template| template.slots.as_slice())
                            .ok_or_else(|| Error::non_finite_inventory(machine.id, None))
                    },
                )?;
                // A branch-joined reference arrives via a block parameter even
                // though no individual arm is must-authorized after the join.
                for group in groups {
                    let slot = DescriptorLocation {
                        root: parameter.place,
                        path: group.rep_path.to_vec(),
                    };
                    let lifetime = descriptor_entry_lifetime_compact_indexed(
                        flow,
                        &predecessors,
                        Some(&cutoff),
                        (block.id, 0),
                        &slot,
                        true,
                        needs_contents,
                    );
                    if group.expansion.is_empty() {
                        compact_lifetimes.push(lifetime);
                    } else {
                        symmetry_lifetimes.push(SymmetryLifetime {
                            rep: lifetime,
                            expansion: group.expansion.clone(),
                        });
                    }
                }
            }
        }
        for (position, operation) in block.operations.iter().enumerate() {
            let birth = (
                block.id,
                u32::try_from(position).map_err(|_| {
                    Error::local(
                        machine.id,
                        Some(operation.id),
                        "reference formation position overflows",
                    )
                })?,
            );
            if operation.declared_invocation().is_some()
                || operation.kind.callable_invocation().is_some()
            {
                let retained =
                    crate::references::reference_completion::reference_call_lifetimes_indexed(
                        module,
                        machine,
                        operation,
                        analysis,
                        crate::references::reference_completion::CallLifetimeIndex {
                            predecessors: &predecessors,
                            cutoff: Some(&cutoff),
                            at: birth,
                            include_surviving: true,
                        },
                    )
                    .map_err(|error| Error::from_graph(module, error))?;
                if !retained.is_empty() {
                    let structural_arguments = operation
                        .declared_invocation()
                        .map(|call| call.structural_arguments)
                        .or_else(|| {
                            operation
                                .kind
                                .callable_invocation()
                                .map(|call| call.structural_arguments)
                        })
                        .ok_or_else(|| {
                            Error::local(
                                machine.id,
                                Some(operation.id),
                                "retained reference disposition lost its invocation",
                            )
                        })?;
                    for retained in retained {
                        let input =
                            structural_arguments.get(retained.position).ok_or_else(|| {
                                Error::local(
                                    machine.id,
                                    Some(operation.id),
                                    "retained reference disposition lost its exact input",
                                )
                            })?;
                        // The retained region, which can be narrower than the input.
                        let source = StructuralArgument {
                            place: input.place,
                            path: retained.path,
                            access: input.access,
                        };
                        let parents = add_dependencies(
                            type_index,
                            prepared,
                            flow,
                            &predecessors,
                            cutoff.is_acyclic(),
                            birth,
                            &retained.lifetime,
                            &source,
                            &mut dependencies,
                            &mut live,
                        )
                        .map_err(|detail| Error::local(machine.id, Some(operation.id), detail))?;
                        for parent in parents {
                            push_retained_input(
                                &mut retained_inputs,
                                birth,
                                (parent, lifetimes.len()),
                            );
                        }
                        lifetimes.push(retained.lifetime);
                    }
                }
            }
            let Some(output) = operation.result.as_structural() else {
                continue;
            };
            let template = DescriptorSlotKind::BorrowedStorage
                .owned_inventory_template_indexed(type_index, output.structural_type)
                .ok_or_else(|| Error::non_finite_inventory(machine.id, Some(operation.id)))?;
            // Forming a reference from the address of a local descriptor cell
            // retains that cell until the new reference ends, just as an
            // explicit structural borrow does. External addresses have no local owner.
            let mut native_lenders = Vec::new();
            if matches!(operation.kind, OperationKind::BorrowAt { .. }) {
                let after = (
                    birth.0,
                    birth.1.checked_add(1).ok_or_else(|| {
                        Error::local(
                            machine.id,
                            Some(operation.id),
                            "native reference formation position overflows",
                        )
                    })?,
                );
                for origin in analysis
                    .symbolic_source_origins(
                        machine.id,
                        after,
                        &DescriptorLocation::whole(output.place),
                    )
                    .into_iter()
                    .flatten()
                {
                    if let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                        source,
                        projection,
                    }) = origin
                        && let Some(path) = projection.captured_storage_path()
                    {
                        native_lenders.push(StructuralArgument {
                            place: source,
                            path,
                            access: StructuralAccess::SharedBorrow,
                        });
                    }
                }
            }
            let include_demanded =
                retained_loan_source(&operation.kind).is_some() || !native_lenders.is_empty();
            if include_demanded {
                for slot_path in &template.slots {
                    let slot = DescriptorLocation {
                        root: output.place,
                        path: slot_path.clone(),
                    };
                    let lifetime = descriptor_location_lifetime_with_contents_indexed(
                        flow,
                        &predecessors,
                        Some(&cutoff),
                        birth,
                        &slot,
                        true,
                        needs_contents,
                    );
                    for source in retained_loan_source(&operation.kind)
                        .into_iter()
                        .chain(&native_lenders)
                    {
                        let parents = add_dependencies(
                            type_index,
                            prepared,
                            flow,
                            &predecessors,
                            cutoff.is_acyclic(),
                            birth,
                            &lifetime,
                            source,
                            &mut dependencies,
                            &mut live,
                        )
                        .map_err(|detail| Error::local(machine.id, Some(operation.id), detail))?;
                        // A loop in the machine need not carry this window. Only
                        // consider a fresh formation when no previous occurrence
                        // can still own a home here, even on a single arrival.
                        if source.access == StructuralAccess::SharedBorrow
                            && matches!(
                                operation.kind,
                                OperationKind::ByteSequenceSubslice { .. }
                                    | OperationKind::ElementViewSubslice { .. }
                            )
                            && let [input] = parents.as_slice()
                            && !lifetime.live.contains(&birth)
                            && lifetime
                                .surviving
                                .get(&birth)
                                .is_none_or(FlatIdSet::is_empty)
                        {
                            shared_windows.push((birth, input.clone(), lifetimes.len()));
                        }
                        for parent in parents {
                            push_retained_input(
                                &mut retained_inputs,
                                birth,
                                (parent, lifetimes.len()),
                            );
                        }
                    }
                    lifetimes.push(lifetime);
                }
            } else {
                let groups = grouped_slots_for_type(
                    &mut grouped_by_type,
                    output.structural_type,
                    &index_symmetry,
                    || Ok(template.slots.as_slice()),
                )?;
                for group in groups {
                    let slot = DescriptorLocation {
                        root: output.place,
                        path: group.rep_path.to_vec(),
                    };
                    let lifetime = descriptor_location_lifetime_compact_indexed(
                        flow,
                        &predecessors,
                        Some(&cutoff),
                        birth,
                        &slot,
                        false,
                        needs_contents,
                    );
                    if group.expansion.is_empty() {
                        compact_lifetimes.push(lifetime);
                    } else {
                        symmetry_lifetimes.push(SymmetryLifetime {
                            rep: lifetime,
                            expansion: group.expansion.clone(),
                        });
                    }
                }
            }
        }
    }
    // A derived reference or call result can outlive its parent's direct uses,
    // including across a branch join where the child only survives via a block
    // parameter. Order the child before every surviving home of the parent loan.
    if !retained_inputs.is_empty() {
        if !retained_inputs.is_sorted_by_key(|(at, _)| *at) {
            retained_inputs.sort_unstable_by_key(|(at, _)| *at);
        }
        let mut windows_at = Vec::new();
        if shared_windows.len() > 1 {
            for (birth, input, index) in &shared_windows {
                let loan = &lifetimes[*index];
                for (&at, names) in &loan.authorized {
                    for name in names {
                        let direct = dependencies.get(at, &predecessors).map_or(0, Vec::len);
                        windows_at.push((
                            at,
                            name,
                            direct,
                            SharedWindow {
                                birth: *birth,
                                input,
                                loan,
                            },
                        ));
                    }
                }
            }
            windows_at.sort_unstable_by_key(|(at, name, ..)| (*at, *name));
        }
        let materialize_compact =
            |compact: &CompactLifetime| -> (FlatLocationMap, Option<FlatLocationMap>) {
                let auth = {
                    let mut out: FlatLocationMap = Vec::with_capacity(
                        compact.authorized.by_pos.len() + compact.authorized.overflow.len(),
                    );
                    for &(pos_idx, ref set) in &compact.authorized.by_pos {
                        let mut locs = Vec::new();
                        set.for_each_bit(|id| {
                            locs.push(compact.authorized.locs[id as usize].clone());
                        });
                        if !locs.is_empty() {
                            sort_dedup_if_needed(&mut locs);
                            out.push((positions[pos_idx as usize], locs));
                        }
                    }
                    for &(pos, ref set) in &compact.authorized.overflow {
                        let mut locs = Vec::new();
                        set.for_each_bit(|id| {
                            locs.push(compact.authorized.locs[id as usize].clone());
                        });
                        if !locs.is_empty() {
                            sort_dedup_if_needed(&mut locs);
                            out.push((pos, locs));
                        }
                    }
                    if !compact.authorized.overflow.is_empty()
                        && !out.is_sorted_by_key(|(pos, _)| *pos)
                    {
                        out.sort_unstable_by_key(|(pos, _)| *pos);
                    }
                    out
                };
                let surv = compact.surviving.as_ref().map(|s| {
                    let mut out: FlatLocationMap =
                        Vec::with_capacity(s.by_pos.len() + s.overflow.len());
                    for &(pos_idx, ref set) in &s.by_pos {
                        let mut locs = Vec::new();
                        set.for_each_bit(|id| locs.push(s.locs[id as usize].clone()));
                        if !locs.is_empty() {
                            sort_dedup_if_needed(&mut locs);
                            out.push((positions[pos_idx as usize], locs));
                        }
                    }
                    for &(pos, ref set) in &s.overflow {
                        let mut locs = Vec::new();
                        set.for_each_bit(|id| locs.push(s.locs[id as usize].clone()));
                        if !locs.is_empty() {
                            sort_dedup_if_needed(&mut locs);
                            out.push((pos, locs));
                        }
                    }
                    if !s.overflow.is_empty() && !out.is_sorted_by_key(|(pos, _)| *pos) {
                        out.sort_unstable_by_key(|(pos, _)| *pos);
                    }
                    out
                });
                (auth, surv)
            };
        // Find the loans that supplied each input at birth, before edge
        // cleanup can retire their descriptor homes.
        let mut lenders = vec![Vec::new(); lifetimes.len()];
        for (index, parent) in lifetimes.iter().enumerate() {
            for (at, authorities) in &parent.authorized {
                let Ok(idx) = retained_inputs.binary_search_by_key(at, |(pos, _)| *pos) else {
                    continue;
                };
                for (input, child) in &retained_inputs[idx].1 {
                    if authorities.contains(input) {
                        lenders[*child].push(index);
                    }
                }
            }
        }
        let mut descendants = vec![Vec::new(); lifetimes.len()];
        let mut visited = vec![usize::MAX; lifetimes.len()];
        let mut pending = Vec::new();
        for (child, loan) in lifetimes.iter().enumerate() {
            visited[child] = child;
            pending.extend_from_slice(&lenders[child]);
            while let Some(index) = pending.pop() {
                if std::mem::replace(&mut visited[index], child) == child {
                    continue;
                }
                let parent = &lifetimes[index];
                let missing_home = record_parent_homes(
                    &predecessors,
                    loan,
                    ParentHomes::FlatMap(&parent.authorized),
                    Some(ParentHomes::FlatMap(&parent.surviving)),
                    &mut dependencies,
                    &mut live,
                );
                // A child may survive the intermediate descriptor. Where
                // that descriptor no longer has a home, there is no slot to
                // carry the ordering edge. Follow its original lenders.
                if missing_home {
                    descendants[index].push(child);
                    pending.extend_from_slice(&lenders[index]);
                }
            }
        }
        // Owned inputs represented by compact or symmetric lifetimes are
        // leaves of this ancestry walk. Match descendants at the same birth
        // and exact path as the intermediate loan.
        for (_, inputs) in &mut retained_inputs {
            for index in 0..inputs.len() {
                let (input, child) = &inputs[index];
                if !descendants[*child].is_empty() {
                    let input = input.clone();
                    for &descendant in &descendants[*child] {
                        inputs.push((input.clone(), descendant));
                    }
                }
            }
        }
        let indexed_retained: Vec<(
            DescriptorPosition,
            Option<u32>,
            &[(DescriptorLocation, usize)],
        )> = retained_inputs
            .iter()
            .map(|(at, inputs)| (*at, predecessors.position_index(*at), inputs.as_slice()))
            .collect();
        for parent in &compact_lifetimes {
            if parent.authorized.is_empty() {
                continue;
            }
            let mut materialized: Option<(FlatLocationMap, Option<FlatLocationMap>)> = None;
            for &(at, pos_idx, inputs) in &indexed_retained {
                let auth_set = match pos_idx {
                    Some(idx) => parent.authorized.set_at_pos(idx),
                    None => parent.authorized.set_at_overflow(at),
                };
                let Some(auth_set) = auth_set else {
                    continue;
                };
                for (input, child) in inputs {
                    if parent
                        .authorized
                        .loc_id(input)
                        .is_some_and(|id| auth_set.contains(id))
                    {
                        let (auth_map, surv_map) =
                            materialized.get_or_insert_with(|| materialize_compact(parent));
                        record_parent_homes(
                            &predecessors,
                            &lifetimes[*child],
                            ParentHomes::Flat(auth_map),
                            surv_map.as_deref().map(ParentHomes::Flat),
                            &mut dependencies,
                            &mut live,
                        );
                    }
                }
            }
        }
        for parent in &symmetry_lifetimes {
            if parent.rep.authorized.is_empty() {
                continue;
            }
            let mut materialized: Option<(FlatLocationMap, Option<FlatLocationMap>)> = None;
            for &(at, pos_idx, inputs) in &indexed_retained {
                let auth_set = match pos_idx {
                    Some(idx) => parent.rep.authorized.set_at_pos(idx),
                    None => parent.rep.authorized.set_at_overflow(at),
                };
                let Some(auth_set) = auth_set else {
                    continue;
                };
                let mut auth_at_pos: Option<Vec<DescriptorLocation>> = None;
                for (input, child) in inputs {
                    let has_matching_root = parent
                        .rep
                        .authorized
                        .locs
                        .iter()
                        .any(|loc| loc.root == input.root);
                    if !has_matching_root {
                        continue;
                    }
                    let direct_hit = parent
                        .rep
                        .authorized
                        .loc_id(input)
                        .is_some_and(|id| auth_set.contains(id));
                    if direct_hit {
                        let (auth_map, surv_map) =
                            materialized.get_or_insert_with(|| materialize_compact(&parent.rep));
                        record_parent_homes(
                            &predecessors,
                            &lifetimes[*child],
                            ParentHomes::Flat(auth_map),
                            surv_map.as_deref().map(ParentHomes::Flat),
                            &mut dependencies,
                            &mut live,
                        );
                    }
                    let authorities = auth_at_pos.get_or_insert_with(|| {
                        let mut list = Vec::new();
                        auth_set.for_each_bit(|id| {
                            list.push(parent.rep.authorized.locs[id as usize].clone());
                        });
                        sort_dedup_if_needed(&mut list);
                        list
                    });
                    if parent.expansion.matches_input(input, authorities) {
                        let (auth_map, surv_map) =
                            materialized.get_or_insert_with(|| materialize_compact(&parent.rep));
                        parent.expansion.for_each_matching_parent(
                            input,
                            authorities,
                            auth_map,
                            surv_map.as_deref().unwrap_or(&[]),
                            |mapped_auth, mapped_surv| {
                                record_parent_homes(
                                    &predecessors,
                                    &lifetimes[*child],
                                    ParentHomes::Flat(mapped_auth),
                                    Some(ParentHomes::Flat(mapped_surv)),
                                    &mut dependencies,
                                    &mut live,
                                );
                            },
                        );
                    }
                }
            }
        }
        for windows in windows_at.chunk_by(|a, b| a.0 == b.0) {
            if windows.len() < 2 {
                continue;
            }
            let (at, _, direct, _) = windows[0];
            // An outer window also authorizes its descendants. Only use a
            // home when there is one innermost window, reached through
            // must-authorized inputs of every other window at that home.
            let innermost = |name: &DescriptorLocation| {
                let i = windows.partition_point(|(_, home, ..)| *home < name);
                let end = i + windows[i..].partition_point(|(_, home, ..)| *home == name);
                let owners = &windows[i..end];
                owners.iter().map(|entry| &entry.3).find(|candidate| {
                    owners.iter().all(|(_, _, _, other)| {
                        other.birth == candidate.birth
                            || other
                                .loan
                                .authorized
                                .get(&candidate.birth)
                                .is_some_and(|names| names.contains(candidate.input))
                    })
                })
            };
            let edges = dependencies.entry_mut(at, &predecessors);
            let mut index = 0;
            edges.retain(|(child, parent)| {
                index += 1;
                index <= direct
                    || !matches!(
                        (innermost(child), innermost(parent)),
                        (Some(left), Some(right)) if left.birth != right.birth
                            && !left.supplies(right) && !right.supplies(left)
                    )
            });
        }
    }
    let mut deferred_live_retained = Vec::new();
    for lifetime in lifetimes {
        let mut live_entries = Vec::new();
        for (at, locations) in lifetime.authorized {
            if locations.is_empty() {
                continue;
            }
            if lifetime.live.contains(&at) {
                live_entries.push((at, locations));
            } else if let Some(pos_idx) = predecessors.position_index(at) {
                has_dead_or_dep[pos_idx as usize] = true;
                any_dead_or_dep = true;
                for loc in locations {
                    raw_dead_by_pos.push((pos_idx, loc));
                }
            } else {
                for loc in locations {
                    overflow_dead.push((at, loc));
                }
            }
        }
        if !live_entries.is_empty() {
            deferred_live_retained.push(live_entries);
        }
    }
    for lifetime in &compact_lifetimes {
        let mut live_cursor = 0usize;
        let live_pos = &lifetime.live_pos;
        for &(pos_idx, ref set) in &lifetime.authorized.by_pos {
            while live_cursor < live_pos.len() && live_pos[live_cursor] < pos_idx {
                live_cursor += 1;
            }
            if live_cursor < live_pos.len() && live_pos[live_cursor] == pos_idx {
                continue;
            }
            let before_len = raw_dead_by_pos.len();
            set.for_each_bit(|id| {
                raw_dead_by_pos.push((pos_idx, lifetime.authorized.locs[id as usize].clone()));
            });
            if raw_dead_by_pos.len() > before_len {
                has_dead_or_dep[pos_idx as usize] = true;
                any_dead_or_dep = true;
            }
        }
        for &(at, ref set) in &lifetime.authorized.overflow {
            set.for_each_bit(|id| {
                overflow_dead.push((at, lifetime.authorized.locs[id as usize].clone()));
            });
        }
    }
    for sym in &symmetry_lifetimes {
        let mut live_cursor = 0usize;
        let live_pos = &sym.rep.live_pos;
        for &(pos_idx, ref set) in &sym.rep.authorized.by_pos {
            while live_cursor < live_pos.len() && live_pos[live_cursor] < pos_idx {
                live_cursor += 1;
            }
            if live_cursor < live_pos.len() && live_pos[live_cursor] == pos_idx {
                continue;
            }
            let before_len = raw_dead_by_pos.len();
            set.for_each_bit(|id| {
                let loc = &sym.rep.authorized.locs[id as usize];
                sym.expansion
                    .for_each_expanded(loc, |expanded| raw_dead_by_pos.push((pos_idx, expanded)));
                raw_dead_by_pos.push((pos_idx, loc.clone()));
            });
            if raw_dead_by_pos.len() > before_len {
                has_dead_or_dep[pos_idx as usize] = true;
                any_dead_or_dep = true;
            }
        }
        for &(at, ref set) in &sym.rep.authorized.overflow {
            set.for_each_bit(|id| {
                let loc = &sym.rep.authorized.locs[id as usize];
                sym.expansion.for_each_expanded(loc, |expanded| {
                    overflow_dead.push((at, expanded));
                });
                overflow_dead.push((at, loc.clone()));
            });
        }
    }
    let mut overflow_dead_grouped: FlatLocationMap = Vec::new();
    if !overflow_dead.is_empty() {
        sort_dedup_if_needed(&mut overflow_dead);
        for (at, loc) in overflow_dead {
            if let Some((last_at, locs)) = overflow_dead_grouped.last_mut()
                && *last_at == at
            {
                locs.push(loc);
            } else {
                overflow_dead_grouped.push((at, vec![loc]));
            }
        }
    }
    for (idx, dep_bucket) in dependencies.by_pos.iter().enumerate() {
        if !dep_bucket.is_empty() {
            has_dead_or_dep[idx] = true;
            any_dead_or_dep = true;
        }
    }
    for live_entries in deferred_live_retained {
        for (at, locations) in live_entries {
            let active = predecessors.position_index(at).map_or_else(
                || {
                    overflow_dead_grouped
                        .binary_search_by_key(&at, |(p, _)| *p)
                        .is_ok()
                        || dependencies
                            .get(at, &predecessors)
                            .is_some_and(|deps| !deps.is_empty())
                },
                |idx| has_dead_or_dep[idx as usize],
            );
            if active {
                live.entry_mut(at, &predecessors).extend(locations);
            }
        }
    }
    if any_dead_or_dep {
        for lifetime in &compact_lifetimes {
            if lifetime.live_pos.is_empty() || lifetime.authorized.by_pos.is_empty() {
                continue;
            }
            let mut live_cursor = 0usize;
            let live_pos = &lifetime.live_pos;
            for &(pos_idx, ref set) in &lifetime.authorized.by_pos {
                if !has_dead_or_dep[pos_idx as usize] {
                    continue;
                }
                while live_cursor < live_pos.len() && live_pos[live_cursor] < pos_idx {
                    live_cursor += 1;
                }
                if live_cursor < live_pos.len() && live_pos[live_cursor] == pos_idx {
                    let target = &mut live.by_pos[pos_idx as usize];
                    set.for_each_bit(|id| {
                        target.push(lifetime.authorized.locs[id as usize].clone());
                    });
                }
            }
        }
        for sym in &symmetry_lifetimes {
            if sym.rep.live_pos.is_empty() || sym.rep.authorized.by_pos.is_empty() {
                continue;
            }
            let mut live_cursor = 0usize;
            let live_pos = &sym.rep.live_pos;
            for &(pos_idx, ref set) in &sym.rep.authorized.by_pos {
                if !has_dead_or_dep[pos_idx as usize] {
                    continue;
                }
                while live_cursor < live_pos.len() && live_pos[live_cursor] < pos_idx {
                    live_cursor += 1;
                }
                if live_cursor < live_pos.len() && live_pos[live_cursor] == pos_idx {
                    let target = &mut live.by_pos[pos_idx as usize];
                    set.for_each_bit(|id| {
                        let loc = &sym.rep.authorized.locs[id as usize];
                        sym.expansion.for_each_expanded(loc, |expanded| {
                            target.push(expanded);
                        });
                        target.push(loc.clone());
                    });
                }
            }
        }
    }
    for bucket in &mut live.by_pos {
        sort_dedup_if_needed(bucket);
    }
    for (_, bucket) in live.iter_overflow_mut() {
        sort_dedup_if_needed(bucket);
    }
    // A parent descriptor backs every child, even when the parent has no
    // direct observation left. Closing only its own use interval would erase
    // the resource the child's permission still depends on.
    let mut live_parents = LiveParents::default();
    for (position, edges) in dependencies.by_pos.iter_mut().enumerate() {
        if !edges.is_empty() {
            sort_dedup_if_needed(edges);
            live_parents.propagate(edges, &mut live.by_pos[position]);
        }
    }
    for (position, edges) in dependencies.iter_overflow_mut() {
        if !edges.is_empty() {
            sort_dedup_if_needed(edges);
            live_parents.propagate(edges, live.entry_mut(position, &predecessors));
        }
    }
    let mut dead_entries: Vec<(DescriptorPosition, Vec<DescriptorLocation>)> = Vec::new();
    if !raw_dead_by_pos.is_empty() {
        sort_dedup_if_needed(&mut raw_dead_by_pos);
        let mut iter = raw_dead_by_pos.into_iter().peekable();
        while let Some(&(pos_idx, _)) = iter.peek() {
            let mut locs = Vec::new();
            while let Some((_, loc)) = iter.next_if(|(p, _)| *p == pos_idx) {
                locs.push(loc);
            }
            dead_entries.push((positions[pos_idx as usize], locs));
        }
    }
    if !overflow_dead_grouped.is_empty() {
        dead_entries.extend(overflow_dead_grouped);
        if !dead_entries.is_sorted_by_key(|(at, _)| *at) {
            dead_entries.sort_unstable_by_key(|(at, _)| *at);
        }
    }
    let mut resolved_segments_by_type: StructuralTypeTable<ResolvedSegmentTable> =
        StructuralTypeTable::new();
    let mut candidates = Candidates::new();
    let mut selected = Vec::new();
    let mut release_order = live_parents.into_release_order();
    for (at, locations) in dead_entries {
        let live_slice = live.get(at, &predecessors).map_or(&[][..], Vec::as_slice);
        let mut live_cursor = 0usize;
        selected.clear();
        'locations: for location in locations {
            while live_cursor < live_slice.len() && live_slice[live_cursor] < location {
                live_cursor += 1;
            }
            if live_slice.get(live_cursor) == Some(&location) {
                continue;
            }
            let root_type = prepared
                .place_types
                .get(&location.root)
                .copied()
                .ok_or_else(|| {
                    Error::at_position(
                        machine,
                        at,
                        None,
                        ErrorKind::InvalidIdentity,
                        "reference disposition lost its root type",
                    )
                })?;
            let segment_table = resolved_segments_by_type
                .get_or_insert_with(root_type, ResolvedSegmentTable::default);
            let Some(resolved_segments) =
                segment_table.get_or_try_insert_with(&location.path, || {
                    let (resolved_seq, _) = type_index
                        .resolved_path(root_type, &location.path, |_, view, _| {
                            match type_index.find(view)?.shape {
                                terminal_psi::StructuralTypeShape::ElementView {
                                    element, ..
                                } => Some(element),
                                _ => None,
                            }
                        })
                        .ok_or_else(|| {
                            Error::at_position(
                                machine,
                                at,
                                None,
                                ErrorKind::InvalidIdentity,
                                "reference disposition has no exact owned path",
                            )
                        })?;
                    if !crate::projection_stays_in_inline_storage(
                        type_index,
                        root_type,
                        &resolved_seq,
                    ) {
                        return Ok(None);
                    }
                    let Some(tip) =
                        crate::runtime_structural_path_tip(type_index, root_type, &resolved_seq)
                    else {
                        return Err(Error::at_position(
                            machine,
                            at,
                            None,
                            ErrorKind::InvalidIdentity,
                            "reference disposition lost its leaf type",
                        ));
                    };
                    Ok(tip.shape.is_borrowed_descriptor().then_some(resolved_seq))
                })?
            else {
                continue;
            };
            for (position, segment) in location.path.iter().enumerate() {
                let crate::descriptor_lifetimes::DescriptorPathSegment::Case(case) = segment else {
                    continue;
                };
                let predicate = crate::descriptor_results::DescriptorCasePredicate {
                    subject: DescriptorLocation {
                        root: location.root,
                        path: location.path[..position].to_vec(),
                    }
                    .into(),
                    case: *case,
                };
                // A possible payload is not an actual descriptor. Propose an
                // inline release only for an established case; ordinary
                // guarded whole-carrier cleanup still owns the other paths.
                if !analysis.case_is_established(machine.id, at, &predicate) {
                    continue 'locations;
                }
            }
            let root = location.root;
            selected.push((
                location,
                Some(Candidate {
                    argument: StructuralArgument {
                        place: root,
                        path: resolved_segments.to_vec(),
                        access: StructuralAccess::Owned,
                    },
                }),
            ));
        }
        if selected.is_empty() {
            continue;
        }
        let dependencies_here = dependencies
            .get(at, &predecessors)
            .map(Vec::as_slice)
            .unwrap_or_default();
        if dependencies_here.is_empty() {
            candidates.releases.extend(
                selected
                    .drain(..)
                    .map(|(_, candidate)| candidate.expect("unpruned reference end")),
            );
        } else if !release_order.emit(&mut selected, dependencies_here, &mut candidates.releases) {
            let fallback_operation = cyclic_birth_operation(machine, &retained_inputs, &selected);
            return Err(Error::at_position(
                machine,
                at,
                fallback_operation,
                ErrorKind::CyclicAncestry,
                "reference disposition has cyclic descriptor-storage ancestry",
            ));
        }
        candidates.finish_append(at);
    }
    Ok(candidates)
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

    fn new(len: usize) -> Self {
        let mut by_pos = Vec::with_capacity(len);
        by_pos.resize_with(len, T::default);
        Self {
            by_pos,
            overflow_keys: Vec::new(),
            overflow_values: Vec::new(),
            overflow_occupied: 0,
        }
    }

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

    fn iter_overflow_mut(&mut self) -> impl Iterator<Item = (DescriptorPosition, &mut T)> {
        self.overflow_keys
            .iter()
            .zip(self.overflow_values.iter_mut())
            .filter_map(|(key, value)| key.map(|position| (position, value)))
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
    // Propagation and release ordering run in separate phases. Reuse the
    // edge buffer for packed parent slots and retire the expansion marks.
    fn into_release_order(mut self) -> ReleaseOrder {
        self.edges.clear();
        ReleaseOrder {
            parents: self.edges,
            ..ReleaseOrder::default()
        }
    }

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
}

impl<'a> ParentHomes<'a> {
    fn get(self, at: DescriptorPosition) -> Option<&'a [DescriptorLocation]> {
        match self {
            Self::FlatMap(map) => map
                .get(&at)
                .map(FlatIdSet::as_slice)
                .filter(|names| !names.is_empty()),
            Self::Flat(entries) => entries
                .binary_search_by_key(&at, |(pos, _)| *pos)
                .ok()
                .map(|idx| entries[idx].1.as_slice())
                .filter(|names| !names.is_empty()),
        }
    }
}

/// A new permission depends on the descriptor that supplied its backing.
fn retained_loan_source(kind: &terminal_psi::OperationKind) -> Option<&StructuralArgument> {
    use terminal_psi::OperationKind;
    match kind {
        OperationKind::EstablishReference { source, .. }
        | OperationKind::EstablishAccessReference { source, .. }
        | OperationKind::EstablishElementView { source, .. }
        | OperationKind::EstablishMutableElementView { source, .. }
        | OperationKind::UpgradeMutability { source }
        | OperationKind::ByteSequenceSubslice { source, .. }
        | OperationKind::ElementViewSubslice { source, .. }
        | OperationKind::ElementViewFixedArray { source, .. } => Some(source),
        _ => None,
    }
}

fn add_dependencies(
    type_index: &StructuralTypeIndex<'_>,
    prepared: &crate::descriptor_results::DescriptorMachine,
    flow: &FlatIdMap<DescriptorPosition, crate::descriptor_lifetimes::DescriptorFlowStep>,
    predecessors: &FlowPredecessors<'_>,
    acyclic: bool,
    birth: DescriptorPosition,
    lifetime: &crate::descriptor_lifetimes::DescriptorLifetime,
    source: &StructuralArgument,
    dependencies: &mut PositionMap<Vec<(DescriptorLocation, DescriptorLocation)>>,
    live: &mut PositionMap<Vec<DescriptorLocation>>,
) -> Result<Vec<DescriptorLocation>, String> {
    if lifetime.authorized.is_empty()
        && lifetime.demanded.is_empty()
        && lifetime.surviving.is_empty()
    {
        return Ok(Vec::new());
    }
    let same_block_max = if acyclic {
        let mut max_ord = birth.1;
        let mut all_same_block = true;
        for &(block, ord) in lifetime
            .authorized
            .keys()
            .chain(lifetime.demanded.keys())
            .chain(lifetime.surviving.keys())
        {
            if block != birth.0 {
                all_same_block = false;
                break;
            }
            if ord > max_ord {
                max_ord = ord;
            }
        }
        all_same_block.then_some((birth.0, max_ord))
    } else {
        None
    };
    let source_type = prepared
        .place_types
        .get(&source.place)
        .copied()
        .ok_or("reference parent lost its source type")?;
    // A runtime element selector has no static slot, but every parent
    // descriptor the reference can borrow from lies inside the storage before
    // that selector. Ordering against all of them is a superset of the real
    // ancestry, so it can only add end-ordering constraints, never drop one.
    let static_prefix = source
        .path
        .iter()
        .position(|segment| segment.runtime_index().is_some())
        .unwrap_or(source.path.len());
    let mut captured = type_index
        .descriptor_location(
            source.place,
            source_type,
            &source.path[..static_prefix],
            None,
        )
        .ok_or("reference parent has no exact captured path")?;
    let parents = if let Some(crossing) = captured.path.iter().position(|segment| {
        matches!(
            segment,
            crate::descriptor_lifetimes::DescriptorPathSegment::Referent
        )
    }) {
        captured.path.truncate(crossing);
        vec![captured]
    } else {
        // A borrow of a generic value retains any loans in its unknown
        // contents together. The opaque coordinate orders releases without
        // inventing an addressable descriptor leaf inside the value.
        DescriptorSlotKind::BorrowedStorage
            .owned_inventory_indexed(type_index, source.place, source_type)
            .ok_or("reference parent has no finite descriptor inventory")?
            .into_observations()
            .filter(|parent| captured.contains(parent))
            .collect()
    };
    for parent in &parents {
        let homes = descriptor_continuation_locations_indexed(
            flow,
            predecessors,
            same_block_max,
            birth,
            parent,
        );
        record_parent_homes(
            predecessors,
            lifetime,
            ParentHomes::FlatMap(&homes),
            None,
            dependencies,
            live,
        );
    }
    Ok(parents)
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

/// Return whether any child position lacked a parent home to order against.
fn record_parent_homes(
    predecessors: &FlowPredecessors<'_>,
    child: &crate::descriptor_lifetimes::DescriptorLifetime,
    homes: ParentHomes<'_>,
    surviving_homes: Option<ParentHomes<'_>>,
    dependencies: &mut PositionMap<Vec<(DescriptorLocation, DescriptorLocation)>>,
    live: &mut PositionMap<Vec<DescriptorLocation>>,
) -> bool {
    let mut missing_home = false;
    let mut parents_at = |at: DescriptorPosition| {
        let parents = homes
            .get(at)
            .or_else(|| surviving_homes.and_then(|surviving| surviving.get(at)));
        missing_home |= parents.is_none();
        parents
    };
    // An opaque or provider result can keep an input borrowed without granting
    // access to it. Keep that input alive while the result still needs it.
    for (&at, demanded) in &child.demanded {
        if !demanded.is_empty()
            && child
                .authorized
                .get(&at)
                .is_none_or(|names| !demanded.is_subset(names))
            && let Some(parents) = parents_at(at)
        {
            let target = live.entry_mut(at, predecessors);
            target.extend(parents.iter().cloned());
        }
    }
    // A live child loan that has no direct must-authorized slot at `at` (for
    // example, a retained call lifetime whose `authorized` map is empty, or a
    // borrow surviving inside one arm of a branch-joined sum) still forbids
    // releasing its parent loan at `at`.
    for &at in &child.live {
        if child.authorized.get(&at).is_none_or(FlatIdSet::is_empty)
            && let Some(parents) = parents_at(at)
        {
            let target = live.entry_mut(at, predecessors);
            for parent in parents {
                target.push(parent.clone());
            }
        }
    }
    let mut record = |at: DescriptorPosition, children: &FlatIdSet<DescriptorLocation>| {
        // A narrowed window carries its parent's authority. Its own moved
        // or copied homes can therefore occur in both continuations.
        // Another home of this child is never a parent to release after it.
        if let Some(parents) = parents_at(at) {
            let target = dependencies.entry_mut(at, predecessors);
            for parent in parents {
                if !children.contains(parent) {
                    for child in children {
                        target.push((child.clone(), parent.clone()));
                    }
                }
            }
        }
    };
    for (&at, children) in &child.authorized {
        record(at, children);
    }
    for (&at, children) in &child.surviving {
        if child.authorized.get(&at).is_none_or(FlatIdSet::is_empty) {
            record(at, children);
        }
    }
    missing_home
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        ContractId, IntegerSign, IntegerType, ScalarType, StructuralPlaceKind, StructuralTypeId,
        ValueId,
    };
    use terminal_psi::{
        Block, BoundaryParameterKind, MachineContract, Operation, OperationKind, OperationResult,
        RegisterTargetApplicability, StructuralMultiplicity, StructuralOperationResult,
        StructuralParameterDeclaration, StructuralPathSegment, StructuralPlaceDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape, SuccessorEdge, TerminalIdentityIndex,
        TerminalMachine, TerminalMachineResult, ValueDeclaration,
    };

    fn release_location(place: u64) -> DescriptorLocation {
        DescriptorLocation {
            root: PlaceId::new(place).unwrap(),
            path: Vec::new(),
        }
    }

    fn release_candidates(count: u64) -> Vec<(DescriptorLocation, Option<Candidate>)> {
        (1..=count)
            .map(|place| {
                let location = release_location(place);
                let candidate = Candidate {
                    argument: StructuralArgument {
                        place: location.root,
                        path: Vec::new(),
                        access: StructuralAccess::Owned,
                    },
                };
                (location, Some(candidate))
            })
            .collect()
    }

    #[test]
    fn live_parents_match_all_three_candidate_graphs_and_seed_sets() {
        let locations = |mask: u8| {
            (0..3)
                .filter(|slot| mask & (1 << slot) != 0)
                .map(|slot| release_location(slot + 1))
                .collect::<Vec<_>>()
        };
        let mut parents = LiveParents::default();
        for graph in 0u8..64 {
            let mut dependencies = Vec::new();
            let mut direct = [0u8; 3];
            let mut bit = 1;
            for (child, targets) in direct.iter_mut().enumerate() {
                for parent in 0..3 {
                    if child == parent {
                        continue;
                    }
                    if graph & bit != 0 {
                        *targets |= 1 << parent;
                        dependencies.push((
                            release_location(child as u64 + 1),
                            release_location(parent as u64 + 1),
                        ));
                    }
                    bit <<= 1;
                }
            }
            for seeds in 0u8..8 {
                let mut expected = seeds;
                // Every reachable vertex has a simple path of at most two edges.
                for _ in 0..2 {
                    let previous = expected;
                    for (child, targets) in direct.iter().enumerate() {
                        if previous & (1 << child) != 0 {
                            expected |= targets;
                        }
                    }
                }
                let mut live = locations(seeds);
                parents.propagate(&dependencies, &mut live);
                assert_eq!(live, locations(expected), "graph {graph}, seeds {seeds}");
            }
        }
    }

    #[test]
    fn live_parents_follow_paths_once_across_shared_ancestors_and_cycles() {
        use crate::descriptor_lifetimes::DescriptorPathSegment::FixedIndex;
        let path = |index| DescriptorLocation {
            root: PlaceId::new(1).unwrap(),
            path: vec![FixedIndex(index)],
        };
        let dependencies = [(0, 1), (1, 0), (2, 1), (3, 1), (4, 2), (4, 3), (5, 5)]
            .map(|(child, parent)| (path(child), path(parent)));
        let mut parents = LiveParents::default();
        let mut live = vec![path(4), path(6)];
        parents.propagate(&dependencies, &mut live);
        assert_eq!(live, [0, 1, 2, 3, 4, 6].map(path));

        let mut other = vec![path(2)];
        parents.propagate(&dependencies[..3], &mut other);
        assert_eq!(other, [0, 1, 2].map(path));
        parents.propagate(&dependencies, &mut other);
        assert_eq!(other, [0, 1, 2].map(path));
    }

    #[test]
    fn release_order_reuses_scratch_for_branches_pruned_ancestors_and_cycles() {
        let mut order = ReleaseOrder::default();
        let dependency = |(child, parent)| (release_location(child), release_location(parent));
        let mut ordered = Vec::new();
        let places = |ordered: &[Candidate]| {
            ordered
                .iter()
                .map(|candidate| candidate.argument.place.get())
                .collect::<Vec<_>>()
        };
        let branches = [(2, 1), (3, 1), (4, 2), (5, 3), (6, 3)].map(dependency);
        assert!(order.emit(&mut release_candidates(6), &branches, &mut ordered));
        assert_eq!(places(&ordered), [4, 2, 5, 6, 3, 1]);

        // Place 7 survives. Its two parents and the cycle above them must
        // survive too, while the independent pair still ends child first.
        let retained = [(1, 2), (2, 1), (3, 1), (4, 2), (6, 5), (7, 3), (7, 4)].map(dependency);
        assert!(order.emit(&mut release_candidates(6), &retained, &mut ordered));
        assert_eq!(places(&ordered[6..]), [6, 5]);

        let mut selected = release_candidates(3);
        let cycle = [(1, 2), (2, 1)].map(dependency);
        assert!(!order.emit(&mut selected, &cycle, &mut ordered));
        assert_eq!(places(&ordered), [4, 2, 5, 6, 3, 1, 6, 5]);
        assert!(selected[0].1.is_some() && selected[1].1.is_some() && selected[2].1.is_none());

        let shared_child = [(3, 1), (3, 2)].map(dependency);
        assert!(order.emit(&mut release_candidates(3), &shared_child, &mut ordered));
        assert_eq!(places(&ordered[8..]), [3, 1, 2]);
    }

    fn block_edge(
        target: BlockId,
        ordinal: u32,
    ) -> crate::descriptor_lifetimes::DescriptorFlowEdge {
        crate::descriptor_lifetimes::DescriptorFlowEdge {
            borrowed_header_ends: Box::default(),
            definitions: Vec::new(),
            edge: None,
            effects: Vec::new(),
            target: (target, ordinal),
            parameters: Vec::new(),
            bindings: Vec::new(),
        }
    }

    #[test]
    fn block_cycle_membership_matches_reachability_for_all_four_block_graphs() {
        use crate::descriptor_lifetimes::DescriptorFlowStep;
        let mut module = cyclic_ancestry_module(false, false);
        let machine = &mut module.machines[0];
        machine.blocks.truncate(4);
        let ids = [1, 2, 3, 4].map(|id| BlockId::new(id).unwrap());
        for (block, id) in machine.blocks.iter_mut().zip(ids) {
            block.id = id;
        }
        // The twelve directed cross-block edges can each be present or absent.
        for mask in 0..(1 << 12) {
            let mut reachable = [0u8; 4];
            let mut flow = FlatIdMap::new();
            let mut bit = 1;
            for (source, source_id) in ids.into_iter().enumerate() {
                let mut step = DescriptorFlowStep::default();
                for (target, target_id) in ids.into_iter().enumerate() {
                    if source == target {
                        continue;
                    }
                    if mask & bit != 0 {
                        reachable[source] |= 1 << target;
                        step.successors.push(block_edge(target_id, 0));
                    }
                    bit <<= 1;
                }
                flow.insert((source_id, 0), step);
            }
            for (via, _) in ids.iter().enumerate() {
                let targets = reachable[via];
                for row in &mut reachable {
                    if *row & (1 << via) != 0 {
                        *row |= targets;
                    }
                }
            }
            let graph = analyze_block_graph(machine, &flow);
            for (slot, targets) in reachable.into_iter().enumerate() {
                assert_eq!(
                    graph.in_cycle[slot],
                    targets & (1 << slot) != 0,
                    "graph {mask}, slot {slot}"
                );
            }
        }
    }

    #[test]
    fn sparse_block_ranges_keep_backedges_and_unknown_entries_conservative() {
        use crate::descriptor_lifetimes::DescriptorFlowStep;
        let mut module = cyclic_ancestry_module(false, false);
        let machine = &mut module.machines[0];
        let [first, second, third, last, unknown] =
            [10, 20, 30, 40, 50].map(|id| BlockId::new(id).unwrap());
        machine.blocks.truncate(4);
        for (block, id) in machine.blocks.iter_mut().zip([last, third, first, second]) {
            block.id = id;
        }
        let mut flow = FlatIdMap::new();
        for (source, ordinal, target, entry) in [
            (second, 0, first, 0),
            (first, 0, first, 1),
            (first, 1, second, 0),
            (first, 2, third, 1),
            (last, 2, last, 1),
        ] {
            let mut step = DescriptorFlowStep::default();
            step.successors.push(block_edge(target, entry));
            flow.insert((source, ordinal), step);
        }
        let graph = analyze_block_graph(machine, &flow);
        assert!(!graph.dense && !graph.is_acyclic);
        assert_eq!(graph.in_cycle, [true, true, false, true]);
        assert_eq!(graph.unsafe_block, [false, false, true, true]);
        let mut step = DescriptorFlowStep::default();
        step.successors.push(block_edge(unknown, 0));
        let graph = analyze_block_graph(machine, &FlatIdMap::from([((first, 0), step)]));
        assert!(!graph.is_acyclic);
        assert_eq!(graph.in_cycle, [false; 4]);
    }

    fn cyclic_ancestry_module(cyclic: bool, with_exit_operation: bool) -> TerminalModule {
        let m_id = MachineId::new(1).unwrap();
        let scalar_ty = StructuralTypeId::new(1).unwrap();
        let ref_ty = StructuralTypeId::new(2).unwrap();
        let scalar_decl = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: scalar_ty,
            identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            )),
            scalar_restriction: None,
        };
        let ref_decl = StructuralTypeDeclaration {
            id: ref_ty,
            identity: TerminalIdentityIndex(2),
            shape: StructuralTypeShape::Reference {
                referent: scalar_ty,
                access: StructuralAccess::SharedBorrow,
            },
            ..scalar_decl.clone()
        };

        let p_in = PlaceId::new(1).unwrap();
        let p_init_sub = PlaceId::new(2).unwrap();
        let p_a = PlaceId::new(3).unwrap();
        let p_b = PlaceId::new(4).unwrap();
        let p_sub_a = PlaceId::new(5).unwrap();
        let p_sub_b = PlaceId::new(6).unwrap();

        let v_c1 = ValueId::new(1).unwrap();
        let v_c2 = ValueId::new(2).unwrap();
        let v_out = ValueId::new(3).unwrap();

        let b_entry = BlockId::new(1).unwrap();
        let b_loop = BlockId::new(2).unwrap();
        let b_back_a = BlockId::new(3).unwrap();
        let b_check_b = BlockId::new(4).unwrap();
        let b_back_b = BlockId::new(5).unwrap();
        let b_exit = BlockId::new(6).unwrap();

        let op_init = OperationId::new(1).unwrap();
        let op_reborrow_a = OperationId::new(2).unwrap();
        let op_reborrow_b = OperationId::new(3).unwrap();
        let op_exit_const = OperationId::new(4).unwrap();

        let owned = |place: PlaceId| StructuralArgument {
            place,
            path: Vec::new(),
            access: StructuralAccess::Owned,
        };
        let reborrow = |id: OperationId, src: PlaceId, dst: PlaceId| {
            Operation::unsuspended(
                id,
                OperationResult::Structural(Box::new(StructuralOperationResult {
                    place: dst,
                    structural_type: ref_ty,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                })),
                OperationKind::EstablishReference {
                    source: StructuralArgument {
                        place: src,
                        path: vec![StructuralPathSegment::Referent],
                        access: StructuralAccess::SharedBorrow,
                    },
                    storage: None,
                },
            )
        };
        let edge_to = |edge: u64, target: BlockId, args: Vec<StructuralArgument>| SuccessorEdge {
            edge: EdgeId::new(edge).unwrap(),
            target,
            arguments: Vec::new(),
            erased_arguments: Vec::new(),
            erased_proof_arguments: Vec::new(),
            structural_arguments: args,
            cleanup_actions: Vec::new(),
        };

        let mut entry_block = Block::plain(
            b_entry,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(1).unwrap(),
                target: b_loop,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: vec![owned(p_in), owned(p_init_sub)],
                cleanup_actions: Vec::new(),
            },
        );
        entry_block.operations = vec![reborrow(op_init, p_in, p_init_sub)];

        let mut loop_block = Block::plain(
            b_loop,
            Vec::new(),
            Terminator::Conditional {
                condition: v_c1,
                when_true: edge_to(2, b_back_a, Vec::new()),
                when_false: edge_to(3, b_check_b, Vec::new()),
            },
        );
        loop_block.structural_parameters = vec![
            StructuralParameterDeclaration {
                place: p_a,
                position: 0,
                structural_type: ref_ty,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            },
            StructuralParameterDeclaration {
                place: p_b,
                position: 1,
                structural_type: ref_ty,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::Owned,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            },
        ];
        let mut back_a_block = Block::plain(
            b_back_a,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(4).unwrap(),
                target: b_loop,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: vec![owned(p_a), owned(p_sub_a)],
                cleanup_actions: Vec::new(),
            },
        );
        back_a_block.operations = vec![reborrow(op_reborrow_a, p_a, p_sub_a)];

        let check_b_block = Block::plain(
            b_check_b,
            Vec::new(),
            Terminator::Conditional {
                condition: v_c2,
                when_true: edge_to(5, b_back_b, Vec::new()),
                when_false: edge_to(6, b_exit, Vec::new()),
            },
        );

        let (back_b_op, back_b_args) = if cyclic {
            (
                reborrow(op_reborrow_b, p_b, p_sub_b),
                vec![owned(p_sub_b), owned(p_b)],
            )
        } else {
            (
                reborrow(op_reborrow_b, p_a, p_sub_b),
                vec![owned(p_a), owned(p_sub_b)],
            )
        };
        let mut back_b_block = Block::plain(
            b_back_b,
            Vec::new(),
            Terminator::Jump {
                edge: EdgeId::new(7).unwrap(),
                target: b_loop,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: back_b_args,
                cleanup_actions: Vec::new(),
            },
        );
        back_b_block.operations = vec![back_b_op];

        let mut exit_block = Block::plain(
            b_exit,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(8).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        if with_exit_operation {
            exit_block.operations = vec![Operation::unsuspended(
                op_exit_const,
                OperationResult::Scalar(ValueDeclaration {
                    id: v_out,
                    scalar_type: ScalarType::Boolean,
                    qualifications: Default::default(),
                }),
                OperationKind::BooleanConstant { value: true },
            )];
        }

        let mut machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: m_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![
                StructuralPlaceDeclaration {
                    id: p_in,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_init_sub,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: op_init,
                        structural_type: ref_ty,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_a,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b_loop,
                        position: 0,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_b,
                    kind: StructuralPlaceKind::BlockParameter {
                        block: b_loop,
                        position: 1,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_sub_a,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: op_reborrow_a,
                        structural_type: ref_ty,
                    },
                },
                StructuralPlaceDeclaration {
                    id: p_sub_b,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: op_reborrow_b,
                        structural_type: ref_ty,
                    },
                },
            ],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![
                entry_block,
                loop_block,
                back_a_block,
                check_b_block,
                back_b_block,
                exit_block,
            ],
            contract: MachineContract {
                result: TerminalMachineResult::Unit,
                parameters: vec![
                    ValueDeclaration {
                        id: v_c1,
                        scalar_type: ScalarType::Boolean,
                        qualifications: Default::default(),
                    },
                    ValueDeclaration {
                        id: v_c2,
                        scalar_type: ScalarType::Boolean,
                        qualifications: Default::default(),
                    },
                ],
                structural_parameters: vec![StructuralParameterDeclaration {
                    place: p_in,
                    position: 0,
                    structural_type: ref_ty,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::Owned,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                }],
                parameter_order: vec![
                    BoundaryParameterKind::Scalar,
                    BoundaryParameterKind::Scalar,
                    BoundaryParameterKind::Structural,
                ],
                ..MachineContract::empty(ContractId::new(1).unwrap())
            },
        };
        let _ = &mut machine;
        let mut module = TerminalModule::for_entry(m_id);
        module.types.structural_types = vec![scalar_decl, ref_decl];
        module.machines = vec![machine];
        module
    }

    #[test]
    fn reference_end_classification_preserves_the_cause_and_location() {
        use crate::descriptor_results::FlowLocationError;
        let module = cyclic_ancestry_module(false, false);
        let machine = &module.machines[0];
        let block = machine
            .blocks
            .iter()
            .find(|block| !block.operations.is_empty())
            .unwrap();
        let position = (block.id, 0);
        let backing = Error::from_graph(
            &module,
            FlowLocationError::InexactReferenceBacking.at(machine.id, position),
        );
        assert_eq!(backing.kind, ErrorKind::InexactReferenceBacking);
        assert_eq!(backing.operation, Some(block.operations[0].id));
        let stale = Error::from_graph(
            &module,
            FlowLocationError::InvalidStorage("stale storage").at(machine.id, position),
        );
        assert_eq!(stale.kind, ErrorKind::InvalidIdentity);
        for operation in [None, backing.operation] {
            let inventory = Error::non_finite_inventory(machine.id, operation);
            assert_eq!(inventory.kind, ErrorKind::NonFiniteInventory);
            assert_eq!(inventory.operation, operation);
        }
    }

    #[test]
    fn cyclic_descriptor_ancestry_reports_real_edge_and_operation_coordinates() {
        let acyclic = cyclic_ancestry_module(false, false);
        assert!(
            candidates(&acyclic).is_ok(),
            "acyclic descriptor ancestry twin must succeed"
        );

        let cyclic_at_terminator = cyclic_ancestry_module(true, false);
        let error = candidates(&cyclic_at_terminator)
            .expect_err("cyclic descriptor ancestry at terminator must fail");
        assert_eq!(error.kind, ErrorKind::CyclicAncestry);
        assert_eq!(error.block, Some(BlockId::new(6).unwrap()));
        assert_eq!(error.edge, Some(EdgeId::new(8).unwrap()));
        assert!(
            error.operation.is_some(),
            "cyclic terminator error should keep a fallback borrow-formation operation"
        );

        let cyclic_at_operation = cyclic_ancestry_module(true, true);
        let op_error = candidates(&cyclic_at_operation)
            .expect_err("cyclic descriptor ancestry before exit operation must fail");
        assert_eq!(op_error.kind, ErrorKind::CyclicAncestry);
        assert_eq!(op_error.block, Some(BlockId::new(6).unwrap()));
        assert_eq!(op_error.operation, Some(OperationId::new(4).unwrap()));
        assert_eq!(op_error.edge, None);
    }

    #[test]
    fn candidates_for_machines_in_scopes_work_and_falls_back_when_cold() {
        let mut two_machine = cyclic_ancestry_module(false, false);
        let m1 = MachineId::new(1).unwrap();
        let m2 = MachineId::new(2).unwrap();
        let mut second = two_machine.machines[0].clone();
        second.id = m2;
        two_machine.machines.push(second);

        // Cold analyses fail closed to full scan when summary-changed edits
        // exist and another borrowed-storage machine has no warm row yet.
        let cold = crate::ModuleAnalyses::new(&two_machine).unwrap();
        assert_eq!(cold.reference_end_affected_machines(&[], &[m1]), None);
        assert_eq!(
            cold.reference_end_affected_machines(&[m1], &[]),
            Some(vec![m1])
        );

        // After warming via a full pass, summary-changed edits with no callers
        // scope strictly to the edited machine.
        let full = candidates_in(&cold)
            .ok()
            .expect("full pass must succeed on acyclic module");
        assert_eq!(
            cold.reference_end_affected_machines(&[], &[m1]),
            Some(vec![m1])
        );
        let scoped = candidates_for_machines_in(&cold, Some(&[m1]))
            .ok()
            .expect("scoped pass must succeed on acyclic module");
        assert_eq!(scoped.get(m1), full.get(m1));
        assert!(scoped.get(m2).unwrap().is_empty());

        // Negative control: excluding a cyclic machine skips its walk while
        // selecting it reports the exact cyclic-ancestry error.
        let cyclic = cyclic_ancestry_module(true, false);
        let cyclic_analyses = crate::ModuleAnalyses::new(&cyclic).unwrap();
        let skipped = candidates_for_machines_in(&cyclic_analyses, Some(&[]))
            .ok()
            .expect("skipping cyclic machine must succeed");
        assert!(skipped.get(m1).unwrap().is_empty());
        let Err(selected_err) = candidates_for_machines_in(&cyclic_analyses, Some(&[m1])) else {
            panic!("selecting cyclic machine must still report its error");
        };
        assert_eq!(selected_err.kind, ErrorKind::CyclicAncestry);
    }

    #[test]
    fn fixed_array_symmetry_collapsing_preserves_explicit_and_symmetric_candidates() {
        let m_id = MachineId::new(1).unwrap();
        let scalar_ty = StructuralTypeId::new(1).unwrap();
        let ref_ty = StructuralTypeId::new(2).unwrap();
        let array_ty = StructuralTypeId::new(3).unwrap();
        let scalar_decl = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: scalar_ty,
            identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            )),
            scalar_restriction: None,
        };
        let ref_decl = StructuralTypeDeclaration {
            id: ref_ty,
            identity: TerminalIdentityIndex(2),
            shape: StructuralTypeShape::Reference {
                referent: scalar_ty,
                access: StructuralAccess::SharedBorrow,
            },
            ..scalar_decl.clone()
        };
        let array_decl = StructuralTypeDeclaration {
            id: array_ty,
            identity: TerminalIdentityIndex(3),
            shape: StructuralTypeShape::FixedArray {
                element: ref_ty,
                length: terminal_psi::ArrayExtent::Literal(32),
            },
            ..scalar_decl.clone()
        };

        let p_arr = PlaceId::new(1).unwrap();
        let p_copy = PlaceId::new(2).unwrap();
        let b_entry = BlockId::new(1).unwrap();
        let op_read_3 = OperationId::new(1).unwrap();

        let mut entry_block = Block::plain(
            b_entry,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        );
        // Explicitly observe element [3] at ordinal 0; elements [0..3, 4..32]
        // are symmetric and dead immediately at ordinal 0, while [3] becomes
        // dead only at ordinal 1 (the terminator).
        entry_block.operations = vec![Operation::unsuspended(
            op_read_3,
            OperationResult::Structural(Box::new(StructuralOperationResult {
                place: p_copy,
                structural_type: ref_ty,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            })),
            OperationKind::EstablishReference {
                source: StructuralArgument {
                    place: p_arr,
                    path: vec![
                        StructuralPathSegment::FixedIndex(3),
                        StructuralPathSegment::Referent,
                    ],
                    access: StructuralAccess::SharedBorrow,
                },
                storage: None,
            },
        )];

        let machine = TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            id: m_id,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![
                StructuralPlaceDeclaration {
                    id: p_arr,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                },
                StructuralPlaceDeclaration {
                    id: p_copy,
                    kind: StructuralPlaceKind::OperationResult {
                        producer: op_read_3,
                        structural_type: ref_ty,
                    },
                },
            ],
            block_entry_claims: Vec::new(),
            call_formations: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: b_entry,
            blocks: vec![entry_block],
            contract: MachineContract {
                result: TerminalMachineResult::Unit,
                parameters: Vec::new(),
                structural_parameters: vec![StructuralParameterDeclaration {
                    place: p_arr,
                    position: 0,
                    structural_type: array_ty,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::Owned,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                }],
                parameter_order: vec![BoundaryParameterKind::Structural],
                ..MachineContract::empty(ContractId::new(1).unwrap())
            },
        };
        let mut module = TerminalModule::for_entry(m_id);
        module.types.structural_types = vec![scalar_decl, ref_decl, array_decl];
        module.machines = vec![machine];

        let table = candidates(&module)
            .ok()
            .expect("32-element fixed array machine must succeed");
        let per_pos = table.get(m_id).expect("machine entry");
        let at_entry = per_pos
            .get(&(b_entry, 0))
            .expect("31 unused elements die at entry");
        assert_eq!(at_entry.len(), 31);
        let mut dead_at_entry: Vec<u64> = at_entry
            .iter()
            .map(|c| {
                assert_eq!(c.argument.place, p_arr);
                match c.argument.path.as_slice() {
                    [StructuralPathSegment::FixedIndex(k)] => *k,
                    other => panic!("unexpected path: {other:?}"),
                }
            })
            .collect();
        dead_at_entry.sort_unstable();
        let expected_at_entry: Vec<u64> = (0..32).filter(|&k| k != 3).collect();
        assert_eq!(dead_at_entry, expected_at_entry);

        let at_term = per_pos
            .get(&(b_entry, 1))
            .expect("element [3] and its copy die at terminator");
        assert!(at_term.iter().any(|c| {
            c.argument.place == p_arr
                && c.argument.path.as_slice() == [StructuralPathSegment::FixedIndex(3)]
        }));
    }

    #[test]
    fn flat_candidates_preserves_sorted_keys_overwrite_and_group_appends() {
        let first_block = BlockId::new(1).unwrap();
        let second_block = BlockId::new(2).unwrap();
        let make = |place: u64| Candidate {
            argument: StructuralArgument {
                place: PlaceId::new(place).unwrap(),
                path: Vec::new(),
                access: StructuralAccess::Owned,
            },
        };
        let mut table = Candidates::from([
            ((second_block, 1), vec![make(2)]),
            ((first_block, 3), vec![make(1)]),
            ((second_block, 1), vec![make(3)]),
        ]);
        assert_eq!(table.len(), 2);
        assert_eq!(
            table.keys().copied().collect::<Vec<_>>(),
            vec![(first_block, 3), (second_block, 1)]
        );
        assert_eq!(table.get(&(second_block, 1)).unwrap().len(), 1);
        assert_eq!(
            table.get(&(second_block, 1)).unwrap()[0].argument.place,
            PlaceId::new(3).unwrap()
        );
        table.releases.push(make(4));
        table.finish_append((second_block, 1));
        table.releases.push(make(5));
        table.finish_append((first_block, 0));
        assert_eq!(
            table.keys().copied().collect::<Vec<_>>(),
            vec![(first_block, 0), (first_block, 3), (second_block, 1)]
        );
        assert_eq!(table.get(&(second_block, 1)).unwrap().len(), 2);
        assert_eq!(table.find_position((first_block, 0)), Ok(0));
        assert_eq!(table.find_position((second_block, 0)), Err(2));
        assert_eq!(table.find_position((second_block, 2)), Err(3));

        // Appending in the middle moves subsequent groups intact. Replacing
        // with an empty group keeps the key, while an empty append is a no-op.
        table.releases.extend([make(6), make(7)]);
        table.finish_append((first_block, 3));
        assert_eq!(
            table.get(&(first_block, 3)).unwrap(),
            [make(1), make(6), make(7)]
        );
        // Same-sized, shrinking and growing replacements must return the
        // original order and leave the following group's releases untouched.
        let middle = (first_block, 3);
        let old = table.insert(middle, vec![make(8), make(9), make(10)]);
        assert_eq!(old.unwrap(), [make(1), make(6), make(7)]);
        assert_eq!(table.get(&middle).unwrap(), [make(8), make(9), make(10)]);
        assert_eq!(table.get(&(second_block, 1)).unwrap(), [make(3), make(4)]);
        let old = table.insert(middle, vec![make(11)]);
        assert_eq!(old.unwrap(), [make(8), make(9), make(10)]);
        let old = table.insert(middle, vec![make(1), make(6), make(7)]);
        assert_eq!(old.unwrap(), [make(11)]);
        assert_eq!(table.iter().next_back().unwrap().1, [make(3), make(4)]);
        let old = table.insert(middle, Vec::new());
        assert_eq!(old.unwrap(), [make(1), make(6), make(7)]);
        assert_eq!(table.insert(middle, Vec::new()), Some(Vec::new()));
        table.finish_append((second_block, 2));
        assert_eq!(table.len(), 3);
        assert_eq!(table.get(&(first_block, 3)).unwrap(), []);
        assert_eq!(table.get(&(second_block, 1)).unwrap(), [make(3), make(4)]);
        assert_eq!(table.iter().next_back().unwrap().1, [make(3), make(4)]);
        assert_eq!(
            table.values().map(<[_]>::len).collect::<Vec<_>>(),
            [1, 0, 2]
        );

        let mut groups = table.into_iter();
        assert_eq!(groups.next().unwrap(), ((first_block, 0), vec![make(5)]));
        assert_eq!(
            groups.next_back().unwrap(),
            ((second_block, 1), vec![make(3), make(4)])
        );
        assert_eq!(groups.next().unwrap(), ((first_block, 3), vec![]));
        assert_eq!(groups.len(), 0);
    }

    #[test]
    fn structural_type_table_and_invocation_owner_dedup_handle_dense_and_sparse() {
        let mut type_table: StructuralTypeTable<u64> = StructuralTypeTable::new();
        for raw_id in [1u64, 5, 4095, 4096, 10_000, 99_999] {
            let type_id = semantic_vocabulary::StructuralTypeId::new(raw_id).unwrap();
            assert_eq!(
                *type_table.get_or_insert_with(type_id, || raw_id * 10),
                raw_id * 10
            );
            assert_eq!(
                *type_table
                    .get_or_try_insert_with::<()>(type_id, || Ok(999))
                    .unwrap(),
                raw_id * 10
            );
        }
        // Trigger overflow growth above 16 sparse structural types.
        for offset in 0..32u64 {
            let raw_id = 50_000 + offset * 3;
            let type_id = semantic_vocabulary::StructuralTypeId::new(raw_id).unwrap();
            assert_eq!(
                *type_table.get_or_insert_with(type_id, || raw_id + 1),
                raw_id + 1
            );
        }
        for offset in 0..32u64 {
            let raw_id = 50_000 + offset * 3;
            let type_id = semantic_vocabulary::StructuralTypeId::new(raw_id).unwrap();
            assert_eq!(*type_table.get_or_insert_with(type_id, || 0), raw_id + 1);
        }

        let mut small_owners = SeenInvocationOwners::for_call_count(4);
        let op1 = crate::descriptor_results::DescriptorInvocationOwner::Operation(
            OperationId::new(1).unwrap(),
        );
        let op2 = crate::descriptor_results::DescriptorInvocationOwner::Operation(
            OperationId::new(2).unwrap(),
        );
        assert!(small_owners.insert(op1));
        assert!(!small_owners.insert(op1));
        assert!(small_owners.insert(op2));

        let mut open_owners = SeenInvocationOwners::for_call_count(20);
        for ordinal in 0..20u32 {
            let owner = crate::descriptor_results::DescriptorInvocationOwner::Cleanup {
                edge: EdgeId::new(7).unwrap(),
                action_ordinal: ordinal,
            };
            assert!(open_owners.insert(owner));
            assert!(!open_owners.insert(owner));
        }

        let mut segments_table = ResolvedSegmentTable::default();
        for field_ordinal in (0..24usize).rev() {
            let key = [
                crate::descriptor_lifetimes::DescriptorPathSegment::FixedIndex(
                    field_ordinal as u64,
                ),
            ];
            let expected = [terminal_psi::StructuralPathSegment::FixedIndex(
                field_ordinal as u64,
            )];
            let mut built = 0usize;
            let inserted = segments_table
                .get_or_try_insert_with::<()>(&key, || {
                    built += 1;
                    Ok(Some(expected.to_vec()))
                })
                .unwrap();
            assert_eq!(built, 1);
            assert_eq!(inserted, Some(expected.as_slice()));
            let reused = segments_table
                .get_or_try_insert_with::<()>(&key, || {
                    built += 1;
                    Ok(None)
                })
                .unwrap();
            assert_eq!(built, 1);
            assert_eq!(reused, Some(expected.as_slice()));
        }
        assert!(segments_table.slots.is_some());
        let missing_key = [crate::descriptor_lifetimes::DescriptorPathSegment::FixedIndex(999)];
        let missing = segments_table
            .get_or_try_insert_with::<()>(&missing_key, || Ok(None))
            .unwrap();
        assert_eq!(missing, None);
    }
}
