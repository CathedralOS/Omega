//! Compute descriptor lifetimes, predecessor indexes, and recurring view
//! authority across formation and successor positions.

use super::live_positions::{
    DeadTailCutoff, DescriptorDemand, DescriptorStart, LocationsByPosition,
    descriptor_location_live_positions, location_live_positions,
};
use super::loan_choices::LoanChoiceLocation;
use super::transport::{transported_locations, transported_locations_with_predecessors};
use super::{DescriptorFlowEdge, DescriptorFlowStep, DescriptorLocation, DescriptorPosition};
use std::collections::{BTreeMap, BTreeSet};

/// One possible input selected by a checked call's returned reference.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct ReturnedLoanOrigin {
    pub leaf: LoanChoiceLocation,
    pub alternatives: usize,
    pub source: usize,
}

pub struct DescriptorLifetime {
    pub(crate) returned_origin: Option<Box<ReturnedLoanOrigin>>,
    /// At this formation the previous dynamic occurrence, when present,
    /// supplies the new one. The external lender still owns the lineage.
    pub(crate) recurring_authority: Option<Box<LocationsByPosition>>,
    pub live: BTreeSet<DescriptorPosition>,
    /// Future demand of each actual carrier spelling. A dead copy can
    /// be released without rewalking the graph from every possible cut.
    pub demanded: BTreeMap<DescriptorPosition, BTreeSet<DescriptorLocation>>,
    pub authorized: BTreeMap<DescriptorPosition, BTreeSet<DescriptorLocation>>,
    /// All carrier names that can still own this resource on any arrival.
    /// Unlike `authorized`, absence of a common name at a join does not
    /// erase a surviving occurrence on one of its predecessors.
    pub surviving: BTreeMap<DescriptorPosition, BTreeSet<DescriptorLocation>>,
}

impl DescriptorLifetime {
    /// Retain a loan across `live` positions without inventing descriptor
    /// carrier authority (for example, a projected callable keeping its
    /// borrowed provider alive until the callable's last use).
    pub fn retained_live_only(live: BTreeSet<DescriptorPosition>) -> Self {
        Self {
            returned_origin: None,
            recurring_authority: None,
            live,
            demanded: BTreeMap::new(),
            authorized: BTreeMap::new(),
            surviving: BTreeMap::new(),
        }
    }

    /// Every returning path lends the next view its last copy of the previous one.
    pub fn reborrows_previous(&self) -> bool {
        self.recurring_authority.is_some()
    }

    /// Permission on every path from this occurrence to the queried position.
    /// Arrivals that precede its formation have a separate lender.
    #[cfg(test)]
    pub(crate) fn authorizes_after_formation(
        &self,
        at: DescriptorPosition,
        name: &DescriptorLocation,
    ) -> bool {
        self.recurring_authority
            .as_ref()
            .and_then(|permissions| permissions.get(&at))
            .is_some_and(|names| names.contains(name))
    }
}

pub(crate) fn descriptor_entry_lifetime(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    entry: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> DescriptorLifetime {
    descriptor_entry_lifetime_with_contents(steps, entry, descriptor, |_, _| false)
}

pub(crate) fn descriptor_entry_lifetime_with_contents(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    entry: DescriptorPosition,
    descriptor: &DescriptorLocation,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> DescriptorLifetime {
    descriptor_lifetime(
        steps,
        entry,
        descriptor,
        DescriptorStart::AtEntry,
        needs_contents,
    )
}

pub fn descriptor_location_lifetime(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> DescriptorLifetime {
    descriptor_location_lifetime_with_contents(steps, birth, descriptor, |_, _| false)
}

pub(crate) fn descriptor_location_lifetime_with_contents(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> DescriptorLifetime {
    descriptor_lifetime(
        steps,
        birth,
        descriptor,
        DescriptorStart::AfterDefinition,
        needs_contents,
    )
}

/// A new edge borrow starts under the selected successor name. Its
/// lifetime follows the same copies and captures as an explicit reference.
#[cfg(test)]
pub(crate) fn descriptor_successor_lifetime(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    target: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> Option<DescriptorLifetime> {
    borrowed_successor(steps, birth, target, descriptor)?;
    Some(descriptor_lifetime(
        steps,
        birth,
        descriptor,
        DescriptorStart::OnEdgeTo(target),
        |_, _| false,
    ))
}

/// The one edge from `birth` to `target` must bind `descriptor` as a borrow;
/// an owned binding or a second edge gives the new borrow no single start.
fn borrowed_successor(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    target: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> Option<()> {
    let mut matching = steps
        .get(&birth)?
        .successors
        .iter()
        .filter(|edge| edge.target == target);
    let selected = matching.next()?;
    if matching.next().is_some()
        || !selected.bindings.iter().any(|binding| {
            binding.parameter == *descriptor
                && binding.access != terminal_psi::StructuralAccess::Owned
        })
    {
        return None;
    }
    Some(())
}

#[inline]
pub(super) fn root_bit(root: semantic_vocabulary::PlaceId) -> u64 {
    1u64 << (root.get() & 63)
}

#[derive(Clone, Copy, Default)]
pub(super) struct StepRootMasks {
    pub(super) observed: u64,
    pub(super) definitions: u64,
    pub(super) derivations: u64,
    pub(super) authority_derivations: u64,
}

impl StepRootMasks {
    fn for_step(step: &DescriptorFlowStep) -> Self {
        let mut masks = Self::default();
        for input in step.observed_inputs() {
            masks.observed |= root_bit(input.root);
        }
        for definition in &step.definitions {
            masks.definitions |= root_bit(definition.root);
        }
        for (source, _) in &step.derivations {
            masks.derivations |= root_bit(source.root);
        }
        for (source, _) in &step.authority_derivations {
            masks.authority_derivations |= root_bit(source.root);
        }
        masks
    }
}

pub struct FlowPredecessors<'a> {
    pub(super) positions: Vec<DescriptorPosition>,
    pub(super) steps: Vec<&'a DescriptorFlowStep>,
    pub(super) root_masks: Vec<StepRootMasks>,
    pub(super) edge_targets: Vec<Vec<u32>>,
    pub(super) pred_edges: Vec<Vec<(u32, &'a DescriptorFlowEdge)>>,
}

impl<'a> FlowPredecessors<'a> {
    pub fn new(steps_map: &'a BTreeMap<DescriptorPosition, DescriptorFlowStep>) -> Self {
        let count = steps_map.len();
        let mut positions = Vec::with_capacity(count);
        let mut steps = Vec::with_capacity(count);
        let mut root_masks = Vec::with_capacity(count);
        for (&position, step) in steps_map {
            positions.push(position);
            steps.push(step);
            root_masks.push(StepRootMasks::for_step(step));
        }
        let mut pred_edges: Vec<Vec<(u32, &'a DescriptorFlowEdge)>> = vec![Vec::new(); count];
        let mut edge_targets = Vec::with_capacity(count);
        for (src_idx, step) in steps.iter().enumerate() {
            let mut targets = Vec::with_capacity(step.successors.len());
            for edge in &step.successors {
                let target_idx = positions
                    .binary_search(&edge.target)
                    .map_or(u32::MAX, |idx| idx as u32);
                if target_idx != u32::MAX {
                    pred_edges[target_idx as usize].push((src_idx as u32, edge));
                }
                targets.push(target_idx);
            }
            edge_targets.push(targets);
        }
        Self {
            positions,
            steps,
            root_masks,
            edge_targets,
            pred_edges,
        }
    }

    #[inline]
    pub(super) fn position_index(&self, position: DescriptorPosition) -> Option<u32> {
        self.positions
            .binary_search(&position)
            .ok()
            .map(|idx| idx as u32)
    }

    pub(crate) fn count(&self, position: DescriptorPosition) -> usize {
        self.position_index(position)
            .map_or(0, |idx| self.pred_edges[idx as usize].len())
    }
}

/// Same lifetime as `descriptor_location_lifetime` (including `surviving`
/// locations for join authority), reusing precomputed `predecessors` and
/// optional acyclic `cutoff` across every query on one machine.
/// `authorized` and `surviving` omit positions with no active locations.
pub fn descriptor_location_lifetime_indexed(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> DescriptorLifetime {
    descriptor_lifetime_with_predecessors(
        steps,
        Some(predecessors),
        cutoff,
        birth,
        descriptor,
        DescriptorStart::AfterDefinition,
        true,
        false,
        true,
        |_, _| false,
    )
}

/// Same lifetime as `descriptor_successor_lifetime` (including `surviving`
/// locations for join authority), reusing precomputed `predecessors` and
/// optional acyclic `cutoff` across every query on one machine.
/// `authorized` and `surviving` omit positions with no active locations.
pub fn descriptor_successor_lifetime_indexed(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    birth: DescriptorPosition,
    target: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> Option<DescriptorLifetime> {
    borrowed_successor(steps, birth, target, descriptor)?;
    Some(descriptor_lifetime_with_predecessors(
        steps,
        Some(predecessors),
        cutoff,
        birth,
        descriptor,
        DescriptorStart::OnEdgeTo(target),
        true,
        false,
        true,
        |_, _| false,
    ))
}

pub(crate) fn descriptor_entry_lifetime_indexed(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    entry: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> DescriptorLifetime {
    descriptor_lifetime_with_predecessors(
        steps,
        Some(predecessors),
        cutoff,
        entry,
        descriptor,
        DescriptorStart::AtEntry,
        true,
        false,
        true,
        |_, _| false,
    )
}

pub(crate) fn descriptor_entry_lifetime_with_contents_indexed(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    entry: DescriptorPosition,
    descriptor: &DescriptorLocation,
    include_demanded: bool,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> DescriptorLifetime {
    descriptor_lifetime_with_predecessors(
        steps,
        Some(predecessors),
        cutoff,
        entry,
        descriptor,
        DescriptorStart::AtEntry,
        true,
        false,
        include_demanded,
        needs_contents,
    )
}

pub(crate) fn descriptor_location_lifetime_with_contents_indexed(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    include_demanded: bool,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> DescriptorLifetime {
    descriptor_lifetime_with_predecessors(
        steps,
        Some(predecessors),
        cutoff,
        birth,
        descriptor,
        DescriptorStart::AfterDefinition,
        include_demanded,
        false,
        include_demanded,
        needs_contents,
    )
}

pub(crate) fn descriptor_continuation_locations_indexed(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: &FlowPredecessors<'_>,
    same_block_max: Option<DescriptorPosition>,
    at: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> BTreeMap<DescriptorPosition, BTreeSet<DescriptorLocation>> {
    transported_locations_with_predecessors(
        steps,
        Some(predecessors),
        None,
        same_block_max,
        at,
        descriptor,
        DescriptorStart::AtEntry,
        false,
        false,
        None,
    )
}

fn descriptor_lifetime(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> DescriptorLifetime {
    descriptor_lifetime_with_predecessors(
        steps,
        None,
        None,
        birth,
        descriptor,
        start,
        true,
        true,
        true,
        needs_contents,
    )
}

#[allow(clippy::too_many_arguments)]
fn descriptor_lifetime_with_predecessors(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: Option<&FlowPredecessors<'_>>,
    cutoff: Option<&DeadTailCutoff>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    include_surviving: bool,
    pad_empty_positions: bool,
    include_demanded: bool,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> DescriptorLifetime {
    let demand = location_live_positions(
        steps,
        predecessors,
        birth,
        descriptor,
        start,
        true,
        cutoff,
        include_demanded,
        &needs_contents,
    );
    let recurring_authority = if start == DescriptorStart::AfterDefinition
        && demand.live.contains(&birth)
        && !demand.escaped
    {
        final_view_reborrow(
            steps,
            predecessors,
            birth,
            descriptor,
            &demand,
            cutoff,
            &needs_contents,
        )
        .map(Box::new)
    } else {
        None
    };
    let mut surviving = BTreeMap::new();
    let authorized = if start == DescriptorStart::AfterDefinition
        && recurring_authority.is_none()
        && !is_fresh_definition(steps, birth, descriptor, &demand.live)
    {
        BTreeMap::new()
    } else {
        transported_locations_with_predecessors(
            steps,
            predecessors,
            cutoff,
            None,
            birth,
            descriptor,
            start,
            false,
            pad_empty_positions,
            include_surviving.then_some(&mut surviving),
        )
    };
    DescriptorLifetime {
        returned_origin: None,
        recurring_authority,
        live: demand.live,
        demanded: demand.names,
        authorized,
        surviving,
    }
}

/// A previous occurrence can hand its permission to the next only when
/// the view being narrowed is its only demanded carrier at the formation.
/// Check its continuation separately, without seeding the new result.
fn final_view_reborrow(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: Option<&FlowPredecessors<'_>>,
    birth: DescriptorPosition,
    result: &DescriptorLocation,
    demand: &DescriptorDemand,
    cutoff: Option<&DeadTailCutoff>,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> Option<LocationsByPosition> {
    let formation = steps.get(&birth)?;
    let [(source, child)] = formation.derivations.as_slice() else {
        return None;
    };
    let access = formation.view_reborrow?;
    if child != result
        || source.overlaps(result)
        || !formation.definitions.contains(result)
        || !demand
            .names
            .get(&birth)
            .is_some_and(|names| names.len() == 1 && names.contains(source))
    {
        return None;
    }
    let previous = location_live_positions(
        steps,
        predecessors,
        birth,
        source,
        DescriptorStart::AfterDefinition,
        true,
        cutoff,
        false,
        needs_contents,
    );
    // A shared child lets a later argument read the old view before the
    // call transfers the child. The old carrier must die before the next
    // formation. An exclusive child suspends its parent immediately.
    if previous.escaped
        || previous.live.contains(&birth)
        || (access != terminal_psi::StructuralAccess::SharedBorrow && !previous.live.is_empty())
    {
        return None;
    }

    returns_with_previous_authority(steps, predecessors, birth, source, result, cutoff)
}

/// Another reborrow can demand the same backing while holding a different
/// immediate loan. Follow permission transfers from this result on every
/// path back to its formation. Initial arrivals have no preceding result.
fn returns_with_previous_authority(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: Option<&FlowPredecessors<'_>>,
    birth: DescriptorPosition,
    source: &DescriptorLocation,
    result: &DescriptorLocation,
    cutoff: Option<&DeadTailCutoff>,
) -> Option<LocationsByPosition> {
    let returns = if let Some(index) = predecessors {
        let birth_global = index.position_index(birth)? as usize;
        let total = index.positions.len();
        let mut seen = vec![false; total];
        let mut pending = vec![birth_global];
        let mut reachable = Vec::new();
        while let Some(pos_idx) = pending.pop() {
            if seen[pos_idx] {
                continue;
            }
            seen[pos_idx] = true;
            reachable.push(pos_idx);
            for &target_idx in &index.edge_targets[pos_idx] {
                if target_idx == u32::MAX {
                    return None;
                }
                let next = target_idx as usize;
                if !seen[next] {
                    pending.push(next);
                }
            }
        }
        reachable.sort_unstable();
        let mut remap = vec![u32::MAX; total];
        for (local_idx, &global_idx) in reachable.iter().enumerate() {
            remap[global_idx] = local_idx as u32;
        }
        let mut positions = Vec::with_capacity(reachable.len());
        let mut step_refs = Vec::with_capacity(reachable.len());
        let mut root_masks = Vec::with_capacity(reachable.len());
        let mut pred_edges: Vec<Vec<(u32, &DescriptorFlowEdge)>> =
            vec![Vec::new(); reachable.len()];
        let mut edge_targets = Vec::with_capacity(reachable.len());
        for (src_local, &global_idx) in reachable.iter().enumerate() {
            positions.push(index.positions[global_idx]);
            let step = index.steps[global_idx];
            step_refs.push(step);
            root_masks.push(index.root_masks[global_idx]);
            let mut targets = Vec::with_capacity(step.successors.len());
            for (edge, &target_global) in step.successors.iter().zip(&index.edge_targets[global_idx])
            {
                let target_local = remap[target_global as usize];
                if target_local != u32::MAX {
                    pred_edges[target_local as usize].push((src_local as u32, edge));
                }
                targets.push(target_local);
            }
            edge_targets.push(targets);
        }
        FlowPredecessors {
            positions,
            steps: step_refs,
            root_masks,
            edge_targets,
            pred_edges,
        }
    } else {
        let mut visited = BTreeSet::new();
        let mut pending = vec![birth];
        while let Some(position) = pending.pop() {
            if !visited.insert(position) {
                continue;
            }
            let step = steps.get(&position)?;
            for edge in &step.successors {
                pending.push(edge.target);
            }
        }
        let positions: Vec<DescriptorPosition> = visited.into_iter().collect();
        let step_refs: Vec<&DescriptorFlowStep> = positions.iter().map(|p| &steps[p]).collect();
        let root_masks: Vec<StepRootMasks> = step_refs
            .iter()
            .map(|step| StepRootMasks::for_step(step))
            .collect();
        let mut pred_edges: Vec<Vec<(u32, &DescriptorFlowEdge)>> = vec![Vec::new(); positions.len()];
        let mut edge_targets = Vec::with_capacity(positions.len());
        for (src_idx, step) in step_refs.iter().enumerate() {
            let mut targets = Vec::with_capacity(step.successors.len());
            for edge in &step.successors {
                let target_idx = positions
                    .binary_search(&edge.target)
                    .map_or(u32::MAX, |idx| idx as u32);
                if target_idx != u32::MAX {
                    pred_edges[target_idx as usize].push((src_idx as u32, edge));
                }
                targets.push(target_idx);
            }
            edge_targets.push(targets);
        }
        FlowPredecessors {
            positions,
            steps: step_refs,
            root_masks,
            edge_targets,
            pred_edges,
        }
    };
    let birth_idx = returns.position_index(birth)? as usize;
    let arrivals = &returns.pred_edges[birth_idx];
    if arrivals.is_empty() {
        return None;
    }
    let mut permissions = transported_locations_with_predecessors(
        steps,
        Some(&returns),
        cutoff,
        None,
        birth,
        result,
        DescriptorStart::AfterDefinition,
        false,
        false,
        None,
    );
    let empty = BTreeSet::new();
    let exact = arrivals.iter().all(|&(from_idx, edge)| {
        let from = returns.positions[from_idx as usize];
        let before = permissions.get(&from).unwrap_or(&empty);
        let mut after = steps[&from].transport_authority(before, false);
        if from == birth {
            after.insert(result.clone());
        }
        edge.transport_locations(&after, false, false)
            .contains(source)
    });
    if !exact {
        return None;
    }
    permissions.insert(birth, BTreeSet::from([source.clone()]));
    Some(permissions)
}

pub(super) fn is_fresh_definition(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    live: &BTreeSet<DescriptorPosition>,
) -> bool {
    !live.contains(&birth)
        && steps.get(&birth).is_some_and(|step| {
            step.definitions
                .iter()
                .any(|definition| definition.contains(descriptor))
        })
}

pub(crate) fn value_locations(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    establishment: DescriptorPosition,
    value: &DescriptorLocation,
    at_entry: bool,
) -> BTreeMap<DescriptorPosition, BTreeSet<DescriptorLocation>> {
    let start = if at_entry {
        DescriptorStart::AtEntry
    } else {
        let live = descriptor_location_live_positions(steps, establishment, value);
        if !is_fresh_definition(steps, establishment, value, &live) {
            return BTreeMap::new();
        }
        DescriptorStart::AfterDefinition
    };
    transported_locations(steps, establishment, value, start, true, None)
}
