//! Compute descriptor lifetimes, predecessor indexes, and recurring view
//! authority across formation and successor positions.

use super::live_positions::{
    DeadTailCutoff, DescriptorDemand, DescriptorStart, LocationsByPosition,
    descriptor_location_live_positions, location_live_positions,
    location_live_positions_compact_indexed,
};
use super::loan_choices::LoanChoiceLocation;
use super::transport::{
    CompactLocations, transported_locations, transported_locations_compact_with_predecessors,
    transported_locations_with_predecessors,
};
use super::{
    DescriptorFlowEdge, DescriptorFlowStep, DescriptorLocation, DescriptorPosition, DescriptorSteps,
};
use crate::descriptor_results::{FlatIdMap, FlatIdSet};

/// One possible input selected by a checked call's returned reference.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct ReturnedLoanOrigin {
    pub leaf: LoanChoiceLocation,
    pub alternatives: usize,
    pub source: usize,
}

#[derive(Clone)]
pub struct DescriptorLifetime {
    pub(crate) returned_origin: Option<std::sync::Arc<ReturnedLoanOrigin>>,
    /// At this formation the previous dynamic occurrence, when present,
    /// supplies the new one. The external lender still owns the lineage.
    pub(crate) recurring_authority: Option<std::sync::Arc<LocationsByPosition>>,
    pub live: FlatIdSet<DescriptorPosition>,
    /// Future demand of each actual carrier spelling. A dead copy can
    /// be released without rewalking the graph from every possible cut.
    pub demanded: FlatIdMap<DescriptorPosition, FlatIdSet<DescriptorLocation>>,
    pub authorized: FlatIdMap<DescriptorPosition, FlatIdSet<DescriptorLocation>>,
    /// All carrier names that can still own this resource on any arrival.
    /// Unlike `authorized`, absence of a common name at a join does not
    /// erase a surviving occurrence on one of its predecessors.
    pub surviving: FlatIdMap<DescriptorPosition, FlatIdSet<DescriptorLocation>>,
}

impl DescriptorLifetime {
    /// Retain a loan across `live` positions without inventing descriptor
    /// carrier authority (for example, a projected callable keeping its
    /// borrowed provider alive until the callable's last use).
    pub fn retained_live_only(live: FlatIdSet<DescriptorPosition>) -> Self {
        Self {
            returned_origin: None,
            recurring_authority: None,
            live,
            demanded: FlatIdMap::new(),
            authorized: FlatIdMap::new(),
            surviving: FlatIdMap::new(),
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
    steps: &impl DescriptorSteps,
    entry: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> DescriptorLifetime {
    descriptor_entry_lifetime_with_contents(steps, entry, descriptor, |_, _| false)
}

pub(crate) fn descriptor_entry_lifetime_with_contents(
    steps: &impl DescriptorSteps,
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
    steps: &impl DescriptorSteps,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> DescriptorLifetime {
    descriptor_location_lifetime_with_contents(steps, birth, descriptor, |_, _| false)
}

pub(crate) fn descriptor_location_lifetime_with_contents(
    steps: &impl DescriptorSteps,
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
    steps: &impl DescriptorSteps,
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
    steps: &impl DescriptorSteps,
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
    pub(super) observed: u64, // 64-bit bloom filter over `PlaceId & 63` of `observed_inputs()`.
    pub(super) definitions: u64, // 64-bit bloom filter over `PlaceId & 63` of `definitions`.
    pub(super) derivations: u64, // 64-bit bloom filter over `PlaceId & 63` of `derivations` sources.
    pub(super) authority_derivations: u64, // 64-bit bloom filter over `PlaceId & 63` of `authority_derivations` sources.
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

const STEP_INDEX_THRESHOLD: usize = 8;

/// Sorted prefix/target indices for large flow steps (`>= 8` rows), avoiding
/// O(N) scans over every field/array slot of large aggregates like `AccessPlan`.
pub(super) struct StepIndex<'a> {
    observed: Option<LocationCoverage<'a>>, // Present when `observed_inputs` has `>= STEP_INDEX_THRESHOLD` rows.
    definitions: Option<LocationCoverage<'a>>, // Present when `definitions` has `>= STEP_INDEX_THRESHOLD` rows.
    derivations_by_src: Option<std::sync::Arc<[(&'a DescriptorLocation, &'a DescriptorLocation)]>>, // Sorted by source location when `derivations.len() >= STEP_INDEX_THRESHOLD`.
    auth_by_src: Option<std::sync::Arc<[(&'a DescriptorLocation, &'a DescriptorLocation)]>>, // Sorted by source location when `authority_derivations.len() >= STEP_INDEX_THRESHOLD`.
    auth_by_dst: Option<std::sync::Arc<[(&'a DescriptorLocation, &'a DescriptorLocation)]>>, // Sorted by destination location for reverse authority lookups.
}

#[inline]
fn loc_key(
    loc: &DescriptorLocation,
) -> (
    semantic_vocabulary::PlaceId,
    &[super::DescriptorPathSegment],
) {
    (loc.root, loc.path.as_slice())
}

/// A sorted parent precedes its entire subtree. Observations and definitions
/// need only the outermost locations. Derivations must keep every pair.
struct LocationCoverage<'a> {
    locations: std::sync::Arc<[&'a DescriptorLocation]>,
}

impl<'a> LocationCoverage<'a> {
    fn new(locations: impl Iterator<Item = &'a DescriptorLocation>) -> Self {
        let mut rows = Vec::with_capacity(locations.size_hint().1.unwrap_or_default());
        rows.extend(locations);
        if !rows.is_sorted() {
            rows.sort_unstable();
        }
        rows.dedup_by(|current, previous| previous.contains(current));
        Self {
            locations: std::sync::Arc::from(rows),
        }
    }

    #[inline]
    fn covers(&self, target: &DescriptorLocation, include_descendants: bool) -> bool {
        // With nested rows removed, only the predecessor can contain the
        // target. If any descendant remains, the first greater row is one.
        let boundary = self
            .locations
            .partition_point(|location| *location <= target);
        let (before, after) = self.locations.split_at(boundary);
        before
            .last()
            .is_some_and(|location| location.contains(target))
            || (include_descendants
                && after
                    .first()
                    .is_some_and(|location| target.contains(location)))
    }
}

fn sorted_pairs_by_src<'a>(
    pairs: &'a [(DescriptorLocation, DescriptorLocation)],
) -> std::sync::Arc<[(&'a DescriptorLocation, &'a DescriptorLocation)]> {
    let mut rows: Vec<(&'a DescriptorLocation, &'a DescriptorLocation)> =
        pairs.iter().map(|(s, d)| (s, d)).collect();
    if rows.len() > 1 && !rows.is_sorted_by(|(a, _), (b, _)| loc_key(a) <= loc_key(b)) {
        rows.sort_unstable_by(|(a, _), (b, _)| loc_key(a).cmp(&loc_key(b)));
    }
    std::sync::Arc::from(rows)
}

fn sorted_pairs_by_dst<'a>(
    pairs: &'a [(DescriptorLocation, DescriptorLocation)],
) -> std::sync::Arc<[(&'a DescriptorLocation, &'a DescriptorLocation)]> {
    let mut rows: Vec<(&'a DescriptorLocation, &'a DescriptorLocation)> =
        pairs.iter().map(|(s, d)| (s, d)).collect();
    if rows.len() > 1 && !rows.is_sorted_by(|(_, a), (_, b)| loc_key(a) <= loc_key(b)) {
        rows.sort_unstable_by(|(_, a), (_, b)| loc_key(a).cmp(&loc_key(b)));
    }
    std::sync::Arc::from(rows)
}

#[inline]
fn for_each_sorted_pair_containing<'a>(
    sorted: &[(&'a DescriptorLocation, &'a DescriptorLocation)],
    loc: &DescriptorLocation,
    key_of: impl Fn(&(&'a DescriptorLocation, &'a DescriptorLocation)) -> &'a DescriptorLocation,
    mut f: impl FnMut(&'a DescriptorLocation, &'a DescriptorLocation),
) {
    let root = loc.root;
    let path = loc.path.as_slice();
    for prefix_len in 0..=path.len() {
        let prefix = &path[..prefix_len];
        let key = (root, prefix);
        let start = sorted.partition_point(|pair| loc_key(key_of(pair)) < key);
        for pair in &sorted[start..] {
            let k = key_of(pair);
            if k.root != root || k.path.as_slice() != prefix {
                break;
            }
            f(pair.0, pair.1);
        }
    }
}

impl<'a> StepIndex<'a> {
    fn build(step: &'a DescriptorFlowStep) -> Option<Self> {
        let index_observations = step.inputs.len() >= STEP_INDEX_THRESHOLD;
        let index_definitions = step.definitions.len() >= STEP_INDEX_THRESHOLD;
        let index_derivations = step.derivations.len() >= STEP_INDEX_THRESHOLD;
        let index_authority = step.authority_derivations.len() >= STEP_INDEX_THRESHOLD;
        if !index_observations && !index_definitions && !index_derivations && !index_authority {
            return None;
        }
        let observed = index_observations.then(|| LocationCoverage::new(step.observed_inputs()));
        let definitions = index_definitions.then(|| LocationCoverage::new(step.definitions.iter()));
        let derivations_by_src = index_derivations.then(|| sorted_pairs_by_src(&step.derivations));
        let auth_by_src = index_authority.then(|| sorted_pairs_by_src(&step.authority_derivations));
        let auth_by_dst = index_authority.then(|| sorted_pairs_by_dst(&step.authority_derivations));
        Some(Self {
            observed,
            definitions,
            derivations_by_src,
            auth_by_src,
            auth_by_dst,
        })
    }
}

fn build_pred_edges_csr<'a>(
    steps: &[&'a DescriptorFlowStep],
    edge_target_offsets: &[u32],
    edge_targets: &[u32],
) -> (Vec<u32>, Vec<(u32, Option<&'a DescriptorFlowEdge>)>) {
    let node_count = steps.len();
    let mut pred_edge_offsets = vec![0u32; node_count + 1];
    for &target_idx in edge_targets {
        if target_idx != u32::MAX {
            pred_edge_offsets[target_idx as usize + 1] += 1;
        }
    }
    for node_index in 0..node_count {
        pred_edge_offsets[node_index + 1] += pred_edge_offsets[node_index];
    }
    let total_preds = pred_edge_offsets[node_count] as usize;
    if total_preds == 0 {
        return (pred_edge_offsets, Vec::new());
    }
    let mut pred_edges = vec![(0u32, None); total_preds];
    let mut write_cursors = pred_edge_offsets[..node_count].to_vec();
    for (source_index, step) in steps.iter().enumerate() {
        let edge_start = edge_target_offsets[source_index] as usize;
        let edge_end = edge_target_offsets[source_index + 1] as usize;
        match step.flow_successors() {
            super::FlowSuccessors::Fallthrough(_) => {
                if let Some(&target_idx) = edge_targets.get(edge_start)
                    && target_idx != u32::MAX
                {
                    let slot = write_cursors[target_idx as usize] as usize;
                    pred_edges[slot] = (source_index as u32, None);
                    write_cursors[target_idx as usize] += 1;
                }
            }
            super::FlowSuccessors::Edges(edges) => {
                for (edge, &target_idx) in edges.iter().zip(&edge_targets[edge_start..edge_end]) {
                    if target_idx != u32::MAX {
                        let slot = write_cursors[target_idx as usize] as usize;
                        pred_edges[slot] = (source_index as u32, Some(edge));
                        write_cursors[target_idx as usize] += 1;
                    }
                }
            }
        }
    }
    (pred_edge_offsets, pred_edges)
}

/// Computes an iterative reverse-postorder numbering over `0..node_count`,
/// seeding entry nodes (zero predecessors) first so DAGs and reducible loops
/// converge in minimal sweeps.
fn build_rpo_order(
    node_count: usize,
    edge_target_offsets: &[u32],
    edge_targets: &[u32],
    pred_edge_offsets: &[u32],
) -> (Vec<u32>, Vec<u32>) {
    if node_count == 0 {
        return (Vec::new(), Vec::new());
    }
    let mut visited = vec![false; node_count];
    let mut postorder = Vec::with_capacity(node_count);
    let mut stack: Vec<(u32, u32)> = Vec::new();
    let visit_root = |root: usize,
                      visited: &mut [bool],
                      postorder: &mut Vec<u32>,
                      stack: &mut Vec<(u32, u32)>| {
        if visited[root] {
            return;
        }
        visited[root] = true;
        stack.push((root as u32, edge_target_offsets[root]));
        while let Some((node, cursor)) = stack.last_mut() {
            let node_index = *node as usize;
            let end = edge_target_offsets[node_index + 1];
            let mut pushed = false;
            while *cursor < end {
                let target = edge_targets[*cursor as usize];
                *cursor += 1;
                if target != u32::MAX && !visited[target as usize] {
                    visited[target as usize] = true;
                    stack.push((target, edge_target_offsets[target as usize]));
                    pushed = true;
                    break;
                }
            }
            if !pushed {
                let (finished, _) = stack.pop().expect("stack non-empty");
                postorder.push(finished);
            }
        }
    };
    for node in 0..node_count {
        if pred_edge_offsets[node] == pred_edge_offsets[node + 1] {
            visit_root(node, &mut visited, &mut postorder, &mut stack);
        }
    }
    for node in 0..node_count {
        if !visited[node] {
            visit_root(node, &mut visited, &mut postorder, &mut stack);
        }
    }
    postorder.reverse();
    let mut rpo_rank = vec![0u32; node_count];
    for (rank, &pos_idx) in postorder.iter().enumerate() {
        rpo_rank[pos_idx as usize] = rank as u32;
    }
    (postorder, rpo_rank)
}

pub struct FlowPredecessors<'a> {
    pub(super) positions: std::sync::Arc<[DescriptorPosition]>, // Strictly ascending positions; dense index `0..positions.len()` keys every parallel array.
    pub(super) steps: std::sync::Arc<[&'a DescriptorFlowStep]>, // Flow step at each dense position index.
    pub(super) root_masks: std::sync::Arc<[StepRootMasks]>, // Per-step root bloom filters to skip unrelated steps in O(1).
    step_index_slots: std::sync::Arc<[u32]>, // Dense slot per position into `step_indices`, or `u32::MAX` when unindexed.
    step_indices: std::sync::Arc<[StepIndex<'a>]>, // Contiguous sorted sub-indices for steps with `>= STEP_INDEX_THRESHOLD` rows.
    edge_target_offsets: std::sync::Arc<[u32]>, // CSR offsets (`len == positions.len() + 1`) into `edge_targets`.
    edge_targets: std::sync::Arc<[u32]>, // Dense target index per successor edge, or `u32::MAX` if target is absent from `positions`.
    pred_edge_offsets: std::sync::Arc<[u32]>, // CSR offsets (`len == positions.len() + 1`) into `pred_edges`.
    pred_edges: std::sync::Arc<[(u32, Option<&'a DescriptorFlowEdge>)]>, // Incoming `(src_idx, edge)` pairs (`None` = plain fallthrough).
    pub(super) rpo_order: std::sync::Arc<[u32]>, // Reverse-postorder sequence: `rpo_rank -> pos_idx`.
    pub(super) rpo_rank: std::sync::Arc<[u32]>,  // Inverse map: `pos_idx -> rpo_rank`.
}

impl<'a> FlowPredecessors<'a> {
    pub fn new(steps_map: &'a impl DescriptorSteps) -> Self {
        let count = steps_map.len();
        let mut positions = Vec::with_capacity(count);
        let mut steps = Vec::with_capacity(count);
        let mut root_masks = Vec::with_capacity(count);
        let mut step_index_slots = Vec::with_capacity(count);
        let mut step_indices = Vec::new();
        let mut total_edges = 0usize;
        for (&position, step) in steps_map.iter() {
            positions.push(position);
            steps.push(step);
            root_masks.push(StepRootMasks::for_step(step));
            if let Some(index) = StepIndex::build(step) {
                step_index_slots.push(step_indices.len() as u32);
                step_indices.push(index);
            } else {
                step_index_slots.push(u32::MAX);
            }
            total_edges += step.successor_count();
        }
        let mut edge_target_offsets = Vec::with_capacity(count + 1);
        edge_target_offsets.push(0u32);
        let mut edge_targets = Vec::with_capacity(total_edges);
        for &step in &steps {
            step.for_each_successor_target(|target| {
                let target_idx = positions
                    .binary_search(&target)
                    .map_or(u32::MAX, |idx| idx as u32);
                edge_targets.push(target_idx);
            });
            edge_target_offsets.push(edge_targets.len() as u32);
        }
        let (pred_edge_offsets, pred_edges) =
            build_pred_edges_csr(&steps, &edge_target_offsets, &edge_targets);
        let (rpo_order, rpo_rank) = build_rpo_order(
            count,
            &edge_target_offsets,
            &edge_targets,
            &pred_edge_offsets,
        );
        Self {
            positions: std::sync::Arc::from(positions),
            steps: std::sync::Arc::from(steps),
            root_masks: std::sync::Arc::from(root_masks),
            step_index_slots: std::sync::Arc::from(step_index_slots),
            step_indices: std::sync::Arc::from(step_indices),
            edge_target_offsets: std::sync::Arc::from(edge_target_offsets),
            edge_targets: std::sync::Arc::from(edge_targets),
            pred_edge_offsets: std::sync::Arc::from(pred_edge_offsets),
            pred_edges: std::sync::Arc::from(pred_edges),
            rpo_order: std::sync::Arc::from(rpo_order),
            rpo_rank: std::sync::Arc::from(rpo_rank),
        }
    }

    #[inline]
    fn step_index(&self, position: usize) -> Option<&StepIndex<'a>> {
        let slot = self.step_index_slots[position];
        (slot != u32::MAX).then(|| &self.step_indices[slot as usize])
    }

    #[inline]
    pub(super) fn edge_targets_for(&self, position_index: usize) -> &[u32] {
        let start = self.edge_target_offsets[position_index] as usize;
        let end = self.edge_target_offsets[position_index + 1] as usize;
        &self.edge_targets[start..end]
    }

    #[inline]
    pub(super) fn pred_edges_for(
        &self,
        position_index: usize,
    ) -> &[(u32, Option<&'a DescriptorFlowEdge>)] {
        let start = self.pred_edge_offsets[position_index] as usize;
        let end = self.pred_edge_offsets[position_index + 1] as usize;
        &self.pred_edges[start..end]
    }

    #[inline]
    pub(crate) fn positions(&self) -> &[DescriptorPosition] {
        &self.positions
    }

    #[inline]
    pub(crate) fn position_index(&self, position: DescriptorPosition) -> Option<u32> {
        self.positions
            .binary_search(&position)
            .ok()
            .map(|idx| idx as u32)
    }

    #[inline]
    pub(super) fn step_observes_location(
        &self,
        position: usize,
        location: &DescriptorLocation,
    ) -> bool {
        if let Some(index) = self.step_index(position)
            && let Some(observed) = &index.observed
        {
            return observed.covers(location, true);
        }
        self.steps[position]
            .observed_inputs()
            .any(|input| input.contains(location) || location.contains(input))
    }

    #[inline]
    pub(super) fn step_any_def_contains(
        &self,
        position: usize,
        location: &DescriptorLocation,
    ) -> bool {
        self.step_any_def_conflicts(position, location, false)
    }

    #[inline]
    pub(super) fn step_any_def_conflicts(
        &self,
        position: usize,
        location: &DescriptorLocation,
        invalidate_containers: bool,
    ) -> bool {
        if let Some(index) = self.step_index(position)
            && let Some(definitions) = &index.definitions
        {
            return definitions.covers(location, invalidate_containers);
        }
        self.steps[position].definitions.iter().any(|definition| {
            definition.contains(location)
                || (invalidate_containers && location.contains(definition))
        })
    }

    #[inline]
    pub(super) fn step_for_each_deriv_from(
        &self,
        position_index: usize,
        loc: &DescriptorLocation,
        mut f: impl FnMut(&'a DescriptorLocation, &'a DescriptorLocation),
    ) {
        if let Some(index) = self.step_index(position_index)
            && let Some(sorted) = index.derivations_by_src.as_deref()
        {
            for_each_sorted_pair_containing(sorted, loc, |pair| pair.0, f);
            return;
        }
        for (source, destination) in &self.steps[position_index].derivations {
            if source.contains(loc) {
                f(source, destination);
            }
        }
    }

    #[inline]
    pub(super) fn step_for_each_auth_from(
        &self,
        position_index: usize,
        loc: &DescriptorLocation,
        mut f: impl FnMut(&'a DescriptorLocation, &'a DescriptorLocation),
    ) {
        if let Some(index) = self.step_index(position_index)
            && let Some(sorted) = index.auth_by_src.as_deref()
        {
            for_each_sorted_pair_containing(sorted, loc, |pair| pair.0, f);
            return;
        }
        for (source, destination) in &self.steps[position_index].authority_derivations {
            if source.contains(loc) {
                f(source, destination);
            }
        }
    }

    #[inline]
    pub(super) fn step_for_each_auth_to(
        &self,
        position_index: usize,
        loc: &DescriptorLocation,
        mut f: impl FnMut(&'a DescriptorLocation, &'a DescriptorLocation) -> bool,
    ) {
        if let Some(index) = self.step_index(position_index)
            && let Some(sorted) = index.auth_by_dst.as_deref()
        {
            let root = loc.root;
            let path = loc.path.as_slice();
            for prefix_len in 0..=path.len() {
                let prefix = &path[..prefix_len];
                let key = (root, prefix);
                let start = sorted.partition_point(|(_, dst)| loc_key(dst) < key);
                for &(src, dst) in &sorted[start..] {
                    if dst.root != root || dst.path.as_slice() != prefix {
                        break;
                    }
                    if !f(src, dst) {
                        return;
                    }
                }
            }
            return;
        }
        for (src, dst) in &self.steps[position_index].authority_derivations {
            if dst.contains(loc) && !f(src, dst) {
                return;
            }
        }
    }

    pub(crate) fn count(&self, position: DescriptorPosition) -> usize {
        self.position_index(position)
            .map_or(0, |idx| self.pred_edges_for(idx as usize).len())
    }
}

/// Same lifetime as `descriptor_location_lifetime` (including `surviving`
/// locations for join authority), reusing precomputed `predecessors` and
/// optional acyclic `cutoff` across every query on one machine.
/// `authorized` and `surviving` omit positions with no active locations.
pub fn descriptor_location_lifetime_indexed(
    steps: &impl DescriptorSteps,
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
    steps: &impl DescriptorSteps,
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
    steps: &impl DescriptorSteps,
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

/// Compact per-position lifetime representation avoiding per-position `BTreeSet`
/// allocations for high-cardinality slot queries (such as `reference_ends`).
pub(crate) struct CompactLifetime {
    /// Sorted dense `pos_idx` values in `FlowPredecessors::positions` where live.
    pub(crate) live_pos: Vec<u32>,
    /// Authorized locations per position.
    pub(crate) authorized: CompactLocations,
    /// Surviving locations when distinct from `authorized` (and requested).
    /// When `None`, surviving equals `authorized` whenever surviving was requested.
    pub(crate) surviving: Option<CompactLocations>,
}

pub(crate) fn descriptor_entry_lifetime_compact_indexed(
    steps: &impl DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    entry: DescriptorPosition,
    descriptor: &DescriptorLocation,
    include_surviving: bool,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> CompactLifetime {
    descriptor_lifetime_compact_with_predecessors(
        steps,
        predecessors,
        cutoff,
        entry,
        descriptor,
        DescriptorStart::AtEntry,
        include_surviving,
        needs_contents,
    )
}

pub(crate) fn descriptor_location_lifetime_compact_indexed(
    steps: &impl DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    include_surviving: bool,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> CompactLifetime {
    descriptor_lifetime_compact_with_predecessors(
        steps,
        predecessors,
        cutoff,
        birth,
        descriptor,
        DescriptorStart::AfterDefinition,
        include_surviving,
        needs_contents,
    )
}

fn descriptor_lifetime_compact_with_predecessors(
    steps: &impl DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
    cutoff: Option<&DeadTailCutoff>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    include_surviving: bool,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> CompactLifetime {
    let (live_pos, escaped, birth_names) = location_live_positions_compact_indexed(
        predecessors,
        birth,
        descriptor,
        start,
        true,
        cutoff,
        &needs_contents,
    );
    let birth_index = predecessors.position_index(birth);
    let birth_is_live = birth_index.is_some_and(|idx| live_pos.binary_search(&idx).is_ok());
    let has_recurring = start == DescriptorStart::AfterDefinition
        && birth_is_live
        && !escaped
        && birth_index.is_some_and(|idx| predecessors.steps[idx as usize].view_reborrow.is_some())
        && {
            let demand = DescriptorDemand {
                escaped,
                live: live_pos
                    .iter()
                    .map(|&idx| predecessors.positions[idx as usize])
                    .collect(),
                names: birth_names
                    .map(|names| FlatIdMap::from([(birth, names)]))
                    .unwrap_or_default(),
            };
            final_view_reborrow(
                steps,
                Some(predecessors),
                birth,
                descriptor,
                &demand,
                cutoff,
                &needs_contents,
            )
            .is_some()
        };
    let fresh = !birth_is_live
        && birth_index
            .is_some_and(|idx| predecessors.step_any_def_contains(idx as usize, descriptor));
    let (authorized, surviving) =
        if start == DescriptorStart::AfterDefinition && !has_recurring && !fresh {
            (CompactLocations::empty(), None)
        } else {
            transported_locations_compact_with_predecessors(
                predecessors,
                cutoff,
                None,
                birth,
                descriptor,
                start,
                false,
                include_surviving,
            )
        };
    CompactLifetime {
        live_pos,
        authorized,
        surviving,
    }
}

pub(crate) fn descriptor_location_lifetime_with_contents_indexed(
    steps: &impl DescriptorSteps,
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
    steps: &impl DescriptorSteps,
    predecessors: &FlowPredecessors<'_>,
    same_block_max: Option<DescriptorPosition>,
    at: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> FlatIdMap<DescriptorPosition, FlatIdSet<DescriptorLocation>> {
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
    steps: &impl DescriptorSteps,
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

fn descriptor_lifetime_with_predecessors(
    steps: &impl DescriptorSteps,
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
        .map(std::sync::Arc::new)
    } else {
        None
    };
    let mut surviving = FlatIdMap::new();
    let authorized = if start == DescriptorStart::AfterDefinition
        && recurring_authority.is_none()
        && !is_fresh_definition_indexed(steps, predecessors, birth, descriptor, &demand.live)
    {
        FlatIdMap::new()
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
    steps: &impl DescriptorSteps,
    predecessors: Option<&FlowPredecessors<'_>>,
    birth: DescriptorPosition,
    result: &DescriptorLocation,
    demand: &DescriptorDemand,
    cutoff: Option<&DeadTailCutoff>,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> Option<LocationsByPosition> {
    let formation = predecessors
        .and_then(|index| {
            index
                .position_index(birth)
                .map(|idx| index.steps[idx as usize])
        })
        .or_else(|| steps.get(&birth))?;
    let [(source, child)] = formation.derivations.as_slice() else {
        return None;
    };
    let access = formation.view_reborrow?;
    let in_place_reborrow = source == result;
    if child != result
        || (!in_place_reborrow && source.overlaps(result))
        || !formation.definitions.contains(result)
        || !demand
            .names
            .get(&birth)
            .is_some_and(|names| names.len() == 1 && names.contains(source))
    {
        return None;
    }
    if !in_place_reborrow {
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
    }

    returns_with_previous_authority(steps, predecessors, birth, source, result, cutoff)
}

/// Another reborrow can demand the same backing while holding a different
/// immediate loan. Follow permission transfers from this result on every
/// path back to its formation. Initial arrivals have no preceding result.
fn returns_with_previous_authority(
    steps: &impl DescriptorSteps,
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
            for &target_idx in index.edge_targets_for(pos_idx) {
                if target_idx == u32::MAX {
                    return None;
                }
                let next = target_idx as usize;
                if !seen[next] {
                    pending.push(next);
                }
            }
        }
        if reachable.len() > 1 && !reachable.is_sorted() {
            reachable.sort_unstable();
        }
        let mut remap = vec![u32::MAX; total];
        for (local_idx, &global_idx) in reachable.iter().enumerate() {
            remap[global_idx] = local_idx as u32;
        }
        let mut positions = Vec::with_capacity(reachable.len());
        let mut step_refs = Vec::with_capacity(reachable.len());
        let mut root_masks = Vec::with_capacity(reachable.len());
        let mut edge_target_offsets = Vec::with_capacity(reachable.len() + 1);
        edge_target_offsets.push(0u32);
        let mut edge_targets = Vec::new();
        let mut step_index_slots = Vec::with_capacity(reachable.len());
        let mut step_indices = Vec::new();
        for &global_idx in &reachable {
            positions.push(index.positions[global_idx]);
            let step = index.steps[global_idx];
            step_refs.push(step);
            root_masks.push(index.root_masks[global_idx]);
            if let Some(step_index) = StepIndex::build(step) {
                step_index_slots.push(step_indices.len() as u32);
                step_indices.push(step_index);
            } else {
                step_index_slots.push(u32::MAX);
            }
            for &target_global in index.edge_targets_for(global_idx) {
                edge_targets.push(remap[target_global as usize]);
            }
            edge_target_offsets.push(edge_targets.len() as u32);
        }
        let (pred_edge_offsets, pred_edges) =
            build_pred_edges_csr(&step_refs, &edge_target_offsets, &edge_targets);
        let (rpo_order, rpo_rank) = build_rpo_order(
            positions.len(),
            &edge_target_offsets,
            &edge_targets,
            &pred_edge_offsets,
        );
        FlowPredecessors {
            positions: std::sync::Arc::from(positions),
            steps: std::sync::Arc::from(step_refs),
            root_masks: std::sync::Arc::from(root_masks),
            step_index_slots: std::sync::Arc::from(step_index_slots),
            step_indices: std::sync::Arc::from(step_indices),
            edge_target_offsets: std::sync::Arc::from(edge_target_offsets),
            edge_targets: std::sync::Arc::from(edge_targets),
            pred_edge_offsets: std::sync::Arc::from(pred_edge_offsets),
            pred_edges: std::sync::Arc::from(pred_edges),
            rpo_order: std::sync::Arc::from(rpo_order),
            rpo_rank: std::sync::Arc::from(rpo_rank),
        }
    } else {
        build_unindexed_reachable_predecessors(steps, birth)?
    };
    let birth_index = returns.position_index(birth)? as usize;
    let arrivals = returns.pred_edges_for(birth_index);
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
    let empty = FlatIdSet::new();
    let exact = arrivals.iter().all(|&(from_idx, edge)| {
        let from = returns.positions[from_idx as usize];
        let before = permissions.get(&from).unwrap_or(&empty);
        let mut after = returns.steps[from_idx as usize].transport_authority(before, false);
        if from == birth {
            after.insert(result.clone());
        }
        match edge {
            Some(edge) => edge
                .transport_locations(&after, false, false)
                .contains(source),
            None => after.contains(source),
        }
    });
    if !exact {
        return None;
    }
    permissions.insert(birth, FlatIdSet::from([source.clone()]));
    Some(permissions)
}

/// Reachable subgraph construction when no prebuilt `FlowPredecessors` index
/// was supplied: collects reachable global step indices via a dense `seen`
/// bitmap, sorts once to preserve ascending `DescriptorPosition` order, and
/// remaps saved edge targets in O(1) without O(P^2) sorted-vector shifts.
fn build_unindexed_reachable_predecessors<'a>(
    steps: &'a impl DescriptorSteps,
    birth: DescriptorPosition,
) -> Option<FlowPredecessors<'a>> {
    let birth_global = steps.index_of(&birth)?;
    let total = steps.len();
    let mut seen = vec![false; total];
    let mut pending = vec![birth_global];
    let mut reachable: Vec<(usize, u32, u32)> = Vec::new();
    let mut dfs_targets: Vec<u32> = Vec::new();
    while let Some(global_idx) = pending.pop() {
        if seen[global_idx] {
            continue;
        }
        seen[global_idx] = true;
        let step = steps.row(global_idx).1;
        let edge_start = dfs_targets.len() as u32;
        let mut missing_target = false;
        step.for_each_successor_target(|target| {
            if missing_target {
                return;
            }
            if let Some(target_global) = steps.index_of(&target) {
                dfs_targets.push(target_global as u32);
                if !seen[target_global] {
                    pending.push(target_global);
                }
            } else {
                missing_target = true;
            }
        });
        if missing_target {
            return None;
        }
        let edge_end = dfs_targets.len() as u32;
        reachable.push((global_idx, edge_start, edge_end));
    }
    if reachable.len() > 1 && !reachable.is_sorted_by_key(|&(global_idx, _, _)| global_idx) {
        reachable.sort_unstable_by_key(|&(global_idx, _, _)| global_idx);
    }
    let mut remap = vec![u32::MAX; total];
    for (local_idx, &(global_idx, _, _)) in reachable.iter().enumerate() {
        remap[global_idx] = local_idx as u32;
    }
    let mut positions = Vec::with_capacity(reachable.len());
    let mut step_refs = Vec::with_capacity(reachable.len());
    let mut root_masks = Vec::with_capacity(reachable.len());
    let mut step_index_slots = Vec::with_capacity(reachable.len());
    let mut step_indices = Vec::new();
    let mut edge_target_offsets = Vec::with_capacity(reachable.len() + 1);
    edge_target_offsets.push(0u32);
    let mut edge_targets = Vec::with_capacity(dfs_targets.len());
    for &(global_idx, edge_start, edge_end) in &reachable {
        let (position, step) = steps.row(global_idx);
        positions.push(*position);
        step_refs.push(step);
        root_masks.push(StepRootMasks::for_step(step));
        if let Some(step_index) = StepIndex::build(step) {
            step_index_slots.push(step_indices.len() as u32);
            step_indices.push(step_index);
        } else {
            step_index_slots.push(u32::MAX);
        }
        for &target_global in &dfs_targets[edge_start as usize..edge_end as usize] {
            edge_targets.push(remap[target_global as usize]);
        }
        edge_target_offsets.push(edge_targets.len() as u32);
    }
    let (pred_edge_offsets, pred_edges) =
        build_pred_edges_csr(&step_refs, &edge_target_offsets, &edge_targets);
    let (rpo_order, rpo_rank) = build_rpo_order(
        positions.len(),
        &edge_target_offsets,
        &edge_targets,
        &pred_edge_offsets,
    );
    Some(FlowPredecessors {
        positions: std::sync::Arc::from(positions),
        steps: std::sync::Arc::from(step_refs),
        root_masks: std::sync::Arc::from(root_masks),
        step_index_slots: std::sync::Arc::from(step_index_slots),
        step_indices: std::sync::Arc::from(step_indices),
        edge_target_offsets: std::sync::Arc::from(edge_target_offsets),
        edge_targets: std::sync::Arc::from(edge_targets),
        pred_edge_offsets: std::sync::Arc::from(pred_edge_offsets),
        pred_edges: std::sync::Arc::from(pred_edges),
        rpo_order: std::sync::Arc::from(rpo_order),
        rpo_rank: std::sync::Arc::from(rpo_rank),
    })
}

fn is_fresh_definition_indexed(
    steps: &impl DescriptorSteps,
    predecessors: Option<&FlowPredecessors<'_>>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    live: &FlatIdSet<DescriptorPosition>,
) -> bool {
    if live.contains(&birth) {
        return false;
    }
    if let Some(index) = predecessors {
        return index
            .position_index(birth)
            .is_some_and(|idx| index.step_any_def_contains(idx as usize, descriptor));
    }
    steps.get(&birth).is_some_and(|step| {
        step.definitions
            .iter()
            .any(|definition| definition.contains(descriptor))
    })
}

pub(super) fn is_fresh_definition(
    steps: &impl DescriptorSteps,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    live: &FlatIdSet<DescriptorPosition>,
) -> bool {
    !live.contains(&birth)
        && steps.get(&birth).is_some_and(|step| {
            step.definitions
                .iter()
                .any(|definition| definition.contains(descriptor))
        })
}

pub(crate) fn value_locations(
    steps: &impl DescriptorSteps,
    establishment: DescriptorPosition,
    value: &DescriptorLocation,
    at_entry: bool,
) -> FlatIdMap<DescriptorPosition, FlatIdSet<DescriptorLocation>> {
    let start = if at_entry {
        DescriptorStart::AtEntry
    } else {
        let live = descriptor_location_live_positions(steps, establishment, value);
        if !is_fresh_definition(steps, establishment, value, &live) {
            return FlatIdMap::new();
        }
        DescriptorStart::AfterDefinition
    };
    transported_locations(steps, establishment, value, start, true, None)
}

#[test]
fn compact_location_coverage_matches_every_subset_of_nested_locations() {
    use super::DescriptorPathSegment::FixedIndex;
    use semantic_vocabulary::PlaceId;

    let location = |root, path: &[u64]| DescriptorLocation {
        root: PlaceId::new(root).unwrap(),
        path: path.iter().copied().map(FixedIndex).collect(),
    };
    let candidates = [
        location(2, &[1, 3, 7, 2]),
        location(1, &[]),
        location(2, &[1, 3, 7]),
        location(2, &[1, 3, 9]),
        location(2, &[1, 3]),
        location(2, &[1, 3, 7]),
        location(2, &[1, 4]),
        location(1, &[1]),
        location(4, &[]),
        location(2, &[]),
    ];
    let probes = [
        location(2, &[1]),
        location(2, &[1, 3, 7, 2, 5]),
        location(2, &[1, 3, 8]),
        location(3, &[]),
        location(5, &[0]),
    ];
    for subset in 0..1usize << candidates.len() {
        let selected = candidates
            .iter()
            .enumerate()
            .filter_map(|(position, location)| (subset & (1 << position) != 0).then_some(location));
        let coverage = LocationCoverage::new(selected.clone());
        assert!(
            coverage
                .locations
                .windows(2)
                .all(|pair| { pair[0] < pair[1] && !pair[0].contains(pair[1]) })
        );
        for target in candidates.iter().chain(&probes) {
            for include_descendants in [false, true] {
                let expected = selected.clone().any(|location| {
                    location.contains(target) || (include_descendants && target.contains(location))
                });
                assert_eq!(
                    coverage.covers(target, include_descendants),
                    expected,
                    "subset {subset}, target {target:?}, include_descendants {include_descendants}"
                );
            }
        }
    }
}

#[test]
fn unindexed_reachable_predecessors_compacts_and_orders_subgraph() {
    use semantic_vocabulary::{BlockId, EdgeId};

    let p0 = (BlockId::new(1).unwrap(), 0u32);
    let p1 = (BlockId::new(1).unwrap(), 1u32);
    let p2 = (BlockId::new(2).unwrap(), 0u32);
    let p3 = (BlockId::new(3).unwrap(), 0u32);
    let edge = |id, target| DescriptorFlowEdge {
        borrowed_header_ends: std::sync::Arc::from([]),
        definitions: Vec::new(),
        edge: Some(EdgeId::new(id).unwrap()),
        effects: Vec::new(),
        target,
        parameters: Vec::new(),
        bindings: Vec::new(),
    };
    let step_with = |successors| DescriptorFlowStep {
        successors,
        ..DescriptorFlowStep::default()
    };

    // Unreachable node p0; birth at p2 -> [p3, p1], p3 -> [p1], p1 -> [].
    // Sorted reachable order must be [p1, p2, p3] with compacted local targets.
    let mut steps = FlatIdMap::new();
    steps.insert(p0, step_with(vec![edge(1, p1)]));
    steps.insert(p1, step_with(Vec::new()));
    steps.insert(p2, step_with(vec![edge(2, p3), edge(3, p1)]));
    steps.insert(p3, step_with(vec![edge(4, p1)]));

    let sub = build_unindexed_reachable_predecessors(&steps, p2).expect("reachable subgraph");
    assert_eq!(sub.positions.as_ref(), &[p1, p2, p3]);
    // Local indices: p1=0, p2=1, p3=2.
    assert_eq!(sub.edge_targets_for(0), &[] as &[u32]);
    assert_eq!(sub.edge_targets_for(1), &[2, 0]);
    assert_eq!(sub.edge_targets_for(2), &[0]);

    // Missing successor target returns None (fail closed).
    let missing = (BlockId::new(9).unwrap(), 0u32);
    let mut broken = FlatIdMap::new();
    broken.insert(p1, step_with(vec![edge(5, missing)]));
    assert!(build_unindexed_reachable_predecessors(&broken, p1).is_none());
}
