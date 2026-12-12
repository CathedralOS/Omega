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
use super::{DescriptorFlowEdge, DescriptorFlowStep, DescriptorLocation, DescriptorPosition};
use crate::descriptor_results::FlatIdMap;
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    entry: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> DescriptorLifetime {
    descriptor_entry_lifetime_with_contents(steps, entry, descriptor, |_, _| false)
}

pub(crate) fn descriptor_entry_lifetime_with_contents(
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> DescriptorLifetime {
    descriptor_location_lifetime_with_contents(steps, birth, descriptor, |_, _| false)
}

pub(crate) fn descriptor_location_lifetime_with_contents(
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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

const STEP_INDEX_THRESHOLD: usize = 8;

/// Sorted prefix/target indices for large flow steps (`>= 8` rows), avoiding
/// O(N) scans over every field/array slot of large aggregates like `AccessPlan`.
pub(super) struct StepIndex<'a> {
    observed: Option<Box<[&'a DescriptorLocation]>>,
    definitions: Option<Box<[&'a DescriptorLocation]>>,
    derivations_by_src: Option<Box<[(&'a DescriptorLocation, &'a DescriptorLocation)]>>,
    auth_by_src: Option<Box<[(&'a DescriptorLocation, &'a DescriptorLocation)]>>,
    auth_by_dst: Option<Box<[(&'a DescriptorLocation, &'a DescriptorLocation)]>>,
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

fn sorted_locs<'a>(
    locs: impl Iterator<Item = &'a DescriptorLocation>,
) -> Box<[&'a DescriptorLocation]> {
    let mut rows: Vec<&'a DescriptorLocation> = locs.collect();
    rows.sort_unstable_by(|a, b| loc_key(a).cmp(&loc_key(b)));
    rows.dedup();
    rows.into_boxed_slice()
}

fn sorted_pairs_by_src<'a>(
    pairs: &'a [(DescriptorLocation, DescriptorLocation)],
) -> Box<[(&'a DescriptorLocation, &'a DescriptorLocation)]> {
    let mut rows: Vec<(&'a DescriptorLocation, &'a DescriptorLocation)> =
        pairs.iter().map(|(s, d)| (s, d)).collect();
    rows.sort_unstable_by(|(a, _), (b, _)| loc_key(a).cmp(&loc_key(b)));
    rows.into_boxed_slice()
}

fn sorted_pairs_by_dst<'a>(
    pairs: &'a [(DescriptorLocation, DescriptorLocation)],
) -> Box<[(&'a DescriptorLocation, &'a DescriptorLocation)]> {
    let mut rows: Vec<(&'a DescriptorLocation, &'a DescriptorLocation)> =
        pairs.iter().map(|(s, d)| (s, d)).collect();
    rows.sort_unstable_by(|(_, a), (_, b)| loc_key(a).cmp(&loc_key(b)));
    rows.into_boxed_slice()
}

#[inline]
fn any_sorted_contains(sorted: &[&DescriptorLocation], loc: &DescriptorLocation) -> bool {
    let root = loc.root;
    let path = loc.path.as_slice();
    for prefix_len in 0..=path.len() {
        let key = (root, &path[..prefix_len]);
        if sorted.binary_search_by(|d| loc_key(d).cmp(&key)).is_ok() {
            return true;
        }
    }
    false
}

#[inline]
fn any_sorted_contained_by(sorted: &[&DescriptorLocation], loc: &DescriptorLocation) -> bool {
    let key = loc_key(loc);
    let pos = sorted.partition_point(|d| loc_key(d) < key);
    sorted.get(pos).is_some_and(|d| loc.contains(d))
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
    fn build(step: &'a DescriptorFlowStep) -> Option<Box<Self>> {
        let obs_count = step.inputs.len();
        let need_obs = obs_count >= STEP_INDEX_THRESHOLD;
        let need_defs = step.definitions.len() >= STEP_INDEX_THRESHOLD;
        let need_derivs = step.derivations.len() >= STEP_INDEX_THRESHOLD;
        let need_auth = step.authority_derivations.len() >= STEP_INDEX_THRESHOLD;
        if !need_obs && !need_defs && !need_derivs && !need_auth {
            return None;
        }
        let observed = need_obs.then(|| sorted_locs(step.observed_inputs()));
        let definitions = need_defs.then(|| sorted_locs(step.definitions.iter()));
        let derivations_by_src = need_derivs.then(|| sorted_pairs_by_src(&step.derivations));
        let auth_by_src = need_auth.then(|| sorted_pairs_by_src(&step.authority_derivations));
        let auth_by_dst = need_auth.then(|| sorted_pairs_by_dst(&step.authority_derivations));
        Some(Box::new(Self {
            observed,
            definitions,
            derivations_by_src,
            auth_by_src,
            auth_by_dst,
        }))
    }
}

pub struct FlowPredecessors<'a> {
    pub(super) positions: Vec<DescriptorPosition>,
    pub(super) steps: Vec<&'a DescriptorFlowStep>,
    pub(super) root_masks: Vec<StepRootMasks>,
    pub(super) step_indices: Vec<Option<Box<StepIndex<'a>>>>,
    pub(super) edge_targets: Vec<Vec<u32>>,
    pub(super) pred_edges: Vec<Vec<(u32, &'a DescriptorFlowEdge)>>,
}

impl<'a> FlowPredecessors<'a> {
    pub fn new(steps_map: &'a FlatIdMap<DescriptorPosition, DescriptorFlowStep>) -> Self {
        let count = steps_map.len();
        let mut positions = Vec::with_capacity(count);
        let mut steps = Vec::with_capacity(count);
        let mut root_masks = Vec::with_capacity(count);
        let mut step_indices = Vec::with_capacity(count);
        for (&position, step) in steps_map {
            positions.push(position);
            steps.push(step);
            root_masks.push(StepRootMasks::for_step(step));
            step_indices.push(StepIndex::build(step));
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
            step_indices,
            edge_targets,
            pred_edges,
        }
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
    pub(super) fn step_observes_location(&self, pos_idx: usize, loc: &DescriptorLocation) -> bool {
        if let Some(index) = self.step_indices[pos_idx].as_deref()
            && let Some(obs) = index.observed.as_deref()
        {
            return any_sorted_contains(obs, loc) || any_sorted_contained_by(obs, loc);
        }
        self.steps[pos_idx]
            .observed_inputs()
            .any(|input| input.contains(loc) || loc.contains(input))
    }

    #[inline]
    pub(super) fn step_any_def_contains(&self, pos_idx: usize, loc: &DescriptorLocation) -> bool {
        if let Some(index) = self.step_indices[pos_idx].as_deref()
            && let Some(defs) = index.definitions.as_deref()
        {
            return any_sorted_contains(defs, loc);
        }
        self.steps[pos_idx]
            .definitions
            .iter()
            .any(|definition| definition.contains(loc))
    }

    #[inline]
    pub(super) fn step_any_def_conflicts(
        &self,
        pos_idx: usize,
        loc: &DescriptorLocation,
        invalidate_containers: bool,
    ) -> bool {
        if let Some(index) = self.step_indices[pos_idx].as_deref()
            && let Some(defs) = index.definitions.as_deref()
        {
            return any_sorted_contains(defs, loc)
                || (invalidate_containers && any_sorted_contained_by(defs, loc));
        }
        self.steps[pos_idx].definitions.iter().any(|definition| {
            definition.contains(loc) || (invalidate_containers && loc.contains(definition))
        })
    }

    #[inline]
    pub(super) fn step_for_each_deriv_from(
        &self,
        pos_idx: usize,
        loc: &DescriptorLocation,
        mut f: impl FnMut(&'a DescriptorLocation, &'a DescriptorLocation),
    ) {
        if let Some(index) = self.step_indices[pos_idx].as_deref()
            && let Some(sorted) = index.derivations_by_src.as_deref()
        {
            for_each_sorted_pair_containing(sorted, loc, |pair| pair.0, f);
            return;
        }
        for (src, dst) in &self.steps[pos_idx].derivations {
            if src.contains(loc) {
                f(src, dst);
            }
        }
    }

    #[inline]
    pub(super) fn step_for_each_auth_from(
        &self,
        pos_idx: usize,
        loc: &DescriptorLocation,
        mut f: impl FnMut(&'a DescriptorLocation, &'a DescriptorLocation),
    ) {
        if let Some(index) = self.step_indices[pos_idx].as_deref()
            && let Some(sorted) = index.auth_by_src.as_deref()
        {
            for_each_sorted_pair_containing(sorted, loc, |pair| pair.0, f);
            return;
        }
        for (src, dst) in &self.steps[pos_idx].authority_derivations {
            if src.contains(loc) {
                f(src, dst);
            }
        }
    }

    #[inline]
    pub(super) fn step_for_each_auth_to(
        &self,
        pos_idx: usize,
        loc: &DescriptorLocation,
        mut f: impl FnMut(&'a DescriptorLocation, &'a DescriptorLocation) -> bool,
    ) {
        if let Some(index) = self.step_indices[pos_idx].as_deref()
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
        for (src, dst) in &self.steps[pos_idx].authority_derivations {
            if dst.contains(loc) && !f(src, dst) {
                return;
            }
        }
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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

#[allow(clippy::too_many_arguments)]
fn descriptor_lifetime_compact_with_predecessors(
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    let birth_idx = predecessors.position_index(birth);
    let birth_is_live = birth_idx.is_some_and(|idx| live_pos.binary_search(&idx).is_ok());
    let has_recurring = start == DescriptorStart::AfterDefinition
        && birth_is_live
        && !escaped
        && birth_idx.is_some_and(|idx| predecessors.steps[idx as usize].view_reborrow.is_some())
        && {
            let demand = DescriptorDemand {
                escaped,
                live: live_pos
                    .iter()
                    .map(|&idx| predecessors.positions[idx as usize])
                    .collect(),
                names: birth_names
                    .map(|names| BTreeMap::from([(birth, names)]))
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
        && birth_idx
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
        && !is_fresh_definition_indexed(steps, predecessors, birth, descriptor, &demand.live)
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
        if reachable.len() > 1 {
            reachable.sort_unstable();
        }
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
        let mut step_indices = Vec::with_capacity(reachable.len());
        for (src_local, &global_idx) in reachable.iter().enumerate() {
            positions.push(index.positions[global_idx]);
            let step = index.steps[global_idx];
            step_refs.push(step);
            root_masks.push(index.root_masks[global_idx]);
            step_indices.push(StepIndex::build(step));
            let mut targets = Vec::with_capacity(step.successors.len());
            for (edge, &target_global) in
                step.successors.iter().zip(&index.edge_targets[global_idx])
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
            step_indices,
            edge_targets,
            pred_edges,
        }
    } else {
        let mut positions: Vec<DescriptorPosition> = Vec::new();
        let mut pending = vec![birth];
        while let Some(position) = pending.pop() {
            if positions.last().is_some_and(|&last| last < position) {
                positions.push(position);
            } else {
                match positions.binary_search(&position) {
                    Ok(_) => continue,
                    Err(index) => positions.insert(index, position),
                }
            }
            let step = steps.get(&position)?;
            for edge in &step.successors {
                pending.push(edge.target);
            }
        }
        let step_refs: Vec<&DescriptorFlowStep> = positions.iter().map(|p| &steps[p]).collect();
        let root_masks: Vec<StepRootMasks> = step_refs
            .iter()
            .map(|step| StepRootMasks::for_step(step))
            .collect();
        let step_indices: Vec<Option<Box<StepIndex<'_>>>> = step_refs
            .iter()
            .map(|step| StepIndex::build(step))
            .collect();
        let mut pred_edges: Vec<Vec<(u32, &DescriptorFlowEdge)>> =
            vec![Vec::new(); positions.len()];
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
            step_indices,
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
        let mut after = returns.steps[from_idx as usize].transport_authority(before, false);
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

fn is_fresh_definition_indexed(
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: Option<&FlowPredecessors<'_>>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    live: &BTreeSet<DescriptorPosition>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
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
