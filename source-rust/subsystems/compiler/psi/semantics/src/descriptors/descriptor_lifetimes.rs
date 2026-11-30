use semantic_vocabulary::{EdgeId, ObligationId};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};
pub use terminal_psi::types::descriptor_locations::{
    DescriptorLocation, DescriptorPathSegment, DescriptorPosition,
};

#[derive(Default)]
struct FastU64Hasher(u64);

impl Hasher for FastU64Hasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = (self.0.rotate_left(5) ^ u64::from(byte)).wrapping_mul(0x517cc1b727220a95);
        }
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.0 = (self.0.rotate_left(5) ^ value).wrapping_mul(0x517cc1b727220a95);
    }
}

type FastU64Map<V> = HashMap<u64, V, BuildHasherDefault<FastU64Hasher>>;

pub(crate) mod arrivals;
pub use arrivals::{
    DescriptorContentsQuery, DescriptorContentsStep, DescriptorFlowBinding, DescriptorFlowSource,
};
pub(crate) mod locations;
pub(crate) mod residences;
pub use locations::{
    StructuralTypeIndex, canonical_descriptor_location, descriptor_location,
    descriptor_location_type, descriptor_path, fixed_runtime_index_alternatives,
    view_element_descriptor_prefix,
};
pub(crate) use residences::{DescriptorResidenceRules, descriptor_residence_live_positions};

/// The operand order also identifies captured constructor elements. A
/// memory operation belongs to its original typed source, not to aliases
/// later added solely to keep a loan alive. Its observation is absent when
/// a replacement does not read the old value. An unavailable source cannot
/// establish permission even when its whole root is observed for liveness.
pub(crate) type DescriptorFlowInput = (
    Option<DescriptorLocation>,
    Option<(access_vocabulary::AccessOperation, DescriptorFlowSource)>,
);

/// A checked execution-owner operation at its original instruction. Park
/// has no owner result, and records its anchor read as a direct flow input.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ActivationAccess {
    Prepare(semantic_vocabulary::MachineId),
    Step(semantic_vocabulary::MachineId),
    Resume,
}

#[derive(Clone, Default)]
pub struct DescriptorFlowStep {
    pub activation_access: Option<(semantic_vocabulary::OperationId, ActivationAccess)>,
    /// Raw borrow formation consumes addresses already evaluated at earlier cuts.
    pub native_borrow: Option<
        Box<(
            DescriptorLocation,
            Vec<super::descriptor_results::NativeAddressObservation>,
        )>,
    >,
    /// The view whose backing this instruction writes. Its current loan
    /// identifies the bytes.
    pub byte_write: Option<semantic_vocabulary::PlaceId>,
    pub definitions: Vec<DescriptorLocation>,
    /// The subset of `definitions` that an owned move consumes rather
    /// than overwrites. Loan liveness treats both alike. Descriptor
    /// replay keeps a consumed parameter's entry value readable, so the
    /// machine's summary can still report the caller's storage behind a
    /// reference the parameter held.
    pub consumed: Vec<DescriptorLocation>,
    pub derivations: Vec<(DescriptorLocation, DescriptorLocation)>,
    /// Exact value copies, including whole records with no descriptor
    /// slots. Backing-preserving projections and content transformations
    /// remain ordinary derivations and cannot transport membership facts.
    pub value_transfers: Vec<(DescriptorLocation, DescriptorLocation)>,
    /// Exact scalar inputs stored by this operation. Expanded numeric terms
    /// can prove equalities but cannot stand in for the copied value.
    pub scalar_value_stores: Vec<(DescriptorLocation, semantic_vocabulary::ValueId)>,
    pub authority_derivations: Vec<(DescriptorLocation, DescriptorLocation)>,
    /// A view formation taking a new loan of an existing view's payload.
    pub view_reborrow: Option<terminal_psi::StructuralAccess>,
    pub inputs: Vec<DescriptorFlowInput>,
    pub may_escape: bool,
    /// Actual outer borrows local to this invocation. All descriptor contents
    /// behind those addresses retain the call's ordinary escape account.
    pub invocation_addresses: Vec<DescriptorLocation>,
    pub successors: Vec<DescriptorFlowEdge>,
}

impl DescriptorFlowStep {
    pub(crate) fn copy_value(
        &mut self,
        source: DescriptorLocation,
        destination: DescriptorLocation,
    ) {
        self.value_transfers
            .push((source.clone(), destination.clone()));
        self.derivations.push((source, destination));
    }

    pub fn transport_authority(
        &self,
        before: &BTreeSet<DescriptorLocation>,
        may: bool,
    ) -> BTreeSet<DescriptorLocation> {
        transport_authority(
            before,
            &self.definitions,
            self.authority_derivations
                .iter()
                .map(|(source, destination)| (source, destination)),
            false,
            may,
        )
    }

    pub fn observed_inputs(&self) -> impl Iterator<Item = &DescriptorLocation> {
        self.inputs.iter().filter_map(|(input, _)| input.as_ref())
    }

    /// A value-transfer rewrite can refine the loan observations without
    /// replacing the instruction's actual memory operations. Constructor
    /// operands are never rewritten here: their order and duplicates are
    /// the captured element roster.
    pub fn replace_value_inputs(&mut self, inputs: impl IntoIterator<Item = DescriptorLocation>) {
        self.inputs.retain(|(_, access)| access.is_some());
        for (observed, _) in &mut self.inputs {
            *observed = None;
        }
        self.inputs
            .extend(inputs.into_iter().map(|input| (Some(input), None)));
    }
}

#[derive(Clone)]
pub struct DescriptorFlowEdge {
    /// A fully restored block borrow can stop naming its captured address on
    /// this edge. Loans stored in its fields keep their own coordinates.
    pub borrowed_header_ends: Box<[semantic_vocabulary::PlaceId]>,
    /// Sources consumed on this selected edge. Destination parameters
    /// remain a separate roster, so swaps capture every old value before
    /// any source or destination is retired.
    pub definitions: Vec<DescriptorLocation>,
    /// Present for a genuine Terminal successor, absent on an internal
    /// operation sequence edge. Cleanup calls select this exact edge.
    pub edge: Option<semantic_vocabulary::EdgeId>,
    /// Prepared ordinary call effects, in this edge's exact action order.
    /// Their inputs are observed at the genuine source terminator cut.
    pub effects: Vec<(
        crate::descriptor_results::DescriptorInvocationOwner,
        DescriptorFlowStep,
    )>,
    pub target: DescriptorPosition,
    pub parameters: Vec<DescriptorLocation>,
    pub bindings: Vec<DescriptorFlowBinding>,
}

impl DescriptorFlowEdge {
    /// A borrowed header keeps the permission of the actual it names.
    /// When the actual crosses a reference, its immediate descriptor is
    /// the authorizing name; an inline projection keeps its root's loan.
    pub(crate) fn borrowed_authority(&self, name: &DescriptorLocation) -> Vec<DescriptorLocation> {
        self.bindings
            .iter()
            .filter(|binding| {
                binding.access != terminal_psi::StructuralAccess::Owned
                    && binding.source_access == binding.access
            })
            .filter_map(|binding| {
                let source = binding.source.exact_location()?;
                let parent = source
                    .path
                    .iter()
                    .rposition(|step| *step == DescriptorPathSegment::Referent);
                let prefix = parent.map_or(&[][..], |position| &source.path[..position]);
                (name.root == source.root && name.path == prefix).then(|| binding.parameter.clone())
            })
            .collect()
    }

    pub fn derivations(
        &self,
    ) -> impl Clone + Iterator<Item = (&DescriptorLocation, &DescriptorLocation)> {
        self.bindings
            .iter()
            .filter_map(DescriptorFlowBinding::locations)
    }

    fn authority_derivations(
        &self,
    ) -> impl Clone + Iterator<Item = (&DescriptorLocation, &DescriptorLocation)> {
        self.bindings
            .iter()
            .filter(|binding| {
                binding.access == terminal_psi::StructuralAccess::Owned
                    || binding.source_access == binding.access
            })
            .filter_map(DescriptorFlowBinding::locations)
    }

    fn ends_address(&self, name: &DescriptorLocation) -> bool {
        name.path.is_empty() && self.borrowed_header_ends.contains(&name.root)
    }

    /// Move the available names across this exact successor. Cleanup
    /// affects names that remain in storage. A block argument instead
    /// keeps the value captured before running the cleanup.
    pub(crate) fn is_plain_fallthrough(&self) -> bool {
        self.borrowed_header_ends.is_empty()
            && self.parameters.is_empty()
            && self.definitions.is_empty()
            && self.effects.is_empty()
            && self.bindings.is_empty()
    }

    pub(crate) fn transport_locations(
        &self,
        before: &BTreeSet<DescriptorLocation>,
        invalidate_containers: bool,
        may: bool,
    ) -> BTreeSet<DescriptorLocation> {
        if self.is_plain_fallthrough() {
            return before.clone();
        }
        let definitions = self
            .parameters
            .iter()
            .chain(&self.definitions)
            .cloned()
            .collect::<Vec<_>>();
        let mut after_cleanup = before.clone();
        for (_, effect) in &self.effects {
            let derivations = if invalidate_containers {
                &effect.derivations
            } else {
                &effect.authority_derivations
            };
            after_cleanup = transport_authority(
                &after_cleanup,
                &effect.definitions,
                derivations
                    .iter()
                    .map(|(source, destination)| (source, destination)),
                invalidate_containers,
                may,
            );
        }
        let mut transported = transport_authority(
            &after_cleanup,
            &definitions,
            std::iter::empty(),
            invalidate_containers,
            may,
        );
        transported.retain(|name| !self.ends_address(name));
        let captured = if invalidate_containers {
            transport_authority(
                before,
                &definitions,
                self.derivations(),
                invalidate_containers,
                may,
            )
        } else {
            transport_authority(
                before,
                &definitions,
                self.authority_derivations(),
                invalidate_containers,
                may,
            )
        };
        transported.extend(captured.into_iter().filter(|name| {
            self.bindings
                .iter()
                .any(|binding| binding.parameter.contains(name))
        }));
        if !invalidate_containers {
            for name in before {
                transported.extend(self.borrowed_authority(name));
            }
        }
        transported
    }

    fn forward_effects(
        &self,
        source: &DescriptorLocation,
        authority: bool,
    ) -> Vec<DescriptorLocation> {
        let mut names = vec![source.clone()];
        for (_, effect) in &self.effects {
            let derivations = if authority {
                &effect.authority_derivations
            } else {
                &effect.derivations
            };
            names = names
                .into_iter()
                .flat_map(|name| {
                    let retained = (!effect
                        .definitions
                        .iter()
                        .any(|definition| definition.contains(&name)))
                    .then(|| name.clone());
                    retained.into_iter().chain(
                        derivations
                            .iter()
                            .filter_map(move |(from, to)| name.transported(from, to)),
                    )
                })
                .collect();
            names.sort();
            names.dedup();
        }
        names
            .into_iter()
            .filter(|name| !self.ends_address(name))
            .filter(|name| {
                !self
                    .parameters
                    .iter()
                    .chain(&self.definitions)
                    .any(|definition| definition.contains(name))
            })
            .collect()
    }

    fn forward_authority(&self, source: &DescriptorLocation) -> Vec<DescriptorLocation> {
        let mut result = self.forward_effects(source, true);
        result.extend(
            self.authority_derivations()
                .filter_map(|(actual, parameter)| source.transported(actual, parameter)),
        );
        result.extend(self.borrowed_authority(source));
        result
    }

    pub fn forward(&self, source: &DescriptorLocation) -> Vec<DescriptorLocation> {
        let mut result = self.forward_effects(source, false);
        result.extend(
            self.derivations()
                .filter_map(|(actual, parameter)| source.transported(actual, parameter)),
        );
        result
    }
}

pub(crate) fn descriptor_location_live_positions(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
) -> BTreeSet<DescriptorPosition> {
    location_live_positions(
        steps,
        None,
        birth,
        descriptor,
        DescriptorStart::AfterDefinition,
        false,
        None,
        false,
        |_, _| false,
    )
    .live
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DescriptorStart {
    AtEntry,
    AfterDefinition,
    OnEdgeTo(DescriptorPosition),
}

type LocationsByPosition = BTreeMap<DescriptorPosition, BTreeSet<DescriptorLocation>>;

struct DescriptorDemand {
    escaped: bool,
    live: BTreeSet<DescriptorPosition>,
    names: BTreeMap<DescriptorPosition, BTreeSet<DescriptorLocation>>,
}

/// Exact per-place dead-tail cutoff for `reference_ends::candidates`.
/// When `cutoff[place] == Some((block, stop_ordinal))`, `place` is never
/// touched again after `stop_ordinal - 1`, never escapes, is never borrowed
/// from, and the step from `stop_ordinal - 1` to `stop_ordinal` is a
/// single-predecessor plain fallthrough in an acyclic block graph. Neither
/// liveness nor reference-end eligibility can change past `(block, stop_ordinal)`,
/// so walks can stop propagating `place` there.
pub struct DeadTailCutoff {
    acyclic: bool,
    stops: Vec<Option<DescriptorPosition>>,
}

impl DeadTailCutoff {
    pub(crate) fn new(acyclic: bool, stops: Vec<Option<DescriptorPosition>>) -> Self {
        Self { acyclic, stops }
    }

    pub(crate) fn is_acyclic(&self) -> bool {
        self.acyclic
    }

    pub(crate) fn stops_after(
        &self,
        place: semantic_vocabulary::PlaceId,
        at: DescriptorPosition,
    ) -> bool {
        let Some(idx) = usize::try_from(place.get() - 1).ok() else {
            return false;
        };
        let Some(Some((block, stop_ordinal))) = self.stops.get(idx).copied() else {
            return false;
        };
        at.0 == block && at.1 >= stop_ordinal
    }
}

#[allow(clippy::too_many_arguments)]
fn location_live_positions(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: Option<&FlowPredecessors<'_>>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    borrowed_authority: bool,
    cutoff: Option<&DeadTailCutoff>,
    include_demanded: bool,
    needs_contents: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> DescriptorDemand {
    let owned_predecessors;
    let index = match predecessors {
        Some(predecessors) => predecessors,
        None => {
            owned_predecessors = FlowPredecessors::new(steps);
            &owned_predecessors
        }
    };
    let pos_count = index.positions.len();
    let mut locs: Vec<DescriptorLocation> = Vec::with_capacity(16);
    let mut loc_ids: BTreeMap<DescriptorLocation, u32> = BTreeMap::new();
    let intern_loc = |locs: &mut Vec<DescriptorLocation>,
                      loc_ids: &mut BTreeMap<DescriptorLocation, u32>,
                      loc: DescriptorLocation|
     -> u32 {
        if let Some(&id) = loc_ids.get(&loc) {
            return id;
        }
        let id = locs.len() as u32;
        loc_ids.insert(loc.clone(), id);
        locs.push(loc);
        id
    };
    let mut occ_map: FastU64Map<u32> = FastU64Map::default();
    let mut occ_pos: Vec<u32> = Vec::new();
    let mut occ_loc: Vec<u32> = Vec::new();
    let mut pred_head: Vec<u32> = Vec::new();
    let mut pred_src: Vec<u32> = Vec::new();
    let mut pred_next: Vec<u32> = Vec::new();
    let mut pending: Vec<u32> = Vec::new();
    let intern_occ = |occ_map: &mut FastU64Map<u32>,
                      occ_pos: &mut Vec<u32>,
                      occ_loc: &mut Vec<u32>,
                      pred_head: &mut Vec<u32>,
                      pending: &mut Vec<u32>,
                      pos_idx: u32,
                      loc_idx: u32|
     -> u32 {
        let key = (u64::from(pos_idx) << 32) | u64::from(loc_idx);
        if let Some(&id) = occ_map.get(&key) {
            return id;
        }
        let id = occ_pos.len() as u32;
        occ_map.insert(key, id);
        occ_pos.push(pos_idx);
        occ_loc.push(loc_idx);
        pred_head.push(u32::MAX);
        pending.push(id);
        id
    };

    match start {
        DescriptorStart::OnEdgeTo(target) => {
            if let Some(target_idx) = index.position_index(target) {
                let loc_idx = intern_loc(&mut locs, &mut loc_ids, descriptor.clone());
                intern_occ(
                    &mut occ_map,
                    &mut occ_pos,
                    &mut occ_loc,
                    &mut pred_head,
                    &mut pending,
                    target_idx,
                    loc_idx,
                );
            }
        }
        DescriptorStart::AtEntry => {
            if let Some(birth_idx) = index.position_index(birth) {
                let loc_idx = intern_loc(&mut locs, &mut loc_ids, descriptor.clone());
                intern_occ(
                    &mut occ_map,
                    &mut occ_pos,
                    &mut occ_loc,
                    &mut pred_head,
                    &mut pending,
                    birth_idx,
                    loc_idx,
                );
            }
        }
        DescriptorStart::AfterDefinition => {
            if let Some(birth_idx) = index.position_index(birth) {
                let step = index.steps[birth_idx as usize];
                let targets = &index.edge_targets[birth_idx as usize];
                for (edge, &target_idx) in step.successors.iter().zip(targets) {
                    if target_idx == u32::MAX {
                        continue;
                    }
                    for name in edge.forward(descriptor) {
                        let loc_idx = intern_loc(&mut locs, &mut loc_ids, name);
                        intern_occ(
                            &mut occ_map,
                            &mut occ_pos,
                            &mut occ_loc,
                            &mut pred_head,
                            &mut pending,
                            target_idx,
                            loc_idx,
                        );
                    }
                }
            }
        }
    }

    let mut observations: Vec<u32> = Vec::new();
    let mut escaped: Vec<u32> = Vec::new();
    let mut outputs: Vec<u32> = Vec::new();
    while let Some(occ_id) = pending.pop() {
        let pos_idx = occ_pos[occ_id as usize];
        let loc_idx = occ_loc[occ_id as usize];
        let position = index.positions[pos_idx as usize];
        let step = index.steps[pos_idx as usize];
        {
            let name = &locs[loc_idx as usize];
            if step
                .observed_inputs()
                .any(|input| input.contains(name) || name.contains(input))
            {
                observations.push(occ_id);
                if step.may_escape
                    && !(borrowed_authority && step.invocation_addresses.contains(name))
                {
                    escaped.push(pos_idx);
                }
            } else if needs_contents(position, name) {
                observations.push(occ_id);
            }
            outputs.clear();
            if !step
                .definitions
                .iter()
                .any(|definition| definition.contains(name))
            {
                outputs.push(loc_idx);
            }
        }
        if !step.derivations.is_empty() {
            let derived: Vec<DescriptorLocation> = {
                let name = &locs[loc_idx as usize];
                step.derivations
                    .iter()
                    .filter_map(|(source, result)| name.transported(source, result))
                    .collect()
            };
            for derived_loc in derived {
                outputs.push(intern_loc(&mut locs, &mut loc_ids, derived_loc));
            }
        }
        let targets = &index.edge_targets[pos_idx as usize];
        for (edge, &target_idx) in step.successors.iter().zip(targets) {
            if target_idx == u32::MAX {
                continue;
            }
            if edge.is_plain_fallthrough() {
                for &out_loc in &outputs {
                    if cutoff.is_some_and(|c| c.stops_after(locs[out_loc as usize].root, position))
                    {
                        continue;
                    }
                    let next_occ = intern_occ(
                        &mut occ_map,
                        &mut occ_pos,
                        &mut occ_loc,
                        &mut pred_head,
                        &mut pending,
                        target_idx,
                        out_loc,
                    );
                    let edge_idx = pred_src.len() as u32;
                    pred_src.push(occ_id);
                    pred_next.push(pred_head[next_occ as usize]);
                    pred_head[next_occ as usize] = edge_idx;
                }
                continue;
            }
            for &out_loc in &outputs {
                if cutoff.is_some_and(|c| c.stops_after(locs[out_loc as usize].root, position)) {
                    continue;
                }
                let destinations: Vec<DescriptorLocation> = {
                    let output = &locs[out_loc as usize];
                    let mut destinations = if borrowed_authority {
                        edge.forward_authority(output)
                    } else {
                        edge.forward(output)
                    };
                    destinations.extend(edge.bindings.iter().filter_map(|binding| {
                        let source = binding.indexed_borrow_source()?;
                        source.overlaps(output).then(|| binding.parameter.clone())
                    }));
                    destinations
                };
                for destination in destinations {
                    let dest_loc = intern_loc(&mut locs, &mut loc_ids, destination);
                    let next_occ = intern_occ(
                        &mut occ_map,
                        &mut occ_pos,
                        &mut occ_loc,
                        &mut pred_head,
                        &mut pending,
                        target_idx,
                        dest_loc,
                    );
                    let edge_idx = pred_src.len() as u32;
                    pred_src.push(occ_id);
                    pred_next.push(pred_head[next_occ as usize]);
                    pred_head[next_occ as usize] = edge_idx;
                }
            }
        }
    }

    let mut observed = vec![false; occ_pos.len()];
    let mut live_pos = vec![false; pos_count];
    while let Some(occ_id) = observations.pop() {
        if observed[occ_id as usize] {
            continue;
        }
        observed[occ_id as usize] = true;
        live_pos[occ_pos[occ_id as usize] as usize] = true;
        let mut edge_idx = pred_head[occ_id as usize];
        while edge_idx != u32::MAX {
            let src = pred_src[edge_idx as usize];
            if !observed[src as usize] {
                observations.push(src);
            }
            edge_idx = pred_next[edge_idx as usize];
        }
    }
    let has_escape = !escaped.is_empty();
    let mut escaped_pos = vec![false; pos_count];
    while let Some(pos_idx) = escaped.pop() {
        if escaped_pos[pos_idx as usize] {
            continue;
        }
        escaped_pos[pos_idx as usize] = true;
        live_pos[pos_idx as usize] = true;
        for &target_idx in &index.edge_targets[pos_idx as usize] {
            if target_idx != u32::MAX && !escaped_pos[target_idx as usize] {
                escaped.push(target_idx);
            }
        }
    }
    let mut live = BTreeSet::new();
    for (pos_idx, &is_live) in live_pos.iter().enumerate() {
        if is_live {
            live.insert(index.positions[pos_idx]);
        }
    }
    let mut names = BTreeMap::<DescriptorPosition, BTreeSet<DescriptorLocation>>::new();
    if include_demanded {
        for (occ_id, (&pos_idx, &loc_idx)) in occ_pos.iter().zip(&occ_loc).enumerate() {
            if observed[occ_id] || escaped_pos[pos_idx as usize] {
                names
                    .entry(index.positions[pos_idx as usize])
                    .or_default()
                    .insert(locs[loc_idx as usize].clone());
            }
        }
    } else if !has_escape
        && let Some(birth_idx) = index.position_index(birth)
        && live_pos[birth_idx as usize]
    {
        for (occ_id, (&pos_idx, &loc_idx)) in occ_pos.iter().zip(&occ_loc).enumerate() {
            if pos_idx == birth_idx && observed[occ_id] {
                names
                    .entry(birth)
                    .or_default()
                    .insert(locs[loc_idx as usize].clone());
            }
        }
    }
    DescriptorDemand {
        live,
        names,
        escaped: has_escape,
    }
}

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
    /// Every returning path lends the next view its last copy of the previous one.
    pub fn reborrows_previous(&self) -> bool {
        self.recurring_authority.is_some()
    }

    /// Permission on every path from this occurrence to the queried position.
    /// Arrivals that precede its formation have a separate lender.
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

pub struct FlowPredecessors<'a> {
    positions: Vec<DescriptorPosition>,
    steps: Vec<&'a DescriptorFlowStep>,
    edge_targets: Vec<Vec<u32>>,
    pred_edges: Vec<Vec<(u32, &'a DescriptorFlowEdge)>>,
}

impl<'a> FlowPredecessors<'a> {
    pub fn new(steps_map: &'a BTreeMap<DescriptorPosition, DescriptorFlowStep>) -> Self {
        let count = steps_map.len();
        let mut positions = Vec::with_capacity(count);
        let mut steps = Vec::with_capacity(count);
        for (&position, step) in steps_map {
            positions.push(position);
            steps.push(step);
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
            edge_targets,
            pred_edges,
        }
    }

    #[inline]
    fn position_index(&self, position: DescriptorPosition) -> Option<u32> {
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
        false,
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
        false,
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

    returns_with_previous_authority(steps, birth, source, result, cutoff)
}

/// Another reborrow can demand the same backing while holding a different
/// immediate loan. Follow permission transfers from this result on every
/// path back to its formation. Initial arrivals have no preceding result.
fn returns_with_previous_authority(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    source: &DescriptorLocation,
    result: &DescriptorLocation,
    cutoff: Option<&DeadTailCutoff>,
) -> Option<LocationsByPosition> {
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
    let returns = FlowPredecessors {
        positions,
        steps: step_refs,
        edge_targets,
        pred_edges,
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

fn is_fresh_definition(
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

pub(crate) type LoanChoiceLocation = (DescriptorPosition, DescriptorLocation);

/// The descriptor carries exactly one loan on each predecessor. A node
/// keeps the edge that selected its parent even after later moves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DescriptorLoanChoice {
    pub root: LoanChoiceLocation,
    pub nodes: BTreeMap<LoanChoiceLocation, LoanChoice>,
}

impl DescriptorLoanChoice {
    /// Each distinct candidate must come from the complete source family
    /// of the same call and returned field. Two live loans by themselves
    /// do not establish that either lends the value being used here.
    pub(crate) fn returned(
        root: LoanChoiceLocation,
        parents: &[(ObligationId, &DescriptorLifetime)],
    ) -> Option<Self> {
        let (_, first) = parents.first()?;
        let family = first.returned_origin.as_ref()?;
        if parents.len() != family.alternatives {
            return None;
        }
        let mut ordinals = BTreeSet::new();
        let mut loans = Vec::with_capacity(parents.len());
        for &(id, life) in parents {
            let origin = life.returned_origin.as_ref()?;
            if origin.leaf != family.leaf
                || origin.alternatives != family.alternatives
                || !ordinals.insert(origin.source)
            {
                return None;
            }
            loans.push(id);
        }
        Some(Self {
            nodes: BTreeMap::from([(
                root.clone(),
                LoanChoice::CallResult {
                    leaf: family.leaf.clone(),
                    loans,
                },
            )]),
            root,
        })
    }

    pub fn includes_incoming(&self) -> bool {
        self.nodes
            .values()
            .any(|node| matches!(node, LoanChoice::Incoming(_)))
    }

    pub fn loans(&self) -> impl Iterator<Item = ObligationId> + '_ {
        self.nodes.values().flat_map(|node| {
            let loans: &[ObligationId] = match node {
                LoanChoice::Loan(parent) => std::slice::from_ref(parent),
                LoanChoice::CallResult { loans, .. } => loans,
                LoanChoice::Incoming(_) | LoanChoice::Arrivals(_) => &[],
            };
            loans.iter().copied()
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoanChoice {
    /// Permission carried from an original incoming view on this arrival.
    Incoming(DescriptorLocation),
    Loan(ObligationId),
    Arrivals(Vec<LoanChoiceArrival>),
    CallResult {
        leaf: LoanChoiceLocation,
        loans: Vec<ObligationId>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoanChoiceArrival {
    /// Internal steps and genuine Terminal edges use the same flow.
    /// A genuine edge keeps its identity even if another edge has the
    /// same starting position and target.
    pub edge: Option<EdgeId>,
    pub source: LoanChoiceLocation,
}

pub(crate) fn joined_loan_authority(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    location: LoanChoiceLocation,
    candidates: &[(ObligationId, &DescriptorLifetime)],
    incoming: Option<(&DescriptorLocation, &DescriptorLifetime)>,
) -> Option<DescriptorLoanChoice> {
    let sources = || {
        candidates
            .iter()
            .map(|(id, life)| (LoanChoice::Loan(*id), *life))
            .chain(incoming.map(|(input, life)| (LoanChoice::Incoming(input.clone()), life)))
    };
    let mut predecessors =
        BTreeMap::<DescriptorPosition, Vec<(DescriptorPosition, &DescriptorFlowEdge)>>::new();
    for (position, step) in steps {
        for edge in &step.successors {
            predecessors
                .entry(edge.target)
                .or_default()
                .push((*position, edge));
        }
    }

    let mut without_choice = BTreeSet::new();
    let mut pending = vec![(location.clone(), false)];
    let mut nodes = BTreeMap::new();
    while let Some((requested, leaving)) = pending.pop() {
        if leaving {
            without_choice.remove(&requested);
            continue;
        }
        if without_choice.contains(&requested) {
            // A cycle without a known loan at its header does not
            // establish that every arrival owns the descriptor.
            return None;
        }
        if nodes.contains_key(&requested) {
            continue;
        }

        let (at, descriptor) = &requested;
        let mut reaching = sources().filter(|(_, lifetime)| {
            lifetime
                .surviving
                .get(at)
                .is_some_and(|names| names.contains(descriptor))
        });
        let (identity, lifetime) = reaching.next()?;
        if reaching.next().is_none()
            && lifetime.live.contains(at)
            && lifetime
                .authorized
                .get(at)
                .is_some_and(|names| names.contains(descriptor))
        {
            nodes.insert(requested, identity);
            continue;
        }

        let mut arrivals = Vec::new();
        for &(from, edge) in predecessors.get(at)? {
            let names = sources()
                .filter_map(|(_, lifetime)| lifetime.surviving.get(&from))
                .flatten()
                .collect::<BTreeSet<_>>();
            let mut matching = names.into_iter().filter(|source| {
                let before = BTreeSet::from([(*source).clone()]);
                let after = steps[&from].transport_authority(&before, false);
                edge.transport_locations(&after, false, false)
                    .contains(descriptor)
            });
            let source = matching.next()?.clone();
            if matching.next().is_some() {
                return None;
            }
            arrivals.push(LoanChoiceArrival {
                edge: edge.edge,
                source: (from, source),
            });
        }
        if arrivals.is_empty() {
            return None;
        }
        without_choice.insert(requested.clone());
        pending.push((requested.clone(), true));
        pending.extend(
            arrivals
                .iter()
                .map(|arrival| (arrival.source.clone(), false)),
        );
        nodes.insert(requested, LoanChoice::Arrivals(arrivals));
    }
    Some(DescriptorLoanChoice {
        root: location,
        nodes,
    })
}

fn transported_locations(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    surviving: Option<&mut LocationsByPosition>,
) -> LocationsByPosition {
    transported_locations_with_predecessors(
        steps,
        None,
        None,
        None,
        birth,
        descriptor,
        start,
        invalidate_containers,
        true,
        surviving,
    )
}

#[derive(Clone)]
enum LocSet {
    Small(u64),
    Large(Vec<u64>),
}

impl Default for LocSet {
    #[inline]
    fn default() -> Self {
        Self::Small(0)
    }
}

impl PartialEq for LocSet {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a == b,
            (Self::Small(a), Self::Large(b)) | (Self::Large(b), Self::Small(a)) => {
                b.first().copied().unwrap_or(0) == *a && b.iter().skip(1).all(|&w| w == 0)
            }
            (Self::Large(a), Self::Large(b)) => {
                let n = a.len().max(b.len());
                (0..n).all(|i| a.get(i).copied().unwrap_or(0) == b.get(i).copied().unwrap_or(0))
            }
        }
    }
}

impl Eq for LocSet {}

impl LocSet {
    const EMPTY: Self = Self::Small(0);

    #[inline]
    fn is_empty(&self) -> bool {
        match self {
            Self::Small(bits) => *bits == 0,
            Self::Large(words) => words.iter().all(|&w| w == 0),
        }
    }

    #[inline]
    fn contains(&self, id: u32) -> bool {
        let idx = (id / 64) as usize;
        let bit = 1u64 << (id % 64);
        match self {
            Self::Small(bits) => idx == 0 && (*bits & bit) != 0,
            Self::Large(words) => words.get(idx).is_some_and(|&w| (w & bit) != 0),
        }
    }

    #[inline]
    fn insert(&mut self, id: u32) -> bool {
        let idx = (id / 64) as usize;
        let bit = 1u64 << (id % 64);
        match self {
            Self::Small(bits) if idx == 0 => {
                let prev = *bits;
                *bits |= bit;
                *bits != prev
            }
            Self::Small(bits) => {
                let mut words = vec![0u64; idx + 1];
                words[0] = *bits;
                words[idx] = bit;
                *self = Self::Large(words);
                true
            }
            Self::Large(words) => {
                if idx >= words.len() {
                    words.resize(idx + 1, 0);
                }
                let prev = words[idx];
                words[idx] |= bit;
                words[idx] != prev
            }
        }
    }

    #[inline]
    fn union_with(&mut self, other: &Self) -> bool {
        match (self, other) {
            (Self::Small(dst), Self::Small(src)) => {
                let prev = *dst;
                *dst |= *src;
                *dst != prev
            }
            (Self::Large(dst), Self::Small(src)) => {
                if *src == 0 {
                    return false;
                }
                if dst.is_empty() {
                    dst.push(*src);
                    return true;
                }
                let prev = dst[0];
                dst[0] |= *src;
                dst[0] != prev
            }
            (this @ Self::Small(_), Self::Large(src)) => {
                let Self::Small(prev0) = *this else {
                    unreachable!();
                };
                if src.iter().skip(1).all(|&w| w == 0) {
                    let s0 = src.first().copied().unwrap_or(0);
                    *this = Self::Small(prev0 | s0);
                    return (prev0 | s0) != prev0;
                }
                let mut words = src.clone();
                words[0] |= prev0;
                let changed = words[0] != prev0 || words.iter().skip(1).any(|&w| w != 0);
                *this = Self::Large(words);
                changed
            }
            (Self::Large(dst), Self::Large(src)) => {
                if src.len() > dst.len() {
                    dst.resize(src.len(), 0);
                }
                let mut changed = false;
                for (d, &s) in dst.iter_mut().zip(src.iter()) {
                    let prev = *d;
                    *d |= s;
                    if *d != prev {
                        changed = true;
                    }
                }
                changed
            }
        }
    }

    #[inline]
    fn intersect_with(&mut self, other: &Self) {
        match (self, other) {
            (Self::Small(dst), Self::Small(src)) => *dst &= *src,
            (Self::Small(dst), Self::Large(src)) => *dst &= src.first().copied().unwrap_or(0),
            (Self::Large(dst), Self::Small(src)) => {
                if let Some(first) = dst.first_mut() {
                    *first &= *src;
                }
                for w in dst.iter_mut().skip(1) {
                    *w = 0;
                }
            }
            (Self::Large(dst), Self::Large(src)) => {
                for (i, d) in dst.iter_mut().enumerate() {
                    *d &= src.get(i).copied().unwrap_or(0);
                }
            }
        }
    }

    #[inline]
    fn for_each_bit(&self, mut f: impl FnMut(u32)) {
        match self {
            Self::Small(bits) => {
                let mut bits = *bits;
                while bits != 0 {
                    let tz = bits.trailing_zeros();
                    f(tz);
                    bits &= bits - 1;
                }
            }
            Self::Large(words) => {
                for (word_idx, &word) in words.iter().enumerate() {
                    let mut bits = word;
                    let base = (word_idx as u32) * 64;
                    while bits != 0 {
                        let tz = bits.trailing_zeros();
                        f(base + tz);
                        bits &= bits - 1;
                    }
                }
            }
        }
    }

    #[inline]
    fn filter_bits(&self, mut keep: impl FnMut(u32) -> bool) -> Self {
        match self {
            Self::Small(bits) => {
                let mut rem = *bits;
                let mut out = 0u64;
                while rem != 0 {
                    let tz = rem.trailing_zeros();
                    if keep(tz) {
                        out |= 1u64 << tz;
                    }
                    rem &= rem - 1;
                }
                Self::Small(out)
            }
            Self::Large(words) => {
                let mut out = vec![0u64; words.len()];
                for (word_idx, &word) in words.iter().enumerate() {
                    let mut rem = word;
                    let base = (word_idx as u32) * 64;
                    let mut dst = 0u64;
                    while rem != 0 {
                        let tz = rem.trailing_zeros();
                        if keep(base + tz) {
                            dst |= 1u64 << tz;
                        }
                        rem &= rem - 1;
                    }
                    out[word_idx] = dst;
                }
                Self::Large(out)
            }
        }
    }

    fn to_btree_set(&self, locs: &[DescriptorLocation]) -> BTreeSet<DescriptorLocation> {
        let mut set = BTreeSet::new();
        self.for_each_bit(|id| {
            set.insert(locs[id as usize].clone());
        });
        set
    }
}

#[inline]
fn intern_transport_loc(
    locs: &mut Vec<DescriptorLocation>,
    loc_ids: &mut BTreeMap<DescriptorLocation, u32>,
    loc: DescriptorLocation,
) -> u32 {
    if locs.len() <= 8 {
        if let Some(id) = locs.iter().position(|existing| existing == &loc) {
            return id as u32;
        }
        let id = locs.len() as u32;
        locs.push(loc.clone());
        if locs.len() > 8 {
            for (i, existing) in locs.iter().enumerate() {
                loc_ids.insert(existing.clone(), i as u32);
            }
        }
        return id;
    }
    if let Some(&id) = loc_ids.get(&loc) {
        return id;
    }
    let id = locs.len() as u32;
    locs.push(loc.clone());
    loc_ids.insert(loc, id);
    id
}

#[inline]
fn lookup_transport_loc(
    locs: &[DescriptorLocation],
    loc_ids: &BTreeMap<DescriptorLocation, u32>,
    loc: &DescriptorLocation,
) -> Option<u32> {
    if locs.len() <= 8 {
        locs.iter()
            .position(|existing| existing == loc)
            .map(|id| id as u32)
    } else {
        loc_ids.get(loc).copied()
    }
}

fn transport_authority_mask(
    before: &LocSet,
    locs: &mut Vec<DescriptorLocation>,
    loc_ids: &mut BTreeMap<DescriptorLocation, u32>,
    definitions: &[DescriptorLocation],
    derivations: &[(DescriptorLocation, DescriptorLocation)],
    invalidate_containers: bool,
    may: bool,
) -> LocSet {
    let mut after = if definitions.is_empty() {
        before.clone()
    } else {
        before.filter_bits(|id| {
            let location = &locs[id as usize];
            !definitions.iter().any(|definition| {
                definition.contains(location)
                    || (invalidate_containers && location.contains(definition))
            })
        })
    };
    if derivations.is_empty() {
        return after;
    }
    let mut candidates = Vec::new();
    before.for_each_bit(|id| {
        let location = &locs[id as usize];
        for (source, destination) in derivations {
            if let Some(derived) = location.transported(source, destination)
                && !candidates.contains(&derived)
            {
                candidates.push(derived);
            }
        }
    });
    for candidate in candidates {
        let mut any_source = false;
        let mut ok = !may;
        for (source, destination) in derivations {
            if let Some(src) = candidate.transported(destination, source) {
                any_source = true;
                let present =
                    lookup_transport_loc(locs, loc_ids, &src).is_some_and(|id| before.contains(id));
                if may {
                    if present {
                        ok = true;
                        break;
                    }
                } else if !present {
                    ok = false;
                    break;
                }
            }
        }
        if any_source && ok {
            let id = intern_transport_loc(locs, loc_ids, candidate);
            after.insert(id);
        }
    }
    after
}

fn materialize_loc_sets(
    index: &FlowPredecessors<'_>,
    established: &[LocSet],
    overflow: &BTreeMap<DescriptorPosition, LocSet>,
    locs: &[DescriptorLocation],
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    pad_empty_positions: bool,
) -> LocationsByPosition {
    let mut out = BTreeMap::new();
    for (pos_idx, set) in established.iter().enumerate() {
        if !set.is_empty() {
            out.insert(index.positions[pos_idx], set.to_btree_set(locs));
        }
    }
    for (&pos, set) in overflow {
        if !set.is_empty() {
            out.insert(pos, set.to_btree_set(locs));
        }
    }
    if pad_empty_positions {
        for &position in steps.keys() {
            out.entry(position).or_default();
        }
    }
    out
}

#[allow(clippy::too_many_arguments)]
fn transported_locations_with_predecessors(
    steps: &BTreeMap<DescriptorPosition, DescriptorFlowStep>,
    predecessors: Option<&FlowPredecessors<'_>>,
    cutoff: Option<&DeadTailCutoff>,
    same_block_max: Option<DescriptorPosition>,
    birth: DescriptorPosition,
    descriptor: &DescriptorLocation,
    start: DescriptorStart,
    invalidate_containers: bool,
    pad_empty_positions: bool,
    surviving: Option<&mut LocationsByPosition>,
) -> LocationsByPosition {
    let owned_predecessors;
    let index = match predecessors {
        Some(predecessors) => predecessors,
        None => {
            owned_predecessors = FlowPredecessors::new(steps);
            &owned_predecessors
        }
    };
    let pos_count = index.positions.len();
    let mut locs: Vec<DescriptorLocation> = Vec::with_capacity(8);
    let mut loc_ids: BTreeMap<DescriptorLocation, u32> = BTreeMap::new();
    let desc_id = intern_transport_loc(&mut locs, &mut loc_ids, descriptor.clone());

    let mut established: Vec<LocSet> = vec![LocSet::EMPTY; pos_count];
    let mut overflow: BTreeMap<DescriptorPosition, LocSet> = BTreeMap::new();
    let birth_idx = index.position_index(birth);
    if start == DescriptorStart::AtEntry {
        if let Some(bi) = birth_idx {
            established[bi as usize].insert(desc_id);
        } else {
            overflow.entry(birth).or_default().insert(desc_id);
        }
    }

    let mut in_worklist = vec![false; pos_count];
    let mut worklist = VecDeque::new();
    if let Some(bi) = birth_idx {
        in_worklist[bi as usize] = true;
        worklist.push_back(bi);
    }
    let mut must_seeds: Vec<u32> = Vec::new();
    let mut needs_must_pass = false;

    while let Some(pos_idx) = worklist.pop_front() {
        in_worklist[pos_idx as usize] = false;
        let position = index.positions[pos_idx as usize];
        let step = index.steps[pos_idx as usize];
        let before = &established[pos_idx as usize];
        if step.authority_derivations.len() > 1 {
            needs_must_pass = true;
            for &target_idx in &index.edge_targets[pos_idx as usize] {
                if target_idx != u32::MAX && Some(target_idx) != birth_idx {
                    must_seeds.push(target_idx);
                }
            }
        }
        let needs_birth_insert = start == DescriptorStart::AfterDefinition && position == birth;
        let mut after = if before.is_empty() {
            LocSet::EMPTY
        } else if step.definitions.is_empty() && step.authority_derivations.is_empty() {
            before.clone()
        } else {
            transport_authority_mask(
                before,
                &mut locs,
                &mut loc_ids,
                &step.definitions,
                &step.authority_derivations,
                invalidate_containers,
                true,
            )
        };
        if needs_birth_insert {
            after.insert(desc_id);
        }
        if after.is_empty() && !matches!(start, DescriptorStart::OnEdgeTo(_)) {
            continue;
        }
        let targets = &index.edge_targets[pos_idx as usize];
        for (edge, &target_idx) in step.successors.iter().zip(targets) {
            if edge.target == birth {
                continue;
            }
            if let Some((block, max_ord)) = same_block_max
                && (edge.target.0 != block || edge.target.1 > max_ord)
            {
                continue;
            }
            let edge_birth = start == DescriptorStart::OnEdgeTo(edge.target) && position == birth;
            if edge.is_plain_fallthrough() && !edge_birth {
                if after.is_empty() {
                    continue;
                }
                let kept = if let Some(cutoff) = cutoff {
                    let filtered = after
                        .filter_bits(|id| !cutoff.stops_after(locs[id as usize].root, position));
                    if filtered.is_empty() {
                        continue;
                    }
                    filtered
                } else {
                    after.clone()
                };
                if target_idx != u32::MAX {
                    if index.pred_edges[target_idx as usize].len() > 1 {
                        needs_must_pass = true;
                        must_seeds.push(target_idx);
                    }
                    if established[target_idx as usize].union_with(&kept)
                        && !in_worklist[target_idx as usize]
                    {
                        in_worklist[target_idx as usize] = true;
                        worklist.push_back(target_idx);
                    }
                } else {
                    overflow.entry(edge.target).or_default().union_with(&kept);
                }
                continue;
            }
            if !edge.effects.is_empty() || edge.bindings.len() > 1 {
                needs_must_pass = true;
                if target_idx != u32::MAX {
                    must_seeds.push(target_idx);
                }
            }
            let mut transported = if after.is_empty() {
                LocSet::EMPTY
            } else {
                let filtered = if let Some(cutoff) = cutoff {
                    after.filter_bits(|id| !cutoff.stops_after(locs[id as usize].root, position))
                } else {
                    after.clone()
                };
                if filtered.is_empty() {
                    LocSet::EMPTY
                } else {
                    let set = filtered.to_btree_set(&locs);
                    let moved = edge.transport_locations(&set, invalidate_containers, true);
                    let mut mask = LocSet::EMPTY;
                    for loc in moved {
                        let id = intern_transport_loc(&mut locs, &mut loc_ids, loc);
                        mask.insert(id);
                    }
                    mask
                }
            };
            if edge_birth {
                transported.insert(desc_id);
            }
            if transported.is_empty() {
                continue;
            }
            if target_idx != u32::MAX {
                if index.pred_edges[target_idx as usize].len() > 1 {
                    needs_must_pass = true;
                    must_seeds.push(target_idx);
                }
                if established[target_idx as usize].union_with(&transported)
                    && !in_worklist[target_idx as usize]
                {
                    in_worklist[target_idx as usize] = true;
                    worklist.push_back(target_idx);
                }
            } else {
                overflow
                    .entry(edge.target)
                    .or_default()
                    .union_with(&transported);
            }
        }
    }

    if let Some(surviving) = surviving {
        *surviving = materialize_loc_sets(
            index,
            &established,
            &overflow,
            &locs,
            steps,
            pad_empty_positions,
        );
    }

    // Start with every name this borrow can reach, then remove names missing
    // on any arrival. When no reached node has multiple predecessors or
    // multi-source derivations, `must` is identical to `may`.
    if needs_must_pass {
        let mut shrink_worklist = VecDeque::new();
        for pos_idx in must_seeds {
            if Some(pos_idx) != birth_idx
                && !established[pos_idx as usize].is_empty()
                && !in_worklist[pos_idx as usize]
            {
                in_worklist[pos_idx as usize] = true;
                shrink_worklist.push_back(pos_idx);
            }
        }
        while let Some(pos_idx) = shrink_worklist.pop_front() {
            in_worklist[pos_idx as usize] = false;
            let position = index.positions[pos_idx as usize];
            let preds = &index.pred_edges[pos_idx as usize];
            let any_empty_pred = preds.is_empty()
                || preds.iter().any(|&(pred_idx, _)| {
                    let has_birth = (start == DescriptorStart::AfterDefinition
                        && Some(pred_idx) == birth_idx)
                        || (start == DescriptorStart::OnEdgeTo(position)
                            && Some(pred_idx) == birth_idx);
                    !has_birth && established[pred_idx as usize].is_empty()
                });
            let current = if any_empty_pred {
                LocSet::EMPTY
            } else {
                let mut current: Option<LocSet> = None;
                for &(pred_idx, edge) in preds {
                    let pred_pos = index.positions[pred_idx as usize];
                    let step = index.steps[pred_idx as usize];
                    let before = &established[pred_idx as usize];
                    let mut after = if before.is_empty() {
                        LocSet::EMPTY
                    } else if step.definitions.is_empty() && step.authority_derivations.is_empty() {
                        before.clone()
                    } else {
                        transport_authority_mask(
                            before,
                            &mut locs,
                            &mut loc_ids,
                            &step.definitions,
                            &step.authority_derivations,
                            invalidate_containers,
                            false,
                        )
                    };
                    if start == DescriptorStart::AfterDefinition && Some(pred_idx) == birth_idx {
                        after.insert(desc_id);
                    }
                    let mut transported = if after.is_empty() {
                        LocSet::EMPTY
                    } else if edge.is_plain_fallthrough() {
                        if let Some(cutoff) = cutoff {
                            after.filter_bits(|id| {
                                !cutoff.stops_after(locs[id as usize].root, pred_pos)
                            })
                        } else {
                            after
                        }
                    } else {
                        let filtered = if let Some(cutoff) = cutoff {
                            after.filter_bits(|id| {
                                !cutoff.stops_after(locs[id as usize].root, pred_pos)
                            })
                        } else {
                            after
                        };
                        if filtered.is_empty() {
                            LocSet::EMPTY
                        } else {
                            let set = filtered.to_btree_set(&locs);
                            let moved =
                                edge.transport_locations(&set, invalidate_containers, false);
                            let mut mask = LocSet::EMPTY;
                            for loc in moved {
                                let id = intern_transport_loc(&mut locs, &mut loc_ids, loc);
                                mask.insert(id);
                            }
                            mask
                        }
                    };
                    if start == DescriptorStart::OnEdgeTo(position) && Some(pred_idx) == birth_idx {
                        transported.insert(desc_id);
                    }
                    match &mut current {
                        None => current = Some(transported),
                        Some(existing) => existing.intersect_with(&transported),
                    }
                    if current.as_ref().is_some_and(LocSet::is_empty) {
                        break;
                    }
                }
                current.unwrap_or(LocSet::EMPTY)
            };
            if established[pos_idx as usize] != current {
                established[pos_idx as usize] = current;
                for &target_idx in &index.edge_targets[pos_idx as usize] {
                    if target_idx != u32::MAX
                        && Some(target_idx) != birth_idx
                        && !established[target_idx as usize].is_empty()
                        && !in_worklist[target_idx as usize]
                    {
                        in_worklist[target_idx as usize] = true;
                        shrink_worklist.push_back(target_idx);
                    }
                }
            }
        }
    }

    materialize_loc_sets(
        index,
        &established,
        &overflow,
        &locs,
        steps,
        pad_empty_positions,
    )
}

fn transport_authority<'locations>(
    before: &BTreeSet<DescriptorLocation>,
    definitions: &[DescriptorLocation],
    derivations: impl Clone
    + Iterator<
        Item = (
            &'locations DescriptorLocation,
            &'locations DescriptorLocation,
        ),
    >,
    invalidate_containers: bool,
    may: bool,
) -> BTreeSet<DescriptorLocation> {
    let mut after = before
        .iter()
        .filter(|location| {
            !definitions.iter().any(|definition| {
                definition.contains(location)
                    || (invalidate_containers && location.contains(definition))
            })
        })
        .cloned()
        .collect::<BTreeSet<_>>();
    let candidates = before
        .iter()
        .flat_map(|location| {
            derivations
                .clone()
                .filter_map(move |(source, destination)| location.transported(source, destination))
        })
        .collect::<BTreeSet<_>>();
    for candidate in candidates {
        let sources = derivations
            .clone()
            .filter_map(|(source, destination)| candidate.transported(destination, source))
            .collect::<Vec<_>>();
        if !sources.is_empty()
            && if may {
                sources.iter().any(|source| before.contains(source))
            } else {
                sources.iter().all(|source| before.contains(source))
            }
        {
            after.insert(candidate);
        }
    }
    after
}

#[cfg(test)]
mod resource_tests;
