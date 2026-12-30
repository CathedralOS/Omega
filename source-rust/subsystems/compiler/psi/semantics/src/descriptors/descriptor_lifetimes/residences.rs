// Support for descriptor_lifetimes: tracks live positions for descriptor residences and captured scalar addresses across control flow.

use super::{DescriptorFlowStep, DescriptorLocation, DescriptorPosition, DescriptorSteps};
use crate::descriptor_results::FlatIdMap;

#[derive(Default)]
pub(crate) struct DescriptorResidenceRules {
    /// A native reference created now captures a scalar address observed earlier.
    pub observations: Vec<(
        DescriptorPosition,
        DescriptorPosition,
        DescriptorLocation,
        DescriptorLocation,
    )>,
    /// Only indirect sources that differ from the prepared graph. Successors
    /// can share a target, so identify the binding by both ordinals.
    pub binding_sources: FlatIdMap<(DescriptorPosition, usize, usize), DescriptorLocation>,
    /// New step derivations only. An invocation capture can instead
    /// belong to one cleanup edge and must stay off the enclosing step.
    additions: FlatIdMap<DescriptorPosition, Vec<(DescriptorLocation, DescriptorLocation)>>,
    pub captures: Vec<(DescriptorPosition, DescriptorLocation, DescriptorLocation)>, // Sorted and deduplicated for binary search in contains_capture().
}

impl DescriptorResidenceRules {
    pub(crate) fn add_step_capture(
        &mut self,
        position: DescriptorPosition,
        step: &DescriptorFlowStep,
        source: DescriptorLocation,
        destination: DescriptorLocation,
    ) {
        let pair = (source, destination);
        if !step.derivations.contains(&pair) {
            let additions = self.additions.entry_or_insert_with(position, Vec::new);
            if !additions.contains(&pair) {
                additions.push(pair.clone());
            }
        }
        self.insert_capture(position, pair.0, pair.1);
    }

    pub(crate) fn insert_capture(
        &mut self,
        position: DescriptorPosition,
        source: DescriptorLocation,
        destination: DescriptorLocation,
    ) {
        if let Err(insert_index) =
            self.captures
                .binary_search_by(|(entry_position, entry_source, entry_destination)| {
                    entry_position
                        .cmp(&position)
                        .then_with(|| entry_source.cmp(&source))
                        .then_with(|| entry_destination.cmp(&destination))
                })
        {
            self.captures
                .insert(insert_index, (position, source, destination));
        }
    }

    pub(crate) fn contains_capture(
        &self,
        position: DescriptorPosition,
        source: &DescriptorLocation,
        destination: &DescriptorLocation,
    ) -> bool {
        self.captures
            .binary_search_by(|(entry_position, entry_source, entry_destination)| {
                entry_position
                    .cmp(&position)
                    .then_with(|| entry_source.cmp(source))
                    .then_with(|| entry_destination.cmp(destination))
            })
            .is_ok()
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ResidenceName {
    Storage(DescriptorLocation),
    AddressContents(DescriptorLocation),
}

impl ResidenceName {
    fn location(&self) -> &DescriptorLocation {
        match self {
            Self::Storage(location) | Self::AddressContents(location) => location,
        }
    }
}

type ResidenceOccurrence = (DescriptorPosition, ResidenceName);

#[inline]
fn hash_residence_occurrence(occurrence: &ResidenceOccurrence) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(occurrence)
}

#[derive(Default)]
struct OccurrenceInterner {
    entries: arena::InlineProbeTable<ResidenceOccurrence>, // Append-only table indexed by occurrence ID.
}

impl OccurrenceInterner {
    fn intern(
        &mut self,
        occurrence: ResidenceOccurrence,
        pred_head: &mut Vec<u32>,
        visited: &mut Vec<bool>,
    ) -> (usize, bool) {
        let hash = hash_residence_occurrence(&occurrence);
        if let Some(entry_index) = self
            .entries
            .get_index(hash, |existing| *existing == occurrence)
        {
            return (entry_index, false);
        }
        let entry_index = self.entries.push_unchecked(hash, occurrence);
        pred_head.push(u32::MAX);
        visited.push(false);
        (entry_index, true)
    }
}

#[derive(Default)]
struct SeenEscapePositions {
    entries: arena::InlineProbeTable<DescriptorPosition>,
}

impl SeenEscapePositions {
    #[inline]
    fn mix_position(position: DescriptorPosition) -> u64 {
        let mut mixed =
            position.0.get().wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(position.1);
        mixed ^= mixed >> 30;
        mixed = mixed.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed ^ (mixed >> 27)
    }

    fn insert(&mut self, position: DescriptorPosition) -> bool {
        self.entries.insert_unique(
            Self::mix_position(position),
            |&existing| existing == position,
            position,
        )
    }
}

#[derive(Default)]
struct ResidenceArena {
    occurrences: OccurrenceInterner,
    pred_head: Vec<u32>,
    pred_src: Vec<u32>,
    pred_next: Vec<u32>,
    visited: Vec<bool>,
    pending: Vec<usize>,
    observations: Vec<usize>,
    escaped: Vec<DescriptorPosition>,
    outputs: Vec<ResidenceName>,
    destinations: Vec<ResidenceName>,
    observed: Vec<bool>,
    escaped_positions: SeenEscapePositions,
}

const RESIDENCE_ARENA_RETENTION_LIMIT: usize = 4_096;

impl crate::machine_arena::ReusableArena for ResidenceArena {
    fn reset(&mut self) {
        self.occurrences.entries.clear_preserving_slots();
        self.pred_head.clear();
        self.pred_src.clear();
        self.pred_next.clear();
        self.visited.clear();
        self.pending.clear();
        self.observations.clear();
        self.escaped.clear();
        self.outputs.clear();
        self.destinations.clear();
        self.observed.clear();
        self.escaped_positions.entries.clear_preserving_slots();
    }

    fn trim_oversized(&mut self) {
        self.reset();
        if self.pred_head.capacity() > RESIDENCE_ARENA_RETENTION_LIMIT {
            self.occurrences = OccurrenceInterner::default();
            self.pred_head = Vec::new();
            self.visited = Vec::new();
            self.observed = Vec::new();
        }
        if self.pred_src.capacity() > RESIDENCE_ARENA_RETENTION_LIMIT {
            self.pred_src = Vec::new();
            self.pred_next = Vec::new();
        }
        if self.pending.capacity() > RESIDENCE_ARENA_RETENTION_LIMIT {
            self.pending = Vec::new();
        }
        if self.observations.capacity() > RESIDENCE_ARENA_RETENTION_LIMIT {
            self.observations = Vec::new();
        }
        if self.escaped.capacity() > RESIDENCE_ARENA_RETENTION_LIMIT {
            self.escaped = Vec::new();
            self.escaped_positions = SeenEscapePositions::default();
        }
        if self.outputs.capacity() > RESIDENCE_ARENA_RETENTION_LIMIT {
            self.outputs = Vec::new();
        }
        if self.destinations.capacity() > RESIDENCE_ARENA_RETENTION_LIMIT {
            self.destinations = Vec::new();
        }
    }
}

thread_local! {
    static RESIDENCE_POOL: std::cell::RefCell<Vec<ResidenceArena>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = RESIDENCE_POOL.try_with(|pool| {
        if let Ok(mut entries) = pool.try_borrow_mut() {
            *entries = Vec::new();
        }
    });
}

pub(crate) fn descriptor_residence_live_positions(
    steps: &impl DescriptorSteps,
    rules: &DescriptorResidenceRules,
    birth: DescriptorPosition,
    residence: &DescriptorLocation,
    at_entry: bool,
    observes: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> Vec<DescriptorPosition> {
    let mut arena_lease = crate::machine_arena::MachineSemanticArena::acquire(&RESIDENCE_POOL);
    // Intrusive singly-linked predecessor lists (u32::MAX terminates each list)
    // avoid per-occurrence Vec allocations during forward discovery and drive
    // the backward reachability walk from observed occurrences.
    let ResidenceArena {
        occurrences,
        pred_head,
        pred_src,
        pred_next,
        visited,
        pending,
        observations,
        escaped,
        outputs,
        destinations,
        observed,
        escaped_positions,
    } = &mut *arena_lease;

    if at_entry {
        let (id, _) = occurrences.intern(
            (birth, ResidenceName::Storage(residence.clone())),
            pred_head,
            visited,
        );
        pending.push(id);
    } else if let Some(step) = steps.get(&birth) {
        if !step.has_successors() {
            return Vec::new();
        }
        step.for_each_successor_target(|target| {
            let (id, inserted) = occurrences.intern(
                (target, ResidenceName::Storage(residence.clone())),
                pred_head,
                visited,
            );
            if inserted {
                pending.push(id);
            }
        });
    } else {
        return Vec::new();
    }

    while let Some(occ_id) = pending.pop() {
        if visited[occ_id] {
            continue;
        }
        visited[occ_id] = true;
        let (position, name) = occurrences.entries.as_slice()[occ_id].clone();
        let Some(step) = steps.get(&position) else {
            continue;
        };
        let location = name.location();
        if step
            .observed_inputs()
            .any(|input| observes(position, input) && input.overlaps(location))
        {
            observations.push(occ_id);
            if step.may_escape {
                escaped.push(position);
            }
        }
        outputs.clear();
        match &name {
            ResidenceName::Storage(_) => {
                if at_entry || position != birth || location != residence {
                    outputs.push(name.clone());
                }
                if !rules.captures.is_empty() {
                    let additions = rules.additions.get(&position).into_iter().flatten();
                    for (source, destination) in step.derivations.iter().chain(additions) {
                        if source.overlaps(location)
                            && rules.contains_capture(position, source, destination)
                        {
                            outputs.push(ResidenceName::AddressContents(destination.clone()));
                        }
                    }
                }
            }
            ResidenceName::AddressContents(_) => {
                if !step
                    .definitions
                    .iter()
                    .any(|definition| definition.contains(location))
                {
                    outputs.push(name.clone());
                }
                for (source, destination) in &step.derivations {
                    if let Some(target) = location.transported(source, destination)
                        && (rules.captures.is_empty()
                            || !rules.contains_capture(position, source, destination))
                    {
                        outputs.push(ResidenceName::AddressContents(target));
                    }
                }
            }
        }
        if outputs.is_empty() {
            continue;
        }
        if let super::FlowSuccessors::Fallthrough(target) = step.flow_successors() {
            for output in outputs.iter() {
                let (next_id, _) = occurrences.intern((target, output.clone()), pred_head, visited);
                let predecessor_edge_index = pred_src.len() as u32;
                pred_src.push(occ_id as u32);
                pred_next.push(pred_head[next_id]);
                pred_head[next_id] = predecessor_edge_index;
                if !visited[next_id] {
                    pending.push(next_id);
                }
            }
            continue;
        }
        for (edge_index, edge) in step.successors.iter().enumerate() {
            for output in outputs.iter() {
                let location = output.location();
                destinations.clear();
                if !edge
                    .parameters
                    .iter()
                    .chain(&edge.definitions)
                    .any(|parameter| parameter.contains(location))
                {
                    destinations.push(output.clone());
                }
                for (binding_index, binding) in edge.bindings.iter().enumerate() {
                    if binding
                        .indexed_borrow_source()
                        .is_some_and(|source| source.overlaps(location))
                    {
                        destinations.push(ResidenceName::Storage(binding.parameter.clone()));
                    }
                    let Some((source, destination)) = binding.locations() else {
                        continue;
                    };
                    let source = rules
                        .binding_sources
                        .get(&(position, edge_index, binding_index))
                        .unwrap_or(source);
                    match output {
                        ResidenceName::Storage(_)
                            if binding.access != terminal_psi::StructuralAccess::Owned
                                && source.overlaps(location) =>
                        {
                            destinations.push(ResidenceName::Storage(destination.clone()));
                        }
                        ResidenceName::AddressContents(_) => {
                            if let Some(target) = location.transported(source, destination) {
                                destinations.push(ResidenceName::AddressContents(target));
                            }
                        }
                        ResidenceName::Storage(_) => {}
                    }
                }
                for destination in destinations.drain(..) {
                    let (next_id, _) =
                        occurrences.intern((edge.target, destination), pred_head, visited);
                    let predecessor_edge_index = pred_src.len() as u32;
                    pred_src.push(occ_id as u32);
                    pred_next.push(pred_head[next_id]);
                    pred_head[next_id] = predecessor_edge_index;
                    if !visited[next_id] {
                        pending.push(next_id);
                    }
                }
            }
        }
    }
    if observations.is_empty() {
        return Vec::new();
    }
    observed.clear();
    observed.resize(occurrences.entries.len(), false);
    let mut live: Vec<DescriptorPosition> = Vec::new();
    while let Some(occ_id) = observations.pop() {
        if !observed[occ_id] {
            observed[occ_id] = true;
            live.push(occurrences.entries.as_slice()[occ_id].0);
            let mut predecessor_edge_index = pred_head[occ_id];
            while predecessor_edge_index != u32::MAX {
                let source_occurrence = pred_src[predecessor_edge_index as usize] as usize;
                if !observed[source_occurrence] {
                    observations.push(source_occurrence);
                }
                predecessor_edge_index = pred_next[predecessor_edge_index as usize];
            }
        }
    }
    if !escaped.is_empty() {
        while let Some(position) = escaped.pop() {
            if escaped_positions.insert(position) {
                live.push(position);
                if let Some(step) = steps.get(&position) {
                    step.for_each_successor_target(|target| escaped.push(target));
                }
            }
        }
    }
    if live.len() > 1 && !live.windows(2).all(|pair| pair[0] < pair[1]) {
        if !live.is_sorted() {
            live.sort_unstable();
        }
        live.dedup();
    }
    live
}

#[cfg(test)]
mod tests {
    use super::{OccurrenceInterner, ResidenceName, SeenEscapePositions};
    use crate::descriptor_lifetimes::DescriptorLocation;
    use semantic_vocabulary::{BlockId, PlaceId};

    #[test]
    fn residence_walk_combines_capture_and_edge_source_without_rewriting_steps() {
        use super::{DescriptorResidenceRules, FlatIdMap, descriptor_residence_live_positions};
        use crate::descriptor_lifetimes::{
            DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowStep,
        };
        use terminal_psi::StructuralAccess;

        let block = BlockId::new(1).unwrap();
        let birth = (block, 0);
        let use_at = (block, 1);
        let location = |id| DescriptorLocation::whole(PlaceId::new(id).unwrap());
        let mut start = DescriptorFlowStep::default();
        start.successors.push(DescriptorFlowEdge {
            borrowed_header_ends: Default::default(),
            definitions: Vec::new(),
            edge: None,
            effects: Vec::new(),
            target: use_at,
            parameters: vec![location(4)],
            bindings: vec![
                DescriptorFlowBinding::new(
                    location(3),
                    location(4),
                    StructuralAccess::Owned,
                    StructuralAccess::Owned,
                )
                .unwrap(),
            ],
        });
        let mut end = DescriptorFlowStep::default();
        end.replace_value_inputs([location(4)]);
        let mut steps = FlatIdMap::default();
        steps.insert(birth, start);
        steps.insert(use_at, end);
        let live = |rules: &DescriptorResidenceRules| {
            descriptor_residence_live_positions(&steps, rules, birth, &location(1), true, |_, _| {
                true
            })
        };
        let mut rules = DescriptorResidenceRules::default();
        rules.insert_capture(birth, location(1), location(2));
        assert!(live(&rules).is_empty());
        rules.binding_sources.insert((birth, 0, 0), location(2));
        // A capture on a cleanup alone cannot propagate along the step.
        assert!(live(&rules).is_empty());
        rules.add_step_capture(birth, &steps[&birth], location(1), location(2));
        assert_eq!(live(&rules), [birth, use_at]);
        assert!(steps[&birth].derivations.is_empty());
        assert_eq!(
            steps[&birth].successors[0].bindings[0]
                .locations()
                .unwrap()
                .0,
            &location(3)
        );
    }

    #[test]
    fn occurrence_interner_and_escape_positions_promote_past_inline_threshold() {
        let mut interner = OccurrenceInterner::default();
        let mut pred_head = Vec::new();
        let mut visited = Vec::new();
        for step in (1u32..=32u32).rev() {
            let pos = (BlockId::new(u64::from(step)).unwrap(), step);
            let loc = DescriptorLocation::whole(PlaceId::new(u64::from(step)).unwrap());
            let (id, inserted) = interner.intern(
                (pos, ResidenceName::Storage(loc.clone())),
                &mut pred_head,
                &mut visited,
            );
            assert!(inserted);
            let (dup_id, dup_inserted) = interner.intern(
                (pos, ResidenceName::Storage(loc)),
                &mut pred_head,
                &mut visited,
            );
            assert!(!dup_inserted);
            assert_eq!(id, dup_id);
        }
        assert!(interner.entries.is_promoted());
        assert_eq!(interner.entries.len(), 32);

        let mut escaped = SeenEscapePositions::default();
        for step in (1u32..=32u32).rev() {
            let pos = (BlockId::new(u64::from(step)).unwrap(), step * 2);
            assert!(escaped.insert(pos));
            assert!(!escaped.insert(pos));
        }
        assert!(escaped.entries.is_promoted());
        for step in 1u32..=32u32 {
            let pos = (BlockId::new(u64::from(step)).unwrap(), step * 2);
            assert!(!escaped.insert(pos));
        }
    }
}
