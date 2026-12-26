// Support for descriptor_lifetimes: tracks live positions for descriptor residences and captured scalar addresses across control flow.

use super::{DescriptorFlowStep, DescriptorLocation, DescriptorPosition};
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
    pub captures: Vec<(DescriptorPosition, DescriptorLocation, DescriptorLocation)>, // Sorted and deduplicated for binary search in contains_capture().
}

impl DescriptorResidenceRules {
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

pub(crate) fn descriptor_residence_live_positions(
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    rules: &DescriptorResidenceRules,
    birth: DescriptorPosition,
    residence: &DescriptorLocation,
    at_entry: bool,
    observes: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> Vec<DescriptorPosition> {
    let mut occurrences = OccurrenceInterner::default();
    // Intrusive singly-linked predecessor lists (u32::MAX terminates each list)
    // avoid per-occurrence Vec allocations during forward discovery and drive
    // the backward reachability walk from observed occurrences.
    let mut pred_head: Vec<u32> = Vec::new();
    let mut pred_src: Vec<u32> = Vec::new();
    let mut pred_next: Vec<u32> = Vec::new();
    let mut visited: Vec<bool> = Vec::new();
    let mut pending: Vec<usize> = Vec::new();

    if at_entry {
        let (id, _) = occurrences.intern(
            (birth, ResidenceName::Storage(residence.clone())),
            &mut pred_head,
            &mut visited,
        );
        pending.push(id);
    } else if let Some(step) = steps.get(&birth) {
        if step.successors.is_empty() {
            return Vec::new();
        }
        for edge in &step.successors {
            let (id, inserted) = occurrences.intern(
                (edge.target, ResidenceName::Storage(residence.clone())),
                &mut pred_head,
                &mut visited,
            );
            if inserted {
                pending.push(id);
            }
        }
    } else {
        return Vec::new();
    }

    let mut observations: Vec<usize> = Vec::new();
    let mut escaped: Vec<DescriptorPosition> = Vec::new();
    let mut outputs: Vec<ResidenceName> = Vec::new();
    let mut destinations: Vec<ResidenceName> = Vec::new();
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
                    for (source, destination) in &step.derivations {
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
        for edge in &step.successors {
            for output in &outputs {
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
                for binding in &edge.bindings {
                    if binding
                        .indexed_borrow_source()
                        .is_some_and(|source| source.overlaps(location))
                    {
                        destinations.push(ResidenceName::Storage(binding.parameter.clone()));
                    }
                    let Some((source, destination)) = binding.locations() else {
                        continue;
                    };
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
                        _ => {}
                    }
                }
                for destination in destinations.drain(..) {
                    let (next_id, _) = occurrences.intern(
                        (edge.target, destination),
                        &mut pred_head,
                        &mut visited,
                    );
                    let edge_idx = pred_src.len() as u32;
                    pred_src.push(occ_id as u32);
                    pred_next.push(pred_head[next_id]);
                    pred_head[next_id] = edge_idx;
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
    let mut observed = vec![false; occurrences.entries.len()];
    let mut live: Vec<DescriptorPosition> = Vec::new();
    while let Some(occ_id) = observations.pop() {
        if !observed[occ_id] {
            observed[occ_id] = true;
            live.push(occurrences.entries.as_slice()[occ_id].0);
            let mut edge_idx = pred_head[occ_id];
            while edge_idx != u32::MAX {
                let source_occurrence = pred_src[edge_idx as usize] as usize;
                if !observed[source_occurrence] {
                    observations.push(source_occurrence);
                }
                edge_idx = pred_next[edge_idx as usize];
            }
        }
    }
    if !escaped.is_empty() {
        let mut escaped_positions = SeenEscapePositions::default();
        while let Some(position) = escaped.pop() {
            if escaped_positions.insert(position) {
                live.push(position);
                if let Some(step) = steps.get(&position) {
                    escaped.extend(step.successors.iter().map(|edge| edge.target));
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
