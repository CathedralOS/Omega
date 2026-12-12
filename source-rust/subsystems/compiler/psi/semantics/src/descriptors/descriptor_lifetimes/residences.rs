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
    pub captures: Vec<(DescriptorPosition, DescriptorLocation, DescriptorLocation)>,
}

impl DescriptorResidenceRules {
    pub(crate) fn insert_capture(
        &mut self,
        position: DescriptorPosition,
        source: DescriptorLocation,
        destination: DescriptorLocation,
    ) {
        if let Err(pos) = self.captures.binary_search_by(|(p, s, d)| {
            p.cmp(&position)
                .then_with(|| s.cmp(&source))
                .then_with(|| d.cmp(&destination))
        }) {
            self.captures.insert(pos, (position, source, destination));
        }
    }

    pub(crate) fn contains_capture(
        &self,
        position: DescriptorPosition,
        source: &DescriptorLocation,
        destination: &DescriptorLocation,
    ) -> bool {
        self.captures
            .binary_search_by(|(p, s, d)| {
                p.cmp(&position)
                    .then_with(|| s.cmp(source))
                    .then_with(|| d.cmp(destination))
            })
            .is_ok()
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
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

pub(crate) fn descriptor_residence_live_positions(
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    rules: &DescriptorResidenceRules,
    birth: DescriptorPosition,
    residence: &DescriptorLocation,
    at_entry: bool,
    observes: impl Fn(DescriptorPosition, &DescriptorLocation) -> bool,
) -> Vec<DescriptorPosition> {
    type Occurrence = (DescriptorPosition, ResidenceName);
    let mut occurrences: Vec<Occurrence> = Vec::new();
    let mut by_occurrence: Vec<(Occurrence, usize)> = Vec::new();
    let mut pred_head: Vec<u32> = Vec::new();
    let mut pred_src: Vec<u32> = Vec::new();
    let mut pred_next: Vec<u32> = Vec::new();
    let mut visited: Vec<bool> = Vec::new();
    let mut pending: Vec<usize> = Vec::new();

    let intern_occ = |occurrences: &mut Vec<Occurrence>,
                      by_occurrence: &mut Vec<(Occurrence, usize)>,
                      pred_head: &mut Vec<u32>,
                      visited: &mut Vec<bool>,
                      occ: Occurrence|
     -> (usize, bool) {
        if let Some((last_occ, last_id)) = by_occurrence.last() {
            if occ > *last_occ {
                let id = occurrences.len();
                occurrences.push(occ.clone());
                by_occurrence.push((occ, id));
                pred_head.push(u32::MAX);
                visited.push(false);
                return (id, true);
            }
            if occ == *last_occ {
                return (*last_id, false);
            }
        } else {
            let id = occurrences.len();
            occurrences.push(occ.clone());
            by_occurrence.push((occ, id));
            pred_head.push(u32::MAX);
            visited.push(false);
            return (id, true);
        }
        match by_occurrence.binary_search_by(|(existing, _)| existing.cmp(&occ)) {
            Ok(slot) => (by_occurrence[slot].1, false),
            Err(slot) => {
                let id = occurrences.len();
                occurrences.push(occ.clone());
                by_occurrence.insert(slot, (occ, id));
                pred_head.push(u32::MAX);
                visited.push(false);
                (id, true)
            }
        }
    };

    if at_entry {
        let (id, _) = intern_occ(
            &mut occurrences,
            &mut by_occurrence,
            &mut pred_head,
            &mut visited,
            (birth, ResidenceName::Storage(residence.clone())),
        );
        pending.push(id);
    } else if let Some(step) = steps.get(&birth) {
        if step.successors.is_empty() {
            return Vec::new();
        }
        for edge in &step.successors {
            let (id, inserted) = intern_occ(
                &mut occurrences,
                &mut by_occurrence,
                &mut pred_head,
                &mut visited,
                (edge.target, ResidenceName::Storage(residence.clone())),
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
        let (position, name) = occurrences[occ_id].clone();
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
                    let (next_id, _) = intern_occ(
                        &mut occurrences,
                        &mut by_occurrence,
                        &mut pred_head,
                        &mut visited,
                        (edge.target, destination),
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
    let mut observed = vec![false; occurrences.len()];
    let mut live: Vec<DescriptorPosition> = Vec::new();
    while let Some(occ_id) = observations.pop() {
        if !observed[occ_id] {
            observed[occ_id] = true;
            live.push(occurrences[occ_id].0);
            let mut edge_idx = pred_head[occ_id];
            while edge_idx != u32::MAX {
                let src = pred_src[edge_idx as usize] as usize;
                if !observed[src] {
                    observations.push(src);
                }
                edge_idx = pred_next[edge_idx as usize];
            }
        }
    }
    if !escaped.is_empty() {
        let mut escaped_positions: Vec<DescriptorPosition> = Vec::new();
        while let Some(position) = escaped.pop() {
            let insert_pos = if let Some(&last) = escaped_positions.last() {
                if position > last {
                    Some(escaped_positions.len())
                } else if position == last {
                    None
                } else {
                    escaped_positions.binary_search(&position).err()
                }
            } else {
                Some(0)
            };
            if let Some(pos) = insert_pos {
                escaped_positions.insert(pos, position);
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
