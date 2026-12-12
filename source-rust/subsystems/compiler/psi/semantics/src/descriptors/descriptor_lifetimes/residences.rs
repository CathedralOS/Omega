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
    let mut predecessors: Vec<Vec<usize>> = Vec::new();
    let mut visited: Vec<bool> = Vec::new();
    let mut pending: Vec<usize> = Vec::new();

    let intern_occ = |occurrences: &mut Vec<Occurrence>,
                      by_occurrence: &mut Vec<(Occurrence, usize)>,
                      predecessors: &mut Vec<Vec<usize>>,
                      visited: &mut Vec<bool>,
                      occ: Occurrence|
     -> (usize, bool) {
        match by_occurrence.binary_search_by(|(existing, _)| existing.cmp(&occ)) {
            Ok(slot) => (by_occurrence[slot].1, false),
            Err(slot) => {
                let id = occurrences.len();
                occurrences.push(occ.clone());
                by_occurrence.insert(slot, (occ, id));
                predecessors.push(Vec::new());
                visited.push(false);
                (id, true)
            }
        }
    };

    if at_entry {
        let (id, _) = intern_occ(
            &mut occurrences,
            &mut by_occurrence,
            &mut predecessors,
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
                &mut predecessors,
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
        let mut outputs = Vec::new();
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
                let mut destinations = Vec::new();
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
                for destination in destinations {
                    let (next_id, _) = intern_occ(
                        &mut occurrences,
                        &mut by_occurrence,
                        &mut predecessors,
                        &mut visited,
                        (edge.target, destination),
                    );
                    predecessors[next_id].push(occ_id);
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
            observations.extend_from_slice(&predecessors[occ_id]);
        }
    }
    if !escaped.is_empty() {
        let mut escaped_positions = Vec::new();
        while let Some(position) = escaped.pop() {
            if let Err(pos) = escaped_positions.binary_search(&position) {
                escaped_positions.insert(pos, position);
                live.push(position);
                if let Some(step) = steps.get(&position) {
                    escaped.extend(step.successors.iter().map(|edge| edge.target));
                }
            }
        }
    }
    if live.len() > 1 {
        live.sort_unstable();
        live.dedup();
    }
    live
}
