//! Track joined loan-authority choices along predecessor edges for returned
//! and reborrowed descriptors.

use super::{
    DescriptorFlowEdge, DescriptorFlowStep, DescriptorLifetime, DescriptorLocation,
    DescriptorPosition,
};
use crate::descriptor_results::FlatIdMap;
use semantic_vocabulary::{EdgeId, ObligationId};

pub(crate) type LoanChoiceLocation = (DescriptorPosition, DescriptorLocation);

/// The descriptor carries exactly one loan on each predecessor. A node
/// keeps the edge that selected its parent even after later moves.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DescriptorLoanChoice {
    pub root: LoanChoiceLocation,
    pub nodes: Vec<(LoanChoiceLocation, LoanChoice)>,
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
        let mut seen_mask = 0u64;
        let mut seen_extended = if family.alternatives > u64::BITS as usize {
            vec![false; family.alternatives - u64::BITS as usize]
        } else {
            Vec::new()
        };
        let mut overflow = Vec::new();
        let mut loans = Vec::with_capacity(parents.len());
        for &(id, life) in parents {
            let origin = life.returned_origin.as_ref()?;
            if origin.leaf != family.leaf || origin.alternatives != family.alternatives {
                return None;
            }
            if origin.source < u64::BITS as usize {
                let source_bit = 1u64 << origin.source;
                if (seen_mask & source_bit) != 0 {
                    return None;
                }
                seen_mask |= source_bit;
            } else if let Some(slot) = seen_extended.get_mut(origin.source - u64::BITS as usize) {
                if *slot {
                    return None;
                }
                *slot = true;
            } else {
                if overflow.contains(&origin.source) {
                    return None;
                }
                overflow.push(origin.source);
            }
            loans.push(id);
        }
        Some(Self {
            nodes: vec![(
                root.clone(),
                LoanChoice::CallResult {
                    leaf: family.leaf.clone(),
                    loans,
                },
            )],
            root,
        })
    }

    /// One node over every element loan a runtime selector may read.
    pub(crate) fn elements(root: LoanChoiceLocation, mut loans: Vec<ObligationId>) -> Self {
        loans.sort_unstable();
        loans.dedup();
        Self {
            nodes: vec![(root.clone(), LoanChoice::Elements(loans))],
            root,
        }
    }

    pub fn get(&self, location: &LoanChoiceLocation) -> Option<&LoanChoice> {
        self.nodes
            .binary_search_by(|(key, _)| key.cmp(location))
            .ok()
            .map(|index| &self.nodes[index].1)
    }

    pub fn take_root(mut self) -> Option<LoanChoice> {
        let index = self
            .nodes
            .binary_search_by(|(key, _)| key.cmp(&self.root))
            .ok()?;
        Some(self.nodes.swap_remove(index).1)
    }

    pub fn includes_incoming(&self) -> bool {
        self.nodes
            .iter()
            .any(|(_, node)| matches!(node, LoanChoice::Incoming(_)))
    }

    pub fn incoming_descriptors(&self) -> impl Iterator<Item = &DescriptorLocation> + '_ {
        self.nodes.iter().filter_map(|(_, node)| match node {
            LoanChoice::Incoming(descriptor) => Some(descriptor),
            _ => None,
        })
    }

    pub fn loans(&self) -> impl Iterator<Item = ObligationId> + '_ {
        self.nodes.iter().flat_map(|(_, node)| {
            let loans: &[ObligationId] = match node {
                LoanChoice::Loan(parent) => std::slice::from_ref(parent),
                LoanChoice::CallResult { loans, .. } | LoanChoice::Elements(loans) => loans,
                LoanChoice::Incoming(_) | LoanChoice::Literal(_) | LoanChoice::Arrivals(_) => &[],
            };
            loans.iter().copied()
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LoanChoice {
    /// Permission carried from an original incoming view on this arrival.
    Incoming(DescriptorLocation),
    /// Shared bytes established by an immutable literal in this machine.
    Literal(DescriptorLocation),
    Loan(ObligationId),
    Arrivals(Vec<LoanChoiceArrival>),
    CallResult {
        leaf: LoanChoiceLocation,
        loans: Vec<ObligationId>,
    },
    /// A reference read through a runtime selector, such as `values[index]`.
    /// The selector may choose any element, so every element's loan is a
    /// possible parent and each one must permit the reborrow.
    Elements(Vec<ObligationId>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LoanChoiceArrival {
    /// Internal steps and genuine Terminal edges use the same flow.
    /// A genuine edge keeps its identity even if another edge has the
    /// same starting position and target.
    pub edge: Option<EdgeId>,
    pub source: LoanChoiceLocation,
}

fn candidate_sources<'a>(
    candidates: &'a [(ObligationId, &'a DescriptorLifetime)],
    base: Option<(&'a LoanChoice, &'a DescriptorLifetime)>,
) -> impl Iterator<Item = (Option<ObligationId>, &'a DescriptorLifetime)> + 'a {
    candidates
        .iter()
        .map(|&(obligation_id, lifetime)| (Some(obligation_id), lifetime))
        .chain(base.map(|(_, lifetime)| (None, lifetime)))
}

fn materialize_loan_choice(
    source_obligation: Option<ObligationId>,
    base: Option<(&LoanChoice, &DescriptorLifetime)>,
) -> Option<LoanChoice> {
    match source_obligation {
        Some(obligation_id) => Some(LoanChoice::Loan(obligation_id)),
        None => Some(base?.0.clone()),
    }
}

pub(crate) fn joined_loan_authority(
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    location: LoanChoiceLocation,
    candidates: &[(ObligationId, &DescriptorLifetime)],
    incoming: Option<(&DescriptorLocation, &DescriptorLifetime)>,
) -> Option<DescriptorLoanChoice> {
    let base = incoming.map(|(original, life)| (LoanChoice::Incoming(original.clone()), life));
    joined_with_base(
        steps,
        location,
        candidates,
        base.as_ref().map(|(node, life)| (node, *life)),
    )
}

impl DescriptorLoanChoice {
    /// A literal supplies immutable backing without borrowing an argument.
    /// Replay its actual definition through the same predecessor graph as
    /// every loan. Do not infer coverage from an unordered list of origins.
    pub(crate) fn joined_with_literal(
        steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
        location: LoanChoiceLocation,
        candidates: &[(ObligationId, &DescriptorLifetime)],
        literal: DescriptorLocation,
        birth: DescriptorPosition,
    ) -> Option<Self> {
        let life = super::descriptor_location_lifetime(steps, birth, &literal);
        let source = LoanChoice::Literal(literal);
        let choice = joined_with_base(steps, location, candidates, Some((&source, &life)))?;
        (choice.nodes.iter().any(|(_, node)| *node == source) && choice.loans().next().is_some())
            .then_some(choice)
    }
}

fn joined_with_base(
    steps: &FlatIdMap<DescriptorPosition, DescriptorFlowStep>,
    location: LoanChoiceLocation,
    candidates: &[(ObligationId, &DescriptorLifetime)],
    base: Option<(&LoanChoice, &DescriptorLifetime)>,
) -> Option<DescriptorLoanChoice> {
    // Fast path: when the root location already resolves to a single live,
    // authorized loan or incoming descriptor, skip predecessor graph construction
    // and inductive grounding altogether.
    {
        let mut root_reaching = candidate_sources(candidates, base).filter(|(_, lifetime)| {
            lifetime
                .surviving
                .get(&location.0)
                .is_some_and(|names| names.contains(&location.1))
        });
        let (first_source, first_lifetime) = root_reaching.next()?;
        if root_reaching.next().is_none()
            && first_lifetime.live.contains(&location.0)
            && first_lifetime
                .authorized
                .get(&location.0)
                .is_some_and(|names| names.contains(&location.1))
        {
            let choice = materialize_loan_choice(first_source, base)?;
            return Some(DescriptorLoanChoice {
                nodes: vec![(location.clone(), choice)],
                root: location,
            });
        }
    }

    let step_positions: Vec<DescriptorPosition> = steps.keys().copied().collect();
    let mut predecessors: Vec<Vec<(DescriptorPosition, &DescriptorFlowStep, &DescriptorFlowEdge)>> =
        vec![Vec::new(); step_positions.len()];
    let mut overflow_predecessors: Vec<(
        DescriptorPosition,
        Vec<(DescriptorPosition, &DescriptorFlowStep, &DescriptorFlowEdge)>,
    )> = Vec::new();
    for (&position, step) in steps {
        for edge in &step.successors {
            if let Ok(target_index) = step_positions.binary_search(&edge.target) {
                predecessors[target_index].push((position, step, edge));
            } else {
                match overflow_predecessors
                    .binary_search_by_key(&edge.target, |(target_position, _)| *target_position)
                {
                    Ok(overflow_index) => {
                        overflow_predecessors[overflow_index]
                            .1
                            .push((position, step, edge));
                    }
                    Err(insert_index) => {
                        overflow_predecessors
                            .insert(insert_index, (edge.target, vec![(position, step, edge)]));
                    }
                }
            }
        }
    }

    let mut pending = vec![location.clone()];
    let mut nodes: Vec<(LoanChoiceLocation, LoanChoice)> = Vec::new();
    let mut names = Vec::new();
    while let Some(requested) = pending.pop() {
        let Err(insert_index) = nodes.binary_search_by(|(key, _)| key.cmp(&requested)) else {
            continue;
        };

        let (at, descriptor) = &requested;
        let mut reaching = candidate_sources(candidates, base).filter(|(_, lifetime)| {
            lifetime
                .surviving
                .get(at)
                .is_some_and(|surviving_names| surviving_names.contains(descriptor))
        });
        let (first_source, lifetime) = reaching.next()?;
        if reaching.next().is_none()
            && lifetime.live.contains(at)
            && lifetime
                .authorized
                .get(at)
                .is_some_and(|authorized_names| authorized_names.contains(descriptor))
        {
            let identity = materialize_loan_choice(first_source, base)?;
            nodes.insert(insert_index, (requested, identity));
            continue;
        }

        let mut arrivals = Vec::new();
        let incoming_edges = if let Ok(target_index) = step_positions.binary_search(at) {
            let list = &predecessors[target_index];
            if list.is_empty() {
                return None;
            }
            list.as_slice()
        } else {
            let overflow_index = overflow_predecessors
                .binary_search_by_key(at, |(target_position, _)| *target_position)
                .ok()?;
            overflow_predecessors[overflow_index].1.as_slice()
        };
        for &(from, from_step, edge) in incoming_edges {
            names.clear();
            for (_, lifetime) in candidate_sources(candidates, base) {
                if let Some(surviving) = lifetime.surviving.get(&from) {
                    names.extend(surviving.iter());
                }
            }
            names.sort_unstable();
            names.dedup();
            let step_is_identity =
                from_step.definitions.is_empty() && from_step.authority_derivations.is_empty();
            let edge_is_plain = edge.is_plain_fallthrough();
            let matched: Option<&DescriptorLocation> = if step_is_identity && edge_is_plain {
                names
                    .binary_search(&descriptor)
                    .ok()
                    .map(|matched_index| names[matched_index])
            } else {
                let mut found = None;
                for &source in &names {
                    let single_before = std::slice::from_ref(source);
                    let reaches_descriptor = if step_is_identity {
                        edge.transport_locations_slice(single_before, false, false)
                            .binary_search(descriptor)
                            .is_ok()
                    } else {
                        let after = from_step.transport_authority_slice(single_before, false);
                        if edge_is_plain {
                            after.binary_search(descriptor).is_ok()
                        } else {
                            edge.transport_locations_slice(&after, false, false)
                                .binary_search(descriptor)
                                .is_ok()
                        }
                    };
                    if reaches_descriptor {
                        if found.is_some() {
                            return None;
                        }
                        found = Some(source);
                    }
                }
                found
            };
            let source = matched?.clone();
            arrivals.push(LoanChoiceArrival {
                edge: edge.edge,
                source: (from, source),
            });
        }
        if arrivals.is_empty() {
            return None;
        }
        pending.extend(arrivals.iter().map(|arrival| arrival.source.clone()));
        nodes.insert(insert_index, (requested, LoanChoice::Arrivals(arrivals)));
    }
    // Every arrival node must be inductively grounded by a base-case `Loan` or
    // `Incoming` or literal node; a self-supporting cycle without one proves no ownership.
    let node_count = nodes.len();
    let mut reverse_counts = vec![0usize; node_count];
    let mut edge_pairs = Vec::new();
    let mut grounded = vec![false; node_count];
    let mut worklist = Vec::with_capacity(node_count);
    for (node_index, (_, choice)) in nodes.iter().enumerate() {
        match choice {
            LoanChoice::Loan(_) | LoanChoice::Incoming(_) | LoanChoice::Literal(_) => {
                grounded[node_index] = true;
                worklist.push(node_index);
            }
            LoanChoice::Arrivals(arrivals) => {
                for arrival in arrivals {
                    if let Ok(source_index) =
                        nodes.binary_search_by(|(key, _)| key.cmp(&arrival.source))
                    {
                        reverse_counts[source_index] += 1;
                        edge_pairs.push((source_index, node_index));
                    }
                }
            }
            LoanChoice::CallResult { .. } | LoanChoice::Elements(_) => {}
        }
    }
    let mut grounded_count = worklist.len();
    if grounded_count < node_count {
        let mut reverse_offsets = Vec::with_capacity(node_count + 1);
        let mut total_edges = 0usize;
        for &count in &reverse_counts {
            reverse_offsets.push(total_edges);
            total_edges += count;
        }
        reverse_offsets.push(total_edges);
        let mut reverse_dependents = vec![0usize; total_edges];
        // Reuse `reverse_counts` as per-source write cursors instead of allocating
        // a separate cursor buffer.
        reverse_counts.copy_from_slice(&reverse_offsets[..node_count]);
        for (source_index, dependent_index) in edge_pairs {
            reverse_dependents[reverse_counts[source_index]] = dependent_index;
            reverse_counts[source_index] += 1;
        }
        while let Some(source_index) = worklist.pop() {
            let start = reverse_offsets[source_index];
            let end = reverse_offsets[source_index + 1];
            for &dependent_index in &reverse_dependents[start..end] {
                if !grounded[dependent_index] {
                    grounded[dependent_index] = true;
                    grounded_count += 1;
                    worklist.push(dependent_index);
                }
            }
        }
        if grounded_count != node_count {
            return None;
        }
    }
    Some(DescriptorLoanChoice {
        root: location,
        nodes,
    })
}
