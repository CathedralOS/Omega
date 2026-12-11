//! Track joined loan-authority choices along predecessor edges for returned
//! and reborrowed descriptors.

use super::{
    DescriptorFlowEdge, DescriptorFlowStep, DescriptorLifetime, DescriptorLocation,
    DescriptorPosition,
};
use semantic_vocabulary::{EdgeId, ObligationId};
use std::collections::{BTreeMap, BTreeSet};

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
        let mut seen = vec![false; family.alternatives];
        let mut overflow = Vec::new();
        let mut loans = Vec::with_capacity(parents.len());
        for &(id, life) in parents {
            let origin = life.returned_origin.as_ref()?;
            if origin.leaf != family.leaf || origin.alternatives != family.alternatives {
                return None;
            }
            if let Some(slot) = seen.get_mut(origin.source) {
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

    /// One node over every element loan a runtime selector may read.
    pub(crate) fn elements(root: LoanChoiceLocation, mut loans: Vec<ObligationId>) -> Self {
        loans.sort_unstable();
        loans.dedup();
        Self {
            nodes: BTreeMap::from([(root.clone(), LoanChoice::Elements(loans))]),
            root,
        }
    }

    pub fn includes_incoming(&self) -> bool {
        self.nodes
            .values()
            .any(|node| matches!(node, LoanChoice::Incoming(_)))
    }

    pub fn incoming_descriptors(&self) -> impl Iterator<Item = &DescriptorLocation> + '_ {
        self.nodes.values().filter_map(|node| match node {
            LoanChoice::Incoming(descriptor) => Some(descriptor),
            _ => None,
        })
    }

    pub fn loans(&self) -> impl Iterator<Item = ObligationId> + '_ {
        self.nodes.values().flat_map(|node| {
            let loans: &[ObligationId] = match node {
                LoanChoice::Loan(parent) => std::slice::from_ref(parent),
                LoanChoice::CallResult { loans, .. } | LoanChoice::Elements(loans) => loans,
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
    let step_positions: Vec<DescriptorPosition> = steps.keys().copied().collect();
    let mut predecessors: Vec<Vec<(DescriptorPosition, &DescriptorFlowEdge)>> =
        vec![Vec::new(); step_positions.len()];
    let mut overflow_predecessors: Vec<(
        DescriptorPosition,
        Vec<(DescriptorPosition, &DescriptorFlowEdge)>,
    )> = Vec::new();
    for (&position, step) in steps {
        for edge in &step.successors {
            if let Ok(idx) = step_positions.binary_search(&edge.target) {
                predecessors[idx].push((position, edge));
            } else {
                match overflow_predecessors.binary_search_by_key(&edge.target, |(p, _)| *p) {
                    Ok(idx) => overflow_predecessors[idx].1.push((position, edge)),
                    Err(idx) => {
                        overflow_predecessors.insert(idx, (edge.target, vec![(position, edge)]));
                    }
                }
            }
        }
    }

    let mut pending = vec![location.clone()];
    let mut nodes = BTreeMap::new();
    let mut names = Vec::new();
    while let Some(requested) = pending.pop() {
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
        let incoming = if let Ok(idx) = step_positions.binary_search(at) {
            let list = &predecessors[idx];
            if list.is_empty() {
                return None;
            }
            list.as_slice()
        } else {
            let idx = overflow_predecessors
                .binary_search_by_key(at, |(p, _)| *p)
                .ok()?;
            overflow_predecessors[idx].1.as_slice()
        };
        for &(from, edge) in incoming {
            names.clear();
            for (_, lifetime) in sources() {
                if let Some(surviving) = lifetime.surviving.get(&from) {
                    names.extend(surviving.iter());
                }
            }
            names.sort_unstable();
            names.dedup();
            let mut matched: Option<&DescriptorLocation> = None;
            for &source in &names {
                let before = BTreeSet::from([source.clone()]);
                let after = steps[&from].transport_authority(&before, false);
                if edge
                    .transport_locations(&after, false, false)
                    .contains(descriptor)
                {
                    if matched.is_some() {
                        return None;
                    }
                    matched = Some(source);
                }
            }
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
        nodes.insert(requested, LoanChoice::Arrivals(arrivals));
    }
    // Every arrival node must be inductively grounded by a base-case `Loan` or
    // `Incoming` node; a self-supporting cycle without one proves no ownership.
    let node_count = nodes.len();
    let keys: Vec<&LoanChoiceLocation> = nodes.keys().collect();
    let mut rev_counts = vec![0usize; node_count];
    let mut edges_buf = Vec::new();
    let mut grounded = vec![false; node_count];
    let mut worklist = Vec::with_capacity(node_count);
    for (idx, (_, choice)) in nodes.iter().enumerate() {
        match choice {
            LoanChoice::Loan(_) | LoanChoice::Incoming(_) => {
                grounded[idx] = true;
                worklist.push(idx);
            }
            LoanChoice::Arrivals(arrivals) => {
                for arrival in arrivals {
                    if let Ok(source_idx) = keys.binary_search(&&arrival.source) {
                        rev_counts[source_idx] += 1;
                        edges_buf.push((source_idx, idx));
                    }
                }
            }
            LoanChoice::CallResult { .. } | LoanChoice::Elements(_) => {}
        }
    }
    let mut grounded_count = worklist.len();
    if grounded_count < node_count {
        let mut rev_offsets = Vec::with_capacity(node_count + 1);
        let mut total = 0usize;
        for &count in &rev_counts {
            rev_offsets.push(total);
            total += count;
        }
        rev_offsets.push(total);
        let mut rev_dependents = vec![0usize; total];
        let mut write_pos = rev_offsets[..node_count].to_vec();
        for (source_idx, dependent_idx) in edges_buf {
            rev_dependents[write_pos[source_idx]] = dependent_idx;
            write_pos[source_idx] += 1;
        }
        while let Some(source_idx) = worklist.pop() {
            let start = rev_offsets[source_idx];
            let end = rev_offsets[source_idx + 1];
            for &dependent_idx in &rev_dependents[start..end] {
                if !grounded[dependent_idx] {
                    grounded[dependent_idx] = true;
                    grounded_count += 1;
                    worklist.push(dependent_idx);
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
