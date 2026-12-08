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

    let mut pending = vec![location.clone()];
    let mut nodes = BTreeMap::new();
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
        pending.extend(arrivals.iter().map(|arrival| arrival.source.clone()));
        nodes.insert(requested, LoanChoice::Arrivals(arrivals));
    }
    // Every arrival node must be inductively grounded by a base-case `Loan` or
    // `Incoming` node; a self-supporting cycle without one proves no ownership.
    let mut grounded: BTreeSet<LoanChoiceLocation> = nodes
        .iter()
        .filter(|(_, choice)| matches!(choice, LoanChoice::Loan(_) | LoanChoice::Incoming(_)))
        .map(|(loc, _)| loc.clone())
        .collect();
    loop {
        let mut progressed = false;
        for (loc, choice) in &nodes {
            if grounded.contains(loc) {
                continue;
            }
            if let LoanChoice::Arrivals(arrivals) = choice
                && arrivals
                    .iter()
                    .any(|arrival| grounded.contains(&arrival.source))
            {
                grounded.insert(loc.clone());
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }
    if grounded.len() != nodes.len() {
        return None;
    }
    Some(DescriptorLoanChoice {
        root: location,
        nodes,
    })
}
