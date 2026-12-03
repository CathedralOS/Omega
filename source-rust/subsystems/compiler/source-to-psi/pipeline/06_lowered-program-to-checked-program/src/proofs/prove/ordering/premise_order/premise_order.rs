//! Transitivity between integer values whose carriers can differ. A premise
//! bounds the difference between its two subjects. Search these bounds first,
//! then construct a certificate for the selected facts.
mod certificate;
mod counterexample;
mod offset;

pub(in crate::proofs::prove) use counterexample::floor_allows_closed_comparison;
pub(crate) use counterexample::{CounterexampleSubject, OrderCounterexample};

use super::super::{BoundFactCursor, IntegerMathTerm, ProofNode, Proposition, Prover, ex_falso};
use bignum::BigInt;
use offset::Edge;
use semantic_vocabulary::ValueId;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
struct Step {
    fact: usize,
    reverse: bool,
    from: ValueId,
    parent: Option<usize>,
}

struct Label {
    distance: BigInt,
    parent: Option<usize>,
}

enum Query<'a> {
    Unshifted(&'a Edge),
    Exact(&'a Edge),
    Contradiction,
}

enum Search {
    Path(Vec<Step>),
    Cycle(Vec<Step>),
    NeedsOffsets,
    Unreachable,
}

impl Prover<'_> {
    pub(in crate::proofs::prove) fn premise_order(&self, goal: &Proposition) -> Option<ProofNode> {
        match goal {
            Proposition::IntegerMathLessThan(..) | Proposition::IntegerMathLessOrEqual(..) => {}
            Proposition::LessThan(l, r) | Proposition::LessOrEqual(l, r) => {
                if !self.bound_facts.has_mixed_or_shifted_order
                    && matches!(
                        (l, r),
                        (
                            semantic_vocabulary::ScalarTerm::Value { .. },
                            semantic_vocabulary::ScalarTerm::Value { .. }
                        )
                    )
                {
                    return None;
                }
            }
            _ => return None,
        }
        let edge = Edge::of(goal)?;
        let query = if edge.ordinary() {
            Query::Unshifted(&edge)
        } else {
            Query::Exact(&edge)
        };
        let mut result = self.order_search(query);
        if matches!(result, Search::NeedsOffsets) {
            result = self.order_search(Query::Exact(&edge));
        }
        match result {
            Search::Path(path) => self.order_certificate(goal, &path),
            Search::Cycle(cycle) => self
                .order_cycle(&cycle)
                .map(|absurd| ex_falso(absurd, goal)),
            Search::NeedsOffsets | Search::Unreachable => None,
        }
    }

    pub(in crate::proofs::prove) fn inconsistent_orders(
        &self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let absurd = self
            .order_contradiction
            .get_or_init(|| {
                let Search::Cycle(cycle) = self.order_search(Query::Contradiction) else {
                    return None;
                };
                self.order_cycle(&cycle).map(Box::new)
            })
            .as_deref()?;
        Some(ex_falso(absurd.clone(), goal))
    }

    /// Bellman-Ford layers retain the strongest difference at each subject.
    /// An unshifted endpoint query only needs weak/strict reachability, so each
    /// subject enters at most two frontiers. Encountering a shifted premise
    /// reopens the same search with exact distances.
    fn order_search(&self, query: Query<'_>) -> Search {
        let ordinary = matches!(query, Query::Unshifted(_));
        let one = BigInt::from_u64(1);
        let mut best = self.bounds.like(None::<BigInt>);
        let mut frontier = BTreeMap::new();
        let mut start_at = |id| {
            if let Some(distance) = best.get_mut(id)
                && distance.is_none()
            {
                *distance = Some(BigInt::zero());
                frontier.insert(
                    id,
                    Label {
                        distance: BigInt::zero(),
                        parent: None,
                    },
                );
            }
        };
        let required = match query {
            Query::Unshifted(edge) | Query::Exact(edge) => {
                start_at(edge.left.subject.id);
                Some((edge.right.subject.id, edge.required()))
            }
            Query::Contradiction => {
                // Every positive cycle contains a positive edge. Its source
                // is a sufficient start in that component; the initial zero
                // labels are search bookkeeping and never become premises.
                for id in self
                    .facts
                    .iter()
                    .filter_map(|fact| Edge::of(fact.proposition())?.positive_start())
                {
                    start_at(id);
                }
                None
            }
        };
        let mut reached = frontier.len();
        let mut steps = Vec::new();
        let mut depth = 0;
        while !frontier.is_empty() {
            let mut next = BTreeMap::new();
            depth += 1;
            for (at, label) in frontier {
                let mut cursor = BoundFactCursor::default();
                while let Some(fact) = self.bound_facts.next(at, &mut cursor) {
                    let Some(edge) = Edge::of(self.facts[fact].proposition()) else {
                        continue;
                    };
                    for (id, delta, reverse) in edge.outgoing(at) {
                        if ordinary && !edge.ordinary() {
                            return Search::NeedsOffsets;
                        }
                        let mut distance = label.distance.add(&delta);
                        if ordinary && distance > one {
                            distance = one.clone();
                        }
                        let Some(bound) = best.get_mut(id) else {
                            continue;
                        };
                        if bound.as_ref().is_some_and(|prior| *prior >= distance) {
                            continue;
                        }
                        reached += usize::from(bound.is_none());
                        *bound = Some(distance.clone());
                        let index = steps.len();
                        steps.push(Step {
                            fact,
                            reverse,
                            from: at,
                            parent: label.parent,
                        });
                        if required
                            .as_ref()
                            .is_some_and(|(target, minimum)| id == *target && distance >= *minimum)
                        {
                            return Search::Path(path(&steps, index));
                        }
                        // Every node on this walk has already been reached.
                        // With this many edges some node occurs twice, with
                        // a strictly stronger label on its second visit.
                        if !ordinary && depth >= reached {
                            return Search::Cycle(cycle(&steps, index, id));
                        }
                        next.insert(
                            id,
                            Label {
                                distance,
                                parent: Some(index),
                            },
                        );
                    }
                }
            }
            frontier = next;
        }
        Search::Unreachable
    }
}

fn path(steps: &[Step], mut index: usize) -> Vec<Step> {
    let mut selected = Vec::new();
    loop {
        let step = steps[index];
        selected.push(step);
        let Some(parent) = step.parent else {
            break;
        };
        index = parent;
    }
    selected.reverse();
    selected
}

fn cycle(steps: &[Step], index: usize, end: ValueId) -> Vec<Step> {
    let selected = path(steps, index);
    let mut positions = BTreeMap::new();
    for (position, value) in selected
        .iter()
        .map(|step| step.from)
        .chain([end])
        .enumerate()
    {
        if let Some(begin) = positions.insert(value, position) {
            return selected[begin..position].to_vec();
        }
    }
    unreachable!("a walk with at least as many edges as reached subjects repeats a subject")
}

pub(in crate::proofs::prove) fn math_order(
    proposition: &Proposition,
) -> Option<(bool, &IntegerMathTerm, &IntegerMathTerm)> {
    match proposition {
        Proposition::IntegerMathLessThan(left, right) => Some((true, left, right)),
        Proposition::IntegerMathLessOrEqual(left, right) => Some((false, left, right)),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
