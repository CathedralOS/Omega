//! Transitivity between integer values whose carriers can differ. A premise
//! bounds the difference between its two subjects. Search these bounds first,
//! then construct a certificate for the selected facts.
mod certificate;
mod offset;

use super::{BoundFactCursor, IntegerMathTerm, ProofNode, Proposition, Prover};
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

enum Search {
    Path(Vec<Step>),
    Cycle(Vec<Step>),
    NeedsOffsets,
    Unreachable,
}

impl Prover<'_> {
    pub(super) fn premise_order(&self, goal: &Proposition) -> Option<ProofNode> {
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
        let mut result = self.order_search(&edge, edge.ordinary());
        if matches!(result, Search::NeedsOffsets) {
            result = self.order_search(&edge, false);
        }
        match result {
            Search::Path(path) => self.order_certificate(goal, &path, false),
            Search::Cycle(cycle) => self.order_certificate(goal, &cycle, true),
            Search::NeedsOffsets | Search::Unreachable => None,
        }
    }

    /// Bellman-Ford layers retain the strongest difference at each subject.
    /// With unshifted terms only weak/strict reachability matters, so each
    /// subject enters at most two frontiers. Encountering a shifted premise
    /// reopens the same search with exact distances.
    fn order_search(&self, goal: &Edge, ordinary: bool) -> Search {
        let start = goal.left.subject.id;
        let required = goal.required();
        let one = BigInt::from_u64(1);
        let mut best = self.bounds.like(None::<BigInt>);
        let Some(start_bound) = best.get_mut(start) else {
            return Search::Unreachable;
        };
        *start_bound = Some(BigInt::zero());
        let mut reached = 1;
        let mut steps = Vec::new();
        let mut frontier = BTreeMap::from([(
            start,
            Label {
                distance: BigInt::zero(),
                parent: None,
            },
        )]);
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
                        if id == goal.right.subject.id && distance >= required {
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

pub(super) fn math_order(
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
