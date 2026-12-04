//! Transitivity between integer values whose carriers can differ. A premise
//! bounds the difference between its two subjects. Search these bounds first,
//! then construct a certificate for the selected facts.
mod certificate;
mod counterexample;
mod offset;

pub(in crate::proofs::prove) use counterexample::floor_allows_closed_comparison;
pub(crate) use counterexample::{CounterexampleSubject, OrderCounterexample};

use super::super::Direction;
use super::super::{BoundFactCursor, IntegerMathTerm, ProofNode, Proposition, Prover, ex_falso};
use crate::known::ValueRows;
use bignum::BigInt;
use offset::{Edge, Relation, Subject};
use semantic_vocabulary::{ScalarTerm, ScalarType};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
enum Premise {
    Fact(usize),
    Carrier(Subject, Direction),
}

impl Subject {
    fn carrier_bound(self, direction: Direction) -> Option<Proposition> {
        let Self::Value(id, ty) = self else {
            return None;
        };
        let subject = ScalarTerm::value(id, ScalarType::Integer(ty));
        let bound = match direction {
            Direction::Lower => ty.minimum_big()?,
            Direction::Upper => ty.maximum_big()?,
        };
        let literal = ScalarTerm::integer_literal(ty, bound).ok()?;
        Some(match direction {
            Direction::Lower => Proposition::LessOrEqual(literal, subject),
            Direction::Upper => Proposition::LessOrEqual(subject, literal),
        })
    }
}

#[derive(Clone, Copy)]
struct Step {
    premise: Premise,
    reverse: bool,
    from: Subject,
    parent: Option<usize>,
}

struct Distances {
    values: ValueRows<Option<BigInt>>,
    zero: Option<BigInt>,
}

impl Distances {
    fn get_mut(&mut self, subject: Subject) -> Option<&mut Option<BigInt>> {
        match subject {
            Subject::Zero => Some(&mut self.zero),
            Subject::Value(id, _) => self.values.get_mut(id),
        }
    }
}

struct Label {
    distance: BigInt,
    parent: Option<usize>,
}

enum Query<'a> {
    Unshifted(&'a Edge),
    Exact(&'a Edge),
    WithCarrierBounds(&'a Edge),
    Endpoint { from: Subject, to: Subject },
    Contradiction,
}

enum Search {
    Path(Vec<Step>),
    Cycle(Vec<Step>),
    Endpoint(BigInt, Vec<Step>),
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
        let edge = self.order_edge(goal)?;
        let query = if edge.ordinary() {
            Query::Unshifted(&edge)
        } else {
            Query::Exact(&edge)
        };
        let mut result = self.order_search(query);
        if matches!(result, Search::NeedsOffsets) {
            result = self.order_search(Query::Exact(&edge));
        }
        self.order_proof(goal, result)
    }

    pub(in crate::proofs::prove) fn order_with_carrier_bounds(
        &self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let edge = self.order_edge(goal)?;
        if edge.relation == Relation::Equal {
            return None;
        }
        self.order_proof(goal, self.order_search(Query::WithCarrierBounds(&edge)))
    }

    pub(in crate::proofs::prove) fn order_endpoint(
        &self,
        term: &ScalarTerm,
        direction: Direction,
    ) -> Option<(BigInt, ProofNode)> {
        let ScalarTerm::Value { id, scalar_type } = term else {
            return None;
        };
        let ty = scalar_type.as_integer()?;
        let subject = Subject::Value(*id, ty);
        let (from, to) = match direction {
            Direction::Lower => (Subject::Zero, subject),
            Direction::Upper => (subject, Subject::Zero),
        };
        let Search::Endpoint(distance, path) = self.order_search(Query::Endpoint { from, to })
        else {
            return None;
        };
        let endpoint = match direction {
            Direction::Lower => distance,
            Direction::Upper => distance.negate(),
        };
        let literal = ScalarTerm::integer_literal(ty, endpoint.clone()).ok()?;
        let goal = match direction {
            Direction::Lower => Proposition::LessOrEqual(literal, term.clone()),
            Direction::Upper => Proposition::LessOrEqual(term.clone(), literal),
        };
        Some((endpoint, self.order_certificate(&goal, &path)?))
    }

    fn order_proof(&self, goal: &Proposition, result: Search) -> Option<ProofNode> {
        match result {
            Search::Path(path) => self.order_certificate(goal, &path),
            Search::Cycle(cycle) => self
                .order_cycle(&cycle)
                .map(|absurd| ex_falso(absurd, goal)),
            Search::Endpoint(..) | Search::NeedsOffsets | Search::Unreachable => None,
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

    fn order_edge(&self, proposition: &Proposition) -> Option<Edge> {
        if self.floor_only() && !floor_allows_closed_comparison(proposition) {
            return None;
        }
        Edge::of(proposition)
    }

    fn next_order_fact(&self, subject: Subject, cursor: &mut BoundFactCursor) -> Option<usize> {
        if let Subject::Value(value, _) = subject {
            return self.bound_facts.next(value, cursor);
        }
        let facts = self.bound_facts.literal_order_sources.get_or_init(|| {
            self.facts
                .iter()
                .enumerate()
                .filter_map(|(index, fact)| {
                    let edge = self.order_edge(fact.proposition())?;
                    (edge.left.subject == Subject::Zero
                        || (edge.relation == Relation::Equal
                            && edge.right.subject == Subject::Zero))
                        .then_some(index)
                })
                .collect()
        });
        let fact = facts.get(cursor.value_position)?;
        cursor.value_position += 1;
        Some(*fact)
    }

    // A path through zero can leave any value at its maximum and enter a value
    // at its minimum. Toward a goal, the entered value must already have a
    // comparison path to that goal: leaving any other value returns to zero,
    // and a path that returns to zero is no stronger than one that left it
    // once unless the premises contradict, which `inconsistent_orders` finds.
    // A contradiction search has no goal and enters every compared value.
    fn carrier_premises<'s>(
        &'s self,
        at: Subject,
        entered: Option<&'s [Subject]>,
    ) -> impl Iterator<Item = Premise> + 's {
        let lower = (at == Subject::Zero)
            .then_some(())
            .into_iter()
            .flat_map(move |_| {
                let compared = entered.is_none().then_some(()).into_iter().flat_map(|_| {
                    self.bound_facts
                        .by_value
                        .members()
                        .filter_map(|(id, facts)| {
                            if facts.is_empty() {
                                return None;
                            }
                            let ty = self.values.scalar_type(id)?.as_integer()?;
                            ty.is_computational().then_some(Subject::Value(id, ty))
                        })
                });
                compared
                    .chain(entered.into_iter().flatten().copied())
                    .map(|subject| Premise::Carrier(subject, Direction::Lower))
            });
        (at != Subject::Zero)
            .then_some(Premise::Carrier(at, Direction::Upper))
            .into_iter()
            .chain(lower)
    }

    /// The values with a comparison path to `target`, and `target` itself.
    fn order_sources(&self, target: Subject) -> Vec<Subject> {
        let mut sources = std::collections::BTreeSet::from([target]);
        let mut pending = vec![target];
        while let Some(at) = pending.pop() {
            let Subject::Value(value, _) = at else {
                continue;
            };
            let mut cursor = BoundFactCursor::default();
            while let Some(fact) = self.bound_facts.next(value, &mut cursor) {
                let Some(edge) = self.order_edge(self.facts[fact].proposition()) else {
                    continue;
                };
                for from in [edge.left.subject, edge.right.subject] {
                    if from != Subject::Zero
                        && !sources.contains(&from)
                        && edge.outgoing(from).any(|(to, ..)| to == at)
                    {
                        sources.insert(from);
                        pending.push(from);
                    }
                }
            }
        }
        sources.remove(&Subject::Zero);
        sources.into_iter().collect()
    }

    fn premise_edge(&self, premise: Premise) -> Option<Edge> {
        match premise {
            Premise::Fact(index) => self.order_edge(self.facts[index].proposition()),
            Premise::Carrier(subject, direction) => Edge::of(&subject.carrier_bound(direction)?),
        }
    }

    /// Bellman-Ford layers retain the strongest difference at each subject.
    /// An unshifted endpoint query only needs weak/strict reachability, so each
    /// subject enters at most two frontiers. Encountering a shifted premise
    /// reopens the same search with exact distances.
    fn order_search(&self, query: Query<'_>) -> Search {
        let ordinary = matches!(query, Query::Unshifted(_));
        let carriers = matches!(
            query,
            Query::WithCarrierBounds(_) | Query::Endpoint { .. } | Query::Contradiction
        );
        let one = BigInt::from_u64(1);
        let mut best = Distances {
            values: self.bounds.like(None),
            zero: None,
        };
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
            Query::Unshifted(edge) | Query::Exact(edge) | Query::WithCarrierBounds(edge) => {
                start_at(edge.left.subject);
                Some((edge.right.subject, Some(edge.required())))
            }
            Query::Endpoint { from, to } => {
                start_at(from);
                Some((to, None))
            }
            Query::Contradiction => {
                // Every positive cycle contains a positive edge. Its source
                // is a sufficient start in that component; the initial zero
                // labels are search bookkeeping and never become premises.
                for id in self
                    .facts
                    .iter()
                    .filter_map(|fact| self.order_edge(fact.proposition())?.positive_start())
                {
                    start_at(id);
                }
                None
            }
        };
        let entered = required
            .as_ref()
            .filter(|_| carriers)
            .map(|(target, _)| self.order_sources(*target));
        let mut reached = frontier.len();
        let mut steps = Vec::new();
        let mut depth = 0;
        let mut endpoint = None;
        while !frontier.is_empty() {
            let mut next = BTreeMap::new();
            depth += 1;
            for (at, label) in frontier {
                let mut cursor = BoundFactCursor::default();
                let facts =
                    std::iter::from_fn(|| self.next_order_fact(at, &mut cursor)).map(Premise::Fact);
                let bounds = carriers
                    .then_some(())
                    .into_iter()
                    .flat_map(|_| self.carrier_premises(at, entered.as_deref()));
                for premise in facts.chain(bounds) {
                    let Some(edge) = self.premise_edge(premise) else {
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
                            premise,
                            reverse,
                            from: at,
                            parent: label.parent,
                        });
                        if let Some((target, minimum)) = &required
                            && id == *target
                        {
                            if let Some(minimum) = minimum {
                                if distance >= *minimum {
                                    return Search::Path(path(&steps, index));
                                }
                            } else {
                                // A stronger finite bound reaches this endpoint along
                                // another path. Leaving it and returning can improve
                                // the distance only if the premises contain a positive
                                // cycle, which the contradiction search checks.
                                endpoint = Some((distance, index));
                                continue;
                            }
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
        match endpoint {
            Some((distance, index)) => Search::Endpoint(distance, path(&steps, index)),
            None => Search::Unreachable,
        }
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

fn cycle(steps: &[Step], index: usize, end: Subject) -> Vec<Step> {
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
