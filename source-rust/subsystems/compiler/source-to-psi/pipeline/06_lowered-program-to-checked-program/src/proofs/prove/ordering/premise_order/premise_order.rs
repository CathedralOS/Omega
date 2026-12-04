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
use std::cell::OnceCell;
use std::collections::BTreeMap;

/// What every order search under one prover reads from its facts. The facts
/// and the checking mode stay fixed for that prover, so each entry is read at
/// most once however many goals search them. Nothing here records a search
/// result or a proof.
#[derive(Default)]
pub(in crate::proofs::prove) struct OrderGraph {
    /// The difference constraint each fact states, by fact index.
    edges: OnceCell<Vec<OnceCell<Option<FactEdge>>>>,
    /// Facts whose constraint leaves a literal.
    literal_sources: OnceCell<Vec<usize>>,
    /// Values that comparisons mention and whose type has a minimum to enter at.
    named: OnceCell<Vec<Subject>>,
    /// A contradiction among the facts and type bounds, when one exists.
    positive_cycle: OnceCell<Option<Vec<Step>>>,
}

struct FactEdge {
    edge: Edge,
    /// `edge.required()`, which every step along the edge adds.
    required: BigInt,
}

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
    /// Keeps `distance` at `subject` when it is stronger than the one there,
    /// and says whether the subject had none. A value outside the namespace
    /// the facts are stated in has no place in the search.
    fn strengthen(&mut self, subject: Subject, distance: &BigInt) -> Option<bool> {
        let best = match subject {
            Subject::Zero => &mut self.zero,
            Subject::Value(id, _) => self.values.get_mut(id)?,
        };
        if best.as_ref().is_some_and(|prior| *prior >= *distance) {
            return None;
        }
        Some(best.replace(distance.clone()).is_none())
    }
}

struct Label {
    distance: BigInt,
    parent: Option<usize>,
    /// Premises on the walk that produced this label.
    length: usize,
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
            .get_or_init(|| self.order_cycle(self.positive_cycle()?).map(Box::new))
            .as_deref()?;
        Some(ex_falso(absurd.clone(), goal))
    }

    fn positive_cycle(&self) -> Option<&[Step]> {
        self.order_graph
            .positive_cycle
            .get_or_init(|| match self.order_search(Query::Contradiction) {
                Search::Cycle(cycle) => Some(cycle),
                _ => None,
            })
            .as_deref()
    }

    /// The values with a chain of facts leading to `target` that stays clear
    /// of zero. Without a contradiction, the strongest path to `target` visits
    /// zero at most once, so it can only leave zero for one of these values.
    fn values_reaching(&self, target: Subject) -> ValueRows<bool> {
        let mut reaching = self.bounds.like(false);
        let mut pending = vec![target];
        while let Some(at) = pending.pop() {
            let Subject::Value(value, _) = at else {
                continue;
            };
            match reaching.get_mut(value) {
                Some(seen) if !*seen => *seen = true,
                _ => continue,
            }
            let mut cursor = BoundFactCursor::default();
            while let Some(index) = self.bound_facts.next(value, &mut cursor) {
                let Some(FactEdge { edge, .. }) = self.fact_edge(index) else {
                    continue;
                };
                if edge.right.subject == at {
                    pending.push(edge.left.subject);
                }
                if edge.relation == Relation::Equal && edge.left.subject == at {
                    pending.push(edge.right.subject);
                }
            }
        }
        reaching
    }

    fn order_edge(&self, proposition: &Proposition) -> Option<Edge> {
        if self.floor_only() && !floor_allows_closed_comparison(proposition) {
            return None;
        }
        Edge::of(proposition)
    }

    fn fact_edge(&self, index: usize) -> Option<&FactEdge> {
        self.order_graph
            .edges
            .get_or_init(|| self.facts.iter().map(|_| OnceCell::new()).collect())[index]
            .get_or_init(|| {
                let edge = self.order_edge(self.facts[index].proposition())?;
                let required = edge.required();
                Some(FactEdge { edge, required })
            })
            .as_ref()
    }

    fn next_order_fact(&self, subject: Subject, cursor: &mut BoundFactCursor) -> Option<usize> {
        if let Subject::Value(value, _) = subject {
            return self.bound_facts.next(value, cursor);
        }
        let facts = self.order_graph.literal_sources.get_or_init(|| {
            (0..self.facts.len())
                .filter_map(|index| {
                    let edge = &self.fact_edge(index)?.edge;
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
    // at its minimum. Only values mentioned by comparisons or by the goal
    // can continue a path to that goal.
    fn carrier_premises(
        &self,
        at: Subject,
        target: Option<Subject>,
    ) -> impl Iterator<Item = Premise> {
        let lower = (at == Subject::Zero)
            .then_some(())
            .into_iter()
            .flat_map(move |()| {
                let named = self.order_graph.named.get_or_init(|| {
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
                        .collect()
                });
                named
                    .iter()
                    .copied()
                    .filter(move |subject| Some(*subject) != target)
                    .chain(target.filter(|subject| *subject != Subject::Zero))
                    .map(|subject| Premise::Carrier(subject, Direction::Lower))
            });
        (at != Subject::Zero)
            .then_some(Premise::Carrier(at, Direction::Upper))
            .into_iter()
            .chain(lower)
    }

    /// Where a type bound leads and the distance it adds.
    fn carrier_step(subject: Subject, direction: Direction) -> Option<(Subject, BigInt)> {
        let distance = Edge::of(&subject.carrier_bound(direction)?)?.required();
        Some(match direction {
            Direction::Lower => (subject, distance),
            Direction::Upper => (Subject::Zero, distance),
        })
    }

    /// Bellman-Ford layers retain the strongest difference at each subject.
    /// An unshifted endpoint query only needs weak/strict reachability, so each
    /// subject enters at most two frontiers. Encountering a shifted premise
    /// reopens the same search with exact distances.
    ///
    /// Type bounds connect zero to every named value, so a stronger label at
    /// zero relabels them all. A search with type bounds therefore expands
    /// zero only when no other subject is waiting. Consistent facts then
    /// expand it once: a later improvement at zero needs a walk from zero
    /// back to zero, which is a positive cycle.
    ///
    /// Every failed goal runs one of these searches, and entering every value
    /// that zero bounds would make each of them read all the facts. When the
    /// facts and type bounds hold no contradiction, zero therefore enters
    /// only the values that lead to the goal. A contradiction among them
    /// keeps the full search, which reports the cycle it reaches.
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
            if best.strengthen(id, &BigInt::zero()).is_some() {
                frontier.insert(
                    id,
                    Label {
                        distance: BigInt::zero(),
                        parent: None,
                        length: 0,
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
                for id in (0..self.facts.len())
                    .filter_map(|index| self.fact_edge(index)?.edge.positive_start())
                {
                    start_at(id);
                }
                None
            }
        };
        let target = required.as_ref().map(|(subject, _)| *subject);
        let reaching = match target {
            Some(target) if carriers && self.positive_cycle().is_none() => {
                Some(self.values_reaching(target))
            }
            _ => None,
        };
        let mut reached = frontier.len();
        let mut steps = Vec::new();
        let mut endpoint = None;
        let mut waiting_zero = None;
        loop {
            if frontier.is_empty() {
                let Some(label) = waiting_zero.take() else {
                    break;
                };
                frontier.insert(Subject::Zero, label);
            }
            let mut next = BTreeMap::new();
            for (at, label) in frontier {
                let mut cursor = BoundFactCursor::default();
                let facts =
                    std::iter::from_fn(|| self.next_order_fact(at, &mut cursor)).map(Premise::Fact);
                let bounds = carriers
                    .then_some(())
                    .into_iter()
                    .flat_map(|()| self.carrier_premises(at, target));
                let leads = |id: Subject| {
                    let (Subject::Zero, Some(reaching), Subject::Value(value, _)) =
                        (at, &reaching, id)
                    else {
                        return true;
                    };
                    reaching.get(value) == Some(&true)
                };
                for premise in facts.chain(bounds) {
                    let bound;
                    let (forward, backward, weight, shifted) = match premise {
                        Premise::Fact(index) => {
                            let Some(FactEdge { edge, required }) = self.fact_edge(index) else {
                                continue;
                            };
                            (
                                (edge.left.subject == at).then_some(edge.right.subject),
                                (edge.relation == Relation::Equal && edge.right.subject == at)
                                    .then_some(edge.left.subject),
                                required,
                                !edge.ordinary(),
                            )
                        }
                        Premise::Carrier(subject, direction) => {
                            if direction == Direction::Lower && !leads(subject) {
                                continue;
                            }
                            let Some((id, distance)) = Self::carrier_step(subject, direction)
                            else {
                                continue;
                            };
                            bound = distance;
                            (Some(id), None, &bound, false)
                        }
                    };
                    let outgoing = forward
                        .map(|id| (id, false))
                        .into_iter()
                        .chain(backward.map(|id| (id, true)));
                    for (id, reverse) in outgoing {
                        if ordinary && shifted {
                            return Search::NeedsOffsets;
                        }
                        if !leads(id) {
                            continue;
                        }
                        let mut distance = if reverse {
                            label.distance.sub(weight)
                        } else {
                            label.distance.add(weight)
                        };
                        if ordinary && distance > one {
                            distance = one.clone();
                        }
                        let Some(first) = best.strengthen(id, &distance) else {
                            continue;
                        };
                        reached += usize::from(first);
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
                        let length = label.length + 1;
                        if !ordinary && length >= reached {
                            return Search::Cycle(cycle(&steps, index, id));
                        }
                        let stronger = Label {
                            distance,
                            parent: Some(index),
                            length,
                        };
                        if carriers && id == Subject::Zero {
                            waiting_zero = Some(stronger);
                        } else {
                            next.insert(id, stronger);
                        }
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
