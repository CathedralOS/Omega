//! Transitivity between integer values whose carriers can differ. A premise
//! bounds the difference between its two subjects. Search these bounds first,
//! then construct a proof evidence record for the selected facts.
mod counterexample;
mod offset;
mod proof_evidence;

pub(in crate::proofs::prove) use counterexample::floor_allows_closed_comparison;
pub(crate) use counterexample::{CounterexampleSubject, OrderCounterexample};

use super::super::Direction;
use super::super::{IntegerMathTerm, ProofNode, Proposition, Prover, ex_falso};
use crate::known::ValueRows;
use bignum::BigInt;
use offset::{Edge, Relation, Subject};
use semantic_vocabulary::{IntegerValue, ScalarTerm, ScalarType};
use std::cmp::Ordering;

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

    /// Direct edge weight for `subject <= max(ty)` (`subject -> Zero`, weight `-max(ty)`).
    fn carrier_upper_weight(self) -> Option<Weight> {
        let Self::Value(_, ty) = self else {
            return None;
        };
        if let Some(max) = ty.maximum_value() {
            match max {
                IntegerValue::Unsigned(v) => {
                    if let Ok(signed) = i128::try_from(v)
                        && let Some(neg) = signed.checked_neg()
                    {
                        return Some(Weight::Small(neg));
                    }
                }
                IntegerValue::Signed(v) => {
                    if let Some(neg) = v.checked_neg() {
                        return Some(Weight::Small(neg));
                    }
                }
            }
        }
        Some(Weight::from_big(ty.maximum_big()?.negate()))
    }

    /// Direct edge weight for `min(ty) <= subject` (`Zero -> subject`, weight `+min(ty)`).
    fn carrier_lower_weight(self) -> Option<Weight> {
        let Self::Value(_, ty) = self else {
            return None;
        };
        if let Some(min) = ty.minimum_value() {
            match min {
                IntegerValue::Unsigned(v) => {
                    if let Ok(signed) = i128::try_from(v) {
                        return Some(Weight::Small(signed));
                    }
                }
                IntegerValue::Signed(v) => return Some(Weight::Small(v)),
            }
        }
        Some(Weight::from_big(ty.minimum_big()?))
    }
}

/// Inline 128-bit difference weight with `BigInt` fallback for wider integers.
#[derive(Clone, PartialEq, Eq)]
enum Weight {
    Small(i128),
    Big(BigInt),
}

impl Weight {
    const ZERO: Self = Self::Small(0);
    const ONE: Self = Self::Small(1);

    fn from_big(value: BigInt) -> Self {
        match value.to_i128() {
            Some(small) => Self::Small(small),
            None => Self::Big(value),
        }
    }

    fn to_big(&self) -> BigInt {
        match self {
            Self::Small(v) => BigInt::from_i128(*v),
            Self::Big(b) => b.clone(),
        }
    }

    fn add(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => match a.checked_add(*b) {
                Some(sum) => Self::Small(sum),
                None => Self::from_big(BigInt::from_i128(*a).add(&BigInt::from_i128(*b))),
            },
            _ => Self::from_big(self.to_big().add(&other.to_big())),
        }
    }

    fn negate(&self) -> Self {
        match self {
            Self::Small(v) => match v.checked_neg() {
                Some(neg) => Self::Small(neg),
                None => Self::Big(BigInt::from_i128(*v).negate()),
            },
            Self::Big(b) => Self::from_big(b.negate()),
        }
    }
}

impl PartialOrd for Weight {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Weight {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a.cmp(b),
            _ => self.to_big().cmp(&other.to_big()),
        }
    }
}

#[derive(Clone, Copy)]
struct Step {
    premise: Premise,
    reverse: bool,
    from: Subject,
    parent: Option<usize>,
}

#[derive(Clone)]
struct DirEdge {
    neighbor: Subject,
    weight: Weight,
    fact_index: usize,
    reverse: bool,
    ordinary: bool,
}

/// Pre-parsed difference-constraint adjacency lists built lazily once per
/// `Prover`. Avoids re-parsing `Edge::of` and `ScalarTerm::operands` on every
/// Bellman-Ford visit, and supports meet-at-zero queries without fanning out
/// from `Subject::Zero` into unrelated values.
pub(in crate::proofs::prove) struct OrderGraph {
    outgoing: ValueRows<Vec<DirEdge>>,
    incoming: ValueRows<Vec<DirEdge>>,
    zero_outgoing: Vec<DirEdge>,
    positive_starts: Vec<Subject>,
    active_subjects: Vec<Subject>,
}

impl OrderGraph {
    fn outgoing(&self, subject: Subject) -> &[DirEdge] {
        match subject {
            Subject::Value(id, _) => self.outgoing.get(id).map_or(&[], Vec::as_slice),
            Subject::Zero => &self.zero_outgoing,
        }
    }

    fn incoming(&self, subject: Subject) -> &[DirEdge] {
        match subject {
            Subject::Value(id, _) => self.incoming.get(id).map_or(&[], Vec::as_slice),
            Subject::Zero => &[],
        }
    }
}

/// Compact distance map for point-to-point searches that typically visit only
/// a handful of subjects, avoiding a full `ValueRows` allocation per query.
struct SmallDistances {
    entries: Vec<(Subject, Weight)>,
    sorted: bool,
}

impl SmallDistances {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            sorted: false,
        }
    }

    /// Returns `(was_new, improved)` and updates the stored distance when `dist`
    /// strictly beats any prior distance for `subject`.
    fn relax(&mut self, subject: Subject, dist: &Weight) -> (bool, bool) {
        if self.sorted {
            match self
                .entries
                .binary_search_by_key(&subject, |(existing, _)| *existing)
            {
                Ok(index) => {
                    let prior = &mut self.entries[index].1;
                    if *prior >= *dist {
                        return (false, false);
                    }
                    *prior = dist.clone();
                    return (false, true);
                }
                Err(index) => {
                    self.entries.insert(index, (subject, dist.clone()));
                    return (true, true);
                }
            }
        }
        for (existing, prior) in &mut self.entries {
            if *existing == subject {
                if *prior >= *dist {
                    return (false, false);
                }
                *prior = dist.clone();
                return (false, true);
            }
        }
        self.entries.push((subject, dist.clone()));
        if self.entries.len() > 32 {
            self.entries.sort_unstable_by_key(|(existing, _)| *existing);
            self.sorted = true;
        }
        (true, true)
    }
}

struct Distances<T = Weight> {
    values: ValueRows<Option<T>>,
    zero: Option<T>,
}

impl<T: Clone> Distances<T> {
    fn get_mut(&mut self, subject: Subject) -> Option<&mut Option<T>> {
        match subject {
            Subject::Zero => Some(&mut self.zero),
            Subject::Value(id, _) => self.values.get_mut(id),
        }
    }
}

struct Label {
    distance: Weight,
    parent: Option<usize>,
}

enum ForwardOutcome {
    Hit(Vec<Step>),
    Cycle(Vec<Step>),
    NeedsOffsets,
    Done { zero: Option<(Weight, Vec<Step>)> },
}

enum BackwardOutcome {
    Cycle(Vec<Step>),
    Done { zero: Option<(Weight, Vec<Step>)> },
}

enum Search {
    Path(Vec<Step>),
    Cycle(Vec<Step>),
    Unreachable,
}

impl Prover<'_> {
    fn order_graph(&self) -> &OrderGraph {
        self.order_graph.get_or_init(|| self.build_order_graph())
    }

    fn build_order_graph(&self) -> OrderGraph {
        let mut outgoing = self.definitions.like(Vec::new());
        let mut incoming = self.definitions.like(Vec::new());
        let mut zero_outgoing = Vec::new();
        let mut positive_starts = Vec::new();

        for (index, fact) in self.facts.iter().enumerate() {
            let prop = fact.proposition();
            if !matches!(
                prop,
                Proposition::Equal(..)
                    | Proposition::LessThan(..)
                    | Proposition::LessOrEqual(..)
                    | Proposition::IntegerMathEqual(..)
                    | Proposition::IntegerMathLessThan(..)
                    | Proposition::IntegerMathLessOrEqual(..)
            ) {
                continue;
            }
            let Some(edge) = self.order_edge(prop) else {
                continue;
            };
            let ordinary = edge.ordinary();
            let req = Weight::from_big(edge.required());
            if let Some(start) = edge.positive_start() {
                positive_starts.push(start);
            }
            let fwd = DirEdge {
                neighbor: edge.right.subject,
                weight: req.clone(),
                fact_index: index,
                reverse: false,
                ordinary,
            };
            match edge.left.subject {
                Subject::Value(id, _) => {
                    if let Some(list) = outgoing.get_mut(id) {
                        list.push(fwd);
                    }
                }
                Subject::Zero => zero_outgoing.push(fwd),
            }
            if let Subject::Value(id, _) = edge.right.subject
                && let Some(list) = incoming.get_mut(id)
            {
                list.push(DirEdge {
                    neighbor: edge.left.subject,
                    weight: req.clone(),
                    fact_index: index,
                    reverse: false,
                    ordinary,
                });
            }
            if edge.relation == Relation::Equal {
                let neg = req.negate();
                let bwd = DirEdge {
                    neighbor: edge.left.subject,
                    weight: neg.clone(),
                    fact_index: index,
                    reverse: true,
                    ordinary,
                };
                match edge.right.subject {
                    Subject::Value(id, _) => {
                        if let Some(list) = outgoing.get_mut(id) {
                            list.push(bwd);
                        }
                    }
                    Subject::Zero => zero_outgoing.push(bwd),
                }
                if let Subject::Value(id, _) = edge.left.subject
                    && let Some(list) = incoming.get_mut(id)
                {
                    list.push(DirEdge {
                        neighbor: edge.right.subject,
                        weight: neg,
                        fact_index: index,
                        reverse: true,
                        ordinary,
                    });
                }
            }
        }

        let active_subjects = self
            .bound_facts
            .by_value
            .members()
            .filter_map(|(id, facts)| {
                if facts.is_empty() {
                    return None;
                }
                let ty = self.values.scalar_type(id)?.as_integer()?;
                ty.is_computational().then_some(Subject::Value(id, ty))
            })
            .collect();

        OrderGraph {
            outgoing,
            incoming,
            zero_outgoing,
            positive_starts,
            active_subjects,
        }
    }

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
        let result = self.meet_at_zero_search(&edge, false);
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
        let result = self.meet_at_zero_search(&edge, true);
        self.order_proof(goal, result)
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
        let graph = self.order_graph();
        let (distance, selected) = match direction {
            Direction::Upper => match forward_search(graph, subject, None, false, true) {
                ForwardOutcome::Done { zero: Some(pair) } => pair,
                _ => return None,
            },
            Direction::Lower => match backward_search(graph, subject, true) {
                BackwardOutcome::Done { zero: Some(pair) } => pair,
                _ => return None,
            },
        };
        let endpoint = match direction {
            Direction::Lower => distance.to_big(),
            Direction::Upper => distance.to_big().negate(),
        };
        let literal = ScalarTerm::integer_literal(ty, endpoint.clone()).ok()?;
        let goal = match direction {
            Direction::Lower => Proposition::LessOrEqual(literal, term.clone()),
            Direction::Upper => Proposition::LessOrEqual(term.clone(), literal),
        };
        Some((endpoint, self.order_proof_evidence(&goal, &selected)?))
    }

    fn order_proof(&self, goal: &Proposition, result: Search) -> Option<ProofNode> {
        match result {
            Search::Path(path) => self.order_proof_evidence(goal, &path),
            Search::Cycle(cycle) => self
                .order_cycle(&cycle)
                .map(|absurd| ex_falso(absurd, goal)),
            Search::Unreachable => None,
        }
    }

    pub(in crate::proofs::prove) fn inconsistent_orders(
        &self,
        goal: &Proposition,
    ) -> Option<ProofNode> {
        let absurd = self
            .order_contradiction
            .get_or_init(|| {
                let Search::Cycle(cycle) = self.contradiction_search() else {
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

    /// Find a path `left ~> right` with weight `>= required` without ever
    /// expanding outgoing edges from `Subject::Zero`:
    /// - Direct paths avoiding `Zero` are found by forward search from `left`.
    /// - Any simple path through `Zero` splits into `(left ~> Zero)` (from the
    ///   forward search) plus `(Zero ~> right)` (from a backward search from
    ///   `right`).
    fn meet_at_zero_search(&self, edge: &Edge, with_carriers: bool) -> Search {
        let from = edge.left.subject;
        let to = edge.right.subject;
        let required = Weight::from_big(edge.required());
        let graph = self.order_graph();

        match (from, to) {
            (Subject::Zero, Subject::Zero) => Search::Unreachable,
            (Subject::Zero, target) => match backward_search(graph, target, with_carriers) {
                BackwardOutcome::Cycle(c) => Search::Cycle(c),
                BackwardOutcome::Done {
                    zero: Some((dist, p)),
                } if dist >= required => Search::Path(p),
                BackwardOutcome::Done { .. } => Search::Unreachable,
            },
            (start, Subject::Zero) => {
                match forward_search(
                    graph,
                    start,
                    Some((Subject::Zero, &required)),
                    false,
                    with_carriers,
                ) {
                    ForwardOutcome::Hit(p) => Search::Path(p),
                    ForwardOutcome::Cycle(c) => Search::Cycle(c),
                    ForwardOutcome::Done {
                        zero: Some((dist, p)),
                    } if dist >= required => Search::Path(p),
                    ForwardOutcome::NeedsOffsets | ForwardOutcome::Done { .. } => {
                        Search::Unreachable
                    }
                }
            }
            (start, target) => {
                let ordinary_first = !with_carriers && edge.ordinary();
                let mut outcome = forward_search(
                    graph,
                    start,
                    Some((target, &required)),
                    ordinary_first,
                    with_carriers,
                );
                if matches!(outcome, ForwardOutcome::NeedsOffsets) {
                    outcome = forward_search(
                        graph,
                        start,
                        Some((target, &required)),
                        false,
                        with_carriers,
                    );
                }
                match outcome {
                    ForwardOutcome::Hit(p) => Search::Path(p),
                    ForwardOutcome::Cycle(c) => Search::Cycle(c),
                    ForwardOutcome::Done {
                        zero: Some((w1, mut p1)),
                    } => match backward_search(graph, target, with_carriers) {
                        BackwardOutcome::Cycle(c) => Search::Cycle(c),
                        BackwardOutcome::Done {
                            zero: Some((w2, p2)),
                        } if w1.add(&w2) >= required => {
                            p1.extend(p2);
                            Search::Path(p1)
                        }
                        BackwardOutcome::Done { .. } => Search::Unreachable,
                    },
                    ForwardOutcome::NeedsOffsets | ForwardOutcome::Done { zero: None } => {
                        Search::Unreachable
                    }
                }
            }
        }
    }

    /// Bellman-Ford contradiction search over all positive-edge starts,
    /// including `Subject::Zero` and carrier bounds. Cached per `Prover` in
    /// `order_contradiction`.
    fn contradiction_search(&self) -> Search {
        let graph = self.order_graph();
        if graph.positive_starts.is_empty() {
            return Search::Unreachable;
        }
        let mut best = Distances {
            values: self.definitions.like(None),
            zero: None,
        };
        let mut frontier: Vec<(Subject, Label)> = Vec::new();
        for &id in &graph.positive_starts {
            if let Some(distance) = best.get_mut(id)
                && distance.is_none()
            {
                *distance = Some(Weight::ZERO);
                frontier.push((
                    id,
                    Label {
                        distance: Weight::ZERO,
                        parent: None,
                    },
                ));
            }
        }
        let mut reached = frontier.len();
        let mut steps = Vec::new();
        let mut depth = 0;
        let mut next: Vec<(Subject, Label)> = Vec::new();
        let mut next_slot = Distances {
            values: self.definitions.like(None),
            zero: None,
        };
        while !frontier.is_empty() {
            next.clear();
            depth += 1;
            let push_next = |next: &mut Vec<(Subject, Label)>,
                             next_slot: &mut Distances<usize>,
                             subject: Subject,
                             label: Label| {
                if let Some(slot) = next_slot.get_mut(subject) {
                    if let Some(idx) = *slot {
                        next[idx].1 = label;
                    } else {
                        *slot = Some(next.len());
                        next.push((subject, label));
                    }
                }
            };
            for (at, label) in frontier.drain(..) {
                for edge in graph.outgoing(at) {
                    let distance = label.distance.add(&edge.weight);
                    let Some(bound) = best.get_mut(edge.neighbor) else {
                        continue;
                    };
                    if bound.as_ref().is_some_and(|prior| *prior >= distance) {
                        continue;
                    }
                    reached += usize::from(bound.is_none());
                    *bound = Some(distance.clone());
                    let index = steps.len();
                    steps.push(Step {
                        premise: Premise::Fact(edge.fact_index),
                        reverse: edge.reverse,
                        from: at,
                        parent: label.parent,
                    });
                    if depth >= reached {
                        return Search::Cycle(cycle(&steps, index, edge.neighbor));
                    }
                    push_next(
                        &mut next,
                        &mut next_slot,
                        edge.neighbor,
                        Label {
                            distance,
                            parent: Some(index),
                        },
                    );
                }
                if at == Subject::Zero {
                    for &subject in &graph.active_subjects {
                        let Some(weight) = subject.carrier_lower_weight() else {
                            continue;
                        };
                        let distance = label.distance.add(&weight);
                        let Some(bound) = best.get_mut(subject) else {
                            continue;
                        };
                        if bound.as_ref().is_some_and(|prior| *prior >= distance) {
                            continue;
                        }
                        reached += usize::from(bound.is_none());
                        *bound = Some(distance.clone());
                        let index = steps.len();
                        steps.push(Step {
                            premise: Premise::Carrier(subject, Direction::Lower),
                            reverse: false,
                            from: Subject::Zero,
                            parent: label.parent,
                        });
                        if depth >= reached {
                            return Search::Cycle(cycle(&steps, index, subject));
                        }
                        push_next(
                            &mut next,
                            &mut next_slot,
                            subject,
                            Label {
                                distance,
                                parent: Some(index),
                            },
                        );
                    }
                } else if let Some(weight) = at.carrier_upper_weight() {
                    let distance = label.distance.add(&weight);
                    let Some(bound) = best.get_mut(Subject::Zero) else {
                        continue;
                    };
                    if !bound.as_ref().is_some_and(|prior| *prior >= distance) {
                        reached += usize::from(bound.is_none());
                        *bound = Some(distance.clone());
                        let index = steps.len();
                        steps.push(Step {
                            premise: Premise::Carrier(at, Direction::Upper),
                            reverse: false,
                            from: at,
                            parent: label.parent,
                        });
                        if depth >= reached {
                            return Search::Cycle(cycle(&steps, index, Subject::Zero));
                        }
                        push_next(
                            &mut next,
                            &mut next_slot,
                            Subject::Zero,
                            Label {
                                distance,
                                parent: Some(index),
                            },
                        );
                    }
                }
            }
            for &(subject, _) in &next {
                if let Some(slot) = next_slot.get_mut(subject) {
                    *slot = None;
                }
            }
            std::mem::swap(&mut frontier, &mut next);
        }
        Search::Unreachable
    }
}

/// Forward Bellman-Ford from `start != Zero` that never expands `Subject::Zero`.
fn forward_search(
    graph: &OrderGraph,
    start: Subject,
    target: Option<(Subject, &Weight)>,
    ordinary_only: bool,
    with_carriers: bool,
) -> ForwardOutcome {
    if !with_carriers && graph.outgoing(start).is_empty() {
        return ForwardOutcome::Done { zero: None };
    }
    let mut best = SmallDistances::new();
    best.relax(start, &Weight::ZERO);
    let mut frontier = vec![(
        start,
        Label {
            distance: Weight::ZERO,
            parent: None,
        },
    )];
    let mut next: Vec<(Subject, Label)> = Vec::new();
    let mut reached = 1usize;
    let mut steps = Vec::new();
    let mut depth = 0usize;
    let mut zero_best: Option<(Weight, usize)> = None;

    while !frontier.is_empty() {
        next.clear();
        depth += 1;
        for (at, label) in frontier.drain(..) {
            if at == Subject::Zero {
                continue;
            }
            for edge in graph.outgoing(at) {
                if ordinary_only && !edge.ordinary {
                    return ForwardOutcome::NeedsOffsets;
                }
                let mut distance = label.distance.add(&edge.weight);
                if ordinary_only && distance > Weight::ONE {
                    distance = Weight::ONE;
                }
                let (was_new, improved) = best.relax(edge.neighbor, &distance);
                if !improved {
                    continue;
                }
                reached += usize::from(was_new);
                let index = steps.len();
                steps.push(Step {
                    premise: Premise::Fact(edge.fact_index),
                    reverse: edge.reverse,
                    from: at,
                    parent: label.parent,
                });
                if let Some((goal_target, minimum)) = target
                    && edge.neighbor == goal_target
                    && distance >= *minimum
                {
                    return ForwardOutcome::Hit(path(&steps, index));
                }
                if edge.neighbor == Subject::Zero {
                    zero_best = Some((distance, index));
                    continue;
                }
                if !ordinary_only && depth >= reached {
                    return ForwardOutcome::Cycle(cycle(&steps, index, edge.neighbor));
                }
                insert_frontier(&mut next, edge.neighbor, distance, Some(index));
            }
            if with_carriers && let Some(weight) = at.carrier_upper_weight() {
                let distance = label.distance.add(&weight);
                let (was_new, improved) = best.relax(Subject::Zero, &distance);
                if improved {
                    reached += usize::from(was_new);
                    let index = steps.len();
                    steps.push(Step {
                        premise: Premise::Carrier(at, Direction::Upper),
                        reverse: false,
                        from: at,
                        parent: label.parent,
                    });
                    if let Some((Subject::Zero, minimum)) = target
                        && distance >= *minimum
                    {
                        return ForwardOutcome::Hit(path(&steps, index));
                    }
                    zero_best = Some((distance, index));
                }
            }
        }
        std::mem::swap(&mut frontier, &mut next);
    }

    ForwardOutcome::Done {
        zero: zero_best.map(|(dist, idx)| (dist, path(&steps, idx))),
    }
}

/// Backward Bellman-Ford from `target != Zero` to `Subject::Zero` using
/// `graph.incoming`, never expanding `Subject::Zero`.
fn backward_search(graph: &OrderGraph, target: Subject, with_carriers: bool) -> BackwardOutcome {
    if !with_carriers && graph.incoming(target).is_empty() {
        return BackwardOutcome::Done { zero: None };
    }
    let mut best = SmallDistances::new();
    best.relax(target, &Weight::ZERO);
    let mut frontier = vec![(
        target,
        Label {
            distance: Weight::ZERO,
            parent: None,
        },
    )];
    let mut next: Vec<(Subject, Label)> = Vec::new();
    let mut reached = 1usize;
    let mut steps = Vec::new();
    let mut depth = 0usize;
    let mut zero_best: Option<(Weight, usize)> = None;

    while !frontier.is_empty() {
        next.clear();
        depth += 1;
        for (at, label) in frontier.drain(..) {
            if at == Subject::Zero {
                continue;
            }
            for edge in graph.incoming(at) {
                let distance = label.distance.add(&edge.weight);
                let (was_new, improved) = best.relax(edge.neighbor, &distance);
                if !improved {
                    continue;
                }
                reached += usize::from(was_new);
                let index = steps.len();
                steps.push(Step {
                    premise: Premise::Fact(edge.fact_index),
                    reverse: edge.reverse,
                    from: edge.neighbor,
                    parent: label.parent,
                });
                if edge.neighbor == Subject::Zero {
                    zero_best = Some((distance, index));
                    continue;
                }
                if depth >= reached {
                    return BackwardOutcome::Cycle(cycle_backward(&steps, index, target));
                }
                insert_frontier(&mut next, edge.neighbor, distance, Some(index));
            }
            if with_carriers && let Some(weight) = at.carrier_lower_weight() {
                let distance = label.distance.add(&weight);
                let (was_new, improved) = best.relax(Subject::Zero, &distance);
                if improved {
                    reached += usize::from(was_new);
                    let index = steps.len();
                    steps.push(Step {
                        premise: Premise::Carrier(at, Direction::Lower),
                        reverse: false,
                        from: Subject::Zero,
                        parent: label.parent,
                    });
                    zero_best = Some((distance, index));
                }
            }
        }
        std::mem::swap(&mut frontier, &mut next);
    }

    BackwardOutcome::Done {
        zero: zero_best.map(|(dist, idx)| (dist, backward_path(&steps, idx))),
    }
}

fn insert_frontier(
    next: &mut Vec<(Subject, Label)>,
    subject: Subject,
    distance: Weight,
    parent: Option<usize>,
) {
    for (existing, label) in next.iter_mut() {
        if *existing == subject {
            label.distance = distance;
            label.parent = parent;
            return;
        }
    }
    next.push((subject, Label { distance, parent }));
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

fn backward_path(steps: &[Step], mut index: usize) -> Vec<Step> {
    let mut selected = Vec::new();
    loop {
        let step = steps[index];
        selected.push(step);
        let Some(parent) = step.parent else {
            break;
        };
        index = parent;
    }
    selected
}

fn cycle(steps: &[Step], index: usize, end: Subject) -> Vec<Step> {
    let selected = path(steps, index);
    let mut positions: Vec<(Subject, usize)> = Vec::with_capacity(selected.len() + 1);
    for (position, value) in selected
        .iter()
        .map(|step| step.from)
        .chain([end])
        .enumerate()
    {
        if let Some(&(_, begin)) = positions.iter().find(|&&(subject, _)| subject == value) {
            return selected[begin..position].to_vec();
        }
        positions.push((value, position));
    }
    unreachable!("a walk with at least as many edges as reached subjects repeats a subject")
}

fn cycle_backward(steps: &[Step], index: usize, end: Subject) -> Vec<Step> {
    let selected = backward_path(steps, index);
    let mut positions: Vec<(Subject, usize)> = Vec::with_capacity(selected.len() + 1);
    for (position, value) in selected
        .iter()
        .map(|step| step.from)
        .chain([end])
        .enumerate()
    {
        if let Some(&(_, begin)) = positions.iter().find(|&&(subject, _)| subject == value) {
            return selected[begin..position].to_vec();
        }
        positions.push((value, position));
    }
    unreachable!(
        "a backward walk with at least as many edges as reached subjects repeats a subject"
    )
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
