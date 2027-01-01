// Difference-constraint order search across fixed integer values whose
// carriers can differ. We parse each order or equality fact once into an edge
// `left + weight <= right` (with `Subject::Zero` standing for mathematical 0 so
// literal bounds become edges to/from zero) and store both outgoing and
// incoming adjacency lists in flat CSR tables (`OrderGraph`), built lazily per
// `Prover`. Point-to-point queries run meet-at-zero Bellman-Ford: forward from
// `left` without ever expanding `Zero`, and (only if `left` reaches `Zero`)
// backward from `right` to `Zero`. This prevents literal bounds from fanning
// out from `Zero` into unrelated values. Only the winning path or positive
// cycle is expanded into kernel proof evidence (`proof_evidence.rs`).
//
// Scope boundary: every edge must relate at most two unit-coefficient integer
// subjects plus a constant offset (`offset.rs`). Multi-variable linear
// combinations and non-unit products belong in `arithmetic::linear`; failed
// order goals that need a concrete violating assignment are handled by
// `counterexample.rs`.
//
// Provenance: `DirEdgeCsr` backports the flat `out_offsets`/`out_edges` and
// `in_offsets`/`in_edges` layout from `proofs/ordering/premise_order.omg`,
// eliminating per-value heap `Vec<DirEdge>` allocations. Unit and integration
// tests live in `tests.rs` and the inline `csr_tests` module at the bottom.
mod counterexample;
mod offset;
mod proof_evidence;

pub(in crate::proofs::prove) use counterexample::floor_allows_closed_comparison;
pub(crate) use counterexample::{CounterexampleSubject, OrderCounterexample};

use super::super::Direction;
use super::super::{IntegerMathTerm, ProofNode, Proposition, Prover, ex_falso};
use crate::known::{ValueFamily, ValueRows};
use bignum::BigInt;
use offset::{Edge, Relation, Subject};
use semantic_vocabulary::{IntegerValue, ScalarTerm, ScalarType, ValueId};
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
                IntegerValue::Unsigned(unsigned) => {
                    if let Ok(signed) = i128::try_from(unsigned)
                        && let Some(neg) = signed.checked_neg()
                    {
                        return Some(Weight::Small(neg));
                    }
                }
                IntegerValue::Signed(signed) => {
                    if let Some(neg) = signed.checked_neg() {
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
                IntegerValue::Unsigned(unsigned) => {
                    if let Ok(signed) = i128::try_from(unsigned) {
                        return Some(Weight::Small(signed));
                    }
                }
                IntegerValue::Signed(signed) => return Some(Weight::Small(signed)),
            }
        }
        Some(Weight::from_big(ty.minimum_big()?))
    }
}

// Inline 128-bit difference weight with `BigInt` fallback for wider integers so
// ordinary fixed-width offsets avoid heap allocation during relaxation.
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
            Self::Small(small) => BigInt::from_i128(*small),
            Self::Big(big) => big.clone(),
        }
    }

    fn add(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Small(left_small), Self::Small(right_small)) => {
                match left_small.checked_add(*right_small) {
                    Some(sum) => Self::Small(sum),
                    None => Self::from_big(
                        BigInt::from_i128(*left_small).add(&BigInt::from_i128(*right_small)),
                    ),
                }
            }
            _ => Self::from_big(self.to_big().add(&other.to_big())),
        }
    }

    fn negate(&self) -> Self {
        match self {
            Self::Small(small) => match small.checked_neg() {
                Some(neg) => Self::Small(neg),
                None => Self::Big(BigInt::from_i128(*small).negate()),
            },
            Self::Big(big) => Self::from_big(big.negate()),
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
            (Self::Small(left_small), Self::Small(right_small)) => left_small.cmp(right_small),
            _ => self.to_big().cmp(&other.to_big()),
        }
    }
}

#[derive(Clone, Copy)]
struct Step {
    premise: Premise, // Either a `Prover::facts` index or an implicit carrier bound.
    reverse: bool,    // True when traversing an equality fact from right to left.
    from: Subject,    // Source subject of this directed step.
    parent: Option<usize>, // Previous step index in the search arena (`None` at the start).
}

#[derive(Clone)]
struct DirEdge {
    neighbor: Subject, // Opposite endpoint in the traversal direction (`outgoing` or `incoming`).
    weight: Weight,    // Minimum `neighbor - subject` shift enforced by this edge.
    fact_index: usize, // Index into `Prover::facts`.
    reverse: bool,     // True for the backward half of an `Equal` fact.
    ordinary: bool, // True when both endpoints have zero offset (eligible for unit-capped fast path).
}

// Flat two-pass CSR adjacency list keyed by `ValueFamily` slot, with a rare
// sorted overflow CSR for values outside the dense family slots.
struct DirEdgeCsr {
    offsets: Vec<u32>, // Row offsets (`family.len() + 1`) into `edges`; empty when no member edges exist.
    edges: Vec<DirEdge>, // Packed edges for dense `ValueFamily` members in insertion order.
    overflow_keys: Vec<ValueId>, // Sorted unique `ValueId`s that fell outside dense family slots.
    overflow_offsets: Vec<u32>, // Row offsets (`overflow_keys.len() + 1`) into `overflow_edges`.
    overflow_edges: Vec<DirEdge>, // Packed edges for `overflow_keys`, preserving authored order per key.
}

impl DirEdgeCsr {
    fn pack_overflow_edges(
        mut overflow_raw: Vec<(ValueId, DirEdge)>,
    ) -> (Vec<ValueId>, Vec<u32>, Vec<DirEdge>) {
        if overflow_raw.is_empty() {
            return (Vec::new(), Vec::new(), Vec::new());
        }
        // Stable sort by `ValueId` preserves authored edge order within each value bucket.
        overflow_raw.sort_by_key(|(value, _)| *value);
        let mut overflow_keys = Vec::new();
        let mut overflow_offsets = Vec::new();
        let mut overflow_edges = Vec::with_capacity(overflow_raw.len());
        overflow_offsets.push(0u32);
        for (value, edge) in overflow_raw {
            if overflow_keys.last() != Some(&value) {
                if !overflow_keys.is_empty() {
                    overflow_offsets.push(overflow_edges.len() as u32);
                }
                overflow_keys.push(value);
            }
            overflow_edges.push(edge);
        }
        overflow_offsets.push(overflow_edges.len() as u32);
        (overflow_keys, overflow_offsets, overflow_edges)
    }

    fn from_member_edges(
        member_count: usize,
        raw: Vec<(usize, DirEdge)>,
        overflow_raw: Vec<(ValueId, DirEdge)>,
    ) -> Self {
        let (overflow_keys, overflow_offsets, overflow_edges) =
            Self::pack_overflow_edges(overflow_raw);
        if raw.is_empty() {
            return Self {
                offsets: Vec::new(),
                edges: Vec::new(),
                overflow_keys,
                overflow_offsets,
                overflow_edges,
            };
        }
        let mut offsets = vec![0u32; member_count + 1];
        for &(slot, _) in &raw {
            offsets[slot + 1] += 1;
        }
        for slot in 0..member_count {
            offsets[slot + 1] += offsets[slot];
        }
        let total = offsets[member_count] as usize;
        let placeholder = DirEdge {
            neighbor: Subject::Zero,
            weight: Weight::ZERO,
            fact_index: 0,
            reverse: false,
            ordinary: false,
        };
        let mut edges = vec![placeholder; total];
        for (slot, edge) in raw {
            let write_pos = offsets[slot] as usize;
            edges[write_pos] = edge;
            offsets[slot] = (write_pos + 1) as u32;
        }
        offsets.copy_within(0..member_count, 1);
        offsets[0] = 0;
        Self {
            offsets,
            edges,
            overflow_keys,
            overflow_offsets,
            overflow_edges,
        }
    }

    fn get(&self, family: &ValueFamily, value: ValueId) -> &[DirEdge] {
        if let Some(slot) = family.index(value) {
            if self.offsets.is_empty() {
                return &[];
            }
            let start = self.offsets[slot] as usize;
            let end = self.offsets[slot + 1] as usize;
            return &self.edges[start..end];
        }
        if self.overflow_keys.is_empty() || !family.contains_in_namespace(value) {
            return &[];
        }
        self.overflow_keys
            .binary_search(&value)
            .ok()
            .map(|key_index| {
                let start = self.overflow_offsets[key_index] as usize;
                let end = self.overflow_offsets[key_index + 1] as usize;
                &self.overflow_edges[start..end]
            })
            .unwrap_or(&[])
    }
}

// Pre-parsed difference-constraint adjacency lists built lazily once per
// `Prover`, avoiding repeated `Edge::of` parsing on every Bellman-Ford visit
// and enabling meet-at-zero queries without fanning out from `Subject::Zero`.
pub(in crate::proofs::prove) struct OrderGraph {
    family: ValueFamily,  // Dense value-ID index shared with `Prover::definitions`.
    outgoing: DirEdgeCsr, // Forward edges `u -> v` for `Subject::Value`.
    incoming: DirEdgeCsr, // Reverse edges `v -> u` for backward meet-at-zero search.
    zero_outgoing: Vec<DirEdge>, // Edges leaving `Subject::Zero` (used only by contradiction search).
    positive_starts: Vec<Subject>, // Subjects with at least one positive-weight outgoing edge (cycle seeds).
    active_subjects: Vec<Subject>, // Computational integer values present in `BoundFacts` (carrier-bound seeds).
}

impl OrderGraph {
    fn outgoing(&self, subject: Subject) -> &[DirEdge] {
        match subject {
            Subject::Value(id, _) => self.outgoing.get(&self.family, id),
            Subject::Zero => &self.zero_outgoing,
        }
    }

    fn incoming(&self, subject: Subject) -> &[DirEdge] {
        match subject {
            Subject::Value(id, _) => self.incoming.get(&self.family, id),
            Subject::Zero => &[],
        }
    }
}

/// Compact distance map for point-to-point searches that typically visit only
/// a handful of subjects, keeping up to 8 entries inline on the stack without
/// heap allocation and spilling into an O(1) open-addressed table past 8.
const INLINE_DISTANCE_LIMIT: usize = 8;

fn subject_distance_hash(subject: Subject) -> usize {
    let raw = match subject {
        Subject::Zero => 0u64,
        Subject::Value(id, _) => id.get(),
    };
    let low_bits = raw & 4_294_967_295u64;
    let high_bits = raw >> 32;
    let mut mixed = raw ^ (low_bits << 17) ^ (high_bits << 23);
    mixed ^= mixed >> 33;
    mixed ^= mixed >> 16;
    mixed as usize
}

enum SmallDistances {
    Inline {
        len: usize, // Active prefix in `entries[..len]`.
        entries: [(Subject, Weight); INLINE_DISTANCE_LIMIT],
    },
    Spilled {
        slots: Vec<Option<(Subject, Weight)>>, // Power-of-two open-addressed table.
        occupied_count: usize,                 // Maintained under 70% load (`* 10 < len * 7`).
    },
}

impl SmallDistances {
    #[inline]
    fn new() -> Self {
        Self::Inline {
            len: 0,
            entries: [const { (Subject::Zero, Weight::ZERO) }; INLINE_DISTANCE_LIMIT],
        }
    }

    /// Returns `(was_new, improved)` and updates the stored distance when `dist`
    /// strictly beats any prior distance for `subject`.
    #[inline]
    fn relax(&mut self, subject: Subject, dist: &Weight) -> (bool, bool) {
        match self {
            Self::Inline { len, entries } => {
                for (existing, prior) in &mut entries[..*len] {
                    if *existing == subject {
                        if *prior >= *dist {
                            return (false, false);
                        }
                        *prior = dist.clone();
                        return (false, true);
                    }
                }
                if *len < INLINE_DISTANCE_LIMIT {
                    entries[*len] = (subject, dist.clone());
                    *len += 1;
                    return (true, true);
                }
                self.spill_and_insert(subject, dist)
            }
            Self::Spilled {
                slots,
                occupied_count,
            } => {
                let mask = slots.len() - 1;
                let mut slot_index = subject_distance_hash(subject) & mask;
                loop {
                    match &mut slots[slot_index] {
                        None => break,
                        Some((existing, prior)) if *existing == subject => {
                            if *prior >= *dist {
                                return (false, false);
                            }
                            *prior = dist.clone();
                            return (false, true);
                        }
                        Some(_) => slot_index = (slot_index + 1) & mask,
                    }
                }
                if (*occupied_count + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2];
                    for (existing, prior) in slots.drain(..).flatten() {
                        insert_distance_slot_fresh(&mut grown, existing, prior);
                    }
                    *slots = grown;
                    insert_distance_slot_fresh(slots, subject, dist.clone());
                } else {
                    slots[slot_index] = Some((subject, dist.clone()));
                }
                *occupied_count += 1;
                (true, true)
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn spill_and_insert(&mut self, subject: Subject, dist: &Weight) -> (bool, bool) {
        let Self::Inline { len, entries } = self else {
            unreachable!();
        };
        let mut slots = vec![None; 32];
        let occupied_count = *len + 1;
        for slot in entries.iter_mut().take(*len) {
            let (existing, prior) = std::mem::replace(slot, (Subject::Zero, Weight::ZERO));
            insert_distance_slot_fresh(&mut slots, existing, prior);
        }
        insert_distance_slot_fresh(&mut slots, subject, dist.clone());
        *self = Self::Spilled {
            slots,
            occupied_count,
        };
        (true, true)
    }
}

fn insert_distance_slot_fresh(
    slots: &mut [Option<(Subject, Weight)>],
    subject: Subject,
    weight: Weight,
) {
    let mask = slots.len() - 1;
    let mut slot_index = subject_distance_hash(subject) & mask;
    while slots[slot_index].is_some() {
        slot_index = (slot_index + 1) & mask;
    }
    slots[slot_index] = Some((subject, weight));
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
        let family = self.definitions.family().clone();
        let member_count = family.len();
        let mut raw_outgoing: Vec<(usize, DirEdge)> = Vec::new();
        let mut overflow_outgoing: Vec<(ValueId, DirEdge)> = Vec::new();
        let mut raw_incoming: Vec<(usize, DirEdge)> = Vec::new();
        let mut overflow_incoming: Vec<(ValueId, DirEdge)> = Vec::new();
        let mut zero_outgoing = Vec::new();
        let mut positive_starts = Vec::new();

        let push_directed = |raw: &mut Vec<(usize, DirEdge)>,
                             overflow: &mut Vec<(ValueId, DirEdge)>,
                             id: ValueId,
                             edge: DirEdge| {
            if !family.contains_in_namespace(id) {
                return;
            }
            if let Some(slot) = family.index(id) {
                raw.push((slot, edge));
            } else {
                overflow.push((id, edge));
            }
        };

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
                    push_directed(&mut raw_outgoing, &mut overflow_outgoing, id, fwd);
                }
                Subject::Zero => zero_outgoing.push(fwd),
            }
            if let Subject::Value(id, _) = edge.right.subject {
                push_directed(
                    &mut raw_incoming,
                    &mut overflow_incoming,
                    id,
                    DirEdge {
                        neighbor: edge.left.subject,
                        weight: req.clone(),
                        fact_index: index,
                        reverse: false,
                        ordinary,
                    },
                );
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
                        push_directed(&mut raw_outgoing, &mut overflow_outgoing, id, bwd);
                    }
                    Subject::Zero => zero_outgoing.push(bwd),
                }
                if let Subject::Value(id, _) = edge.left.subject {
                    push_directed(
                        &mut raw_incoming,
                        &mut overflow_incoming,
                        id,
                        DirEdge {
                            neighbor: edge.right.subject,
                            weight: neg,
                            fact_index: index,
                            reverse: true,
                            ordinary,
                        },
                    );
                }
            }
        }

        let active_subjects = self
            .bound_facts()
            .non_empty_member_values()
            .into_iter()
            .filter_map(|id| {
                let ty = self.values.scalar_type(id)?.as_integer()?;
                ty.is_computational().then_some(Subject::Value(id, ty))
            })
            .collect();

        OrderGraph {
            outgoing: DirEdgeCsr::from_member_edges(member_count, raw_outgoing, overflow_outgoing),
            incoming: DirEdgeCsr::from_member_edges(member_count, raw_incoming, overflow_incoming),
            family,
            zero_outgoing,
            positive_starts,
            active_subjects,
        }
    }

    pub(in crate::proofs::prove) fn premise_order(&self, goal: &Proposition) -> Option<ProofNode> {
        match goal {
            Proposition::IntegerMathLessThan(..) | Proposition::IntegerMathLessOrEqual(..) => {}
            Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
                if !self.bound_facts().has_mixed_or_shifted_order
                    && matches!(
                        (left, right),
                        (
                            semantic_vocabulary::ScalarTerm::Value { .. },
                            semantic_vocabulary::ScalarTerm::Value { .. }
                        )
                    )
                {
                    return None;
                }
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => return None,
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
        let value_type = scalar_type.as_integer()?;
        let subject = Subject::Value(*id, value_type);
        let graph = self.order_graph();
        let (distance, selected) = match direction {
            Direction::Upper => match forward_search(graph, subject, None, false, true) {
                ForwardOutcome::Done { zero: Some(pair) } => pair,
                ForwardOutcome::Hit(_)
                | ForwardOutcome::Cycle(_)
                | ForwardOutcome::NeedsOffsets
                | ForwardOutcome::Done { .. } => return None,
            },
            Direction::Lower => match backward_search(graph, subject, true) {
                BackwardOutcome::Done { zero: Some(pair) } => pair,
                BackwardOutcome::Cycle(_) | BackwardOutcome::Done { .. } => return None,
            },
        };
        let endpoint = match direction {
            Direction::Lower => distance.to_big(),
            Direction::Upper => distance.to_big().negate(),
        };
        let literal = ScalarTerm::integer_literal(value_type, endpoint.clone()).ok()?;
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
                self.order_cycle(&cycle).map(std::sync::Arc::new)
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
                BackwardOutcome::Cycle(cycle) => Search::Cycle(cycle),
                BackwardOutcome::Done {
                    zero: Some((dist, steps)),
                } if dist >= required => Search::Path(steps),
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
                    ForwardOutcome::Hit(steps) => Search::Path(steps),
                    ForwardOutcome::Cycle(cycle) => Search::Cycle(cycle),
                    ForwardOutcome::Done {
                        zero: Some((dist, steps)),
                    } if dist >= required => Search::Path(steps),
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
                    ForwardOutcome::Hit(steps) => Search::Path(steps),
                    ForwardOutcome::Cycle(cycle) => Search::Cycle(cycle),
                    ForwardOutcome::Done {
                        zero: Some((w1, mut p1)),
                    } => match backward_search(graph, target, with_carriers) {
                        BackwardOutcome::Cycle(cycle) => Search::Cycle(cycle),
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
                    if let Some(slot_index) = *slot {
                        next[slot_index].1 = label;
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

const INLINE_STEPS: usize = 8;
const EMPTY_STEP: Step = Step {
    premise: Premise::Fact(0),
    reverse: false,
    from: Subject::Zero,
    parent: None,
};

// Stack-first step arena for point-to-point Bellman-Ford searches; most paths
// finish within `INLINE_STEPS` relaxations without heap allocation.
struct SmallSteps {
    inline: [Step; INLINE_STEPS],
    inline_len: usize,   // Active prefix in `inline[..inline_len]`.
    overflow: Vec<Step>, // Indices `>= inline_len` spill here.
}

impl SmallSteps {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [EMPTY_STEP; INLINE_STEPS],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn push(&mut self, step: Step) -> usize {
        if self.overflow.is_empty() && self.inline_len < INLINE_STEPS {
            let step_index = self.inline_len;
            self.inline[step_index] = step;
            self.inline_len += 1;
            step_index
        } else {
            let step_index = self.inline_len + self.overflow.len();
            self.overflow.push(step);
            step_index
        }
    }

    #[inline]
    fn get(&self, index: usize) -> Step {
        if index < self.inline_len {
            self.inline[index]
        } else {
            self.overflow[index - self.inline_len]
        }
    }

    fn forward_path(&self, mut index: usize) -> Vec<Step> {
        let mut selected = Vec::new();
        loop {
            let step = self.get(index);
            selected.push(step);
            let Some(parent) = step.parent else {
                break;
            };
            index = parent;
        }
        selected.reverse();
        selected
    }

    fn backward_path(&self, mut index: usize) -> Vec<Step> {
        let mut selected = Vec::new();
        loop {
            let step = self.get(index);
            selected.push(step);
            let Some(parent) = step.parent else {
                break;
            };
            index = parent;
        }
        selected
    }
}

const INLINE_FRONTIER: usize = 4;

// Stack-first Bellman-Ford frontier queue deduplicating subjects per wave.
struct SmallFrontier {
    inline: [Option<(Subject, Label)>; INLINE_FRONTIER],
    inline_len: usize,               // Active prefix in `inline[..inline_len]`.
    overflow: Vec<(Subject, Label)>, // Entries past `INLINE_FRONTIER` spill here.
}

impl SmallFrontier {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [const { None }; INLINE_FRONTIER],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.inline_len == 0 && self.overflow.is_empty()
    }

    #[inline]
    fn clear(&mut self) {
        for slot in self.inline.iter_mut().take(self.inline_len) {
            *slot = None;
        }
        self.inline_len = 0;
        self.overflow.clear();
    }

    #[inline]
    fn upsert(&mut self, subject: Subject, distance: Weight, parent: Option<usize>) {
        for slot in self.inline.iter_mut().take(self.inline_len) {
            if let Some((existing, label)) = slot
                && *existing == subject
            {
                label.distance = distance;
                label.parent = parent;
                return;
            }
        }
        for (existing, label) in &mut self.overflow {
            if *existing == subject {
                label.distance = distance;
                label.parent = parent;
                return;
            }
        }
        if self.overflow.is_empty() && self.inline_len < INLINE_FRONTIER {
            self.inline[self.inline_len] = Some((subject, Label { distance, parent }));
            self.inline_len += 1;
        } else {
            self.overflow.push((subject, Label { distance, parent }));
        }
    }

    #[inline]
    fn pop_front_to(&mut self, mut visit: impl FnMut(Subject, Label) -> std::ops::ControlFlow<()>) {
        let len = self.inline_len;
        self.inline_len = 0;
        for slot in self.inline.iter_mut().take(len) {
            if let Some((subject, label)) = slot.take()
                && visit(subject, label).is_break()
            {
                for rest in self.inline.iter_mut().take(len) {
                    *rest = None;
                }
                self.overflow.clear();
                return;
            }
        }
        for (subject, label) in self.overflow.drain(..) {
            if visit(subject, label).is_break() {
                break;
            }
        }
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
    if graph.outgoing(start).is_empty() {
        if !with_carriers {
            return ForwardOutcome::Done { zero: None };
        }
        let Some(weight) = start.carrier_upper_weight() else {
            return ForwardOutcome::Done { zero: None };
        };
        let step = vec![Step {
            premise: Premise::Carrier(start, Direction::Upper),
            reverse: false,
            from: start,
            parent: None,
        }];
        if let Some((Subject::Zero, minimum)) = target
            && weight >= *minimum
        {
            return ForwardOutcome::Hit(step);
        }
        return ForwardOutcome::Done {
            zero: Some((weight, step)),
        };
    }
    let mut best = SmallDistances::new();
    best.relax(start, &Weight::ZERO);
    let mut frontier = SmallFrontier::new();
    frontier.upsert(start, Weight::ZERO, None);
    let mut next = SmallFrontier::new();
    let mut reached = 1usize;
    let mut steps = SmallSteps::new();
    let mut depth = 0usize;
    let mut zero_best: Option<(Weight, usize)> = None;
    let mut early: Option<ForwardOutcome> = None;

    while !frontier.is_empty() {
        next.clear();
        depth += 1;
        frontier.pop_front_to(|at, label| {
            if at == Subject::Zero {
                return std::ops::ControlFlow::Continue(());
            }
            for edge in graph.outgoing(at) {
                if ordinary_only && !edge.ordinary {
                    early = Some(ForwardOutcome::NeedsOffsets);
                    return std::ops::ControlFlow::Break(());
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
                let index = steps.push(Step {
                    premise: Premise::Fact(edge.fact_index),
                    reverse: edge.reverse,
                    from: at,
                    parent: label.parent,
                });
                if let Some((goal_target, minimum)) = target
                    && edge.neighbor == goal_target
                    && distance >= *minimum
                {
                    early = Some(ForwardOutcome::Hit(steps.forward_path(index)));
                    return std::ops::ControlFlow::Break(());
                }
                if edge.neighbor == Subject::Zero {
                    zero_best = Some((distance, index));
                    continue;
                }
                if !ordinary_only && depth >= reached {
                    let selected = steps.forward_path(index);
                    early = Some(ForwardOutcome::Cycle(extract_first_cycle(
                        &selected,
                        edge.neighbor,
                        "a walk with at least as many edges as reached subjects repeats a subject",
                    )));
                    return std::ops::ControlFlow::Break(());
                }
                next.upsert(edge.neighbor, distance, Some(index));
            }
            if with_carriers && let Some(weight) = at.carrier_upper_weight() {
                let distance = label.distance.add(&weight);
                let (was_new, improved) = best.relax(Subject::Zero, &distance);
                if improved {
                    reached += usize::from(was_new);
                    let index = steps.push(Step {
                        premise: Premise::Carrier(at, Direction::Upper),
                        reverse: false,
                        from: at,
                        parent: label.parent,
                    });
                    if let Some((Subject::Zero, minimum)) = target
                        && distance >= *minimum
                    {
                        early = Some(ForwardOutcome::Hit(steps.forward_path(index)));
                        return std::ops::ControlFlow::Break(());
                    }
                    zero_best = Some((distance, index));
                }
            }
            std::ops::ControlFlow::Continue(())
        });
        if let Some(outcome) = early {
            return outcome;
        }
        std::mem::swap(&mut frontier, &mut next);
    }

    ForwardOutcome::Done {
        zero: zero_best.map(|(dist, step_index)| (dist, steps.forward_path(step_index))),
    }
}

/// Backward Bellman-Ford from `target != Zero` to `Subject::Zero` using
/// `graph.incoming`, never expanding `Subject::Zero`.
fn backward_search(graph: &OrderGraph, target: Subject, with_carriers: bool) -> BackwardOutcome {
    if graph.incoming(target).is_empty() {
        if !with_carriers {
            return BackwardOutcome::Done { zero: None };
        }
        let Some(weight) = target.carrier_lower_weight() else {
            return BackwardOutcome::Done { zero: None };
        };
        return BackwardOutcome::Done {
            zero: Some((
                weight,
                vec![Step {
                    premise: Premise::Carrier(target, Direction::Lower),
                    reverse: false,
                    from: Subject::Zero,
                    parent: None,
                }],
            )),
        };
    }
    let mut best = SmallDistances::new();
    best.relax(target, &Weight::ZERO);
    let mut frontier = SmallFrontier::new();
    frontier.upsert(target, Weight::ZERO, None);
    let mut next = SmallFrontier::new();
    let mut reached = 1usize;
    let mut steps = SmallSteps::new();
    let mut depth = 0usize;
    let mut zero_best: Option<(Weight, usize)> = None;
    let mut early: Option<BackwardOutcome> = None;

    while !frontier.is_empty() {
        next.clear();
        depth += 1;
        frontier.pop_front_to(|at, label| {
            if at == Subject::Zero {
                return std::ops::ControlFlow::Continue(());
            }
            for edge in graph.incoming(at) {
                let distance = label.distance.add(&edge.weight);
                let (was_new, improved) = best.relax(edge.neighbor, &distance);
                if !improved {
                    continue;
                }
                reached += usize::from(was_new);
                let index = steps.push(Step {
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
                    let selected = steps.backward_path(index);
                    early = Some(BackwardOutcome::Cycle(extract_first_cycle(
                        &selected,
                        target,
                        "a backward walk with at least as many edges as reached subjects repeats a subject",
                    )));
                    return std::ops::ControlFlow::Break(());
                }
                next.upsert(edge.neighbor, distance, Some(index));
            }
            if with_carriers && let Some(weight) = at.carrier_lower_weight() {
                let distance = label.distance.add(&weight);
                let (was_new, improved) = best.relax(Subject::Zero, &distance);
                if improved {
                    reached += usize::from(was_new);
                    let index = steps.push(Step {
                        premise: Premise::Carrier(at, Direction::Lower),
                        reverse: false,
                        from: Subject::Zero,
                        parent: label.parent,
                    });
                    zero_best = Some((distance, index));
                }
            }
            std::ops::ControlFlow::Continue(())
        });
        if let Some(outcome) = early {
            return outcome;
        }
        std::mem::swap(&mut frontier, &mut next);
    }

    BackwardOutcome::Done {
        zero: zero_best.map(|(dist, step_index)| (dist, steps.backward_path(step_index))),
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

fn hash_subject(subject: Subject) -> usize {
    let key = match subject {
        Subject::Zero => 0x9e37_79b9_7f4a_7c15u64,
        Subject::Value(value_id, integer_type) => {
            let width_bits = u64::from(integer_type.bits().unwrap_or(0));
            let sign_bit = u64::from(matches!(
                integer_type.sign(),
                semantic_vocabulary::IntegerSign::Signed
            ));
            value_id.get().wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ ((width_bits << 1) | sign_bit)
        }
    };
    (key ^ (key >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9) as usize
}

fn extract_first_cycle(
    selected: &[Step],
    end: Subject,
    unreachable_msg: &'static str,
) -> Vec<Step> {
    const INLINE_WALK_LIMIT: usize = 16;
    let total_subjects = selected.len() + 1;
    let mut positions: Vec<(Subject, usize)> = Vec::with_capacity(total_subjects);
    if total_subjects <= INLINE_WALK_LIMIT {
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
        unreachable!("{unreachable_msg}")
    }
    const EMPTY_SLOT: u32 = u32::MAX;
    let slot_capacity = ((total_subjects * 10) / 7 + 1).next_power_of_two().max(32);
    let mut slots: Vec<u32> = vec![EMPTY_SLOT; slot_capacity];
    let slot_mask = slot_capacity - 1;
    for (position, value) in selected
        .iter()
        .map(|step| step.from)
        .chain([end])
        .enumerate()
    {
        let mut slot_index = hash_subject(value) & slot_mask;
        loop {
            let entry_slot = slots[slot_index];
            if entry_slot == EMPTY_SLOT {
                let entry_index = positions.len();
                let next_slot =
                    u32::try_from(entry_index).expect("cycle extraction table exceeded u32 limit");
                assert!(
                    next_slot != EMPTY_SLOT,
                    "cycle extraction table exceeded u32 limit"
                );
                positions.push((value, position));
                slots[slot_index] = next_slot;
                break;
            }
            let (existing_subject, begin) = positions[entry_slot as usize];
            if existing_subject == value {
                return selected[begin..position].to_vec();
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }
    unreachable!("{unreachable_msg}")
}

fn cycle(steps: &[Step], index: usize, end: Subject) -> Vec<Step> {
    let selected = path(steps, index);
    extract_first_cycle(
        &selected,
        end,
        "a walk with at least as many edges as reached subjects repeats a subject",
    )
}

pub(in crate::proofs::prove) fn math_order(
    proposition: &Proposition,
) -> Option<(bool, &IntegerMathTerm, &IntegerMathTerm)> {
    match proposition {
        Proposition::IntegerMathLessThan(left, right) => Some((true, left, right)),
        Proposition::IntegerMathLessOrEqual(left, right) => Some((false, left, right)),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

#[cfg(test)]
mod csr_tests {
    use super::{DirEdge, DirEdgeCsr, SmallDistances, Subject, Weight};
    use crate::known::{ProofValues, ValueFamily};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, Proposition, ScalarTerm, ScalarType, ValueId,
    };

    struct RangeValues(u64, usize);

    impl<'a> From<&'a RangeValues> for ProofValues<'a> {
        fn from(range: &'a RangeValues) -> Self {
            Self::Range {
                start: range.0,
                count: range.1,
            }
        }
    }

    fn named_bool(raw: u64) -> Proposition {
        Proposition::Equal(
            ScalarTerm::value(
                ValueId::new(raw).unwrap(),
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            ),
            ScalarTerm::Boolean(true),
        )
    }

    fn dir_edge(fact_index: usize, weight: i128) -> DirEdge {
        DirEdge {
            neighbor: Subject::Zero,
            weight: Weight::Small(weight),
            fact_index,
            reverse: false,
            ordinary: true,
        }
    }

    #[test]
    fn dir_edge_csr_preserves_insertion_order_and_handles_empty_and_overflow() {
        let props = [named_bool(1), named_bool(3)];
        let family = ValueFamily::of(&RangeValues(1, 10), &props);
        let value_1 = ValueId::new(1).unwrap();
        let value_2 = ValueId::new(2).unwrap();
        let value_3 = ValueId::new(3).unwrap();
        let value_5 = ValueId::new(5).unwrap();
        let value_6 = ValueId::new(6).unwrap();

        let empty = DirEdgeCsr::from_member_edges(family.len(), Vec::new(), Vec::new());
        assert!(empty.offsets.is_empty() && empty.edges.is_empty());
        assert!(empty.overflow_keys.is_empty() && empty.overflow_offsets.is_empty());
        assert!(empty.get(&family, value_1).is_empty());

        // Interleaved overflow edges across multiple keys preserve exact per-key insertion order.
        let overflow = vec![
            (value_5, dir_edge(11, 1)),
            (value_2, dir_edge(9, -3)),
            (value_5, dir_edge(12, 2)),
            (value_2, dir_edge(14, 5)),
        ];

        let csr = DirEdgeCsr::from_member_edges(
            family.len(),
            vec![
                (0, dir_edge(1, 2)),
                (1, dir_edge(2, 4)),
                (0, dir_edge(5, 7)),
            ],
            overflow,
        );
        let v1_facts: Vec<usize> = csr
            .get(&family, value_1)
            .iter()
            .map(|e| e.fact_index)
            .collect();
        let v2_facts: Vec<usize> = csr
            .get(&family, value_2)
            .iter()
            .map(|e| e.fact_index)
            .collect();
        let v3_facts: Vec<usize> = csr
            .get(&family, value_3)
            .iter()
            .map(|e| e.fact_index)
            .collect();
        let v5_facts: Vec<usize> = csr
            .get(&family, value_5)
            .iter()
            .map(|e| e.fact_index)
            .collect();
        assert_eq!(v1_facts, vec![1, 5]);
        assert_eq!(v2_facts, vec![9, 14]);
        assert_eq!(v3_facts, vec![2]);
        assert_eq!(v5_facts, vec![11, 12]);
        assert!(csr.get(&family, value_6).is_empty());
    }

    #[test]
    fn small_distances_spills_and_grows_while_preserving_relaxation_order() {
        let mut distances = SmallDistances::new();
        assert_eq!(
            distances.relax(Subject::Zero, &Weight::Small(0)),
            (true, true)
        );
        assert_eq!(
            distances.relax(Subject::Zero, &Weight::Small(0)),
            (false, false)
        );
        assert_eq!(
            distances.relax(Subject::Zero, &Weight::Small(4)),
            (false, true)
        );

        let i64_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        for raw in (1u64..=120).rev() {
            let subject = Subject::Value(ValueId::new(raw).unwrap(), i64_type);
            assert_eq!(distances.relax(subject, &Weight::Small(10)), (true, true));
            assert_eq!(distances.relax(subject, &Weight::Small(8)), (false, false));
            assert_eq!(distances.relax(subject, &Weight::Small(15)), (false, true));
        }
        // Re-checking earlier inline and post-spill entries rejects equal/worse distances.
        assert_eq!(
            distances.relax(Subject::Zero, &Weight::Small(3)),
            (false, false)
        );
        let earlier = Subject::Value(ValueId::new(120).unwrap(), i64_type);
        assert_eq!(distances.relax(earlier, &Weight::Small(15)), (false, false));
        assert_eq!(distances.relax(earlier, &Weight::Small(16)), (false, true));
    }

    #[test]
    fn extract_first_cycle_matches_inline_and_indexed_walks() {
        let i64_type = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let make_subject = |raw: u64| Subject::Value(ValueId::new(raw).unwrap(), i64_type);

        // Short walk (<= 16 subjects): repeats subject 2 at end.
        let short_steps: Vec<super::Step> = (1u64..=5u64)
            .map(|step_index| super::Step {
                premise: super::Premise::Fact(step_index as usize),
                reverse: false,
                from: make_subject(step_index),
                parent: None,
            })
            .collect();
        let short_cycle = super::extract_first_cycle(&short_steps, make_subject(2), "short");
        assert_eq!(short_cycle.len(), 4);
        assert!(short_cycle[0].from == make_subject(2));
        assert!(short_cycle[3].from == make_subject(5));

        // Long walk (> 16 subjects): repeats subject 10 mid-walk before end.
        let mut long_steps: Vec<super::Step> = (1u64..=24u64)
            .map(|step_index| super::Step {
                premise: super::Premise::Fact(step_index as usize),
                reverse: false,
                from: make_subject(step_index),
                parent: None,
            })
            .collect();
        long_steps.push(super::Step {
            premise: super::Premise::Fact(25),
            reverse: false,
            from: make_subject(10),
            parent: None,
        });
        let long_cycle = super::extract_first_cycle(&long_steps, Subject::Zero, "long");
        assert_eq!(long_cycle.len(), 15);
        assert!(long_cycle[0].from == make_subject(10));
        assert!(long_cycle[14].from == make_subject(24));
    }
}

#[cfg(test)]
mod tests;
