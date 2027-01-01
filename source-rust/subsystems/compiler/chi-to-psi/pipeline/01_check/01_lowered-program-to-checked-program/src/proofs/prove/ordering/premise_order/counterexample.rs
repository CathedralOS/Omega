// Difference-constraint counterexample search for unproved order goals. When
// an order goal (`<`, `<=`, `==`, or `!=`) is not proved from the facts in
// scope, we build a difference-constraint graph over fixed non-address integer
// order atoms and carrier bounds, add the negated goal, and run queue-based
// shortest paths (CSR SPFA) to obtain a candidate integer assignment. Before
// emitting the witness we evaluate every derived definition and re-check every
// original assumption and semantic axiom in scope against that assignment,
// then filter the reported subjects to the connected component of the goal.
//
// Scope boundary: we only emit a counterexample after full premise validation
// succeeds, so a goal that follows from non-order premises (such as `2 * i <= n`
// and `n <= 2 * j` implying `i <= j`) never receives a spurious witness.
// Weighted goals with one scaled summand (`rest + count * k <= limit`) delegate
// fixing the scaled subject to `weighted.rs` before solving the residual graph.

mod edge_rows;
mod weighted;

use super::super::super::Prover;
use crate::known::ValueRows;
use bignum::BigInt;
use edge_rows::EdgeRows;
use semantic_vocabulary::{
    IntegerCarrier, IntegerMathLiteral, IntegerMathTerm, IntegerType, IntegerValue, Proposition,
    ScalarTerm, ScalarType, ValueId,
};
use terminal_semantics::inhabitation::{known_predicate_with, known_scalar_value_with};

/// One integer subject named by a counterexample assignment.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum CounterexampleSubject {
    Value(ValueId),
    Read(ScalarTerm),
}

/// A validated satisfying assignment of the premises in scope that violates an
/// order goal (`wiki/spec/proofs/contracts.md#required-automatic-discharge`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct OrderCounterexample {
    pub(crate) assignments: Vec<(CounterexampleSubject, BigInt)>,
}

#[derive(Clone)]
struct OrderTerm {
    subject: Option<(CounterexampleSubject, IntegerType)>, // `None` for a pure constant offset.
    offset: BigInt, // Constant added to `subject` (or the literal value).
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AtomRelation {
    LessThan,
    LessOrEqual,
    Equal,
    NotEqual,
}

struct OrderAtom {
    left: OrderTerm,        // Left operand of the difference constraint.
    right: OrderTerm,       // Right operand of the difference constraint.
    relation: AtomRelation, // Comparison operator; `NotEqual` is only accepted for goals.
}

struct Edge {
    from: usize,    // Source node (`0` is constant zero; `1..` index `Graph::subjects`).
    to: usize,      // Target node; encodes `dist[to] <= dist[from] + weight`.
    weight: BigInt, // Upper bound on `dist[to] - dist[from]`.
}

fn big_int_from_math_literal(literal: IntegerMathLiteral) -> BigInt {
    let magnitude = BigInt::from_u128(literal.magnitude());
    if literal.negative() {
        magnitude.negate()
    } else {
        magnitude
    }
}

fn big_int_from_integer_value(value: IntegerValue) -> BigInt {
    match value {
        IntegerValue::Unsigned(unsigned_value) => BigInt::from_u128(unsigned_value),
        IntegerValue::Signed(signed_value) => {
            let magnitude = BigInt::from_u128(signed_value.unsigned_abs());
            if signed_value < 0 {
                magnitude.negate()
            } else {
                magnitude
            }
        }
    }
}

fn fixed_non_address(value_type: IntegerType) -> Option<IntegerType> {
    (value_type.carrier() == IntegerCarrier::Fixed && !value_type.is_address())
        .then_some(value_type)
}

fn parse_math_term(term: &IntegerMathTerm) -> Option<OrderTerm> {
    match term {
        IntegerMathTerm::IntegerLiteral(literal) => Some(OrderTerm {
            subject: None,
            offset: big_int_from_math_literal(*literal),
        }),
        IntegerMathTerm::MathValue { value, source_type } => Some(OrderTerm {
            subject: Some((
                CounterexampleSubject::Value(*value),
                fixed_non_address(*source_type)?,
            )),
            offset: BigInt::zero(),
        }),
        IntegerMathTerm::Embed(scalar) => parse_scalar_term(scalar),
        IntegerMathTerm::Add(left, right) => {
            let left = parse_math_term(left)?;
            let right = parse_math_term(right)?;
            match (left.subject, right.subject) {
                (Some(subject), None) | (None, Some(subject)) => Some(OrderTerm {
                    subject: Some(subject),
                    offset: left.offset.add(&right.offset),
                }),
                (None, None) => Some(OrderTerm {
                    subject: None,
                    offset: left.offset.add(&right.offset),
                }),
                (Some(_), Some(_)) => None,
            }
        }
        IntegerMathTerm::Subtract(left, right) => {
            let left = parse_math_term(left)?;
            let right = parse_math_term(right)?;
            if right.subject.is_some() {
                return None;
            }
            Some(OrderTerm {
                subject: left.subject,
                offset: left.offset.sub(&right.offset),
            })
        }
        IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => None,
    }
}

fn parse_scalar_term(term: &ScalarTerm) -> Option<OrderTerm> {
    match term {
        semantic_vocabulary::scalar_integer_literal!() => Some(OrderTerm {
            subject: None,
            offset: term.integer_big()?.1,
        }),
        ScalarTerm::Value { id, scalar_type } => Some(OrderTerm {
            subject: Some((
                CounterexampleSubject::Value(*id),
                fixed_non_address(scalar_type.as_integer()?)?,
            )),
            offset: BigInt::zero(),
        }),
        ScalarTerm::StructuralRead { scalar_type, .. } => Some(OrderTerm {
            subject: Some((
                CounterexampleSubject::Read(term.clone()),
                fixed_non_address(scalar_type.as_integer()?)?,
            )),
            offset: BigInt::zero(),
        }),
        ScalarTerm::ExactIntegerAdd { left, right, .. } => {
            let left = parse_scalar_term(left)?;
            let right = parse_scalar_term(right)?;
            match (left.subject, right.subject) {
                (Some(subject), None) | (None, Some(subject)) => Some(OrderTerm {
                    subject: Some(subject),
                    offset: left.offset.add(&right.offset),
                }),
                (None, None) => Some(OrderTerm {
                    subject: None,
                    offset: left.offset.add(&right.offset),
                }),
                (Some(_), Some(_)) => None,
            }
        }
        ScalarTerm::ExactIntegerSubtract { left, right, .. } => {
            let left = parse_scalar_term(left)?;
            let right = parse_scalar_term(right)?;
            if right.subject.is_some() {
                return None;
            }
            Some(OrderTerm {
                subject: left.subject,
                offset: left.offset.sub(&right.offset),
            })
        }
        semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
        | semantic_vocabulary::ScalarTerm::Application { .. }
        | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
        | semantic_vocabulary::ScalarTerm::BooleanField { .. }
        | semantic_vocabulary::ScalarTerm::IntegerField { .. }
        | semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
        | semantic_vocabulary::ScalarTerm::ViewExtent { .. }
        | semantic_vocabulary::ScalarTerm::Boolean(_)
        | semantic_vocabulary::ScalarTerm::BooleanNot { .. }
        | semantic_vocabulary::ScalarTerm::BooleanEqual { .. }
        | semantic_vocabulary::ScalarTerm::IntegerEqual { .. }
        | semantic_vocabulary::ScalarTerm::IntegerLessThan { .. }
        | semantic_vocabulary::ScalarTerm::IntegerLessOrEqual { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseAnd { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseNot { .. }
        | semantic_vocabulary::ScalarTerm::IntegerWiden { .. }
        | semantic_vocabulary::ScalarTerm::IntegerExactCast { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseOr { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseXor { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftLeft { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftRight { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerShiftLeft { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerShiftRight { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerMultiply { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerDivide { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerRemainder { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerDivide { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerRemainder { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerDivide { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerRemainder { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerAdd { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerAdd { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerSubtract { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerSubtract { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerMultiply { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerMultiply { .. }
        | semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. }
        | semantic_vocabulary::ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

fn parse_atom(proposition: &Proposition, allow_not_equal: bool) -> Option<OrderAtom> {
    match proposition {
        Proposition::LessThan(left_term, right_term) => Some(OrderAtom {
            left: parse_scalar_term(left_term)?,
            right: parse_scalar_term(right_term)?,
            relation: AtomRelation::LessThan,
        }),
        Proposition::LessOrEqual(left_term, right_term) => Some(OrderAtom {
            left: parse_scalar_term(left_term)?,
            right: parse_scalar_term(right_term)?,
            relation: AtomRelation::LessOrEqual,
        }),
        Proposition::Equal(left_term, right_term) => Some(OrderAtom {
            left: parse_scalar_term(left_term)?,
            right: parse_scalar_term(right_term)?,
            relation: AtomRelation::Equal,
        }),
        Proposition::IntegerMathLessThan(left_term, right_term) => Some(OrderAtom {
            left: parse_math_term(left_term)?,
            right: parse_math_term(right_term)?,
            relation: AtomRelation::LessThan,
        }),
        Proposition::IntegerMathLessOrEqual(left_term, right_term) => Some(OrderAtom {
            left: parse_math_term(left_term)?,
            right: parse_math_term(right_term)?,
            relation: AtomRelation::LessOrEqual,
        }),
        Proposition::IntegerMathEqual(left_term, right_term) => Some(OrderAtom {
            left: parse_math_term(left_term)?,
            right: parse_math_term(right_term)?,
            relation: AtomRelation::Equal,
        }),
        Proposition::Disjunction(arms) if allow_not_equal => {
            let [first, second] = arms.as_slice() else {
                return None;
            };
            match (first, second) {
                (Proposition::LessThan(l1, r1), Proposition::LessThan(l2, r2))
                    if l1 == r2 && r1 == l2 =>
                {
                    Some(OrderAtom {
                        left: parse_scalar_term(l1)?,
                        right: parse_scalar_term(r1)?,
                        relation: AtomRelation::NotEqual,
                    })
                }
                (
                    Proposition::IntegerMathLessThan(l1, r1),
                    Proposition::IntegerMathLessThan(l2, r2),
                ) if l1 == r2 && r1 == l2 => Some(OrderAtom {
                    left: parse_math_term(l1)?,
                    right: parse_math_term(r1)?,
                    relation: AtomRelation::NotEqual,
                }),
                _ => None,
            }
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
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

/// The floor may evaluate constants and compare subjects with literal offsets.
/// General symbolic normalization can prove more, even after substituting
/// the exact definitions of a goal's operands.
pub(in crate::proofs::prove) fn floor_allows_closed_comparison(goal: &Proposition) -> bool {
    match goal {
        Proposition::IntegerMathEqual(left, right)
        | Proposition::IntegerMathLessOrEqual(left, right)
        | Proposition::IntegerMathLessThan(left, right) => {
            left == right
                || [left, right].into_iter().all(|term| {
                    super::super::super::closed_mathematical(term, &|_| false)
                        || parse_math_term(term).is_some()
                })
        }
        Proposition::Equal(left, right)
        | Proposition::LessOrEqual(left, right)
        | Proposition::LessThan(left, right)
            if left.scalar_type().as_integer().is_some() =>
        {
            left == right
                || [left, right]
                    .into_iter()
                    .all(|term| term.integer_big().is_some() || parse_scalar_term(term).is_some())
        }
        Proposition::Implication {
            premise,
            conclusion,
        } if **conclusion == Proposition::Falsehood => floor_allows_closed_comparison(premise),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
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
        | Proposition::ModelSpecificWritten { .. } => true,
    }
}

struct Graph {
    subjects: Vec<(CounterexampleSubject, IntegerType)>, // Node `0` is constant zero; nodes `1..` index `subjects[node - 1]`.
    value_nodes: ValueRows<Option<usize>>, // Maps `ValueId` -> node index in `1..=subjects.len()`.
    edges: Vec<Edge>, // Difference constraints `dist[to] - dist[from] <= weight`.
}

impl Graph {
    fn new(value_nodes: ValueRows<Option<usize>>) -> Self {
        Self {
            subjects: Vec::new(),
            value_nodes,
            edges: Vec::new(),
        }
    }

    fn node(&mut self, subject: &(CounterexampleSubject, IntegerType)) -> Option<usize> {
        let existing = match &subject.0 {
            CounterexampleSubject::Value(id) => *self.value_nodes.get(*id)?,
            CounterexampleSubject::Read(_) => self
                .subjects
                .iter()
                .position(|(key, _)| key == &subject.0)
                .map(|position| position + 1),
        };
        if let Some(node) = existing {
            return (self.subjects[node - 1].1 == subject.1).then_some(node);
        }

        let value_type = fixed_non_address(subject.1)?;
        let (min, max) = (value_type.minimum_big()?, value_type.maximum_big()?);
        let id = self.subjects.len() + 1;
        if let CounterexampleSubject::Value(value) = subject.0 {
            *self.value_nodes.get_mut(value)? = Some(id);
        }
        self.subjects.push(subject.clone());
        // `min <= x` means `0 - x <= -min`, and `x <= max` means `x - 0 <= max`.
        self.edges.push(Edge {
            from: id,
            to: 0,
            weight: min.negate(),
        });
        self.edges.push(Edge {
            from: 0,
            to: id,
            weight: max,
        });
        Some(id)
    }

    fn add_le(&mut self, left: &OrderTerm, right: &OrderTerm, strict: bool) -> Option<()> {
        let left_node = match &left.subject {
            Some(subject) => self.node(subject)?,
            None => 0,
        };
        let right_node = match &right.subject {
            Some(subject) => self.node(subject)?,
            None => 0,
        };
        // `u + c1 <= v + c2` <=> `u - v <= c2 - c1` (subtract 1 for strict).
        let mut weight = right.offset.sub(&left.offset);
        if strict {
            weight = weight.sub(&BigInt::from_u64(1));
        }
        self.edges.push(Edge {
            from: right_node,
            to: left_node,
            weight,
        });
        Some(())
    }

    fn add_atom(&mut self, atom: &OrderAtom) -> Option<()> {
        match atom.relation {
            AtomRelation::LessThan => self.add_le(&atom.left, &atom.right, true),
            AtomRelation::LessOrEqual => self.add_le(&atom.left, &atom.right, false),
            AtomRelation::Equal => {
                self.add_le(&atom.left, &atom.right, false)?;
                self.add_le(&atom.right, &atom.left, false)
            }
            AtomRelation::NotEqual => None,
        }
    }

    fn violate(&mut self, goal: &OrderAtom) -> Option<Vec<BigInt>> {
        match goal.relation {
            AtomRelation::LessOrEqual => self.add_le(&goal.right, &goal.left, true)?,
            AtomRelation::LessThan => self.add_le(&goal.right, &goal.left, false)?,
            AtomRelation::NotEqual => {
                self.add_le(&goal.left, &goal.right, false)?;
                self.add_le(&goal.right, &goal.left, false)?;
            }
            AtomRelation::Equal => {
                self.add_le(&goal.left, &goal.right, true)?;
                if let Some(solution) = self.solve() {
                    return Some(solution);
                }
                // Only the final strict comparison changes for the other orientation.
                self.edges.pop()?;
                self.add_le(&goal.right, &goal.left, true)?;
            }
        }
        self.solve()
    }

    /// Queue-based shortest paths (CSR SPFA) from a super-source at 0, shifted so `dist[0] == 0`.
    fn solve(&self) -> Option<Vec<BigInt>> {
        let count = self.subjects.len() + 1;
        let outgoing = EdgeRows::by_source(count, &self.edges);

        let mut dist = vec![BigInt::zero(); count];
        let mut path_lengths = vec![0usize; count];
        let mut in_queue = vec![true; count];
        let mut worklist: std::collections::VecDeque<usize> = (0..count).collect();
        while let Some(from_node) = worklist.pop_front() {
            in_queue[from_node] = false;
            for &edge_index in outgoing.row(from_node) {
                let edge = &self.edges[edge_index];
                let candidate = dist[from_node].add(&edge.weight);
                if candidate < dist[edge.to] {
                    dist[edge.to] = candidate;
                    let next_length = path_lengths[from_node] + 1;
                    if next_length >= count {
                        return None;
                    }
                    path_lengths[edge.to] = next_length;
                    if !in_queue[edge.to] {
                        in_queue[edge.to] = true;
                        worklist.push_back(edge.to);
                    }
                }
            }
        }
        if !dist[0].is_zero() {
            let origin = dist[0].clone();
            for value in &mut dist {
                *value = value.sub(&origin);
            }
        }
        Some(dist)
    }
}

fn eval_math_term<V: Fn(ValueId) -> Option<BigInt>, R: Fn(&ScalarTerm) -> Option<BigInt>>(
    term: &IntegerMathTerm,
    lookup_value: &V,
    lookup_read: &R,
) -> Option<BigInt> {
    match term {
        IntegerMathTerm::IntegerLiteral(literal) => Some(big_int_from_math_literal(*literal)),
        IntegerMathTerm::MathValue { value, .. } => lookup_value(*value),
        IntegerMathTerm::Embed(scalar) => eval_scalar_as_math(scalar, lookup_value, lookup_read),
        IntegerMathTerm::Add(left_term, right_term) => Some(
            eval_math_term(left_term, lookup_value, lookup_read)?.add(&eval_math_term(
                right_term,
                lookup_value,
                lookup_read,
            )?),
        ),
        IntegerMathTerm::Subtract(left_term, right_term) => Some(
            eval_math_term(left_term, lookup_value, lookup_read)?.sub(&eval_math_term(
                right_term,
                lookup_value,
                lookup_read,
            )?),
        ),
        IntegerMathTerm::Multiply(left_term, right_term) => Some(
            eval_math_term(left_term, lookup_value, lookup_read)?.mul(&eval_math_term(
                right_term,
                lookup_value,
                lookup_read,
            )?),
        ),
        IntegerMathTerm::ShiftLeft { value, count } => {
            let shifted_value = eval_math_term(value, lookup_value, lookup_read)?;
            let shift_count = eval_math_term(count, lookup_value, lookup_read)?;
            if shift_count.is_negative() {
                return None;
            }
            let shift = usize::try_from(shift_count.to_u128()?).ok()?;
            if shift > 4096 {
                return None;
            }
            Some(shifted_value.shl_bits(shift))
        }
        IntegerMathTerm::Quotient(left_term, right_term) => {
            let lv = eval_math_term(left_term, lookup_value, lookup_read)?;
            let rv = eval_math_term(right_term, lookup_value, lookup_read)?;
            let (quotient, _) = lv.div_rem(&rv)?;
            Some(quotient)
        }
        IntegerMathTerm::Remainder(left_term, right_term) => {
            let lv = eval_math_term(left_term, lookup_value, lookup_read)?;
            let rv = eval_math_term(right_term, lookup_value, lookup_read)?;
            let (_, remainder) = lv.div_rem(&rv)?;
            Some(remainder)
        }
    }
}

fn eval_scalar_as_math<V: Fn(ValueId) -> Option<BigInt>, R: Fn(&ScalarTerm) -> Option<BigInt>>(
    term: &ScalarTerm,
    lookup_value: &V,
    lookup_read: &R,
) -> Option<BigInt> {
    match term {
        semantic_vocabulary::scalar_integer_literal!() => Some(term.integer_big()?.1),
        ScalarTerm::Value { id, .. } => lookup_value(*id),
        ScalarTerm::StructuralRead { .. } => lookup_read(term),
        ScalarTerm::ExactIntegerAdd { left, right, .. } => Some(
            eval_scalar_as_math(left, lookup_value, lookup_read)?.add(&eval_scalar_as_math(
                right,
                lookup_value,
                lookup_read,
            )?),
        ),
        ScalarTerm::ExactIntegerSubtract { left, right, .. } => Some(
            eval_scalar_as_math(left, lookup_value, lookup_read)?.sub(&eval_scalar_as_math(
                right,
                lookup_value,
                lookup_read,
            )?),
        ),
        ScalarTerm::ExactIntegerMultiply { left, right, .. } => Some(
            eval_scalar_as_math(left, lookup_value, lookup_read)?.mul(&eval_scalar_as_math(
                right,
                lookup_value,
                lookup_read,
            )?),
        ),
        ScalarTerm::IntegerExactCast { operand, .. } | ScalarTerm::IntegerWiden { operand, .. } => {
            eval_scalar_as_math(operand, lookup_value, lookup_read)
        }
        semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
        | semantic_vocabulary::ScalarTerm::Application { .. }
        | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
        | semantic_vocabulary::ScalarTerm::BooleanField { .. }
        | semantic_vocabulary::ScalarTerm::IntegerField { .. }
        | semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
        | semantic_vocabulary::ScalarTerm::ViewExtent { .. }
        | semantic_vocabulary::ScalarTerm::Boolean(_)
        | semantic_vocabulary::ScalarTerm::BooleanNot { .. }
        | semantic_vocabulary::ScalarTerm::BooleanEqual { .. }
        | semantic_vocabulary::ScalarTerm::IntegerEqual { .. }
        | semantic_vocabulary::ScalarTerm::IntegerLessThan { .. }
        | semantic_vocabulary::ScalarTerm::IntegerLessOrEqual { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseAnd { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseNot { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseOr { .. }
        | semantic_vocabulary::ScalarTerm::IntegerBitwiseXor { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftLeft { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftRight { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerShiftLeft { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerShiftRight { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerDivide { .. }
        | semantic_vocabulary::ScalarTerm::ExactIntegerRemainder { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerDivide { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerRemainder { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerDivide { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerRemainder { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerAdd { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerAdd { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerSubtract { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerSubtract { .. }
        | semantic_vocabulary::ScalarTerm::WrappingIntegerMultiply { .. }
        | semantic_vocabulary::ScalarTerm::SaturatingIntegerMultiply { .. }
        | semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. }
        | semantic_vocabulary::ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

fn eval_proposition<
    S: Fn(ValueId) -> Option<(ScalarType, IntegerValue)>,
    V: Fn(ValueId) -> Option<BigInt>,
    R: Fn(&ScalarTerm) -> Option<BigInt>,
>(
    proposition: &Proposition,
    lookup_scalar: &S,
    lookup_value: &V,
    lookup_read: &R,
) -> Option<bool> {
    match proposition {
        Proposition::Truth => Some(true),
        Proposition::Falsehood => Some(false),
        Proposition::Conjunction(parts) => {
            let mut all_known = true;
            for part in parts {
                match eval_proposition(part, lookup_scalar, lookup_value, lookup_read) {
                    Some(false) => return Some(false),
                    Some(true) => {}
                    None => all_known = false,
                }
            }
            all_known.then_some(true)
        }
        Proposition::Disjunction(parts) => {
            let mut all_known = true;
            for part in parts {
                match eval_proposition(part, lookup_scalar, lookup_value, lookup_read) {
                    Some(true) => return Some(true),
                    Some(false) => {}
                    None => all_known = false,
                }
            }
            all_known.then_some(false)
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => match eval_proposition(premise, lookup_scalar, lookup_value, lookup_read) {
            Some(false) => Some(true),
            Some(true) => eval_proposition(conclusion, lookup_scalar, lookup_value, lookup_read),
            None => match eval_proposition(conclusion, lookup_scalar, lookup_value, lookup_read) {
                Some(true) => Some(true),
                _ => None,
            },
        },
        Proposition::IntegerMathLessThan(left_term, right_term) => Some(
            eval_math_term(left_term, lookup_value, lookup_read)?
                < eval_math_term(right_term, lookup_value, lookup_read)?,
        ),
        Proposition::IntegerMathLessOrEqual(left_term, right_term) => Some(
            eval_math_term(left_term, lookup_value, lookup_read)?
                <= eval_math_term(right_term, lookup_value, lookup_read)?,
        ),
        Proposition::IntegerMathEqual(left_term, right_term) => Some(
            eval_math_term(left_term, lookup_value, lookup_read)?
                == eval_math_term(right_term, lookup_value, lookup_read)?,
        ),
        Proposition::LessThan(left_term, right_term)
            if left_term.scalar_type().as_integer().is_some()
                && right_term.scalar_type().as_integer().is_some() =>
        {
            if let (Some(lv), Some(rv)) = (
                eval_scalar_as_math(left_term, lookup_value, lookup_read),
                eval_scalar_as_math(right_term, lookup_value, lookup_read),
            ) {
                return Some(lv < rv);
            }
            known_predicate_with(proposition, lookup_scalar)
        }
        Proposition::LessOrEqual(left_term, right_term)
            if left_term.scalar_type().as_integer().is_some()
                && right_term.scalar_type().as_integer().is_some() =>
        {
            if let (Some(lv), Some(rv)) = (
                eval_scalar_as_math(left_term, lookup_value, lookup_read),
                eval_scalar_as_math(right_term, lookup_value, lookup_read),
            ) {
                return Some(lv <= rv);
            }
            known_predicate_with(proposition, lookup_scalar)
        }
        Proposition::Equal(left_term, right_term)
            if left_term.scalar_type().as_integer().is_some()
                && right_term.scalar_type().as_integer().is_some() =>
        {
            if let (Some(lv), Some(rv)) = (
                eval_scalar_as_math(left_term, lookup_value, lookup_read),
                eval_scalar_as_math(right_term, lookup_value, lookup_read),
            ) {
                return Some(lv == rv);
            }
            known_predicate_with(proposition, lookup_scalar)
        }
        Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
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
        | Proposition::ModelSpecificWritten { .. } => {
            known_predicate_with(proposition, lookup_scalar)
        }
    }
}

fn proposition_mentions_any_value(proposition: &Proposition, targets: &ValueRows<bool>) -> bool {
    let mut mentioned = false;
    let _ = proposition.visit_value_ids(|id| {
        if !mentioned && targets.get(id).copied().unwrap_or(false) {
            mentioned = true;
        }
    });
    mentioned
}

fn proposition_mentions_any_read(proposition: &Proposition, reads: &[ScalarTerm]) -> bool {
    if reads.is_empty() {
        return false;
    }
    let mut mentioned = false;
    proposition.visit_scalar_terms(|term| {
        if !mentioned && reads.contains(term) {
            mentioned = true;
        }
    });
    mentioned
}

fn flatten_conjunction<'a>(proposition: &'a Proposition, out: &mut Vec<&'a Proposition>) {
    match proposition {
        Proposition::Conjunction(parts) => {
            for part in parts {
                flatten_conjunction(part, out);
            }
        }
        other @ Proposition::Truth
        | other @ Proposition::Falsehood
        | other @ Proposition::Atom(_)
        | other @ Proposition::CpuSupports(_)
        | other @ Proposition::Equal(..)
        | other @ Proposition::LessThan(..)
        | other @ Proposition::LessOrEqual(..)
        | other @ Proposition::IntegerMathEqual(..)
        | other @ Proposition::IntegerMathLessThan(..)
        | other @ Proposition::IntegerMathLessOrEqual(..)
        | other @ Proposition::IeeeFloatComparison { .. }
        | other @ Proposition::ScalarIeeeFloatComparison { .. }
        | other @ Proposition::StructuralCaseMembership { .. }
        | other @ Proposition::Disjunction(_)
        | other @ Proposition::Implication { .. }
        | other @ Proposition::ContentConservation(_)
        | other @ Proposition::FloatIntegerConversion(_)
        | other @ Proposition::IeeeFloatIntegerExact { .. }
        | other @ Proposition::IntegerIeeeFloatExact { .. }
        | other @ Proposition::DeclarationIdentity(_)
        | other @ Proposition::IsMere(_)
        | other @ Proposition::Squash(_)
        | other @ Proposition::Boxed(_)
        | other @ Proposition::Universal { .. }
        | other @ Proposition::PortWritten { .. }
        | other @ Proposition::ModelSpecificWritten { .. } => out.push(other),
    }
}

fn populate_boolean_literal(
    proposition: &Proposition,
    scalar_values: &mut ValueRows<Option<(ScalarType, IntegerValue)>>,
) {
    let mut record = |subject: &ScalarTerm, holds: bool| {
        if let ScalarTerm::Value { id, .. } = subject
            && let Some(slot) = scalar_values.get_mut(*id)
            && slot.is_none()
        {
            *slot = Some((
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                IntegerValue::Unsigned(u128::from(holds)),
            ));
        }
    };
    if let Some((left, right)) = proposition.as_equal() {
        for (subject, literal) in [(left, right), (right, left)] {
            if let ScalarTerm::Boolean(holds) = literal {
                record(subject, *holds);
            }
        }
    } else if let Proposition::Implication {
        premise,
        conclusion,
    } = proposition
        && **conclusion == Proposition::Falsehood
        && let Some((left, right)) = premise.as_equal()
    {
        for (subject, literal) in [(left, right), (right, left)] {
            if let ScalarTerm::Boolean(holds) = literal {
                record(subject, !*holds);
            }
        }
    }
}

impl Prover<'_> {
    /// When `goal` is an order goal that does not follow from the premises in
    /// scope, returns a validated integer assignment satisfying the premises
    /// and violating `goal`.
    pub(crate) fn order_counterexample(&self, goal: &Proposition) -> Option<OrderCounterexample> {
        // An assignment violating one conjunct refutes the whole requirement.
        // Each candidate must still satisfy every premise at the call or exit.
        if let Proposition::Conjunction(parts) = goal {
            return parts
                .iter()
                .find_map(|part| self.order_counterexample(part));
        }
        if let Some(cx) = self.order_counterexample_with_extra(goal, &[]) {
            return Some(cx);
        }
        // A match or branch join records its arms as a disjunction premise.
        // Try each arm as temporary extra constraints, then re-validate the
        // resulting assignment against every original assumption and axiom.
        for fact in self.facts.iter().take(64) {
            if let Proposition::Disjunction(arms) = fact.proposition() {
                for arm in arms.iter().take(8) {
                    if let Some(cx) = self.order_counterexample_with_extra(goal, &[arm]) {
                        return Some(cx);
                    }
                }
            }
        }
        None
    }

    fn order_counterexample_with_extra(
        &self,
        goal: &Proposition,
        extra_facts: &[&Proposition],
    ) -> Option<OrderCounterexample> {
        let (mut goal_atom, weighted) = match parse_atom(goal, true) {
            Some(atom) => (atom, None),
            None => {
                let (atom, term) = weighted::WeightedTerm::split_goal(goal)?;
                (atom, Some(term))
            }
        };
        let mut graph = Graph::new(self.definitions.like(None));
        // Register the goal's own subjects first so they have deterministic
        // positions and carrier bounds even when no premise mentions them.
        if let Some(subject) = &goal_atom.left.subject {
            graph.node(subject)?;
        }
        if let Some(subject) = &goal_atom.right.subject {
            graph.node(subject)?;
        }
        let mut order_fact_positions = Vec::new();
        for (index, fact) in self.facts.iter().enumerate() {
            if let Some(atom) = parse_atom(fact.proposition(), false) {
                graph.add_atom(&atom)?;
                order_fact_positions.push(index);
            }
        }
        let mut flattened_extra = Vec::new();
        for extra in extra_facts {
            flatten_conjunction(extra, &mut flattened_extra);
        }
        for prop in &flattened_extra {
            if let Some(atom) = parse_atom(prop, false) {
                graph.add_atom(&atom)?;
            }
        }
        if let Some(term) = &weighted {
            term.fix_in(&mut graph, &mut goal_atom)?;
        }
        let dist = graph.violate(&goal_atom)?;
        let subjects = graph.subjects;
        // Build concrete scalar and BigInt assignments, then evaluate derived
        // definitions (such as `2 * i` or Boolean guard results) in definition
        // order so non-order premises can be checked faithfully.
        {
            let mut scalar_values = self.definitions.like(None::<(ScalarType, IntegerValue)>);
            let mut big_values = self.definitions.like(None::<BigInt>);
            let mut read_values: Vec<(&ScalarTerm, &BigInt)> = Vec::new();
            for (index, (subject, ty)) in subjects.iter().enumerate() {
                let value = &dist[index + 1];
                match subject {
                    CounterexampleSubject::Value(id) => {
                        if let Some(slot) = big_values.get_mut(*id) {
                            *slot = Some(value.clone());
                        }
                        if let Some(integer) = ty.compact_literal(value)
                            && let Some(slot) = scalar_values.get_mut(*id)
                        {
                            *slot = Some((ScalarType::Integer(*ty), integer));
                        }
                    }
                    CounterexampleSubject::Read(term) => {
                        read_values.push((term, value));
                    }
                }
            }
            // Populate any literal Boolean equalities already in scope (for taken guards
            // and selected disjunction arms).
            for fact in &self.facts {
                populate_boolean_literal(fact.proposition(), &mut scalar_values);
            }
            for prop in &flattened_extra {
                populate_boolean_literal(prop, &mut scalar_values);
            }
            for &index in &*self.equations {
                let Some((ScalarTerm::Value { id, scalar_type }, term)) =
                    self.facts[index].proposition().as_equal()
                else {
                    continue;
                };
                if !big_values.get(*id).is_some_and(Option::is_some) {
                    let evaluated = eval_scalar_as_math(
                        term,
                        &|value_id| {
                            big_values
                                .get(value_id)
                                .and_then(|slot| slot.as_ref().cloned())
                        },
                        &|read| {
                            read_values
                                .iter()
                                .find(|&&(candidate, _)| candidate == read)
                                .map(|&(_, read_value)| read_value.clone())
                        },
                    );
                    if let Some(evaluated_value) = evaluated {
                        if let Some(slot) = big_values.get_mut(*id) {
                            *slot = Some(evaluated_value.clone());
                        }
                        if let Some(integer) = scalar_type
                            .as_integer()
                            .and_then(fixed_non_address)
                            .and_then(|ty| ty.compact_literal(&evaluated_value))
                            && let Some(slot) = scalar_values.get_mut(*id)
                            && slot.is_none()
                        {
                            *slot = Some((*scalar_type, integer));
                        }
                    }
                }
                if !scalar_values.get(*id).is_some_and(Option::is_some)
                    && let Some(calculated) = known_scalar_value_with(term, |value_id| {
                        scalar_values.get(value_id).copied().flatten()
                    })
                    && let Some(slot) = scalar_values.get_mut(*id)
                {
                    *slot = Some(calculated);
                    if let ScalarType::Integer(_) = calculated.0
                        && let Some(big_slot) = big_values.get_mut(*id)
                        && big_slot.is_none()
                    {
                        *big_slot = Some(big_int_from_integer_value(calculated.1));
                    }
                }
            }
            let lookup_scalar = |value_id: ValueId| scalar_values.get(value_id).copied().flatten();
            let lookup_value = |value_id: ValueId| {
                big_values
                    .get(value_id)
                    .and_then(|slot| slot.as_ref().cloned())
            };
            let lookup_read = |read: &ScalarTerm| {
                read_values
                    .iter()
                    .find(|&&(candidate, _)| candidate == read)
                    .map(|&(_, read_value)| read_value.clone())
            };
            // Confirm that the goal itself is violated by this assignment.
            if eval_proposition(goal, &lookup_scalar, &lookup_value, &lookup_read) != Some(false) {
                return None;
            }
            // Even an unrelated premise can make the path impossible. Only report
            // a witness after the same assignment satisfies every assumption and axiom.
            if !self.assumptions.iter().chain(self.axioms).all(|premise| {
                eval_proposition(premise, &lookup_scalar, &lookup_value, &lookup_read) == Some(true)
            }) {
                return None;
            }
        }
        // Show the checked values connected to the goal.
        let mut connected_values = self.definitions.like(false);
        let mut connected_reads = Vec::new();
        for (subject, _) in goal_atom
            .left
            .subject
            .iter()
            .chain(&goal_atom.right.subject)
            .chain(weighted.as_ref().map(|term| &term.subject))
        {
            match subject {
                CounterexampleSubject::Value(id) => {
                    if let Some(slot) = connected_values.get_mut(*id) {
                        *slot = true;
                    }
                }
                CounterexampleSubject::Read(term) => {
                    if !connected_reads.contains(term) {
                        connected_reads.push(term.clone());
                    }
                }
            }
        }
        let premise_count = self.assumptions.len() + self.axioms.len();
        let mut merged_premises = vec![false; premise_count];
        loop {
            let mut grew = false;
            for (premise_index, proposition) in
                self.assumptions.iter().chain(self.axioms).enumerate()
            {
                if merged_premises[premise_index] {
                    continue;
                }
                if !proposition_mentions_any_value(proposition, &connected_values)
                    && !proposition_mentions_any_read(proposition, &connected_reads)
                {
                    continue;
                }
                merged_premises[premise_index] = true;
                let _ = proposition.visit_value_ids(|id| {
                    if let Some(slot) = connected_values.get_mut(id)
                        && !*slot
                    {
                        *slot = true;
                        grew = true;
                    }
                });
                proposition.visit_scalar_terms(|term| {
                    if matches!(term, ScalarTerm::StructuralRead { .. })
                        && !connected_reads.contains(term)
                    {
                        connected_reads.push(term.clone());
                        grew = true;
                    }
                });
            }
            if !grew {
                break;
            }
        }
        // Keep only subjects connected to the goal, excluding internal values
        // defined as plain literals or exact copies of an already-reported read.
        let mut literal_values = self.definitions.like(false);
        let mut read_aliases: Vec<(ValueId, &ScalarTerm)> = Vec::new();
        for &index in &order_fact_positions {
            if self.facts[index].axiom.is_none() {
                continue;
            }
            if let Some((ScalarTerm::Value { id, .. }, rhs)) =
                self.facts[index].proposition().as_equal()
            {
                if rhs.integer_value().is_some() {
                    if let Some(slot) = literal_values.get_mut(*id) {
                        *slot = true;
                    }
                } else if matches!(rhs, ScalarTerm::StructuralRead { .. }) {
                    read_aliases.push((*id, rhs));
                }
            }
        }
        let mut assignments = Vec::new();
        for ((subject, _), value) in subjects.into_iter().zip(dist.into_iter().skip(1)) {
            let relevant = match &subject {
                CounterexampleSubject::Value(id) => {
                    connected_values.get(*id).copied().unwrap_or(false)
                        && !literal_values.get(*id).copied().unwrap_or(false)
                        && (connected_reads.is_empty()
                            || !read_aliases.iter().any(|&(alias, read)| {
                                alias == *id && connected_reads.contains(read)
                            }))
                }
                CounterexampleSubject::Read(term) => connected_reads.contains(term),
            };
            if relevant {
                assignments.push((subject, value));
            }
        }
        if assignments.is_empty() {
            return None;
        }
        // Deterministic ordering: goal subjects first (already registered first),
        // keeping stable order for readability.
        Some(OrderCounterexample { assignments })
    }
}
