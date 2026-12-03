//! Difference-constraint counterexample search for unproved order goals.
//!
//! When an order goal (`<`, `<=`, `==`, or `!=`) is not proved from the facts
//! in scope, Bellman-Ford over the order atoms and carrier bounds produces a
//! candidate integer assignment violating the goal. The assignment is emitted
//! only after re-checking every premise and semantic axiom in scope against it,
//! so a goal that follows from non-order premises (such as `2 * i <= n` and
//! `n <= 2 * j` implying `i <= j`) never receives a spurious counterexample.

use super::super::super::Prover;
use bignum::BigInt;
use semantic_vocabulary::{
    IntegerCarrier, IntegerMathLiteral, IntegerMathTerm, IntegerSign, IntegerType, IntegerValue,
    Proposition, ScalarTerm, ScalarType, ValueId,
};
use terminal_semantics::inhabitation::{known_predicate_with, known_scalar_value_with};

/// Maximum difference-constraint graph size solved for a counterexample.
const MAX_COUNTEREXAMPLE_NODES: usize = 512;
const MAX_COUNTEREXAMPLE_EDGES: usize = 4_096;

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
    subject: Option<(CounterexampleSubject, IntegerType)>,
    offset: BigInt,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AtomRelation {
    LessThan,
    LessOrEqual,
    Equal,
    NotEqual,
}

struct OrderAtom {
    left: OrderTerm,
    right: OrderTerm,
    relation: AtomRelation,
}

#[derive(Clone)]
struct Edge {
    from: usize,
    to: usize,
    weight: BigInt,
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
        IntegerValue::Unsigned(n) => BigInt::from_u128(n),
        IntegerValue::Signed(n) => {
            let magnitude = BigInt::from_u128(n.unsigned_abs());
            if n < 0 { magnitude.negate() } else { magnitude }
        }
    }
}

fn big_int_pow2(shift: usize) -> BigInt {
    let mut result = BigInt::from_u64(1);
    let mut base = BigInt::from_u64(2);
    let mut exp = shift;
    while exp > 0 {
        if exp & 1 == 1 {
            result = result.mul(&base);
        }
        exp >>= 1;
        if exp > 0 {
            base = base.mul(&base);
        }
    }
    result
}

fn carrier_bounds(ty: IntegerType) -> Option<(BigInt, BigInt)> {
    if ty.carrier() != IntegerCarrier::Fixed || ty.is_address() {
        return None;
    }
    let bits = ty.bits()?;
    if bits == 0 || bits > 4096 {
        return None;
    }
    let one = BigInt::from_u64(1);
    match ty.sign() {
        IntegerSign::Unsigned => {
            let max = big_int_pow2(bits as usize).sub(&one);
            Some((BigInt::zero(), max))
        }
        IntegerSign::Signed => {
            let half = big_int_pow2((bits - 1) as usize);
            let min = half.negate();
            let max = half.sub(&one);
            Some((min, max))
        }
    }
}

fn integer_value_from_big_int(ty: IntegerType, value: &BigInt) -> Option<IntegerValue> {
    let (min, max) = carrier_bounds(ty)?;
    if value < &min || value > &max {
        return None;
    }
    let magnitude = value.abs().to_u128()?;
    let candidate = match ty.sign() {
        IntegerSign::Unsigned => {
            if value.is_negative() {
                return None;
            }
            IntegerValue::Unsigned(magnitude)
        }
        IntegerSign::Signed => {
            if value.is_negative() {
                if magnitude == (1u128 << 127) {
                    IntegerValue::Signed(i128::MIN)
                } else {
                    IntegerValue::Signed(-i128::try_from(magnitude).ok()?)
                }
            } else {
                IntegerValue::Signed(i128::try_from(magnitude).ok()?)
            }
        }
    };
    Some(candidate)
}

fn fixed_non_address(ty: IntegerType) -> Option<IntegerType> {
    (ty.carrier() == IntegerCarrier::Fixed && !ty.is_address()).then_some(ty)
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
        ScalarTerm::Integer { value, .. } => Some(OrderTerm {
            subject: None,
            offset: big_int_from_integer_value(*value),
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
        _ => None,
    }
}

fn parse_atom(proposition: &Proposition, allow_not_equal: bool) -> Option<OrderAtom> {
    match proposition {
        Proposition::LessThan(l, r) => Some(OrderAtom {
            left: parse_scalar_term(l)?,
            right: parse_scalar_term(r)?,
            relation: AtomRelation::LessThan,
        }),
        Proposition::LessOrEqual(l, r) => Some(OrderAtom {
            left: parse_scalar_term(l)?,
            right: parse_scalar_term(r)?,
            relation: AtomRelation::LessOrEqual,
        }),
        Proposition::Equal(l, r) => Some(OrderAtom {
            left: parse_scalar_term(l)?,
            right: parse_scalar_term(r)?,
            relation: AtomRelation::Equal,
        }),
        Proposition::IntegerMathLessThan(l, r) => Some(OrderAtom {
            left: parse_math_term(l)?,
            right: parse_math_term(r)?,
            relation: AtomRelation::LessThan,
        }),
        Proposition::IntegerMathLessOrEqual(l, r) => Some(OrderAtom {
            left: parse_math_term(l)?,
            right: parse_math_term(r)?,
            relation: AtomRelation::LessOrEqual,
        }),
        Proposition::IntegerMathEqual(l, r) => Some(OrderAtom {
            left: parse_math_term(l)?,
            right: parse_math_term(r)?,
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
        _ => None,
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
                    .all(|term| term.integer_value().is_some() || parse_scalar_term(term).is_some())
        }
        Proposition::Implication {
            premise,
            conclusion,
        } if **conclusion == Proposition::Falsehood => floor_allows_closed_comparison(premise),
        _ => true,
    }
}

struct Graph {
    /// Node `0` is the constant zero. Nodes `1..` index into `subjects[node - 1]`.
    subjects: Vec<(CounterexampleSubject, IntegerType)>,
    edges: Vec<Edge>,
}

impl Graph {
    fn new() -> Self {
        Self {
            subjects: Vec::new(),
            edges: Vec::new(),
        }
    }

    fn node(&mut self, subject: &(CounterexampleSubject, IntegerType)) -> Option<usize> {
        if let Some(position) = self
            .subjects
            .iter()
            .position(|(existing, _)| existing == &subject.0)
        {
            return Some(position + 1);
        }
        if self.subjects.len() + 1 >= MAX_COUNTEREXAMPLE_NODES {
            return None;
        }
        let (min, max) = carrier_bounds(subject.1)?;
        self.subjects.push(subject.clone());
        let id = self.subjects.len();
        // `min <= x` <=> `0 - x <= -min`, `x <= max` <=> `x - 0 <= max`.
        self.push_edge(id, 0, min.negate())?;
        self.push_edge(0, id, max)?;
        Some(id)
    }

    fn push_edge(&mut self, from: usize, to: usize, weight: BigInt) -> Option<()> {
        if self.edges.len() >= MAX_COUNTEREXAMPLE_EDGES {
            return None;
        }
        self.edges.push(Edge { from, to, weight });
        Some(())
    }

    fn add_le(&mut self, left: &OrderTerm, right: &OrderTerm, strict: bool) -> Option<()> {
        let u = match &left.subject {
            Some(subject) => self.node(subject)?,
            None => 0,
        };
        let v = match &right.subject {
            Some(subject) => self.node(subject)?,
            None => 0,
        };
        // `u + c1 <= v + c2` <=> `u - v <= c2 - c1` (subtract 1 for strict).
        let mut weight = right.offset.sub(&left.offset);
        if strict {
            weight = weight.sub(&BigInt::from_u64(1));
        }
        self.push_edge(v, u, weight)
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

    /// Bellman-Ford shortest paths from a super-source at 0, shifted so `dist[0] == 0`.
    fn solve(&self) -> Option<Vec<BigInt>> {
        let count = self.subjects.len() + 1;
        let mut dist = vec![BigInt::zero(); count];
        for _ in 1..count {
            let mut changed = false;
            for edge in &self.edges {
                let candidate = dist[edge.from].add(&edge.weight);
                if candidate < dist[edge.to] {
                    dist[edge.to] = candidate;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for edge in &self.edges {
            if dist[edge.from].add(&edge.weight) < dist[edge.to] {
                return None;
            }
        }
        let origin = dist[0].clone();
        for value in &mut dist {
            *value = value.sub(&origin);
        }
        Some(dist)
    }
}

fn eval_math_term(
    term: &IntegerMathTerm,
    lookup_value: &dyn Fn(ValueId) -> Option<BigInt>,
    lookup_read: &dyn Fn(&ScalarTerm) -> Option<BigInt>,
) -> Option<BigInt> {
    match term {
        IntegerMathTerm::IntegerLiteral(literal) => Some(big_int_from_math_literal(*literal)),
        IntegerMathTerm::MathValue { value, .. } => lookup_value(*value),
        IntegerMathTerm::Embed(scalar) => eval_scalar_as_math(scalar, lookup_value, lookup_read),
        IntegerMathTerm::Add(l, r) => Some(
            eval_math_term(l, lookup_value, lookup_read)?.add(&eval_math_term(
                r,
                lookup_value,
                lookup_read,
            )?),
        ),
        IntegerMathTerm::Subtract(l, r) => Some(
            eval_math_term(l, lookup_value, lookup_read)?.sub(&eval_math_term(
                r,
                lookup_value,
                lookup_read,
            )?),
        ),
        IntegerMathTerm::Multiply(l, r) => Some(
            eval_math_term(l, lookup_value, lookup_read)?.mul(&eval_math_term(
                r,
                lookup_value,
                lookup_read,
            )?),
        ),
        IntegerMathTerm::ShiftLeft { value, count } => {
            let v = eval_math_term(value, lookup_value, lookup_read)?;
            let c = eval_math_term(count, lookup_value, lookup_read)?;
            if c.is_negative() {
                return None;
            }
            let shift = usize::try_from(c.to_u128()?).ok()?;
            if shift > 4096 {
                return None;
            }
            Some(v.mul(&big_int_pow2(shift)))
        }
        IntegerMathTerm::Quotient(l, r) => {
            let lv = eval_math_term(l, lookup_value, lookup_read)?;
            let rv = eval_math_term(r, lookup_value, lookup_read)?;
            let (q, _) = lv.div_rem(&rv)?;
            Some(q)
        }
        IntegerMathTerm::Remainder(l, r) => {
            let lv = eval_math_term(l, lookup_value, lookup_read)?;
            let rv = eval_math_term(r, lookup_value, lookup_read)?;
            let (_, rem) = lv.div_rem(&rv)?;
            Some(rem)
        }
    }
}

fn eval_scalar_as_math(
    term: &ScalarTerm,
    lookup_value: &dyn Fn(ValueId) -> Option<BigInt>,
    lookup_read: &dyn Fn(&ScalarTerm) -> Option<BigInt>,
) -> Option<BigInt> {
    match term {
        ScalarTerm::Integer { value, .. } => Some(big_int_from_integer_value(*value)),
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
        _ => None,
    }
}

fn eval_proposition(
    proposition: &Proposition,
    lookup_scalar: &dyn Fn(ValueId) -> Option<(ScalarType, IntegerValue)>,
    lookup_value: &dyn Fn(ValueId) -> Option<BigInt>,
    lookup_read: &dyn Fn(&ScalarTerm) -> Option<BigInt>,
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
        Proposition::IntegerMathLessThan(l, r) => Some(
            eval_math_term(l, lookup_value, lookup_read)?
                < eval_math_term(r, lookup_value, lookup_read)?,
        ),
        Proposition::IntegerMathLessOrEqual(l, r) => Some(
            eval_math_term(l, lookup_value, lookup_read)?
                <= eval_math_term(r, lookup_value, lookup_read)?,
        ),
        Proposition::IntegerMathEqual(l, r) => Some(
            eval_math_term(l, lookup_value, lookup_read)?
                == eval_math_term(r, lookup_value, lookup_read)?,
        ),
        Proposition::LessThan(l, r)
            if l.scalar_type().as_integer().is_some() && r.scalar_type().as_integer().is_some() =>
        {
            if let (Some(lv), Some(rv)) = (
                eval_scalar_as_math(l, lookup_value, lookup_read),
                eval_scalar_as_math(r, lookup_value, lookup_read),
            ) {
                return Some(lv < rv);
            }
            known_predicate_with(proposition, lookup_scalar)
        }
        Proposition::LessOrEqual(l, r)
            if l.scalar_type().as_integer().is_some() && r.scalar_type().as_integer().is_some() =>
        {
            if let (Some(lv), Some(rv)) = (
                eval_scalar_as_math(l, lookup_value, lookup_read),
                eval_scalar_as_math(r, lookup_value, lookup_read),
            ) {
                return Some(lv <= rv);
            }
            known_predicate_with(proposition, lookup_scalar)
        }
        Proposition::Equal(l, r)
            if l.scalar_type().as_integer().is_some() && r.scalar_type().as_integer().is_some() =>
        {
            if let (Some(lv), Some(rv)) = (
                eval_scalar_as_math(l, lookup_value, lookup_read),
                eval_scalar_as_math(r, lookup_value, lookup_read),
            ) {
                return Some(lv == rv);
            }
            known_predicate_with(proposition, lookup_scalar)
        }
        _ => known_predicate_with(proposition, lookup_scalar),
    }
}

fn proposition_mentions_any_value(proposition: &Proposition, targets: &[ValueId]) -> bool {
    let mut mentioned = false;
    let _ = proposition.visit_value_ids(|id| {
        if targets.binary_search(&id).is_ok() {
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

impl Prover<'_> {
    /// When `goal` is an order goal that does not follow from the premises in
    /// scope, returns a validated integer assignment satisfying the premises
    /// and violating `goal`.
    pub(crate) fn order_counterexample(&self, goal: &Proposition) -> Option<OrderCounterexample> {
        let goal_atom = parse_atom(goal, true)?;
        let mut base = Graph::new();
        // Register the goal's own subjects first so they have deterministic
        // positions and carrier bounds even when no premise mentions them.
        if let Some(subject) = &goal_atom.left.subject {
            base.node(subject)?;
        }
        if let Some(subject) = &goal_atom.right.subject {
            base.node(subject)?;
        }
        let mut order_fact_positions = Vec::new();
        for (index, fact) in self.facts.iter().enumerate() {
            if let Some(atom) = parse_atom(fact.proposition(), false) {
                base.add_atom(&atom)?;
                order_fact_positions.push(index);
            }
        }
        let dist = match goal_atom.relation {
            AtomRelation::LessOrEqual => {
                let mut g = Graph {
                    subjects: base.subjects.clone(),
                    edges: base.edges.clone(),
                };
                g.add_le(&goal_atom.right, &goal_atom.left, true)?;
                g.solve()?
            }
            AtomRelation::LessThan => {
                let mut g = Graph {
                    subjects: base.subjects.clone(),
                    edges: base.edges.clone(),
                };
                g.add_le(&goal_atom.right, &goal_atom.left, false)?;
                g.solve()?
            }
            AtomRelation::NotEqual => {
                let mut g = Graph {
                    subjects: base.subjects.clone(),
                    edges: base.edges.clone(),
                };
                g.add_le(&goal_atom.left, &goal_atom.right, false)?;
                g.add_le(&goal_atom.right, &goal_atom.left, false)?;
                g.solve()?
            }
            AtomRelation::Equal => {
                let mut first = Graph {
                    subjects: base.subjects.clone(),
                    edges: base.edges.clone(),
                };
                first.add_le(&goal_atom.left, &goal_atom.right, true)?;
                if let Some(solution) = first.solve() {
                    solution
                } else {
                    let mut second = Graph {
                        subjects: base.subjects.clone(),
                        edges: base.edges.clone(),
                    };
                    second.add_le(&goal_atom.right, &goal_atom.left, true)?;
                    second.solve()?
                }
            }
        };
        let subjects = base.subjects;
        // Build concrete scalar and BigInt assignments, then evaluate derived
        // definitions (such as `2 * i` or Boolean guard results) in definition
        // order so non-order premises can be checked faithfully.
        let mut scalar_values = self.definitions.like(None::<(ScalarType, IntegerValue)>);
        let mut big_values = self.definitions.like(None::<BigInt>);
        let mut read_values: Vec<(ScalarTerm, BigInt)> = Vec::new();
        for (index, (subject, ty)) in subjects.iter().enumerate() {
            let value = &dist[index + 1];
            match subject {
                CounterexampleSubject::Value(id) => {
                    if let Some(slot) = big_values.get_mut(*id) {
                        *slot = Some(value.clone());
                    }
                    if let Some(integer) = integer_value_from_big_int(*ty, value)
                        && let Some(slot) = scalar_values.get_mut(*id)
                    {
                        *slot = Some((ScalarType::Integer(*ty), integer));
                    }
                }
                CounterexampleSubject::Read(term) => {
                    read_values.push((term.clone(), value.clone()));
                }
            }
        }
        // Populate any literal Boolean equalities already in scope (for taken guards).
        for fact in &self.facts {
            if let Some((left, right)) = fact.proposition().as_equal() {
                for (subject, literal) in [(left, right), (right, left)] {
                    if let (ScalarTerm::Value { id, .. }, ScalarTerm::Boolean(holds)) =
                        (subject, literal)
                        && let Some(slot) = scalar_values.get_mut(*id)
                        && slot.is_none()
                    {
                        *slot = Some((
                            ScalarType::Boolean,
                            IntegerValue::Unsigned(u128::from(*holds)),
                        ));
                    }
                }
            }
        }
        for &index in &self.equations {
            let Some((ScalarTerm::Value { id, scalar_type }, term)) =
                self.facts[index].proposition().as_equal()
            else {
                continue;
            };
            if big_values.get(*id).is_none_or(Option::is_none) {
                let evaluated = eval_scalar_as_math(
                    term,
                    &|v| big_values.get(v).and_then(|slot| slot.as_ref().cloned()),
                    &|read| {
                        read_values
                            .iter()
                            .find(|(candidate, _)| candidate == read)
                            .map(|(_, val)| val.clone())
                    },
                );
                if let Some(val) = evaluated {
                    if let Some(slot) = big_values.get_mut(*id) {
                        *slot = Some(val.clone());
                    }
                    if let Some(integer) = scalar_type
                        .as_integer()
                        .and_then(|ty| integer_value_from_big_int(ty, &val))
                        && let Some(slot) = scalar_values.get_mut(*id)
                        && slot.is_none()
                    {
                        *slot = Some((*scalar_type, integer));
                    }
                }
            }
            if scalar_values.get(*id).is_none_or(Option::is_none)
                && let Some(calculated) =
                    known_scalar_value_with(term, |v| scalar_values.get(v).copied().flatten())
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
        let lookup_scalar = |v: ValueId| scalar_values.get(v).copied().flatten();
        let lookup_value = |v: ValueId| big_values.get(v).and_then(|slot| slot.as_ref().cloned());
        let lookup_read = |read: &ScalarTerm| {
            read_values
                .iter()
                .find(|(candidate, _)| candidate == read)
                .map(|(_, val)| val.clone())
        };
        // Confirm that the goal itself is violated by this assignment.
        if eval_proposition(goal, &lookup_scalar, &lookup_value, &lookup_read) != Some(false) {
            return None;
        }
        // Compute the subjects connected to the goal through any premise or axiom
        // so we verify every non-order premise touching the goal's variables.
        let mut connected_values = Vec::new();
        let mut connected_reads = Vec::new();
        for endpoint in [&goal_atom.left, &goal_atom.right] {
            if let Some((subject, _)) = &endpoint.subject {
                match subject {
                    CounterexampleSubject::Value(id) => connected_values.push(*id),
                    CounterexampleSubject::Read(term) => connected_reads.push(term.clone()),
                }
            }
        }
        connected_values.sort_unstable();
        connected_values.dedup();
        loop {
            let before = connected_values.len() + connected_reads.len();
            for proposition in self.assumptions.iter().chain(self.axioms) {
                if !proposition_mentions_any_value(proposition, &connected_values)
                    && !proposition_mentions_any_read(proposition, &connected_reads)
                {
                    continue;
                }
                let _ = proposition.visit_value_ids(|id| {
                    if let Err(pos) = connected_values.binary_search(&id) {
                        connected_values.insert(pos, id);
                    }
                });
                proposition.visit_scalar_terms(|term| {
                    if matches!(term, ScalarTerm::StructuralRead { .. })
                        && !connected_reads.contains(term)
                    {
                        connected_reads.push(term.clone());
                    }
                });
            }
            if connected_values.len() + connected_reads.len() == before {
                break;
            }
        }
        // Validate every assumption and axiom in scope. Any premise that
        // evaluates to false (such as `2 * i <= n`), or any non-order premise
        // touching the goal's connected component that cannot be confirmed true,
        // disqualifies this candidate counterexample.
        for proposition in self.assumptions.iter().chain(self.axioms) {
            match eval_proposition(proposition, &lookup_scalar, &lookup_value, &lookup_read) {
                Some(true) => {}
                Some(false) => return None,
                None => {
                    if parse_atom(proposition, false).is_some() {
                        continue;
                    }
                    if proposition_mentions_any_value(proposition, &connected_values)
                        || proposition_mentions_any_read(proposition, &connected_reads)
                    {
                        return None;
                    }
                }
            }
        }
        // Keep only subjects connected to the goal, excluding internal values
        // defined as plain literals or exact copies of an already-reported read.
        let mut literal_values = Vec::new();
        let mut read_aliases = Vec::new();
        for &index in &order_fact_positions {
            if let Some((ScalarTerm::Value { id, .. }, rhs)) =
                self.facts[index].proposition().as_equal()
            {
                if rhs.integer_value().is_some() && self.facts[index].axiom.is_some() {
                    literal_values.push(*id);
                } else if matches!(rhs, ScalarTerm::StructuralRead { .. })
                    && self.facts[index].axiom.is_some()
                {
                    read_aliases.push((*id, rhs.clone()));
                }
            }
        }
        let mut assignments = Vec::new();
        for (index, (subject, _)) in subjects.into_iter().enumerate() {
            let value = dist[index + 1].clone();
            let relevant = match &subject {
                CounterexampleSubject::Value(id) => {
                    connected_values.binary_search(id).is_ok()
                        && !literal_values.contains(id)
                        && !read_aliases
                            .iter()
                            .any(|(alias, read)| alias == id && connected_reads.contains(read))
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
