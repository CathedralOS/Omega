// Range goals at parameter widths (`u<N>`, `i<N>`) and wide fixed widths (`N > 128`) using symbolic power-of-two carrier endpoints.
//
// A width-generic body is judged once with its width `N` as a rigid `u64` input
// (`wiki/spec/language/numeric_values.md`, "Width-indexed integers"). Its
// carrier endpoints are terms over `N` (`2^N - 1` unsigned; `-2^(N-1)` and
// `2^(N-1) - 1` signed via `IntegerMathTerm::carrier_maximum`), so the literal
// bounds carried by the rest of `Prover` say nothing about them.
//
// We prove `sum <= endpoint` (or `endpoint <= sum`) by bounding each operand
// from its carrier endpoint (`IntegerCarrierBound`), literal equality, exact
// cast (`IntegerCastBound`), or hypothesis order (with `IntegerOrderDiscreteness`
// for strict orders), translating the bounds together via
// `IntegerMathOrderTranslation`, and meeting the endpoint with ring
// normalization (`ClosedIntegerRelation`) or `IntegerPowerOfTwoOrder`
// (`m <= N => 2^m <= 2^N`). Wrapping, saturating, and trapping arithmetic at a
// parameter width are refused earlier in `prepared_typed_trees_to_lowered_program`.

use std::sync::Arc;

use proof_admission::{PrimitiveJudgment, ProofRule, compare_integer_math_terms, decide_primitive};
use semantic_vocabulary::{
    IntegerMathTerm, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType, ValueId,
};

use super::super::{
    BoundFactCursor, Direction, ProofNode, Prover, Unproven, chain_math, ends, flip, node,
    primitive, translate,
};

/// Returns true if `integer` uses `2^N - 1` or `±2^(N-1)` power-of-two bounds
/// (a parameter width `u<N>`/`i<N>` or a fixed width `N > 128` too wide for `IntegerValue`).
fn has_width_power_endpoint(integer: IntegerType) -> bool {
    integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed
        && (integer.minimum_value().is_none() || integer.maximum_value().is_none())
}

/// Returns true if `term` refers to a parameter-width or wide fixed integer
/// type, or `2^N`/`2^(N-1)` for a width parameter `N` (`width`). Shifting any
/// other value by a variable count is an ordinary shift, not a width bound.
pub(in crate::proofs::prove) fn mentions_parameter_width<W: Fn(ValueId) -> bool>(
    term: &IntegerMathTerm,
    width: &W,
) -> bool {
    match term {
        IntegerMathTerm::MathValue { source_type, .. } => has_width_power_endpoint(*source_type),
        IntegerMathTerm::Embed(term) => term
            .scalar_type()
            .as_integer()
            .is_some_and(has_width_power_endpoint),
        IntegerMathTerm::ShiftLeft { value, count }
            if **value == IntegerMathTerm::literal(IntegerValue::Unsigned(1))
                && width_exponent(count).is_some_and(width) =>
        {
            true
        }
        IntegerMathTerm::IntegerLiteral(_) => false,
        IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => term
            .operands()
            .into_iter()
            .any(|operand| mentions_parameter_width(operand, width)),
    }
}

/// Extracts width parameter `N` from exponent `N` or `N - 1`.
fn width_exponent(count: &IntegerMathTerm) -> Option<ValueId> {
    let binder = |term: &IntegerMathTerm| match term {
        IntegerMathTerm::MathValue { source_type, value }
            if *source_type == IntegerType::width_binder() =>
        {
            Some(*value)
        }
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => None,
    };
    match count {
        IntegerMathTerm::Subtract(width, one)
            if **one == IntegerMathTerm::literal(IntegerValue::Unsigned(1)) =>
        {
            binder(width)
        }
        count @ IntegerMathTerm::IntegerLiteral(_)
        | count @ IntegerMathTerm::MathValue { .. }
        | count @ IntegerMathTerm::Embed(_)
        | count @ IntegerMathTerm::Add(..)
        | count @ IntegerMathTerm::Subtract(..)
        | count @ IntegerMathTerm::Multiply(..)
        | count @ IntegerMathTerm::ShiftLeft { .. }
        | count @ IntegerMathTerm::Quotient(..)
        | count @ IntegerMathTerm::Remainder(..) => binder(count),
    }
}

/// Returns true if `left <= right` matches what this module proves: one side
/// is a value, literal, sum, or difference, the other is a bound, and a
/// parameter width appears.
pub(in crate::proofs::prove) fn covered<W: Fn(ValueId) -> bool>(
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
    width: &W,
) -> bool {
    (mentions_parameter_width(left, width) || mentions_parameter_width(right, width))
        && (expression(left).is_some() || expression(right).is_some())
}

#[derive(Clone, Copy)]
enum WidthExpression<'a> {
    Leaf(&'a IntegerMathTerm),
    Add(&'a IntegerMathTerm, &'a IntegerMathTerm),
    Subtract(&'a IntegerMathTerm, &'a IntegerMathTerm),
}

/// Parses one side of a width goal as a single leaf, sum, or difference.
fn expression(term: &IntegerMathTerm) -> Option<WidthExpression<'_>> {
    let leaf = |term: &IntegerMathTerm| {
        matches!(
            term,
            IntegerMathTerm::MathValue { .. } | IntegerMathTerm::IntegerLiteral(_)
        )
    };
    match term {
        IntegerMathTerm::Add(left, right) if leaf(left) && leaf(right) => {
            Some(WidthExpression::Add(left.as_ref(), right.as_ref()))
        }
        IntegerMathTerm::Subtract(left, right) if leaf(left) && leaf(right) => {
            Some(WidthExpression::Subtract(left.as_ref(), right.as_ref()))
        }
        term if leaf(term) => Some(WidthExpression::Leaf(term)),
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => None,
    }
}

fn flip_direction(direction: Direction) -> Direction {
    match direction {
        Direction::Upper => Direction::Lower,
        Direction::Lower => Direction::Upper,
    }
}

fn literal(value: i128) -> IntegerMathTerm {
    IntegerMathTerm::literal(IntegerValue::Signed(value))
}

fn add(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Add(Box::new(left), Box::new(right))
}

fn subtract(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Subtract(Box::new(left), Box::new(right))
}

fn order(low: IntegerMathTerm, high: IntegerMathTerm) -> Proposition {
    Proposition::IntegerMathLessOrEqual(low, high)
}

/// Collects the exponent of every symbolic power of two in `term`.
fn exponents(term: &IntegerMathTerm, found: &mut Vec<IntegerMathTerm>) {
    match term {
        IntegerMathTerm::ShiftLeft { value, count }
            if width_exponent(count).is_some()
                && **value == IntegerMathTerm::literal(IntegerValue::Unsigned(1)) =>
        {
            if !found.contains(count) {
                found.push(count.as_ref().clone());
            }
        }
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => {
            for operand in term.operands() {
                exponents(operand, found);
            }
        }
    }
}

impl Prover<'_> {
    /// Index widths only when a rule asks about a parameter in this value scope.
    pub(in crate::proofs::prove) fn is_width_binder(&self, candidate: ValueId) -> bool {
        self.width_binders
            .get_or_init(|| {
                let mut binders = Vec::new();
                for position in 0..self.values.count() {
                    let value = self
                        .values
                        .identity(position)
                        .expect("proof value owner retains each actual input identity");
                    if let Some(ScalarType::Integer(integer)) = self.values.scalar_type(value)
                        && let Some(semantic_vocabulary::IntegerWidth::Parameter(parameter)) =
                            integer.width()
                    {
                        binders.push(parameter.value);
                    }
                }
                binders.sort_unstable();
                binders.dedup();
                std::sync::Arc::from(binders)
            })
            .binary_search(&candidate)
            .is_ok()
    }

    /// Proves `left <= right` when a parameter width appears.
    pub(in crate::proofs::prove) fn width_goal(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Result<ProofNode, Unproven> {
        let mut attempts = Vec::with_capacity(2);
        if let Some(expr) = expression(left) {
            attempts.push((expr, Direction::Upper, right));
        }
        if let Some(expr) = expression(right) {
            attempts.push((expr, Direction::Lower, left));
        }
        if attempts.is_empty() {
            return Err("a width goal over no sum of values");
        }
        for (expr, direction, endpoint) in attempts {
            if let Some(proof) = self.width_goal_directed(left, right, expr, direction, endpoint) {
                return Ok(proof);
            }
        }
        Err("no bound of the operands meets the width's endpoint")
    }

    fn width_goal_directed(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
        expression: WidthExpression<'_>,
        direction: Direction,
        endpoint: &IntegerMathTerm,
    ) -> Option<ProofNode> {
        let totals: Vec<ProofNode> = match expression {
            WidthExpression::Leaf(operand) => self.operand_bounds(operand, direction),
            WidthExpression::Add(first, second) => {
                let first_bounds = self.operand_bounds(first, direction);
                let second_bounds = self.operand_bounds(second, direction);
                let mut results = Vec::new();
                for first_bound in &first_bounds {
                    for second_bound in &second_bounds {
                        if let Some(total) = self.total_add(first_bound, second_bound, direction) {
                            results.push(total);
                        }
                    }
                }
                results
            }
            WidthExpression::Subtract(first, second) => {
                let first_bounds = self.operand_bounds(first, direction);
                let second_bounds = self.operand_bounds(second, flip_direction(direction));
                let mut results = Vec::new();
                for first_bound in &first_bounds {
                    for second_bound in &second_bounds {
                        if let Some(total) =
                            self.total_subtract(first, second, first_bound, second_bound, direction)
                        {
                            results.push(total);
                        }
                    }
                }
                results
            }
        };
        for total in totals {
            let Some((low, high)) = ends(&total) else {
                continue;
            };
            let meet = match direction {
                Direction::Upper => self.width_order(high, endpoint).or_else(|| {
                    self.operand_bounds(endpoint, Direction::Lower)
                        .into_iter()
                        .find_map(|bound| {
                            let (bound_low, _) = ends(&bound)?;
                            let bridge = self.width_order(high, bound_low)?;
                            chain_math(bridge, bound)
                        })
                }),
                Direction::Lower => self.width_order(endpoint, low).or_else(|| {
                    self.operand_bounds(endpoint, Direction::Upper)
                        .into_iter()
                        .find_map(|bound| {
                            let (_, bound_high) = ends(&bound)?;
                            let bridge = self.width_order(bound_high, low)?;
                            chain_math(bound, bridge)
                        })
                }),
            };
            let Some(meet) = meet else {
                continue;
            };
            let proof = match direction {
                Direction::Upper => chain_math(total, meet),
                Direction::Lower => chain_math(meet, total),
            };
            if let Some(proof) = proof
                && matches!(
                    &proof.conclusion,
                    Proposition::IntegerMathLessOrEqual(l, r) if l == left && r == right
                )
            {
                return Some(proof);
            }
        }
        None
    }

    /// Collects known `operand <= bound` (or `bound <= operand` for `Lower`) proofs.
    fn operand_bounds(
        &mut self,
        operand: &IntegerMathTerm,
        direction: Direction,
    ) -> Vec<ProofNode> {
        let mut bounds = Vec::new();
        match operand {
            IntegerMathTerm::IntegerLiteral(_) => {
                bounds.extend(self.closed_math_le(operand, operand));
            }
            IntegerMathTerm::MathValue { source_type, value } => {
                let subject = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
                bounds.extend(self.value_bounds(&subject, *source_type, direction, 2));
            }
            IntegerMathTerm::Embed(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => {}
        }
        bounds
    }

    fn value_bounds(
        &mut self,
        subject: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
        depth: usize,
    ) -> Vec<ProofNode> {
        let mut bounds = Vec::new();
        let ScalarTerm::Value { id, .. } = subject else {
            return bounds;
        };
        let value = IntegerMathTerm::MathValue {
            source_type: integer,
            value: *id,
        };
        bounds.extend(self.carrier_endpoint(&value, integer, direction));
        let tracked = self.bound_facts().tracks_value(*id);
        let mut cursor = BoundFactCursor::default();
        let mut linear_index = 0usize;
        while let Some(index) = if tracked {
            self.bound_facts().next(*id, &mut cursor)
        } else if linear_index < self.facts.len() {
            let next_index = linear_index;
            linear_index += 1;
            Some(next_index)
        } else {
            None
        } {
            let axiom = self.facts[index].axiom;
            let relevant = match self.facts[index].proposition() {
                Proposition::Equal(left, ScalarTerm::Integer { .. }) => left == subject,
                Proposition::Equal(left, ScalarTerm::IntegerExactCast { .. }) => {
                    left == subject && depth > 0
                }
                Proposition::LessThan(low, high) | Proposition::LessOrEqual(low, high)
                    if low != high && low.scalar_type() == high.scalar_type() =>
                {
                    match direction {
                        Direction::Upper => low == subject,
                        Direction::Lower => high == subject,
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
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
                | Proposition::ModelSpecificWritten { .. } => false,
            };
            if !relevant {
                continue;
            }
            let proposition = self.facts[index].proposition().clone();
            match &proposition {
                // Literal bound from an equality fact.
                Proposition::Equal(left, literal @ ScalarTerm::Integer { .. })
                    if left == subject =>
                {
                    let proof = self.facts[index].proof(&self.facts);
                    let oriented = match direction {
                        Direction::Upper => Some(proof),
                        Direction::Lower => flip(proof).ok(),
                    };
                    let Some(oriented) = oriented else { continue };
                    let (low, high) = match direction {
                        Direction::Upper => (value.clone(), lift(literal)),
                        Direction::Lower => (lift(literal), value.clone()),
                    };
                    bounds.push(node(
                        order(low, high),
                        ProofRule::IntegerOrderWeakening {
                            relation: Arc::new(oriented),
                        },
                    ));
                }
                // Exact cast preserves its operand's value.
                Proposition::Equal(
                    left,
                    ScalarTerm::IntegerExactCast {
                        source_type,
                        operand,
                        ..
                    },
                ) if left == subject && depth > 0 => {
                    let Some(axiom) = axiom else { continue };
                    for root in self.value_bounds(operand, *source_type, direction, depth - 1) {
                        let Some((low, high)) = ends(&root) else {
                            continue;
                        };
                        let conclusion = match direction {
                            Direction::Upper => order(value.clone(), high.clone()),
                            Direction::Lower => order(low.clone(), value.clone()),
                        };
                        bounds.push(node(
                            conclusion,
                            ProofRule::IntegerCastBound {
                                root_bound: Arc::new(root),
                                witness: std::sync::Arc::new(
                                    proof_admission::IntegerCastChainWitness {
                                        root: operand.as_ref().clone(),
                                        target: subject.clone(),
                                        definition_axioms: vec![axiom],
                                    },
                                ),
                            },
                        ));
                    }
                }
                // Ordering against another value or literal, chained to its bounds.
                Proposition::LessThan(low, high) | Proposition::LessOrEqual(low, high)
                    if low != high && low.scalar_type() == high.scalar_type() =>
                {
                    let strict = matches!(proposition, Proposition::LessThan(..));
                    let other = match direction {
                        Direction::Upper if low == subject => high,
                        Direction::Lower if high == subject => low,
                        Direction::Upper | Direction::Lower => continue,
                    };
                    let other_bounds: Vec<(IntegerMathTerm, ProofNode)> = match other {
                        ScalarTerm::Value { id: other_id, .. } => {
                            let other_value = IntegerMathTerm::MathValue {
                                source_type: integer,
                                value: *other_id,
                            };
                            let found = if depth > 0 {
                                self.value_bounds(other, integer, direction, depth - 1)
                            } else {
                                self.carrier_endpoint(&other_value, integer, direction)
                                    .into_iter()
                                    .collect()
                            };
                            found
                                .into_iter()
                                .map(|endpoint| (other_value.clone(), endpoint))
                                .collect()
                        }
                        ScalarTerm::Integer { .. } => {
                            let other_value = lift(other);
                            if let Some(endpoint) = self.closed_math_le(&other_value, &other_value)
                            {
                                vec![(other_value, endpoint)]
                            } else {
                                Vec::new()
                            }
                        }
                        ScalarTerm::IntegerExactCast {
                            source_type,
                            target_type,
                            operand,
                        } if matches!(operand.as_ref(), ScalarTerm::Integer { .. }) => {
                            // `known/known.rs` unfolds `v_cast < n` to
                            // `IntegerExactCast(literal) < n`. Rebind onto
                            // `v_cast` with `ValueEqualityTransport` so
                            // `IntegerCastBound` supplies the literal bound.
                            if let Some((cast_value, cast_id, equalities)) =
                                self.rebind_cast_literal(*source_type, *target_type, operand)
                            {
                                let rebound_proposition = match (direction, strict) {
                                    (Direction::Upper, true) => {
                                        Proposition::LessThan(subject.clone(), cast_value.clone())
                                    }
                                    (Direction::Upper, false) => Proposition::LessOrEqual(
                                        subject.clone(),
                                        cast_value.clone(),
                                    ),
                                    (Direction::Lower, true) => {
                                        Proposition::LessThan(cast_value.clone(), subject.clone())
                                    }
                                    (Direction::Lower, false) => Proposition::LessOrEqual(
                                        cast_value.clone(),
                                        subject.clone(),
                                    ),
                                };
                                let rebound_relation = node(
                                    rebound_proposition,
                                    ProofRule::ValueEqualityTransport {
                                        premise: self.facts[index].proof_arc(&self.facts),
                                        equalities,
                                    },
                                );
                                let cast_math = IntegerMathTerm::MathValue {
                                    source_type: integer,
                                    value: cast_id,
                                };
                                let found = if depth > 0 {
                                    self.value_bounds(&cast_value, integer, direction, depth - 1)
                                } else {
                                    self.carrier_endpoint(&cast_math, integer, direction)
                                        .into_iter()
                                        .collect()
                                };
                                for endpoint in found {
                                    if let Some(bound) = self.relational_bound(
                                        rebound_relation.clone(),
                                        strict,
                                        &value,
                                        &cast_math,
                                        endpoint,
                                        direction,
                                    ) {
                                        bounds.push(bound);
                                    }
                                }
                            }
                            continue;
                        }
                        ScalarTerm::DeclarationApplication { .. }
                        | ScalarTerm::Application { .. }
                        | ScalarTerm::StructuralRead { .. }
                        | ScalarTerm::IeeeFloatLiteral(_)
                        | ScalarTerm::BooleanField { .. }
                        | ScalarTerm::IntegerField { .. }
                        | ScalarTerm::IeeeFloatField { .. }
                        | ScalarTerm::ViewExtent { .. }
                        | ScalarTerm::Boolean(_)
                        | ScalarTerm::BooleanNot { .. }
                        | ScalarTerm::BooleanEqual { .. }
                        | ScalarTerm::IntegerEqual { .. }
                        | ScalarTerm::IntegerLessThan { .. }
                        | ScalarTerm::IntegerLessOrEqual { .. }
                        | ScalarTerm::IntegerBitwiseAnd { .. }
                        | ScalarTerm::IntegerBitwiseNot { .. }
                        | ScalarTerm::IntegerWiden { .. }
                        | ScalarTerm::IntegerExactCast { .. }
                        | ScalarTerm::IntegerBitwiseOr { .. }
                        | ScalarTerm::IntegerBitwiseXor { .. }
                        | ScalarTerm::WrappingIntegerShiftLeft { .. }
                        | ScalarTerm::WrappingIntegerShiftRight { .. }
                        | ScalarTerm::ExactIntegerShiftLeft { .. }
                        | ScalarTerm::ExactIntegerShiftRight { .. }
                        | ScalarTerm::ExactIntegerAdd { .. }
                        | ScalarTerm::ExactIntegerSubtract { .. }
                        | ScalarTerm::ExactIntegerMultiply { .. }
                        | ScalarTerm::ExactIntegerDivide { .. }
                        | ScalarTerm::ExactIntegerRemainder { .. }
                        | ScalarTerm::WrappingIntegerDivide { .. }
                        | ScalarTerm::WrappingIntegerRemainder { .. }
                        | ScalarTerm::SaturatingIntegerDivide { .. }
                        | ScalarTerm::SaturatingIntegerRemainder { .. }
                        | ScalarTerm::WrappingIntegerAdd { .. }
                        | ScalarTerm::SaturatingIntegerAdd { .. }
                        | ScalarTerm::WrappingIntegerSubtract { .. }
                        | ScalarTerm::SaturatingIntegerSubtract { .. }
                        | ScalarTerm::WrappingIntegerMultiply { .. }
                        | ScalarTerm::SaturatingIntegerMultiply { .. }
                        | ScalarTerm::ByteSequencePredicate { .. }
                        | ScalarTerm::WideInteger { .. }
                        | ScalarTerm::IeeeFloatBits { .. } => continue,
                    };
                    let relation = self.facts[index].proof(&self.facts);
                    for (other_value, endpoint) in other_bounds {
                        if let Some(bound) = self.relational_bound(
                            relation.clone(),
                            strict,
                            &value,
                            &other_value,
                            endpoint,
                            direction,
                        ) {
                            bounds.push(bound);
                        }
                    }
                }
                // Mathematical ordering against a literal or another integer
                // value (e.g. from `requires n >= 0` or mixed-width comparisons).
                Proposition::IntegerMathLessThan(low, high)
                | Proposition::IntegerMathLessOrEqual(low, high)
                    if low != high =>
                {
                    let strict = matches!(proposition, Proposition::IntegerMathLessThan(..));
                    let other = match direction {
                        Direction::Upper if low == &value => high,
                        Direction::Lower if high == &value => low,
                        Direction::Upper | Direction::Lower => continue,
                    };
                    let other_bounds: Vec<ProofNode> = match other {
                        IntegerMathTerm::IntegerLiteral(_) => self
                            .closed(order(other.clone(), other.clone()))
                            .into_iter()
                            .collect(),
                        IntegerMathTerm::MathValue {
                            source_type,
                            value: other_id,
                        } => {
                            let other_scalar =
                                ScalarTerm::value(*other_id, ScalarType::Integer(*source_type));
                            if depth > 0 {
                                self.value_bounds(&other_scalar, *source_type, direction, depth - 1)
                            } else {
                                self.carrier_endpoint(other, *source_type, direction)
                                    .into_iter()
                                    .collect()
                            }
                        }
                        IntegerMathTerm::Embed(_)
                        | IntegerMathTerm::Add(..)
                        | IntegerMathTerm::Subtract(..)
                        | IntegerMathTerm::Multiply(..)
                        | IntegerMathTerm::ShiftLeft { .. }
                        | IntegerMathTerm::Quotient(..)
                        | IntegerMathTerm::Remainder(..) => continue,
                    };
                    let relation = self.facts[index].proof(&self.facts);
                    for endpoint in other_bounds {
                        if let Some(bound) = self.relational_bound(
                            relation.clone(),
                            strict,
                            &value,
                            other,
                            endpoint,
                            direction,
                        ) {
                            bounds.push(bound);
                        }
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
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
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
        bounds
    }

    /// Finds a value `v_cast` defined as `IntegerExactCast(v_lit)` where
    /// `v_lit == literal`, returning `(v_cast, v_cast_id, [v_cast == cast(v_lit), v_lit == literal])`.
    pub(in crate::proofs::prove) fn rebind_cast_literal(
        &self,
        source_type: IntegerType,
        target_type: IntegerType,
        literal: &ScalarTerm,
    ) -> Option<(ScalarTerm, ValueId, Vec<Arc<ProofNode>>)> {
        for &index in self.bound_facts().exact_cast_definitions() {
            let Proposition::Equal(
                cast_val @ ScalarTerm::Value { id: cast_id, .. },
                ScalarTerm::IntegerExactCast {
                    source_type: actual_source,
                    target_type: actual_target,
                    operand,
                },
            ) = self.facts[index].proposition()
            else {
                continue;
            };
            if *actual_source != source_type || *actual_target != target_type {
                continue;
            }
            if operand.as_ref() == literal {
                return Some((
                    cast_val.clone(),
                    *cast_id,
                    vec![self.facts[index].proof_arc(&self.facts)],
                ));
            }
            let ScalarTerm::Value { id: operand_id, .. } = operand.as_ref() else {
                continue;
            };
            let tracked = self.bound_facts().tracks_value(*operand_id);
            let mut cursor = BoundFactCursor::default();
            let mut linear_index = 0usize;
            while let Some(lit_index) = if tracked {
                self.bound_facts().next(*operand_id, &mut cursor)
            } else if linear_index < self.facts.len() {
                let next_index = linear_index;
                linear_index += 1;
                Some(next_index)
            } else {
                None
            } {
                let Proposition::Equal(lit_val, rhs) = self.facts[lit_index].proposition() else {
                    continue;
                };
                if lit_val == operand.as_ref() && rhs == literal {
                    return Some((
                        cast_val.clone(),
                        *cast_id,
                        vec![
                            self.facts[index].proof_arc(&self.facts),
                            self.facts[lit_index].proof_arc(&self.facts),
                        ],
                    ));
                }
            }
        }
        None
    }

    /// Derives `value <= endpoint - 1` from `value < other <= endpoint` (or
    /// `value <= endpoint` when non-strict), mirrored for `Lower`.
    fn relational_bound(
        &mut self,
        relation: ProofNode,
        strict: bool,
        value: &IntegerMathTerm,
        other: &IntegerMathTerm,
        endpoint: ProofNode,
        direction: Direction,
    ) -> Option<ProofNode> {
        let one = literal(1);
        if !strict {
            let relation = self.mathematical(relation)?;
            return match direction {
                Direction::Upper => chain_math(relation, endpoint),
                Direction::Lower => chain_math(endpoint, relation),
            };
        }
        match direction {
            Direction::Upper => {
                // value + 1 <= other <= endpoint, then subtract the one.
                let stepped = node(
                    order(
                        add(
                            value.clone(),
                            IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
                        ),
                        other.clone(),
                    ),
                    ProofRule::IntegerOrderDiscreteness {
                        relation: Arc::new(relation),
                    },
                );
                let lowered = translate(chain_math(stepped, endpoint)?, literal(-1))?;
                let (low, _) = ends(&lowered)?;
                let rejoined = self.closed(order(value.clone(), low.clone()))?;
                chain_math(rejoined, lowered)
            }
            Direction::Lower => {
                // endpoint + 1 <= other + 1 <= value.
                let stepped = node(
                    order(
                        add(
                            other.clone(),
                            IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
                        ),
                        value.clone(),
                    ),
                    ProofRule::IntegerOrderDiscreteness {
                        relation: Arc::new(relation),
                    },
                );
                chain_math(translate(endpoint, one)?, stepped)
            }
        }
    }

    /// Proves the type min or max bound of `value` in `direction`.
    fn carrier_endpoint(
        &self,
        value: &IntegerMathTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<ProofNode> {
        let conclusion = match direction {
            Direction::Upper => order(value.clone(), IntegerMathTerm::carrier_maximum(integer)?),
            Direction::Lower => order(IntegerMathTerm::carrier_minimum(integer)?, value.clone()),
        };
        decide_primitive(
            self.context,
            &conclusion,
            PrimitiveJudgment::IntegerCarrierBound,
        )
        .ok()?;
        Some(primitive(
            conclusion,
            PrimitiveJudgment::IntegerCarrierBound,
        ))
    }

    /// Converts a scalar `<=` proof to a mathematical integer `<=` proof by
    /// chaining with reflexive `right <= right`.
    fn mathematical(&self, proof: ProofNode) -> Option<ProofNode> {
        let (left, right) = match &proof.conclusion {
            Proposition::IntegerMathLessOrEqual(..) => return Some(proof),
            Proposition::LessOrEqual(left, right) => (left.clone(), right.clone()),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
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
        };
        let reflexive = self.closed(Proposition::LessOrEqual(right.clone(), right.clone()))?;
        Some(node(
            order(lift(&left), lift(&right)),
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: Arc::new(proof),
                middle_less_or_equal_right: Arc::new(reflexive),
            },
        ))
    }

    /// Adds operand bounds: `a + b <= A + B` from `a <= A` and `b <= B`
    /// (mirrored for `Lower`).
    fn total_add(
        &mut self,
        first: &ProofNode,
        second: &ProofNode,
        direction: Direction,
    ) -> Option<ProofNode> {
        // For `Upper`: a + b <= A + b, and b + A <= B + A.
        let first_outer = match direction {
            Direction::Upper => ends(first)?.1.clone(),
            Direction::Lower => ends(first)?.0.clone(),
        };
        let second_inner = match direction {
            Direction::Upper => ends(second)?.0.clone(),
            Direction::Lower => ends(second)?.1.clone(),
        };
        let moved_first = translate(first.clone(), second_inner)?;
        let moved_second = translate(second.clone(), first_outer)?;
        match direction {
            Direction::Upper => {
                let (_, middle) = ends(&moved_first)?;
                let (start, _) = ends(&moved_second)?;
                let joined = self.closed(order(middle.clone(), start.clone()))?;
                chain_math(chain_math(moved_first, joined)?, moved_second)
            }
            Direction::Lower => {
                let (_, end) = ends(&moved_second)?;
                let (middle, _) = ends(&moved_first)?;
                let joined = self.closed(order(end.clone(), middle.clone()))?;
                chain_math(chain_math(moved_second, joined)?, moved_first)
            }
        }
    }

    /// Combines operand bounds for subtraction:
    /// - `Upper`: `a - b <= A - B` from `a <= A` and `B <= b`
    /// - `Lower`: `A - B <= a - b` from `A <= a` and `b <= B`
    fn total_subtract(
        &mut self,
        minuend: &IntegerMathTerm,
        subtrahend: &IntegerMathTerm,
        first: &ProofNode,
        second: &ProofNode,
        direction: Direction,
    ) -> Option<ProofNode> {
        let difference = subtract(minuend.clone(), subtrahend.clone());
        let first_outer = match direction {
            Direction::Upper => ends(first)?.1.clone(),
            Direction::Lower => ends(first)?.0.clone(),
        };
        let second_outer = match direction {
            Direction::Upper => ends(second)?.0.clone(),
            Direction::Lower => ends(second)?.1.clone(),
        };
        let moved_first = translate(first.clone(), subtract(literal(0), subtrahend.clone()))?;
        let moved_second = translate(
            second.clone(),
            subtract(first_outer, add(subtrahend.clone(), second_outer)),
        )?;
        match direction {
            Direction::Upper => {
                let (start, middle) = ends(&moved_first)?;
                let (second_start, _) = ends(&moved_second)?;
                let into = self.closed(order(difference, start.clone()))?;
                let join = self.closed(order(middle.clone(), second_start.clone()))?;
                chain_math(
                    chain_math(chain_math(into, moved_first)?, join)?,
                    moved_second,
                )
            }
            Direction::Lower => {
                let (_, second_end) = ends(&moved_second)?;
                let (middle, end) = ends(&moved_first)?;
                let join = self.closed(order(second_end.clone(), middle.clone()))?;
                let out = self.closed(order(end.clone(), difference))?;
                chain_math(
                    chain_math(chain_math(moved_second, join)?, moved_first)?,
                    out,
                )
            }
        }
    }

    /// Proves `low <= high` when the terms differ by a constant or a
    /// power of two ordered by the width's lower bound.
    fn width_order(&mut self, low: &IntegerMathTerm, high: &IntegerMathTerm) -> Option<ProofNode> {
        if matches!(compare_integer_math_terms(low, high), Ok(Some(ordering)) if ordering.is_le()) {
            return self.closed(order(low.clone(), high.clone()));
        }
        let mut found = Vec::new();
        exponents(low, &mut found);
        exponents(high, &mut found);
        for exponent in found {
            let Some(power_order) = self.power_order(&exponent) else {
                continue;
            };
            let Some((least, power)) = ends(&power_order)
                .map(|(lower_term, power_term)| (lower_term.clone(), power_term.clone()))
            else {
                continue;
            };
            // Cancel the power where `high` adds it, or where `low`
            // subtracts it.
            for addend in [
                subtract(high.clone(), power.clone()),
                subtract(low.clone(), least.clone()),
            ] {
                let Some(moved) = translate(power_order.clone(), addend) else {
                    continue;
                };
                let Some((start, end)) = ends(&moved)
                    .map(|(start_term, end_term)| (start_term.clone(), end_term.clone()))
                else {
                    continue;
                };
                let (Some(into), Some(out)) = (
                    self.closed(order(low.clone(), start)),
                    self.closed(order(end, high.clone())),
                ) else {
                    continue;
                };
                if let Some(proof) =
                    chain_math(into, moved).and_then(|chained| chain_math(chained, out))
                {
                    return Some(proof);
                }
            }
        }
        None
    }

    /// Proves `2^m <= 2^exponent` from the lower bound `m` of width `N` or `N - 1`.
    fn power_order(&mut self, exponent: &IntegerMathTerm) -> Option<ProofNode> {
        let (width, reduced) = match exponent {
            IntegerMathTerm::MathValue { .. } => (exponent, false),
            IntegerMathTerm::Subtract(width, one)
                if **one == IntegerMathTerm::literal(IntegerValue::Unsigned(1)) =>
            {
                (width.as_ref(), true)
            }
            IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::Embed(_)
            | IntegerMathTerm::Add(..)
            | IntegerMathTerm::Subtract(..)
            | IntegerMathTerm::Multiply(..)
            | IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => return None,
        };
        let IntegerMathTerm::MathValue { value, .. } = width else {
            return None;
        };
        let bound = self.bound(*value, Direction::Lower)?;
        let least = match bound.literal.compact()? {
            IntegerValue::Unsigned(least) => i128::try_from(least).ok()?,
            IntegerValue::Signed(least) => least,
        };
        let at_width = self.mathematical(bound.proof)?;
        let premise = if reduced {
            if least < 1 {
                return None;
            }
            let moved = translate(at_width, literal(-1))?;
            let (start, end) = ends(&moved)
                .map(|(start_term, end_term)| (start_term.clone(), end_term.clone()))?;
            let into = self.closed(order(literal(least - 1), start))?;
            let out = self.closed(order(end, exponent.clone()))?;
            chain_math(chain_math(into, moved)?, out)?
        } else {
            at_width
        };
        let (low, high) = ends(&premise)
            .map(|(lower_term, upper_term)| (lower_term.clone(), upper_term.clone()))?;
        let power = |count| IntegerMathTerm::ShiftLeft {
            value: Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
            count: Box::new(count),
        };
        Some(node(
            order(power(low), power(high)),
            ProofRule::IntegerPowerOfTwoOrder {
                order: Arc::new(premise),
            },
        ))
    }
}

/// Lifts an integer scalar term into a mathematical integer term.
fn lift(term: &ScalarTerm) -> IntegerMathTerm {
    IntegerMathTerm::embed(term.clone()).expect("an integer operand")
}
