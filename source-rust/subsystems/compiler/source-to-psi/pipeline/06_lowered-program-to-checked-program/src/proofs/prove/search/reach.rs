/*
Which goals the integer rules can decide at all.

A bound goal is decided from the intervals of the values it names, and an
interval comes from a value's defining operation and its operands' intervals
(`Prover::definition`). For some operations the rules give the result no
interval that says what the operation computes:

- an exclusive or, a bitwise not and every wrapping or saturating operation
  have no rule here at all;
- a bitwise and or a bitwise or gets the hull of a mask, not its value:
  `value & 63` for `value` in `112..=127` lies in `48..=63`, and the rules
  say `0..=63`. It "needs the operation evaluated", and closed evaluation
  covers add, subtract, multiply and left shift only;
- a quotient, a remainder or a right shift whose divisor or count is a value
  that no earlier result equation fixes to a literal: the endpoint chain
  replays those steps only by a literal or landed operand, so the operand's
  own interval, even `3..=3`, is not used.

A goal that depends on such a value has no derivation in the rules whether
or not the program is right, so failing to prove it says nothing about the
program. `wiki/spec/build/compiler_request.md`, "Outcomes": an unsupported
valid case is `Incomplete`, with "no claim that the unproved conclusion is
false". The owner's ruling on `unproved-goal-form-outcome` draws the same
line by the goal's form; this reads the form with each value replaced by the
operation that defines it, which is what the goal says once its equations
are substituted.

The reading is by form alone, never by the outcome of a search: an operation
the rules do bound exactly (add, subtract, multiply, a cast, a left shift, a
divide or right shift by a literal) is reached, and a goal that fails on
those alone stays a rejection.

Two kinds of value have no defining operation in the machine that names them
and can still stand for one the rules do not reach: a formal whose input
condition was inferred from a caller's unreached actual, and the result of a
call to a private helper whose body returns such a value. Those are passed
in as `unreached` (`crate::Unreached`).
*/

use semantic_vocabulary::{Proposition, ScalarTerm, ScalarType, ValueId};

use super::super::{Direction, Prover};

impl Prover<'_> {
    /// Whether deciding `goal` needs the interval of a value the rules do
    /// not reach: one of `unreached`, or one a result equation defines by an
    /// operation the rules give no exact interval, followed through every
    /// equation that defines a value the goal names.
    pub(crate) fn beyond_rules(&mut self, goal: &Proposition, unreached: &[ValueId]) -> bool {
        let mut pending = Vec::new();
        goal.visit_value_ids(|value| pending.push(value));
        let exposed = pending.clone();
        self.any_beyond_rules(pending, &exposed, unreached)
    }

    /// `beyond_rules` for one value: whether its interval is one the rules
    /// do not reach.
    pub(crate) fn value_beyond_rules(&mut self, value: ValueId, unreached: &[ValueId]) -> bool {
        self.any_beyond_rules(vec![value], &[value], unreached)
    }

    /// `beyond_rules` for one crossing value when `exposed` lists every value
    /// crossing the same boundary.
    pub(crate) fn crossing_beyond_rules(
        &mut self,
        value: ValueId,
        exposed: &[ValueId],
        unreached: &[ValueId],
    ) -> bool {
        self.any_beyond_rules(vec![value], exposed, unreached)
    }

    /// Whether the prover already derives a single exact literal for `value`
    /// (`lower == upper`). Once an operation's result lands on a concrete
    /// literal, there is no interval-approximation loss on that value.
    fn is_landed_literal(&mut self, value: ValueId) -> bool {
        let Some(ScalarType::Integer(integer)) = self.values.scalar_type(value) else {
            return false;
        };
        let Some(lower) = self.bound_endpoint(value, Direction::Lower) else {
            return false;
        };
        let Some(upper) = self.bound_endpoint(value, Direction::Upper) else {
            return false;
        };
        lower.compare(integer, &upper) == Some(std::cmp::Ordering::Equal)
    }

    fn any_beyond_rules(
        &mut self,
        mut pending: Vec<ValueId>,
        exposed: &[ValueId],
        unreached: &[ValueId],
    ) -> bool {
        // A block predicate retains its independently available conjuncts.
        // Read their defining equalities too, without treating an alternative
        // inside a disjunction as an unconditional definition.
        let mut propositions: Vec<_> = self
            .facts
            .iter()
            .map(|fact| (fact.proposition(), fact.axiom))
            .collect();
        let mut definitions = Vec::new();
        while let Some((proposition, axiom)) = propositions.pop() {
            match proposition {
                Proposition::Conjunction(parts) => {
                    propositions.extend(parts.iter().map(|part| (part, axiom)))
                }
                Proposition::Equal(left, right) => {
                    definitions.push((left.clone(), right.clone(), axiom))
                }
                _ => {}
            }
        }
        let mut seen = self.bounds.like(false);
        while let Some(value) = pending.pop() {
            let Some(seen) = seen.get_mut(value) else {
                continue;
            };
            if std::mem::replace(seen, true) {
                continue;
            }
            if unreached.contains(&value) {
                if self.is_landed_literal(value) {
                    continue;
                }
                return true;
            }
            for (left, right, axiom) in &definitions {
                for (subject, definition) in [(left, right), (right, left)] {
                    if !matches!(subject, ScalarTerm::Value { id, .. } if *id == value) {
                        continue;
                    }
                    if self.exact_low_bit_mask(definition, *axiom, exposed, unreached) {
                        continue;
                    }
                    if self.exact_unconstrained_remainder(definition, exposed, unreached) {
                        if let ScalarTerm::ExactIntegerRemainder { right, .. } = definition {
                            right.visit_value_ids(|operand| {
                                pending.push(operand);
                                true
                            });
                        }
                        continue;
                    }
                    // A checked arrival can retain an exact operation's
                    // denotation inside its predicate. Moving that equation
                    // from an operation axiom to a block assumption does not
                    // add integer rules for wrapping arithmetic that wraps.
                    let reached_op = if self.wrapping_within_carrier(definition) {
                        true
                    } else {
                        within_rules(definition)
                            && axiom.is_none_or(|axiom| self.reaches(axiom, definition))
                    };
                    if !reached_op {
                        if self.is_landed_literal(value) {
                            continue;
                        }
                        return true;
                    }
                    definition.visit_value_ids(|operand| {
                        pending.push(operand);
                        true
                    });
                }
            }
        }
        false
    }

    /// Whether `definition` defines `value` as `input & mask` (or `mask &
    /// input`) where `mask` is a contiguous nonnegative low-bit mask `2^k - 1`
    /// and `input` is an unconstrained scalar input that appears in
    /// `self.facts` only under this exact `input & mask` expression (and never
    /// in `exposed`). Under those conditions every value in `[0, mask]` is
    /// realized by `input = v` with no side correlations, so the interval
    /// `[0, mask]` the bitwise-AND rules establish is exact.
    fn exact_low_bit_mask(
        &self,
        definition: &ScalarTerm,
        axiom: Option<usize>,
        exposed: &[ValueId],
        unreached: &[ValueId],
    ) -> bool {
        let ScalarTerm::IntegerBitwiseAnd {
            scalar_type,
            left,
            right,
        } = definition
        else {
            return false;
        };
        if scalar_type.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
            || scalar_type.is_address()
        {
            return false;
        }
        let literal_mask = |term: &ScalarTerm, at_axiom: Option<usize>| -> Option<u128> {
            let raw = if let Some((_, literal)) = term.integer_value() {
                literal
            } else if let Some(axiom_index) = at_axiom
                && let Some(landing) = self.landing(term, axiom_index)
                && let Proposition::Equal(_, literal) = &self.axioms[landing]
            {
                literal.integer_value()?.1
            } else {
                return None;
            };
            let mask = match raw {
                semantic_vocabulary::IntegerValue::Unsigned(v) => v,
                semantic_vocabulary::IntegerValue::Signed(v) if v >= 0 => v as u128,
                semantic_vocabulary::IntegerValue::Signed(_) => return None,
            };
            (mask.wrapping_add(1) & mask == 0).then_some(mask)
        };
        let (input, mask) = match (left.as_ref(), right.as_ref()) {
            (ScalarTerm::Value { id, .. }, other) => {
                let Some(mask) = literal_mask(other, axiom) else {
                    return false;
                };
                (*id, mask)
            }
            (other, ScalarTerm::Value { id, .. }) => {
                let Some(mask) = literal_mask(other, axiom) else {
                    return false;
                };
                (*id, mask)
            }
            _ => return false,
        };
        if !self.values.is_scalar_input(input)
            || unreached.contains(&input)
            || exposed.contains(&input)
        {
            return false;
        }
        for fact in &self.facts {
            let mut total_uses = 0usize;
            fact.proposition().visit_value_ids(|id| {
                if id == input {
                    total_uses += 1;
                }
            });
            if total_uses == 0 {
                continue;
            }
            let mut masked_uses = 0usize;
            fact.proposition().visit_scalar_terms(|term| {
                if let ScalarTerm::IntegerBitwiseAnd {
                    scalar_type: ty,
                    left,
                    right,
                } = term
                    && ty == scalar_type
                    && ((matches!(left.as_ref(), ScalarTerm::Value { id, .. } if *id == input)
                        && literal_mask(right, fact.axiom) == Some(mask))
                        || (matches!(right.as_ref(), ScalarTerm::Value { id, .. } if *id == input)
                            && literal_mask(left, fact.axiom) == Some(mask)))
                {
                    masked_uses += 1;
                }
            });
            if masked_uses != total_uses {
                return false;
            }
        }
        true
    }

    /// Whether `definition` defines `value` as `input % divisor` on a fixed-width
    /// integer where `input` is a nonnegative scalar input (`0 <= input`, with
    /// optional upper literal bound `input <= U`) appearing in `self.facts` only
    /// under this exact `input % divisor` expression and literal bounds on
    /// `input` (and never in `exposed`), with `0 < divisor`. Then every integer
    /// in `[0, min(U, divisor - 1)]` is realized by `input = k`, so the interval
    /// `remainder_below_divisor` / `remainder_within_dividend` proves is exact.
    fn exact_unconstrained_remainder(
        &mut self,
        definition: &ScalarTerm,
        exposed: &[ValueId],
        unreached: &[ValueId],
    ) -> bool {
        let ScalarTerm::ExactIntegerRemainder {
            scalar_type,
            left,
            right,
        } = definition
        else {
            return false;
        };
        if scalar_type.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
            || scalar_type.is_address()
        {
            return false;
        }
        let ScalarTerm::Value { id: input, .. } = left.as_ref() else {
            return false;
        };
        if !self.values.is_scalar_input(*input)
            || unreached.contains(input)
            || exposed.contains(input)
        {
            return false;
        }
        // Check that `input` has lower bound 0 (either unsigned with no tighter
        // lower bound, or signed with `0 <= input` as its tightest lower bound).
        let Some((in_lower, _)) = self.operand_math_bounds(left, *scalar_type) else {
            return false;
        };
        if in_lower.negative() || in_lower.magnitude() != 0 {
            return false;
        }
        // For signed carriers, also require a proved positive divisor.
        if scalar_type.sign() == semantic_vocabulary::IntegerSign::Signed {
            let Some((div_lower, _)) = self.operand_math_bounds(right, *scalar_type) else {
                return false;
            };
            if div_lower.negative() || div_lower.magnitude() == 0 {
                return false;
            }
        }
        for fact in &self.facts {
            let prop = fact.proposition();
            let mut total_uses = 0usize;
            prop.visit_value_ids(|id| {
                if id == *input {
                    total_uses += 1;
                }
            });
            if total_uses == 0 {
                continue;
            }
            // Literal bounds directly on `input` (e.g. `0 <= d`, `d <= 100`)
            // are already captured in `in_lower`/`in_upper` above.
            let is_literal_bound_on_input = match prop {
                Proposition::LessOrEqual(a, b) | Proposition::LessThan(a, b) => {
                    (matches!(a, ScalarTerm::Value { id, .. } if id == input)
                        && b.integer_value().is_some())
                        || (matches!(b, ScalarTerm::Value { id, .. } if id == input)
                            && a.integer_value().is_some())
                }
                _ => false,
            };
            if is_literal_bound_on_input {
                continue;
            }
            let mut rem_uses = 0usize;
            prop.visit_scalar_terms(|term| {
                if let ScalarTerm::ExactIntegerRemainder {
                    scalar_type: ty,
                    left: l,
                    right: r,
                } = term
                    && ty == scalar_type
                    && matches!(l.as_ref(), ScalarTerm::Value { id, .. } if id == input)
                    && r == right
                {
                    rem_uses += 1;
                }
            });
            if rem_uses != total_uses {
                return false;
            }
        }
        true
    }

    /// Whether `operand` is a literal, landed by an earlier axiom, or already
    /// proved equal to a single literal (`lower == upper`).
    fn is_fixed_operand(&mut self, operand: &ScalarTerm, axiom: usize) -> bool {
        matches!(operand, ScalarTerm::Integer { .. })
            || self.landing(operand, axiom).is_some()
            || matches!(operand, ScalarTerm::Value { id, .. } if self.is_landed_literal(*id))
    }

    /// Bounds `(lower, upper)` of `operand` as `IntegerMathLiteral`s, when both
    /// endpoints are known.
    fn operand_math_bounds(
        &mut self,
        operand: &ScalarTerm,
        integer: semantic_vocabulary::IntegerType,
    ) -> Option<(
        semantic_vocabulary::IntegerMathLiteral,
        semantic_vocabulary::IntegerMathLiteral,
    )> {
        use semantic_vocabulary::IntegerMathLiteral;
        match operand {
            ScalarTerm::Integer { scalar_type, value } if *scalar_type == integer => {
                let lit = IntegerMathLiteral::from_integer_value(*value);
                Some((lit, lit))
            }
            ScalarTerm::Value { id, .. } => {
                let lower = self.bound_literal(*id, Direction::Lower)?;
                let upper = self.bound_literal(*id, Direction::Upper)?;
                Some((
                    IntegerMathLiteral::from_integer_value(lower),
                    IntegerMathLiteral::from_integer_value(upper),
                ))
            }
            _ => None,
        }
    }

    /// Whether `operand` is proved strictly positive (`0 < lower`) or strictly
    /// negative (`upper < 0`).
    fn has_constant_nonzero_sign(
        &mut self,
        operand: &ScalarTerm,
        integer: semantic_vocabulary::IntegerType,
    ) -> bool {
        let Some((lower, upper)) = self.operand_math_bounds(operand, integer) else {
            return false;
        };
        let pos = !lower.negative() && lower.magnitude() > 0;
        let neg = upper.negative() && upper.magnitude() > 0;
        pos || neg
    }

    /// Whether a wrapping add, subtract, or multiply stays completely inside
    /// its carrier on every corner of its operands' intervals, so the prover's
    /// four-corner `DirectAdd`/`DirectSubtract`/`DirectMultiply` rule bounds it
    /// exactly.
    fn wrapping_within_carrier(&mut self, definition: &ScalarTerm) -> bool {
        use semantic_vocabulary::IntegerMathLiteral;
        let fits = |val: i128, ty: semantic_vocabulary::IntegerType| {
            let v = if val < 0 {
                IntegerMathLiteral::new(true, val.unsigned_abs()).ok()?
            } else {
                IntegerMathLiteral::new(false, val as u128).ok()?
            };
            v.as_integer_value(ty)
        };
        let to_i128 = |lit: IntegerMathLiteral| -> Option<i128> {
            if lit.negative() {
                if lit.magnitude() == (i128::MAX as u128) + 1 {
                    Some(i128::MIN)
                } else {
                    i128::try_from(lit.magnitude()).ok()?.checked_neg()
                }
            } else {
                i128::try_from(lit.magnitude()).ok()
            }
        };
        match definition {
            ScalarTerm::WrappingIntegerAdd {
                scalar_type,
                left,
                right,
            } => {
                let Some((l1, u1)) = self.operand_math_bounds(left, *scalar_type) else {
                    return false;
                };
                let Some((l2, u2)) = self.operand_math_bounds(right, *scalar_type) else {
                    return false;
                };
                let (Some(l1), Some(u1), Some(l2), Some(u2)) =
                    (to_i128(l1), to_i128(u1), to_i128(l2), to_i128(u2))
                else {
                    return false;
                };
                l1.checked_add(l2)
                    .and_then(|v| fits(v, *scalar_type))
                    .is_some()
                    && u1
                        .checked_add(u2)
                        .and_then(|v| fits(v, *scalar_type))
                        .is_some()
            }
            ScalarTerm::WrappingIntegerSubtract {
                scalar_type,
                left,
                right,
            } => {
                let Some((l1, u1)) = self.operand_math_bounds(left, *scalar_type) else {
                    return false;
                };
                let Some((l2, u2)) = self.operand_math_bounds(right, *scalar_type) else {
                    return false;
                };
                let (Some(l1), Some(u1), Some(l2), Some(u2)) =
                    (to_i128(l1), to_i128(u1), to_i128(l2), to_i128(u2))
                else {
                    return false;
                };
                l1.checked_sub(u2)
                    .and_then(|v| fits(v, *scalar_type))
                    .is_some()
                    && u1
                        .checked_sub(l2)
                        .and_then(|v| fits(v, *scalar_type))
                        .is_some()
            }
            ScalarTerm::WrappingIntegerMultiply {
                scalar_type,
                left,
                right,
            } => {
                let Some((l1, u1)) = self.operand_math_bounds(left, *scalar_type) else {
                    return false;
                };
                let Some((l2, u2)) = self.operand_math_bounds(right, *scalar_type) else {
                    return false;
                };
                let (Some(l1), Some(u1), Some(l2), Some(u2)) =
                    (to_i128(l1), to_i128(u1), to_i128(l2), to_i128(u2))
                else {
                    return false;
                };
                [(l1, l2), (l1, u2), (u1, l2), (u1, u2)]
                    .into_iter()
                    .all(|(a, b)| {
                        a.checked_mul(b)
                            .and_then(|v| fits(v, *scalar_type))
                            .is_some()
                    })
            }
            _ => false,
        }
    }

    /// Whether the rules give the result of `definition`, the operation
    /// result equation `axiom` states, the interval the operation maps its
    /// operands' intervals to.
    fn reaches(&mut self, axiom: usize, definition: &ScalarTerm) -> bool {
        if unbounded_operation(definition) {
            return false;
        }
        match definition {
            ScalarTerm::ExactIntegerDivide {
                scalar_type, right, ..
            } => {
                self.is_fixed_operand(right, axiom)
                    || self.has_constant_nonzero_sign(right, *scalar_type)
            }
            ScalarTerm::ExactIntegerRemainder { right, .. } => self.is_fixed_operand(right, axiom),
            ScalarTerm::ExactIntegerShiftRight { count, .. } => self.is_fixed_operand(count, axiom),
            // Add, subtract, multiply, saturating add/sub/mul, a cast and a
            // left shift map their operands' intervals exactly; a copy, a read,
            // a literal or a Boolean is read through its own equation. A
            // failure on these is a failure of the program's facts.
            _ => true,
        }
    }
}

/// Whether `term` is an operation the rules give no interval that says what
/// it computes, whatever its operands: an exclusive or, a mask, a bitwise
/// not, wrapping operations (unless proved non-wrapping), and saturating
/// division/remainder.
fn unbounded_operation(term: &ScalarTerm) -> bool {
    matches!(
        term,
        ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
    )
}

/// Whether a goal that compares `term` is one the rules can decide from its
/// form: no such operation stands in it at any depth. A clause may state one
/// directly (`requires left +% right == total`), which says what a goal over
/// the value a body computes by it says, and is `Incomplete` for the same
/// reason when it has no derivation.
pub(crate) fn within_rules(term: &ScalarTerm) -> bool {
    !unbounded_operation(term) && term.operands().into_iter().all(within_rules)
}
