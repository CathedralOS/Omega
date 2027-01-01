// Support for `search`: decides whether an unproved goal depends on an
// operation the integer rules cannot bound (`Incomplete` per
// `wiki/spec/build/compiler_request.md` "Outcomes" and the
// `unproved-goal-form-outcome` ruling) rather than an actual program error.
//
// Specifically, exclusive-or, bitwise-not, wrapping ops that can wrap,
// saturating divide/remainder, non-exact bitwise masks (`value & 63` on
// `112..=127` gives hull `0..=63`), and divide/remainder without a fixed or
// constant-nonzero-sign divisor leave the result interval undecided. We follow
// every defining equality reachable from the goal (plus caller-supplied
// `unreached` formals/call results) so failing on those stays `Incomplete`
// unless the value has already landed on a single literal.

use std::cmp::Ordering;

use semantic_vocabulary::{IntegerType, Proposition, ScalarTerm, ScalarType, ValueId};

use super::super::{BoundLiteral, Direction, Prover};

impl Prover<'_> {
    /// Whether deciding `goal` needs the interval of a value the rules do
    /// not reach: one of `unreached`, or one a result equation defines by an
    /// operation the rules give no exact interval, followed through every
    /// equation that defines a value the goal names.
    pub(crate) fn beyond_rules(&mut self, goal: &Proposition, unreached: &[ValueId]) -> bool {
        let mut pending = Vec::new();
        goal.visit_value_ids(|value| pending.push(value));
        if pending.is_empty() {
            return false;
        }
        let exposed = pending.clone();
        self.any_beyond_rules(pending, &exposed, unreached)
    }

    /// Whether the prover already derives a single exact literal for `value`
    /// (`lower == upper`). Once an operation's result lands on a concrete
    /// literal, there is no interval-approximation loss on that value.
    fn is_landed_literal(&mut self, value: ValueId) -> bool {
        let Some(ScalarType::Integer(integer)) = self.values.scalar_type(value) else {
            return false;
        };
        self.landed_literal(value, integer).is_some()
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
        let mut conj_stack: Vec<(&Proposition, Option<usize>)> = Vec::new();
        let mut definitions_by_value = self
            .definitions
            .like(Vec::<(ScalarTerm, Option<usize>)>::new());
        let mut record_equality = |left: &ScalarTerm, right: &ScalarTerm, axiom: Option<usize>| {
            if let ScalarTerm::Value { id, .. } = left
                && let Some(bucket) = definitions_by_value.get_mut(*id)
            {
                bucket.push((right.clone(), axiom));
            }
            if let ScalarTerm::Value { id, .. } = right
                && let Some(bucket) = definitions_by_value.get_mut(*id)
            {
                bucket.push((left.clone(), axiom));
            }
        };
        for fact in &self.facts {
            match fact.proposition() {
                Proposition::Equal(left, right) => record_equality(left, right, fact.axiom),
                Proposition::Conjunction(parts) => {
                    conj_stack.extend(parts.iter().map(|part| (part, fact.axiom)));
                    while let Some((proposition, axiom)) = conj_stack.pop() {
                        match proposition {
                            Proposition::Conjunction(nested) => {
                                conj_stack.extend(nested.iter().map(|part| (part, axiom)));
                            }
                            Proposition::Equal(left, right) => record_equality(left, right, axiom),
                            Proposition::Truth
                            | Proposition::Falsehood
                            | Proposition::Atom(_)
                            | Proposition::CpuSupports(_)
                            | Proposition::LessThan(..)
                            | Proposition::LessOrEqual(..)
                            | Proposition::IntegerMathEqual(..)
                            | Proposition::IntegerMathLessThan(..)
                            | Proposition::IntegerMathLessOrEqual(..)
                            | Proposition::IeeeFloatComparison { .. }
                            | Proposition::ScalarIeeeFloatComparison { .. }
                            | Proposition::StructuralCaseMembership { .. }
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
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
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
        let mut seen = self.definitions.like(false);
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
            let Some(value_definitions) = definitions_by_value.get(value) else {
                continue;
            };
            for (definition, axiom) in value_definitions {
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
                        && !axiom.is_some_and(|axiom| !self.reaches(axiom, definition))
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
                && let Some(Proposition::Equal(_, literal)) = self.axioms.get(landing)
            {
                literal.integer_value()?.1
            } else {
                return None;
            };
            let mask = match raw {
                semantic_vocabulary::IntegerValue::Unsigned(unsigned) => unsigned,
                semantic_vocabulary::IntegerValue::Signed(signed) if signed >= 0 => signed as u128,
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
        // The dividend's range must start at zero, with a known upper bound.
        if self.operand_bound_sign(left, *scalar_type, Direction::Lower) != Some(Ordering::Equal)
            || self.bound_endpoint(*input, Direction::Upper).is_none()
        {
            return false;
        }
        // A positive divisor gives the full nonnegative remainder range.
        if scalar_type.sign() == semantic_vocabulary::IntegerSign::Signed
            && self.operand_bound_sign(right, *scalar_type, Direction::Lower)
                != Some(Ordering::Greater)
        {
            return false;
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
            // The interval already accounts for direct literal bounds on the dividend.
            let is_literal_bound_on_input = match prop {
                Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right) => {
                    (matches!(left, ScalarTerm::Value { id, .. } if id == input)
                        && matches!(right, semantic_vocabulary::scalar_integer_literal!()))
                        || (matches!(right, ScalarTerm::Value { id, .. } if id == input)
                            && matches!(left, semantic_vocabulary::scalar_integer_literal!()))
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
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
            if is_literal_bound_on_input {
                continue;
            }
            let mut rem_uses = 0usize;
            prop.visit_scalar_terms(|term| {
                if let ScalarTerm::ExactIntegerRemainder {
                    scalar_type: ty,
                    left: dividend,
                    right: divisor,
                } = term
                    && ty == scalar_type
                    && matches!(dividend.as_ref(), ScalarTerm::Value { id, .. } if id == input)
                    && divisor == right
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
        matches!(operand, semantic_vocabulary::scalar_integer_literal!())
            || self.landing(operand, axiom).is_some()
            || matches!(operand, ScalarTerm::Value { id, .. } if self.is_landed_literal(*id))
    }

    /// Compare one proved endpoint to zero at the operand's declared width.
    fn operand_bound_sign(
        &mut self,
        operand: &ScalarTerm,
        integer: IntegerType,
        direction: Direction,
    ) -> Option<Ordering> {
        let bound = match operand {
            ScalarTerm::Value { id, .. } => self.bound_endpoint(*id, direction)?,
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
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => BoundLiteral::from_scalar(operand)?,
        };
        bound.compare(integer, &BoundLiteral::from(integer.zero()))
    }

    /// A strictly positive lower bound or strictly negative upper bound excludes zero.
    fn has_constant_nonzero_sign(&mut self, operand: &ScalarTerm, integer: IntegerType) -> bool {
        self.operand_bound_sign(operand, integer, Direction::Lower) == Some(Ordering::Greater)
            || self.operand_bound_sign(operand, integer, Direction::Upper) == Some(Ordering::Less)
    }

    /// Ask the same interval rule the prover uses whether any input can wrap.
    /// Either direction checks the entire interval, regardless of the goal.
    fn wrapping_within_carrier(&mut self, definition: &ScalarTerm) -> bool {
        match definition {
            ScalarTerm::WrappingIntegerAdd { scalar_type, .. }
            | ScalarTerm::WrappingIntegerSubtract { scalar_type, .. }
            | ScalarTerm::WrappingIntegerMultiply { scalar_type, .. } => self
                .direct_policy_or_divide_bound(definition, *scalar_type, Direction::Upper)
                .is_some(),
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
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
            | ScalarTerm::Integer { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => false,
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
            }
            | ScalarTerm::ExactIntegerRemainder {
                scalar_type, right, ..
            } => {
                self.is_fixed_operand(right, axiom)
                    || self.has_constant_nonzero_sign(right, *scalar_type)
            }
            // Add, subtract, multiply, saturating add/sub/mul, a cast and a
            // shifts map their operands' intervals; a copy, a read,
            // a literal or a Boolean is read through its own equation. A
            // failure on these is a failure of the program's facts.
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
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
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => true,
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
