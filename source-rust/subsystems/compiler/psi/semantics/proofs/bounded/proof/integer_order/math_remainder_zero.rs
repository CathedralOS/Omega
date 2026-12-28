// Local checker for `ProofRule::IntegerMathRemainderZero`: proves
// `dividend % d == 0` (or `0 == dividend % d`) in unbounded mathematical `Int`
// from equality-substitution premises and factor-divisibility premises
// (including divisor refinement `d_prem % d == 0`), supporting `address` as
// well as fixed-width integer carriers.

use bignum::BigInt;
use semantic_vocabulary::{
    IntegerMathTerm, IntegerType, Proposition, ScalarTerm, ScalarType, ValueId,
};

use super::ProofError;
use crate::integer_rules::closed_integer::big_integer_literal;

const MAXIMUM_REMAINDER_NODES: usize = 256;
const MAXIMUM_REMAINDER_DEPTH: usize = 32;
const MAXIMUM_MONOMIALS: usize = 256;

type VarKey = (IntegerType, ValueId);
type Monomial = Vec<VarKey>;
type Polynomial = Vec<(Monomial, BigInt)>;

pub(crate) fn is_zero_math_term(term: &IntegerMathTerm) -> bool {
    match term {
        IntegerMathTerm::IntegerLiteral(literal) => big_integer_literal(*literal).is_zero(),
        IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Embed(_)
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => false,
    }
}

pub(crate) fn extract_remainder_zero_goal(
    conclusion: &Proposition,
) -> Option<(&IntegerMathTerm, &IntegerMathTerm, bool)> {
    let Proposition::IntegerMathEqual(left, right) = conclusion else {
        return None;
    };
    if let IntegerMathTerm::Remainder(dividend, divisor) = left
        && is_zero_math_term(right)
    {
        return Some((dividend.as_ref(), divisor.as_ref(), false));
    }
    if let IntegerMathTerm::Remainder(dividend, divisor) = right
        && is_zero_math_term(left)
    {
        return Some((dividend.as_ref(), divisor.as_ref(), true));
    }
    None
}

pub(crate) fn closed_math_big(term: &IntegerMathTerm) -> Option<BigInt> {
    match term {
        IntegerMathTerm::IntegerLiteral(literal) => Some(big_integer_literal(*literal)),
        IntegerMathTerm::Embed(scalar) => scalar.integer_big().map(|(_, value)| value),
        IntegerMathTerm::MathValue { .. }
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => None,
    }
}

fn scalar_is_zero(term: &ScalarTerm) -> bool {
    term.integer_big().is_some_and(|(_, value)| value.is_zero())
}

pub(crate) fn match_divisibility_premise(prop: &Proposition) -> Option<(VarKey, BigInt)> {
    match prop {
        Proposition::IntegerMathEqual(left, right) => {
            let remainder_term = if is_zero_math_term(right) {
                left
            } else if is_zero_math_term(left) {
                right
            } else {
                return None;
            };
            let IntegerMathTerm::Remainder(dividend, divisor) = remainder_term else {
                return None;
            };
            let IntegerMathTerm::MathValue { source_type, value } = dividend.as_ref() else {
                return None;
            };
            let divisor_big = closed_math_big(divisor)?;
            if divisor_big.is_zero() {
                return None;
            }
            Some(((*source_type, *value), divisor_big))
        }
        Proposition::Equal(left, right) => {
            let remainder_term = if scalar_is_zero(right) {
                left
            } else if scalar_is_zero(left) {
                right
            } else {
                return None;
            };
            let ScalarTerm::ExactIntegerRemainder {
                scalar_type,
                left: dividend,
                right: divisor,
            } = remainder_term
            else {
                return None;
            };
            let ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(var_ty),
            } = dividend.as_ref()
            else {
                return None;
            };
            if var_ty != scalar_type {
                return None;
            }
            let (_, divisor_big) = divisor.integer_big()?;
            if divisor_big.is_zero() {
                return None;
            }
            Some(((*var_ty, *id), divisor_big))
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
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
        | Proposition::ModelSpecificWritten { .. } => None,
    }
}

pub(crate) fn resolve_divisor_from_premises(
    divisor: &IntegerMathTerm,
    premises: &[&Proposition],
) -> Option<(BigInt, Option<usize>)> {
    if let Some(value) = closed_math_big(divisor) {
        return (!value.is_zero()).then_some((value, None));
    }
    for (index, prop) in premises.iter().enumerate() {
        match prop {
            Proposition::IntegerMathEqual(left, right) => {
                let candidate = if left == divisor {
                    right
                } else if right == divisor {
                    left
                } else {
                    continue;
                };
                if let Some(value) = closed_math_big(candidate)
                    && !value.is_zero()
                {
                    return Some((value, Some(index)));
                }
            }
            Proposition::Equal(left, right) => {
                let IntegerMathTerm::MathValue { source_type, value } = divisor else {
                    continue;
                };
                let target = ScalarTerm::value(*value, ScalarType::Integer(*source_type));
                let candidate = if left == &target {
                    right
                } else if right == &target {
                    left
                } else {
                    continue;
                };
                if let Some((_, big)) = candidate.integer_big()
                    && !big.is_zero()
                {
                    return Some((big, Some(index)));
                }
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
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
    None
}

fn combine_polynomials(left: Polynomial, right: Polynomial, subtract: bool) -> Option<Polynomial> {
    let mut out = left;
    for (monomial, coefficient) in right {
        let adjusted = if subtract {
            coefficient.negate()
        } else {
            coefficient
        };
        if adjusted.is_zero() {
            continue;
        }
        if let Some(slot) = out.iter_mut().find(|(existing, _)| *existing == monomial) {
            slot.1 = slot.1.add(&adjusted);
        } else {
            if out.len() >= MAXIMUM_MONOMIALS {
                return None;
            }
            out.push((monomial, adjusted));
        }
    }
    out.retain(|(_, coefficient)| !coefficient.is_zero());
    out.sort_by(|(left_entry, _), (right_entry, _)| left_entry.cmp(right_entry));
    Some(out)
}

fn multiply_polynomials(left: &Polynomial, right: &Polynomial) -> Option<Polynomial> {
    let mut output_polynomial: Polynomial = Vec::new();
    for (lm, lc) in left {
        for (rm, rc) in right {
            let prod_c = lc.mul(rc);
            if prod_c.is_zero() {
                continue;
            }
            let mut merged = Vec::with_capacity(lm.len() + rm.len());
            merged.extend_from_slice(lm);
            merged.extend_from_slice(rm);
            merged.sort_unstable();
            if let Some(slot) = output_polynomial
                .iter_mut()
                .find(|(existing, _)| *existing == merged)
            {
                slot.1 = slot.1.add(&prod_c);
            } else {
                if output_polynomial.len() >= MAXIMUM_MONOMIALS {
                    return None;
                }
                output_polynomial.push((merged, prod_c));
            }
        }
    }
    output_polynomial.retain(|(_, coeff)| !coeff.is_zero());
    output_polynomial.sort_by(|(left_entry, _), (right_entry, _)| left_entry.cmp(right_entry));
    Some(output_polynomial)
}

fn constant_poly(value: BigInt) -> Polynomial {
    if value.is_zero() {
        Vec::new()
    } else {
        vec![(Vec::new(), value)]
    }
}

struct Expander<'a> {
    premises: &'a [&'a Proposition],
    active: Vec<bool>,
    nodes: usize,
}

impl<'a> Expander<'a> {
    fn new(premises: &'a [&'a Proposition]) -> Self {
        Self {
            premises,
            active: vec![false; premises.len()],
            nodes: 0,
        }
    }

    fn expand_var(
        &mut self,
        value_type: IntegerType,
        id: ValueId,
        depth: usize,
    ) -> Option<Polynomial> {
        let math_var = IntegerMathTerm::MathValue {
            source_type: value_type,
            value: id,
        };
        let scalar_var = ScalarTerm::value(id, ScalarType::Integer(value_type));
        for (slot, prop) in self.premises.iter().enumerate() {
            if self.active[slot] {
                continue;
            }
            match prop {
                Proposition::IntegerMathEqual(left, right) => {
                    let other = if left == &math_var && right != &math_var {
                        right
                    } else if right == &math_var && left != &math_var {
                        left
                    } else {
                        continue;
                    };
                    self.active[slot] = true;
                    let expanded = self.expand_math(other, depth + 1);
                    self.active[slot] = false;
                    if let Some(poly) = expanded {
                        return Some(poly);
                    }
                }
                Proposition::Equal(left, right) => {
                    let other = if left == &scalar_var && right != &scalar_var {
                        right
                    } else if right == &scalar_var && left != &scalar_var {
                        left
                    } else {
                        continue;
                    };
                    self.active[slot] = true;
                    let expanded = self.expand_scalar(other, depth + 1);
                    self.active[slot] = false;
                    if let Some(poly) = expanded {
                        return Some(poly);
                    }
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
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
        Some(vec![(vec![(value_type, id)], BigInt::from_u64(1))])
    }

    fn expand_math(&mut self, term: &IntegerMathTerm, depth: usize) -> Option<Polynomial> {
        self.nodes = self.nodes.checked_add(1)?;
        if self.nodes > MAXIMUM_REMAINDER_NODES || depth > MAXIMUM_REMAINDER_DEPTH {
            return None;
        }
        if !matches!(term, IntegerMathTerm::Embed(_))
            && let Some(value) = closed_math_big(term)
        {
            return Some(constant_poly(value));
        }
        match term {
            IntegerMathTerm::IntegerLiteral(literal) => {
                Some(constant_poly(big_integer_literal(*literal)))
            }
            IntegerMathTerm::MathValue { source_type, value } => {
                self.expand_var(*source_type, *value, depth)
            }
            IntegerMathTerm::Embed(scalar) => self.expand_scalar(scalar, depth + 1),
            IntegerMathTerm::Add(left, right) => {
                let lp = self.expand_math(left, depth + 1)?;
                let rp = self.expand_math(right, depth + 1)?;
                combine_polynomials(lp, rp, false)
            }
            IntegerMathTerm::Subtract(left, right) => {
                let lp = self.expand_math(left, depth + 1)?;
                let rp = self.expand_math(right, depth + 1)?;
                combine_polynomials(lp, rp, true)
            }
            IntegerMathTerm::Multiply(left, right) => {
                let lp = self.expand_math(left, depth + 1)?;
                let rp = self.expand_math(right, depth + 1)?;
                multiply_polynomials(&lp, &rp)
            }
            IntegerMathTerm::ShiftLeft { .. }
            | IntegerMathTerm::Quotient(..)
            | IntegerMathTerm::Remainder(..) => None,
        }
    }

    fn expand_scalar(&mut self, term: &ScalarTerm, depth: usize) -> Option<Polynomial> {
        self.nodes = self.nodes.checked_add(1)?;
        if self.nodes > MAXIMUM_REMAINDER_NODES || depth > MAXIMUM_REMAINDER_DEPTH {
            return None;
        }
        match term {
            ScalarTerm::Value {
                id,
                scalar_type: ScalarType::Integer(ty),
            } => self.expand_var(*ty, *id, depth),
            ScalarTerm::Integer { value, .. } => Some(constant_poly(big_integer_literal(
                semantic_vocabulary::IntegerMathLiteral::from_integer_value(*value),
            ))),
            ScalarTerm::WideInteger { .. } => {
                let (_, value) = term.integer_big()?;
                Some(constant_poly(value))
            }
            ScalarTerm::IntegerWiden {
                source_type,
                target_type,
                operand,
            } if source_type != target_type
                && source_type.can_widen_to(*target_type)
                && operand.scalar_type() == ScalarType::Integer(*source_type) =>
            {
                self.expand_scalar(operand, depth + 1)
            }
            ScalarTerm::IntegerExactCast {
                source_type,
                target_type,
                operand,
            } if source_type != target_type
                && source_type.can_exact_cast_to(*target_type)
                && !source_type.can_widen_to(*target_type)
                && operand.scalar_type() == ScalarType::Integer(*source_type) =>
            {
                self.expand_scalar(operand, depth + 1)
            }
            ScalarTerm::ExactIntegerAdd {
                scalar_type,
                left,
                right,
            } if left.scalar_type() == ScalarType::Integer(*scalar_type)
                && right.scalar_type() == ScalarType::Integer(*scalar_type) =>
            {
                let lp = self.expand_scalar(left, depth + 1)?;
                let rp = self.expand_scalar(right, depth + 1)?;
                combine_polynomials(lp, rp, false)
            }
            ScalarTerm::ExactIntegerSubtract {
                scalar_type,
                left,
                right,
            } if left.scalar_type() == ScalarType::Integer(*scalar_type)
                && right.scalar_type() == ScalarType::Integer(*scalar_type) =>
            {
                let lp = self.expand_scalar(left, depth + 1)?;
                let rp = self.expand_scalar(right, depth + 1)?;
                combine_polynomials(lp, rp, true)
            }
            ScalarTerm::ExactIntegerMultiply {
                scalar_type,
                left,
                right,
            } if left.scalar_type() == ScalarType::Integer(*scalar_type)
                && right.scalar_type() == ScalarType::Integer(*scalar_type) =>
            {
                let lp = self.expand_scalar(left, depth + 1)?;
                let rp = self.expand_scalar(right, depth + 1)?;
                multiply_polynomials(&lp, &rp)
            }
            ScalarTerm::Value { .. }
            | ScalarTerm::DeclarationApplication { .. }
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
            | ScalarTerm::IeeeFloatBits { .. } => None,
        }
    }
}

pub fn check<'a>(
    conclusion: &Proposition,
    premises: impl Iterator<Item = &'a Proposition>,
) -> Result<(), ProofError> {
    let Some((dividend, divisor, _zero_on_left)) = extract_remainder_zero_goal(conclusion) else {
        return Err(ProofError::RuleConclusionMismatch(
            "integer math remainder zero",
        ));
    };
    let premises: Vec<&Proposition> = premises.collect();
    let Some((divisor_big, _)) = resolve_divisor_from_premises(divisor, &premises) else {
        return Err(ProofError::RulePremiseMismatch(
            "integer math remainder zero divisor",
        ));
    };
    let mut divisible: Vec<VarKey> = Vec::new();
    for prop in &premises {
        if let Some((var_key, premise_divisor)) = match_divisibility_premise(prop)
            && premise_divisor
                .div_rem(&divisor_big)
                .is_some_and(|(_, remainder)| remainder.is_zero())
            && !divisible.contains(&var_key)
        {
            divisible.push(var_key);
        }
    }
    let mut expander = Expander::new(&premises);
    let Some(poly) = expander.expand_math(dividend, 0) else {
        return Err(ProofError::RulePremiseMismatch(
            "integer math remainder zero polynomial",
        ));
    };
    for (factors, coefficient) in &poly {
        if coefficient
            .div_rem(&divisor_big)
            .is_some_and(|(_, remainder)| remainder.is_zero())
        {
            continue;
        }
        if factors.iter().any(|factor| divisible.contains(factor)) {
            continue;
        }
        return Err(ProofError::RulePremiseMismatch(
            "integer math remainder zero divisibility",
        ));
    }
    Ok(())
}
