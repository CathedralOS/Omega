// Evaluates closed unbounded `IntegerMathTerm` expressions under cumulative
// per-invocation node, depth, bit-width, allocation, and limb-work limits.

use std::cmp::Ordering;

use bignum::BigInt;
use semantic_vocabulary::{IntegerMathLiteral, IntegerMathTerm};

const MAXIMUM_TERM_NODES: usize = 8_192;
const MAXIMUM_TERM_DEPTH: usize = 128;
const MAXIMUM_RESULT_BITS: usize = 65_536;
const MAXIMUM_ALLOCATION_LIMBS: usize = 262_144;
const MAXIMUM_LIMB_WORK: usize = 1_048_576;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ClosedIntegerEvaluationError {
    ResourceLimitExceeded,
}

impl std::fmt::Display for ClosedIntegerEvaluationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("closed mathematical integer evaluation resource limit exceeded")
    }
}

impl std::error::Error for ClosedIntegerEvaluationError {}

#[derive(Default)]
pub struct ClosedIntegerEvaluator {
    term_nodes: usize, // Cumulative AST nodes visited across all calls; capped at `MAXIMUM_TERM_NODES`.
    allocation_limbs: usize, // Cumulative 64-bit limbs budgeted for BigInt results; never reset between calls.
    limb_work: usize, // Cumulative quadratic/linear limb-operation work; capped at `MAXIMUM_LIMB_WORK`.
}

impl ClosedIntegerEvaluator {
    pub fn compare(
        &mut self,
        left: &IntegerMathTerm,
        right: &IntegerMathTerm,
    ) -> Result<Option<Ordering>, ClosedIntegerEvaluationError> {
        // Bound AST size and recursion depth upfront before allocating any `BigInt`.
        self.check_term_size(left)?;
        self.check_term_size(right)?;
        let Some(left) = self.evaluate(left)? else {
            return Ok(None);
        };
        let Some(right) = self.evaluate(right)? else {
            return Ok(None);
        };
        self.charge(0, left.bit_length().max(right.bit_length()).div_ceil(64))?;
        Ok(Some(left.cmp(&right)))
    }

    pub fn evaluate_closed(
        &mut self,
        term: &IntegerMathTerm,
    ) -> Result<Option<BigInt>, ClosedIntegerEvaluationError> {
        self.check_term_size(term)?;
        self.evaluate(term)
    }

    fn check_term_size(
        &mut self,
        root: &IntegerMathTerm,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        self.check_term_size_at(root, 1)
    }

    fn check_term_size_at(
        &mut self,
        term: &IntegerMathTerm,
        depth: usize,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        charge_limit(&mut self.term_nodes, 1, MAXIMUM_TERM_NODES)?;
        if depth > MAXIMUM_TERM_DEPTH {
            return Err(ClosedIntegerEvaluationError::ResourceLimitExceeded);
        }
        match term {
            IntegerMathTerm::MathValue { .. } | IntegerMathTerm::IntegerLiteral(_) => Ok(()),
            IntegerMathTerm::Embed(scalar) => self.check_scalar_term_size(scalar, depth + 1),
            IntegerMathTerm::Add(left, right)
            | IntegerMathTerm::Subtract(left, right)
            | IntegerMathTerm::Multiply(left, right)
            | IntegerMathTerm::Quotient(left, right)
            | IntegerMathTerm::Remainder(left, right)
            | IntegerMathTerm::ShiftLeft {
                value: left,
                count: right,
            } => {
                self.check_term_size_at(left, depth + 1)?;
                self.check_term_size_at(right, depth + 1)
            }
        }
    }

    fn check_scalar_term_size(
        &mut self,
        scalar: &semantic_vocabulary::ScalarTerm,
        depth: usize,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        charge_limit(&mut self.term_nodes, 1, MAXIMUM_TERM_NODES)?;
        if depth > MAXIMUM_TERM_DEPTH {
            return Err(ClosedIntegerEvaluationError::ResourceLimitExceeded);
        }
        match scalar {
            semantic_vocabulary::ScalarTerm::DeclarationApplication { arguments, .. } => {
                for argument in arguments {
                    self.check_scalar_term_size(argument, depth + 1)?;
                }
                Ok(())
            }
            semantic_vocabulary::ScalarTerm::StructuralRead { path, .. } => {
                for segment in path {
                    if let semantic_vocabulary::ScalarReadProjection::Index(index) = segment {
                        self.check_scalar_term_size(index, depth + 1)?;
                    }
                }
                Ok(())
            }
            semantic_vocabulary::scalar_term_unary_operand!(operand) => {
                self.check_scalar_term_size(operand, depth + 1)
            }
            semantic_vocabulary::scalar_term_binary_operands!(left, right) => {
                self.check_scalar_term_size(left, depth + 1)?;
                self.check_scalar_term_size(right, depth + 1)
            }
            semantic_vocabulary::ScalarTerm::Value { .. }
            | semantic_vocabulary::ScalarTerm::Application { .. }
            | semantic_vocabulary::ScalarTerm::Boolean(_)
            | semantic_vocabulary::ScalarTerm::Integer { .. }
            | semantic_vocabulary::ScalarTerm::WideInteger { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
            | semantic_vocabulary::ScalarTerm::BooleanField { .. }
            | semantic_vocabulary::ScalarTerm::IntegerField { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
            | semantic_vocabulary::ScalarTerm::ViewExtent { .. }
            | semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. } => Ok(()),
        }
    }

    fn evaluate(
        &mut self,
        term: &IntegerMathTerm,
    ) -> Result<Option<BigInt>, ClosedIntegerEvaluationError> {
        let (left, right) = match term {
            IntegerMathTerm::MathValue { .. } => return Ok(None),
            IntegerMathTerm::Embed(scalar) => {
                let Some((_, value)) = scalar.integer_big() else {
                    self.charge(8, 8)?;
                    return Ok(None);
                };
                if value.bit_length() > MAXIMUM_RESULT_BITS {
                    return Err(ClosedIntegerEvaluationError::ResourceLimitExceeded);
                }
                let limbs = value.magnitude_words().len().max(1);
                self.charge(limbs.max(8), limbs.max(8))?;
                return Ok(Some(value));
            }
            IntegerMathTerm::IntegerLiteral(literal) => {
                self.charge(8, 8)?;
                return Ok(Some(big_integer_literal(*literal)));
            }
            IntegerMathTerm::Add(left, right)
            | IntegerMathTerm::Subtract(left, right)
            | IntegerMathTerm::Multiply(left, right)
            | IntegerMathTerm::Quotient(left, right)
            | IntegerMathTerm::Remainder(left, right)
            | IntegerMathTerm::ShiftLeft {
                value: left,
                count: right,
            } => (left, right),
        };
        let Some(left) = self.evaluate(left)? else {
            return Ok(None);
        };
        let Some(right) = self.evaluate(right)? else {
            return Ok(None);
        };
        let left_bits = left.bit_length();
        let right_bits = right.bit_length();
        let left_limbs = left_bits.div_ceil(64);
        let right_limbs = right_bits.div_ceil(64);
        let (result_bits, work, shift_count) = match term {
            IntegerMathTerm::Multiply(_, _) => (
                left_bits + right_bits,
                2 * left_limbs * right_limbs + 2 * (left_limbs + right_limbs + 1),
                0,
            ),
            IntegerMathTerm::Quotient(_, _) | IntegerMathTerm::Remainder(_, _) => {
                // Division by zero has no closed mathematical value, so leave the
                // comparison unknown instead of panicking or blaming resource limits.
                if right.is_zero() {
                    return Ok(None);
                }
                (
                    left_bits.max(right_bits) + 1,
                    2 * left_limbs * right_limbs + 2 * (left_limbs + right_limbs + 1),
                    0,
                )
            }
            IntegerMathTerm::ShiftLeft { .. } => {
                // Negative shift counts are outside the closed relation; huge positive
                // counts must fail the bit-width check before `shl_bits` allocates.
                if right.is_negative() {
                    return Ok(None);
                }
                let count = right
                    .to_u64()
                    .and_then(|count| usize::try_from(count).ok())
                    .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
                let result_bits = left_bits
                    .checked_add(count)
                    .filter(|&bits| bits <= MAXIMUM_RESULT_BITS)
                    .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
                (
                    result_bits,
                    4 * (result_bits.div_ceil(64) + left_limbs + right_limbs + 1),
                    count,
                )
            }
            IntegerMathTerm::MathValue { .. }
            | IntegerMathTerm::Embed(_)
            | IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::Add(_, _)
            | IntegerMathTerm::Subtract(_, _) => (
                left_bits.max(right_bits) + 1,
                4 * (left_limbs + right_limbs + 1),
                0,
            ),
        };
        if result_bits > MAXIMUM_RESULT_BITS {
            return Err(ClosedIntegerEvaluationError::ResourceLimitExceeded);
        }
        // Charge estimated allocation and limb work before running the `BigInt` op
        // so a single oversized multiply, divide, or shift trips the budget first.
        let allocation_limbs = 4 * (left_limbs + right_limbs + result_bits.div_ceil(64) + 1);
        self.charge(allocation_limbs, work)?;
        let result = match term {
            IntegerMathTerm::Add(_, _) => left.add(&right),
            IntegerMathTerm::Subtract(_, _) => left.sub(&right),
            IntegerMathTerm::Multiply(_, _) => left.mul(&right),
            IntegerMathTerm::ShiftLeft { .. } => left.shl_bits(shift_count),
            IntegerMathTerm::Quotient(_, _) => {
                let Some((quotient, _)) = left.div_rem(&right) else {
                    return Ok(None);
                };
                quotient
            }
            IntegerMathTerm::Remainder(_, _) => {
                let Some((_, remainder)) = left.div_rem(&right) else {
                    return Ok(None);
                };
                remainder
            }
            IntegerMathTerm::MathValue { .. }
            | IntegerMathTerm::IntegerLiteral(_)
            | IntegerMathTerm::Embed(_) => {
                return Ok(None);
            }
        };
        Ok(Some(result))
    }

    fn charge(
        &mut self,
        allocation_limbs: usize,
        limb_work: usize,
    ) -> Result<(), ClosedIntegerEvaluationError> {
        charge_limit(
            &mut self.allocation_limbs,
            allocation_limbs,
            MAXIMUM_ALLOCATION_LIMBS,
        )?;
        charge_limit(&mut self.limb_work, limb_work, MAXIMUM_LIMB_WORK)
    }
}

fn charge_limit(
    used: &mut usize,
    amount: usize,
    limit: usize,
) -> Result<(), ClosedIntegerEvaluationError> {
    *used = used
        .checked_add(amount)
        .filter(|total| *total <= limit)
        .ok_or(ClosedIntegerEvaluationError::ResourceLimitExceeded)?;
    Ok(())
}

pub fn check_integer_math_term_size(
    left: &IntegerMathTerm,
    right: &IntegerMathTerm,
) -> Result<(), ClosedIntegerEvaluationError> {
    let mut evaluator = ClosedIntegerEvaluator::default();
    evaluator.check_term_size(left)?;
    evaluator.check_term_size(right)
}

pub fn big_integer_literal(literal: IntegerMathLiteral) -> BigInt {
    let magnitude = BigInt::from_u128(literal.magnitude());
    if literal.negative() {
        magnitude.negate()
    } else {
        magnitude
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ClosedIntegerEvaluationError, ClosedIntegerEvaluator, IntegerMathTerm,
        MAXIMUM_ALLOCATION_LIMBS, MAXIMUM_LIMB_WORK, MAXIMUM_RESULT_BITS, MAXIMUM_TERM_DEPTH,
        MAXIMUM_TERM_NODES, Ordering,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ValueId};

    fn integer(value: i128) -> IntegerMathTerm {
        IntegerMathTerm::literal(IntegerValue::Signed(value))
    }

    fn shift(value: IntegerMathTerm, count: IntegerMathTerm) -> IntegerMathTerm {
        IntegerMathTerm::ShiftLeft {
            value: Box::new(value),
            count: Box::new(count),
        }
    }

    #[test]
    fn every_closed_constructor_preserves_signed_unbounded_denotation() {
        let maximum = IntegerMathTerm::literal(IntegerValue::Unsigned(u128::MAX));
        let beyond = IntegerMathTerm::Add(Box::new(maximum.clone()), Box::new(integer(1)));
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&beyond, &maximum),
            Ok(Some(Ordering::Greater))
        );
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&beyond, &shift(integer(1), integer(128))),
            Ok(Some(Ordering::Equal))
        );
        let negative = IntegerMathTerm::Subtract(Box::new(integer(0)), Box::new(beyond.clone()));
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&negative, &integer(i128::MIN)),
            Ok(Some(Ordering::Less))
        );
        let product = IntegerMathTerm::Multiply(Box::new(negative), Box::new(integer(-2)));
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&product, &shift(integer(1), integer(129))),
            Ok(Some(Ordering::Equal))
        );
        assert_eq!(
            ClosedIntegerEvaluator::default()
                .compare(&shift(integer(-3), integer(4)), &integer(-48)),
            Ok(Some(Ordering::Equal))
        );
        assert_eq!(
            ClosedIntegerEvaluator::default()
                .compare(&shift(integer(-3), integer(0)), &integer(-3)),
            Ok(Some(Ordering::Equal))
        );
        assert_eq!(
            ClosedIntegerEvaluator::default()
                .compare(&shift(integer(0), integer(100)), &integer(0)),
            Ok(Some(Ordering::Equal))
        );
    }

    #[test]
    fn open_values_and_negative_shift_counts_have_no_closed_relation() {
        let open = IntegerMathTerm::MathValue {
            source_type: IntegerType::new(IntegerSign::Signed, 32).expect("i32"),
            value: ValueId::new(1).expect("value identity"),
        };
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&open, &integer(0)),
            Ok(None)
        );
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&integer(0), &open),
            Ok(None)
        );
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&shift(integer(1), integer(-1)), &integer(0)),
            Ok(None)
        );
    }

    #[test]
    fn embedding_observes_wrapped_result_not_unbounded_sum() {
        use semantic_vocabulary::ScalarTerm;
        let byte = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let scalar = ScalarTerm::WrappingIntegerAdd {
            scalar_type: byte,
            left: Box::new(ScalarTerm::integer(byte, IntegerValue::Unsigned(255)).unwrap()),
            right: Box::new(ScalarTerm::integer(byte, IntegerValue::Unsigned(1)).unwrap()),
        };
        let embedded = IntegerMathTerm::embed(scalar).unwrap();
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&embedded, &integer(0)),
            Ok(Some(Ordering::Equal))
        );
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&embedded, &integer(256)),
            Ok(Some(Ordering::Less))
        );
        let mathematical = IntegerMathTerm::Add(Box::new(integer(255)), Box::new(integer(1)));
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&mathematical, &integer(256)),
            Ok(Some(Ordering::Equal))
        );
    }

    #[test]
    fn giant_and_unrepresentable_positive_shifts_refuse_before_allocation() {
        for count in [MAXIMUM_RESULT_BITS as u128, u64::MAX as u128, u128::MAX] {
            let term = shift(
                integer(1),
                IntegerMathTerm::literal(IntegerValue::Unsigned(count)),
            );
            assert_eq!(
                ClosedIntegerEvaluator::default().compare(&term, &integer(0)),
                Err(ClosedIntegerEvaluationError::ResourceLimitExceeded)
            );
        }
        let limit = shift(integer(1), integer((MAXIMUM_RESULT_BITS - 1) as i128));
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&limit, &integer(0)),
            Ok(Some(Ordering::Greater))
        );
    }

    #[test]
    fn depth_is_checked_iteratively_before_evaluation() {
        let mut term = integer(1);
        for _ in 0..MAXIMUM_TERM_DEPTH {
            term = IntegerMathTerm::Add(Box::new(term), Box::new(integer(0)));
        }
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&term, &integer(0)),
            Err(ClosedIntegerEvaluationError::ResourceLimitExceeded)
        );
    }

    #[test]
    fn node_budget_is_shared_between_operands() {
        fn tree(depth: usize) -> IntegerMathTerm {
            if depth == 0 {
                return integer(1);
            }
            IntegerMathTerm::Add(Box::new(tree(depth - 1)), Box::new(tree(depth - 1)))
        }
        let term = tree(12);
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&term, &integer(4096)),
            Ok(Some(Ordering::Equal))
        );
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&term, &term),
            Err(ClosedIntegerEvaluationError::ResourceLimitExceeded)
        );
    }

    #[test]
    fn multiplication_work_is_shared_between_operands() {
        let operand = shift(integer(1), integer(32_767));
        let product = IntegerMathTerm::Multiply(Box::new(operand.clone()), Box::new(operand));
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&product, &integer(0)),
            Ok(Some(Ordering::Greater))
        );
        assert_eq!(
            ClosedIntegerEvaluator::default().compare(&product, &product),
            Err(ClosedIntegerEvaluationError::ResourceLimitExceeded)
        );
    }

    #[test]
    fn retained_allocation_and_work_are_charged_before_arithmetic() {
        let mut evaluator = ClosedIntegerEvaluator {
            allocation_limbs: MAXIMUM_ALLOCATION_LIMBS - 7,
            ..ClosedIntegerEvaluator::default()
        };
        assert_eq!(
            evaluator.compare(&integer(1), &integer(1)),
            Err(ClosedIntegerEvaluationError::ResourceLimitExceeded)
        );
        let mut evaluator = ClosedIntegerEvaluator {
            limb_work: MAXIMUM_LIMB_WORK - 7,
            ..ClosedIntegerEvaluator::default()
        };
        assert_eq!(
            evaluator.compare(&integer(1), &integer(1)),
            Err(ClosedIntegerEvaluationError::ResourceLimitExceeded)
        );
    }

    #[test]
    fn repeated_relations_do_not_reset_the_invocation_budget() {
        let mut evaluator = ClosedIntegerEvaluator::default();
        for _ in 0..MAXIMUM_TERM_NODES / 2 {
            assert_eq!(
                evaluator.compare(&integer(1), &integer(1)),
                Ok(Some(Ordering::Equal))
            );
        }
        assert_eq!(
            evaluator.compare(&integer(1), &integer(1)),
            Err(ClosedIntegerEvaluationError::ResourceLimitExceeded)
        );
    }
}
