//! Each bit of a pointwise operation depends only on the bits at that position.
//! Give each distinct term one Boolean choice and evaluate all positions in
//! parallel, retaining every literal's actual bit pattern. Equality on every
//! row then proves equality for arbitrary words, whose bits may vary freely.
use crate::integer_rules::closed_integer::ClosedIntegerEvaluationError;
use semantic_vocabulary::{IntegerValue, ScalarTerm};

use ClosedIntegerEvaluationError::ResourceLimitExceeded;

#[derive(Clone, Copy)]
enum Word {
    Atom(usize),
    Constant(u128),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Xor(usize, usize),
}

const MAXIMUM_DEPTH: usize = 128;
const MAXIMUM_NODES: usize = 8192;
const MAXIMUM_EVALUATIONS: usize = 262_144;

pub(super) fn equal(
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<bool, ClosedIntegerEvaluationError> {
    let Some(carrier) = left.scalar_type().as_integer() else {
        return Ok(false);
    };
    let Some(bits) = carrier.bits() else {
        return Ok(false);
    };
    if carrier.is_address()
        || right.scalar_type() != left.scalar_type()
        || !(pointwise(left) || pointwise(right))
    {
        return Ok(false);
    }
    // This also bounds structural comparisons and constant evaluation inside
    // opaque atoms. Those terms need no algebraic interpretation here.
    let mut remaining = MAXIMUM_NODES;
    let mut children = Vec::new();
    limit(left, 0, &mut remaining, &mut children)?;
    limit(right, 0, &mut remaining, &mut children)?;

    let mut atoms = Vec::new();
    let mut tape = Vec::new();
    let left = compile(left, &mut atoms, &mut tape)?;
    let right = compile(right, &mut atoms, &mut tape)?;
    let rows = 1usize
        .checked_shl(atoms.len().try_into().map_err(|_| ResourceLimitExceeded)?)
        .ok_or(ResourceLimitExceeded)?;
    if rows > MAXIMUM_EVALUATIONS / tape.len() {
        return Err(ResourceLimitExceeded);
    }
    let mask = u128::MAX >> (128 - bits);
    let mut values: Vec<u128> = Vec::with_capacity(tape.len());
    for row in 0..rows {
        values.clear();
        for &op in &tape {
            let value = match op {
                Word::Atom(bit) => {
                    if row & (1 << bit) == 0 {
                        0
                    } else {
                        mask
                    }
                }
                Word::Constant(bits) => bits & mask,
                Word::Not(x) => !values[x] & mask,
                Word::And(x, y) => values[x] & values[y],
                Word::Or(x, y) => values[x] | values[y],
                Word::Xor(x, y) => values[x] ^ values[y],
            };
            values.push(value);
        }
        if values[left] != values[right] {
            return Ok(false);
        }
    }
    Ok(true)
}

fn pointwise(term: &ScalarTerm) -> bool {
    matches!(
        term,
        ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
    )
}

fn limit<'a>(
    term: &'a ScalarTerm,
    depth: usize,
    remaining: &mut usize,
    children: &mut Vec<&'a ScalarTerm>,
) -> Result<(), ClosedIntegerEvaluationError> {
    if depth >= MAXIMUM_DEPTH || *remaining == 0 {
        return Err(ResourceLimitExceeded);
    }
    *remaining -= 1;
    let start = children.len();
    term.append_operands(children);
    while children.len() > start {
        let child = children.pop().unwrap();
        limit(child, depth + 1, remaining, children)?;
    }
    Ok(())
}

fn compile<'a>(
    term: &'a ScalarTerm,
    atoms: &mut Vec<&'a ScalarTerm>,
    tape: &mut Vec<Word>,
) -> Result<usize, ClosedIntegerEvaluationError> {
    let word = match term {
        ScalarTerm::IntegerBitwiseNot { operand, .. } => Word::Not(compile(operand, atoms, tape)?),
        ScalarTerm::IntegerBitwiseAnd { left, right, .. } => {
            Word::And(compile(left, atoms, tape)?, compile(right, atoms, tape)?)
        }
        ScalarTerm::IntegerBitwiseOr { left, right, .. } => {
            Word::Or(compile(left, atoms, tape)?, compile(right, atoms, tape)?)
        }
        ScalarTerm::IntegerBitwiseXor { left, right, .. } => {
            Word::Xor(compile(left, atoms, tape)?, compile(right, atoms, tape)?)
        }
        other => match other.integer_value() {
            Some((_, IntegerValue::Signed(value))) => Word::Constant(value as u128),
            Some((_, IntegerValue::Unsigned(value))) => Word::Constant(value),
            None => {
                let index = match atoms.iter().position(|&prior| prior == other) {
                    Some(index) => index,
                    None if atoms.len() < MAXIMUM_EVALUATIONS.ilog2() as usize => {
                        let index = atoms.len();
                        atoms.push(other);
                        index
                    }
                    None => return Err(ResourceLimitExceeded),
                };
                Word::Atom(index)
            }
        },
    };
    let index = tape.len();
    tape.push(word);
    Ok(index)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bounded_denotation::test_utilities::{assert_refused, verify_and_assert_forged};
    use crate::{PrimitiveJudgment, ProofNode, ProofRule, decide_primitive};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, Proposition, PropositionContext, ScalarType, ValueId,
    };

    fn variable(ty: IntegerType, index: u64) -> ScalarTerm {
        ScalarTerm::value(ValueId::new(index).unwrap(), ScalarType::Integer(ty))
    }

    #[test]
    fn bitwise_decision_agrees_with_every_three_bit_pair() {
        // Include a nonuniform mask and test every possible equality among
        // these expressions, so constant bits cannot disappear in replay.
        let ty = IntegerType::new(IntegerSign::Unsigned, 3).unwrap();
        let context = PropositionContext::from_value_types(
            (1..=2).map(|n| (ValueId::new(n).unwrap(), ScalarType::Integer(ty))),
        )
        .unwrap();
        let expressions = |x: ScalarTerm, y: ScalarTerm| {
            let lit = |n| ScalarTerm::integer(ty, IntegerValue::Unsigned(n)).unwrap();
            let and = |a, b| ScalarTerm::integer_bitwise_and(ty, a, b).unwrap();
            let or = |a, b| ScalarTerm::integer_bitwise_or(ty, a, b).unwrap();
            let xor = |a, b| ScalarTerm::integer_bitwise_xor(ty, a, b).unwrap();
            let not = |a| ScalarTerm::integer_bitwise_not(ty, a).unwrap();
            vec![
                x.clone(),
                y.clone(),
                lit(0),
                lit(7),
                and(x.clone(), y.clone()),
                and(y.clone(), x.clone()),
                or(x.clone(), y.clone()),
                xor(x.clone(), y.clone()),
                xor(x.clone(), x.clone()),
                and(x.clone(), not(x.clone())),
                or(x.clone(), not(x.clone())),
                not(not(x.clone())),
                and(x.clone(), lit(5)),
                and(x.clone(), lit(3)),
                or(and(x.clone(), lit(5)), and(x, lit(2))),
            ]
        };
        let symbolic = expressions(variable(ty, 1), variable(ty, 2));
        let mut truth = vec![Vec::new(); symbolic.len()];
        for x in 0..8 {
            for y in 0..8 {
                let literal = |n| ScalarTerm::integer(ty, IntegerValue::Unsigned(n)).unwrap();
                for (column, expr) in truth.iter_mut().zip(expressions(literal(x), literal(y))) {
                    column.push(expr.integer_value().unwrap());
                }
            }
        }
        for (i, left) in symbolic.iter().enumerate() {
            for (j, right) in symbolic.iter().enumerate() {
                let goal = Proposition::Equal(left.clone(), right.clone());
                assert_eq!(
                    decide_primitive(&context, &goal, PrimitiveJudgment::ClosedIntegerRelation)
                        .is_ok(),
                    truth[i] == truth[j],
                    "{goal:?}"
                );
            }
        }
    }

    #[test]
    fn saved_bitwise_decision_preserves_atom_identity_and_word_type() {
        for (sign, bits) in [
            (IntegerSign::Signed, 1),
            (IntegerSign::Signed, 8),
            (IntegerSign::Unsigned, 128),
        ] {
            let ty = IntegerType::new(sign, bits).unwrap();
            let x = variable(ty, 1);
            let y = variable(ty, 2);
            let context = PropositionContext::from_value_types([
                (ValueId::new(1).unwrap(), ScalarType::Integer(ty)),
                (ValueId::new(2).unwrap(), ScalarType::Integer(ty)),
            ])
            .unwrap();
            // A wrapping sum is one arbitrary atom, shared only by identical occurrences.
            let sum = ScalarTerm::wrapping_integer_add(ty, x.clone(), y.clone()).unwrap();
            let make = |a, b| {
                Proposition::Equal(
                    ScalarTerm::integer_bitwise_xor(ty, a, b).unwrap(),
                    ScalarTerm::integer(ty, ty.zero()).unwrap(),
                )
            };
            let good = make(sum.clone(), sum.clone());
            let proof = |g: &Proposition| ProofNode {
                conclusion: g.clone(),
                rule: ProofRule::Primitive(PrimitiveJudgment::ClosedIntegerRelation),
            };
            verify_and_assert_forged(&context, &good, &[], &[], &proof(&good));
            let subjects = [
                (ValueId::new(1).unwrap(), ScalarType::Integer(ty)),
                (ValueId::new(2).unwrap(), ScalarType::Integer(ty)),
            ];
            let mut published = crate::verify_bounded_theorem(
                &subjects,
                &[],
                &[],
                &good,
                &[],
                &[],
                &proof(&good),
                &mut mathematical_kernel::Budget::default(),
            )
            .expect("replay the exact primitive after binding both arbitrary words")
            .denotation;
            assert!(published.certificate.context.is_empty());
            mathematical_kernel::verify_mathematical_certificate(
                &mut published.arena,
                &published.certificate,
                &mut mathematical_kernel::Budget::default(),
            )
            .unwrap();
            let bad = make(sum, x);
            assert_refused(&context, &bad, &[], &[], &proof(&bad));
            let other = IntegerType::new(
                if sign == IntegerSign::Signed {
                    IntegerSign::Unsigned
                } else {
                    IntegerSign::Signed
                },
                bits,
            )
            .unwrap();
            let malformed = Proposition::Equal(
                ScalarTerm::IntegerBitwiseXor {
                    scalar_type: ty,
                    left: Box::new(y),
                    right: Box::new(variable(other, 1)),
                },
                ScalarTerm::integer(ty, ty.zero()).unwrap(),
            );
            assert!(
                decide_primitive(
                    &context,
                    &malformed,
                    PrimitiveJudgment::ClosedIntegerRelation
                )
                .is_err()
            );
        }
    }

    #[test]
    fn complement_is_minus_one_minus_the_operand_at_its_own_width() {
        for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
            let ty = IntegerType::new(sign, 3).unwrap();
            let zero = ScalarTerm::integer(ty, ty.zero()).unwrap();
            let one = ScalarTerm::integer(ty, IntegerValue::for_sign(sign, 1).unwrap()).unwrap();
            let sub = |x, y| ScalarTerm::wrapping_integer_subtract(ty, x, y).unwrap();
            let check = |x: ScalarTerm| {
                let complement = ScalarTerm::integer_bitwise_not(ty, x.clone()).unwrap();
                let negated = sub(zero.clone(), x);
                let correct = sub(negated.clone(), one.clone());
                (complement, correct, negated)
            };
            let range = match sign {
                IntegerSign::Signed => -4..4,
                IntegerSign::Unsigned => 0..8,
            };
            for literal in range {
                let value = ScalarTerm::integer(ty, IntegerValue::for_sign(sign, literal).unwrap())
                    .unwrap();
                let (complement, correct, wrong) = check(value);
                assert_eq!(complement.integer_value(), correct.integer_value());
                assert_ne!(complement.integer_value(), wrong.integer_value());
            }
            let context = PropositionContext::from_value_types([(
                ValueId::new(1).unwrap(),
                ScalarType::Integer(ty),
            )])
            .unwrap();
            let (complement, correct, wrong) = check(variable(ty, 1));
            let verified = |rhs| {
                decide_primitive(
                    &context,
                    &Proposition::Equal(complement.clone(), rhs),
                    PrimitiveJudgment::ClosedIntegerRelation,
                )
                .is_ok()
            };
            assert!(verified(correct));
            assert!(!verified(wrong));
        }
    }

    #[test]
    fn expensive_bitwise_tables_establish_nothing() {
        let ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let mut word = variable(ty, 1);
        for n in 2..=20 {
            word = ScalarTerm::integer_bitwise_xor(ty, word, variable(ty, n)).unwrap();
        }
        assert_eq!(equal(&word, &variable(ty, 1)), Err(ResourceLimitExceeded));
    }
}
