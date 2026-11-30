//! Each bit of a pointwise operation depends only on the bits at that position.
//! Give each distinct term one Boolean choice and evaluate all positions in
//! parallel, retaining every literal's actual bit pattern. One input word
//! may choose different rows at different positions.
use crate::integer_rules::closed_integer::ClosedIntegerEvaluationError;
use semantic_vocabulary::{IntegerSign, IntegerType, Proposition, ScalarTerm};

use ClosedIntegerEvaluationError::ResourceLimitExceeded;

#[derive(Clone, Copy)]
enum Word {
    Atom(usize),
    Constant(usize),
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Xor(usize, usize),
}

const MAXIMUM_DEPTH: usize = 128;
const MAXIMUM_NODES: usize = 8192;
const MAXIMUM_EVALUATIONS: usize = 262_144;

pub(super) fn establishes(goal: &Proposition) -> Result<bool, ClosedIntegerEvaluationError> {
    let (left, right) = match goal {
        Proposition::Equal(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::LessOrEqual(left, right) => (left, right),
        _ => return Ok(false),
    };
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

    let limbs = usize::from(bits).div_ceil(64);
    let mut atoms = Vec::new();
    let mut constants = Vec::new();
    let mut tape = Vec::new();
    let left = compile(left, carrier, limbs, &mut atoms, &mut constants, &mut tape)?;
    let right = compile(right, carrier, limbs, &mut atoms, &mut constants, &mut tape)?;
    let rows = 1usize
        .checked_shl(atoms.len().try_into().map_err(|_| ResourceLimitExceeded)?)
        .ok_or(ResourceLimitExceeded)?;
    if rows.saturating_mul(limbs) > MAXIMUM_EVALUATIONS / tape.len() {
        return Err(ResourceLimitExceeded);
    }
    let equality = matches!(goal, Proposition::Equal(..));
    let mut values: Vec<u64> = Vec::with_capacity(tape.len());
    // Evaluate from the most significant 64-bit limb down so ordered
    // comparisons settle at the highest differing bit across arbitrary widths.
    let mut ordered_outcome = std::cmp::Ordering::Equal;
    for limb in (0..limbs).rev() {
        let top_limb = limb + 1 == limbs;
        let limb_bits = if top_limb && bits % 64 != 0 {
            bits % 64
        } else {
            64
        };
        let mask = if limb_bits == 64 {
            u64::MAX
        } else {
            (1u64 << limb_bits) - 1
        };
        // Flipping the sign bit makes unsigned comparison agree with signed order.
        let bias = if top_limb && carrier.sign() == IntegerSign::Signed {
            1u64 << (limb_bits - 1)
        } else {
            0
        };
        let mut may_be_greater = 0u64;
        let mut must_be_less = mask;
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
                    Word::Constant(slot) => constants[slot][limb] & mask,
                    Word::Not(x) => !values[x] & mask,
                    Word::And(x, y) => values[x] & values[y],
                    Word::Or(x, y) => values[x] | values[y],
                    Word::Xor(x, y) => values[x] ^ values[y],
                };
                values.push(value);
            }
            let (lhs, rhs) = (values[left] ^ bias, values[right] ^ bias);
            if equality {
                if lhs != rhs {
                    return Ok(false);
                }
                continue;
            }
            may_be_greater |= lhs & !rhs;
            must_be_less &= !lhs & rhs;
        }
        if !equality && may_be_greater != must_be_less {
            ordered_outcome = may_be_greater.cmp(&must_be_less);
            break;
        }
    }
    // The highest differing bit decides word order. At each position the
    // largest possible comparison is greater if any row permits it, less if
    // every row requires it, and equal otherwise. The two masks are disjoint.
    Ok(match goal {
        Proposition::LessThan(..) => ordered_outcome == std::cmp::Ordering::Less,
        Proposition::LessOrEqual(..) => ordered_outcome != std::cmp::Ordering::Greater,
        Proposition::Equal(..) => true,
        _ => false,
    })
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
    carrier: IntegerType,
    limbs: usize,
    atoms: &mut Vec<&'a ScalarTerm>,
    constants: &mut Vec<Vec<u64>>,
    tape: &mut Vec<Word>,
) -> Result<usize, ClosedIntegerEvaluationError> {
    let word = match term {
        ScalarTerm::IntegerBitwiseNot { operand, .. } => {
            Word::Not(compile(operand, carrier, limbs, atoms, constants, tape)?)
        }
        ScalarTerm::IntegerBitwiseAnd { left, right, .. } => Word::And(
            compile(left, carrier, limbs, atoms, constants, tape)?,
            compile(right, carrier, limbs, atoms, constants, tape)?,
        ),
        ScalarTerm::IntegerBitwiseOr { left, right, .. } => Word::Or(
            compile(left, carrier, limbs, atoms, constants, tape)?,
            compile(right, carrier, limbs, atoms, constants, tape)?,
        ),
        ScalarTerm::IntegerBitwiseXor { left, right, .. } => Word::Xor(
            compile(left, carrier, limbs, atoms, constants, tape)?,
            compile(right, carrier, limbs, atoms, constants, tape)?,
        ),
        other => match other.integer_big() {
            Some((_, big)) => {
                let bytes = carrier
                    .to_twos_complement_le_bytes(&big)
                    .ok_or(ResourceLimitExceeded)?;
                let mut words = vec![0u64; limbs];
                for (index, chunk) in bytes.chunks(8).enumerate() {
                    let mut buf = [0u8; 8];
                    buf[..chunk.len()].copy_from_slice(chunk);
                    words[index] = u64::from_le_bytes(buf);
                }
                let slot = constants.len();
                constants.push(words);
                Word::Constant(slot)
            }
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
        IntegerSign, IntegerType, IntegerValue, Proposition, PropositionContext, ScalarType,
        ValueId,
    };

    fn variable(ty: IntegerType, index: u64) -> ScalarTerm {
        ScalarTerm::value(ValueId::new(index).unwrap(), ScalarType::Integer(ty))
    }

    #[test]
    fn bitwise_decision_agrees_with_every_three_bit_pair() {
        for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
            check_three_bit_relations(sign);
        }
    }

    fn check_three_bit_relations(sign: IntegerSign) {
        let ty = IntegerType::new(sign, 3).unwrap();
        let literal = |bits: i128| {
            let value = if sign == IntegerSign::Signed && bits >= 4 {
                bits - 8
            } else {
                bits
            };
            ScalarTerm::integer(ty, IntegerValue::for_sign(sign, value).unwrap()).unwrap()
        };
        let context = PropositionContext::from_value_types(
            (1..=2).map(|n| (ValueId::new(n).unwrap(), ScalarType::Integer(ty))),
        )
        .unwrap();
        let expressions = |x: ScalarTerm, y: ScalarTerm| {
            let lit = literal;
            let and = |a, b| ScalarTerm::integer_bitwise_and(ty, a, b).unwrap();
            let or = |a, b| ScalarTerm::integer_bitwise_or(ty, a, b).unwrap();
            let xor = |a, b| ScalarTerm::integer_bitwise_xor(ty, a, b).unwrap();
            let not = |a| ScalarTerm::integer_bitwise_not(ty, a).unwrap();
            vec![
                x.clone(),
                y.clone(),
                lit(0),
                lit(7),
                lit(4),
                or(and(x.clone(), lit(3)), lit(4)),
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
                for (column, expr) in truth.iter_mut().zip(expressions(literal(x), literal(y))) {
                    column.push(expr.integer_value().unwrap());
                }
            }
        }
        for (i, left) in symbolic.iter().enumerate() {
            for (j, right) in symbolic.iter().enumerate() {
                if !pointwise(left) && !pointwise(right) {
                    continue;
                }
                let pairs = || truth[i].iter().zip(&truth[j]);
                for (goal, expected) in [
                    (
                        Proposition::Equal(left.clone(), right.clone()),
                        truth[i] == truth[j],
                    ),
                    (
                        Proposition::LessThan(left.clone(), right.clone()),
                        pairs().all(|(a, b)| a < b),
                    ),
                    (
                        Proposition::LessOrEqual(left.clone(), right.clone()),
                        pairs().all(|(a, b)| a <= b),
                    ),
                ] {
                    assert_eq!(
                        decide_primitive(&context, &goal, PrimitiveJudgment::ClosedIntegerRelation)
                            .is_ok(),
                        expected,
                        "{sign:?} {goal:?}"
                    );
                }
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
            let masked = ScalarTerm::integer_bitwise_and(ty, x.clone(), y.clone()).unwrap();
            let bound = Proposition::LessOrEqual(masked, x.clone());
            let mut goals = vec![good];
            if sign == IntegerSign::Unsigned {
                goals.push(bound);
            } else {
                assert_refused(&context, &bound, &[], &[], &proof(&bound));
            }
            for goal in goals {
                let mut published = crate::verify_bounded_theorem(
                    &subjects,
                    &[],
                    &[],
                    &goal,
                    &[],
                    &[],
                    &proof(&goal),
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
            }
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
        assert_eq!(
            establishes(&Proposition::Equal(word, variable(ty, 1))),
            Err(ResourceLimitExceeded)
        );
    }
}
