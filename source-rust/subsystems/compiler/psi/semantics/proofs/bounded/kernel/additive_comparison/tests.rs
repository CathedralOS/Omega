// Tests the bit-serial additive comparison decider against exhaustive 8-bit truth tables, resource limits, and wide carriers up to 4096 bits.

use super::*;
use crate::{PrimitiveJudgment, decide_primitive};
use semantic_vocabulary::{PropositionContext, ScalarType};

fn variable(value_type: IntegerType, n: u64) -> ScalarTerm {
    ScalarTerm::value(ValueId::new(n).unwrap(), ScalarType::Integer(value_type))
}

#[test]
fn decision_matches_exhaustive_signed_and_unsigned_words() {
    // Evaluate full integers directly as a separate reference. Every pair of
    // eight-bit inputs occurs, including signed endpoints and wraparound.
    for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
        let ty = IntegerType::new(sign, 8).unwrap();
        let x = variable(ty, 1);
        let y = variable(ty, 2);
        let zero = ScalarTerm::integer(ty, ty.zero()).unwrap();
        let sub = ScalarTerm::wrapping_integer_subtract(ty, x.clone(), y.clone()).unwrap();
        let sum = ScalarTerm::wrapping_integer_add(ty, sub.clone(), y.clone()).unwrap();
        let terms = [zero, x, y, sub, sum];
        let guards = [(0, 2, false), (0, 2, true), (2, 1, false), (2, 1, true)];
        let goals = [
            (3, 1, false),
            (3, 1, true),
            (0, 3, false),
            (4, 1, false),
            (1, 4, true),
        ];
        let relation = |(a, b, strict): (usize, usize, bool)| {
            if strict {
                Proposition::LessThan(terms[a].clone(), terms[b].clone())
            } else {
                Proposition::LessOrEqual(terms[a].clone(), terms[b].clone())
            }
        };
        let numeric = |word: u8| {
            if sign == IntegerSign::Signed {
                i16::from(word as i8)
            } else {
                i16::from(word)
            }
        };
        let mut expected = [[true; 5]; 16];
        for x in u8::MIN..=u8::MAX {
            for y in u8::MIN..=u8::MAX {
                let sub = x.wrapping_sub(y);
                let values = [0, x, y, sub, sub.wrapping_add(y)].map(numeric);
                let holds = |(a, b, strict): (usize, usize, bool)| {
                    if strict {
                        values[a] < values[b]
                    } else {
                        values[a] <= values[b]
                    }
                };
                let valid = guards
                    .iter()
                    .enumerate()
                    .fold(0, |mask, (i, g)| mask | (usize::from(holds(*g)) << i));
                for (mask, outcomes) in expected.iter_mut().enumerate().skip(1) {
                    if mask & valid == mask {
                        for (outcome, goal) in outcomes.iter_mut().zip(goals) {
                            *outcome &= holds(goal);
                        }
                    }
                }
            }
        }
        let context = PropositionContext::from_value_types(
            (1..=2).map(|n| (ValueId::new(n).unwrap(), ScalarType::Integer(ty))),
        )
        .unwrap();
        for (mask, outcomes) in expected.iter().enumerate().skip(1) {
            let premises: Vec<_> = guards
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, g)| relation(*g))
                .collect();
            let premise = match premises.as_slice() {
                [one] => one.clone(),
                _ => Proposition::Conjunction(premises),
            };
            for (expected, goal) in outcomes.iter().zip(goals) {
                let proposition = Proposition::Implication {
                    premise: Box::new(premise.clone()),
                    conclusion: Box::new(relation(goal)),
                };
                context.validate(&proposition).unwrap();
                assert_eq!(
                    decide_primitive(
                        &context,
                        &proposition,
                        PrimitiveJudgment::ClosedIntegerRelation
                    )
                    .is_ok(),
                    *expected,
                    "{sign:?} {mask} {goal:?}"
                );
            }
        }
    }
}

#[test]
fn unsupported_carriers_and_resource_limits_establish_nothing() {
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let x = variable(integer_type, 1);
    let mut expression = x.clone();
    for n in 2..=8 {
        expression =
            ScalarTerm::wrapping_integer_add(integer_type, expression, variable(integer_type, n))
                .unwrap();
    }
    let reflexive = Proposition::LessOrEqual(expression.clone(), expression);
    let implication = |premise, conclusion| Proposition::Implication {
        premise: Box::new(premise),
        conclusion: Box::new(conclusion),
    };
    assert_eq!(
        establishes(&implication(
            Proposition::Equal(x.clone(), x.clone()),
            reflexive
        )),
        None
    );
    // Six inputs fit the structural limits. A 128-bit connected chain has
    // enough distinct live order states to exhaust the transition budget.
    let wide = IntegerType::new(IntegerSign::Unsigned, 128).unwrap();
    let chain = (1..6)
        .map(|n| Proposition::LessOrEqual(variable(wide, n), variable(wide, n + 1)))
        .collect();
    let total =
        ScalarTerm::wrapping_integer_add(wide, variable(wide, 1), variable(wide, 6)).unwrap();
    let goal = Proposition::LessOrEqual(total.clone(), total);
    assert_eq!(
        establishes(&implication(Proposition::Conjunction(chain), goal)),
        None
    );
    let wrong = variable(IntegerType::new(IntegerSign::Signed, 8).unwrap(), 1);
    let sum = ScalarTerm::wrapping_integer_add(integer_type, x.clone(), x.clone()).unwrap();
    assert_eq!(
        establishes(&implication(
            Proposition::Equal(x.clone(), wrong),
            Proposition::LessOrEqual(sum.clone(), sum)
        )),
        None
    );
}

#[test]
fn wide_guarded_increment_keeps_the_high_word_and_sign_bit() {
    use bignum::BigInt;

    for width in [65, 129, 4096] {
        for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
            let carrier = IntegerType::new(sign, width).unwrap();
            let input = variable(carrier, 1);
            let literal = |value| ScalarTerm::integer_literal(carrier, value).unwrap();
            let one = BigInt::from_u64(1);
            let maximum = carrier.maximum_big().unwrap();
            let incremented =
                ScalarTerm::wrapping_integer_add(carrier, input.clone(), literal(one.clone()))
                    .unwrap();
            for (limit, expected) in [(maximum.sub(&one), true), (maximum, false)] {
                let claim = Proposition::Implication {
                    premise: Box::new(Proposition::LessOrEqual(input.clone(), literal(limit))),
                    conclusion: Box::new(Proposition::LessThan(input.clone(), incremented.clone())),
                };
                assert_eq!(
                    establishes(&claim),
                    Some(expected),
                    "{sign:?} width {width}"
                );
            }
        }
    }
}
