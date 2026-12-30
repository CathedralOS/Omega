// Unit tests for `ScalarRefinement` closure checks, carrier validation, and instantiation.

use super::*;
use crate::{IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, PlaceId, ScalarTerm};

#[test]
fn compound_mathematical_predicates_keep_their_operators_and_literals() {
    let integer = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let subject = IntegerMathTerm::MathValue {
        source_type: integer,
        value: ScalarRefinement::SUBJECT,
    };
    let predicate = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::Multiply(Box::new(subject.clone()), Box::new(subject)),
        IntegerMathTerm::literal(IntegerValue::Signed(100)),
    );
    let refinement =
        ScalarRefinement::new(ScalarType::Integer(integer), predicate.clone()).unwrap();
    let value = ValueId::new(7).unwrap();
    let instantiated = refinement.instantiate(value);
    let expected = predicate;
    let expected = expected.remapped_value_ids(|_| value).unwrap();
    assert_eq!(instantiated, expected);
    let Proposition::IntegerMathLessOrEqual(IntegerMathTerm::Multiply(left, right), literal) =
        &instantiated
    else {
        panic!("substitution preserves mathematical multiplication and comparison");
    };
    assert_eq!(
        left.as_ref(),
        &IntegerMathTerm::MathValue {
            source_type: integer,
            value,
        },
    );
    assert_eq!(left, right);
    assert_eq!(
        literal,
        &IntegerMathTerm::literal(IntegerValue::Signed(100))
    );
}

#[test]
fn nonzero_is_an_ordinary_disjunction_over_the_exact_snapshot() {
    let integer = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let carrier = ScalarType::Integer(integer);
    let subject = ScalarTerm::value(ScalarRefinement::SUBJECT, carrier);
    let zero = ScalarTerm::integer(integer, crate::IntegerValue::Signed(0)).unwrap();
    let refinement = ScalarRefinement::new(
        carrier,
        Proposition::Disjunction(vec![
            Proposition::LessThan(subject.clone(), zero.clone()),
            Proposition::LessThan(zero, subject),
        ]),
    )
    .unwrap();
    let value = ValueId::new(17).unwrap();
    let instantiated = refinement.instantiate(value);
    let mut values = Vec::new();
    assert!(instantiated.visit_value_ids(|value| values.push(value)));
    assert_eq!(values, vec![value, value]);
    PropositionContext::from_value_types([(value, carrier)])
        .unwrap()
        .validate(&instantiated)
        .unwrap();
}

#[test]
fn foreign_values_structural_observations_and_opaque_assumptions_reject() {
    for predicate in [
        Proposition::Equal(
            ScalarTerm::value(
                ValueId::new(2).unwrap(),
                ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
            ),
            ScalarTerm::boolean(true),
        ),
        Proposition::Equal(
            ScalarTerm::boolean_field_path(
                PlaceId::new(1).unwrap(),
                Vec::new(),
                crate::BooleanWidth::BYTE,
            ),
            ScalarTerm::boolean(true),
        ),
        Proposition::Atom(crate::PropositionId::new(1).unwrap()),
    ] {
        assert_eq!(
            ScalarRefinement::new(
                ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
                predicate
            ),
            Err(ScalarRefinementError::NotClosed),
        );
    }
}

#[test]
fn a_subject_cannot_be_reinterpreted_at_another_carrier() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let subject = ScalarTerm::value(ScalarRefinement::SUBJECT, ScalarType::Integer(integer));
    assert!(matches!(
        ScalarRefinement::new(
            ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
            Proposition::Equal(subject.clone(), subject)
        ),
        Err(ScalarRefinementError::InvalidPredicate(_)),
    ));
}
