// Tests open-term polynomial normalization, constant-difference ordering, opaque non-ring operations, and exact vs. wrapping embeds.

use super::{constant_difference, constant_difference_ordering};
use bignum::BigInt;
use semantic_vocabulary::{IntegerMathTerm, IntegerSign, IntegerType, IntegerValue, ValueId};
use std::cmp::Ordering;

fn math_type() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64")
}

fn atom(id: u64) -> IntegerMathTerm {
    IntegerMathTerm::MathValue {
        source_type: math_type(),
        value: ValueId::new(id).expect("value identity"),
    }
}

fn integer(value: i128) -> IntegerMathTerm {
    IntegerMathTerm::literal(IntegerValue::Signed(value))
}

fn add(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Add(Box::new(left), Box::new(right))
}

fn subtract(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Subtract(Box::new(left), Box::new(right))
}

fn multiply(left: IntegerMathTerm, right: IntegerMathTerm) -> IntegerMathTerm {
    IntegerMathTerm::Multiply(Box::new(left), Box::new(right))
}

#[test]
fn accumulator_recurrence_normalizes_to_zero_difference() {
    let accumulator = atom(1);
    let remaining = atom(2);
    let updated = add(
        add(accumulator.clone(), integer(1)),
        subtract(remaining.clone(), integer(1)),
    );
    let conserved = add(accumulator, remaining);
    assert_eq!(
        constant_difference_ordering(&updated, &conserved),
        Ok(Some(Ordering::Equal))
    );
}

#[test]
fn commutativity_and_distribution_are_identities_not_assumptions() {
    let x = atom(1);
    let y = atom(2);
    assert_eq!(
        constant_difference(
            &multiply(x.clone(), y.clone()),
            &multiply(y.clone(), x.clone())
        ),
        Ok(Some(BigInt::zero())),
        "x·y and y·x normalize identically"
    );
    let distributed = multiply(x.clone(), add(y.clone(), integer(3)));
    let expanded = add(multiply(x.clone(), y), multiply(x, integer(3)));
    assert_eq!(
        constant_difference_ordering(&distributed, &expanded),
        Ok(Some(Ordering::Equal))
    );
}

#[test]
fn constant_offsets_carry_their_exact_ordering() {
    let x = atom(1);
    assert_eq!(
        constant_difference_ordering(&x.clone(), &add(x.clone(), integer(1))),
        Ok(Some(Ordering::Less))
    );
    assert_eq!(
        constant_difference_ordering(&add(x.clone(), integer(1)), &subtract(x, integer(-2))),
        Ok(Some(Ordering::Less))
    );
}

#[test]
fn nonconstant_differences_and_unmatched_atoms_establish_nothing() {
    let x = atom(1);
    let y = atom(2);
    assert_eq!(
        constant_difference(&add(x.clone(), integer(1)), &y),
        Ok(None)
    );
    let acc = atom(3);
    let remaining = atom(4);
    let forwarded = add(acc.clone(), subtract(remaining.clone(), integer(1)));
    let conserved = add(acc, remaining);
    assert_eq!(
        constant_difference_ordering(&forwarded, &conserved),
        Ok(Some(Ordering::Less)),
        "the wrong-step difference is decided as <, never as ="
    );
    assert_eq!(constant_difference(&x, &y), Ok(None));
}

#[test]
fn open_operations_outside_the_ring_stay_opaque() {
    let shift = IntegerMathTerm::ShiftLeft {
        value: Box::new(atom(1)),
        count: Box::new(integer(3)),
    };
    let x = atom(1);
    assert_eq!(
        constant_difference(&shift, &multiply(x, integer(8))),
        Ok(None),
        "shift(x,3) is not secretly rewritten to 8x"
    );
    assert_eq!(
        constant_difference_ordering(&shift, &shift),
        Ok(Some(Ordering::Equal))
    );
    let closed = IntegerMathTerm::ShiftLeft {
        value: Box::new(integer(1)),
        count: Box::new(integer(5)),
    };
    assert_eq!(
        constant_difference(&closed, &integer(32)),
        Ok(Some(BigInt::zero()))
    );
}

#[test]
fn embedded_exact_arithmetic_expands_but_wrapping_keeps_its_denotation() {
    use semantic_vocabulary::{ScalarTerm, ScalarType};
    let carrier = math_type();
    let scalar = ScalarTerm::value(ValueId::new(1).unwrap(), ScalarType::Integer(carrier));
    let one = ScalarTerm::integer(carrier, IntegerValue::Unsigned(1)).unwrap();
    let exact = IntegerMathTerm::embed(ScalarTerm::ExactIntegerAdd {
        scalar_type: carrier,
        left: Box::new(scalar.clone()),
        right: Box::new(one.clone()),
    })
    .unwrap();
    assert_eq!(
        constant_difference(&exact, &add(atom(1), integer(1))),
        Ok(Some(BigInt::zero()))
    );
    let wrapping = IntegerMathTerm::embed(ScalarTerm::WrappingIntegerAdd {
        scalar_type: carrier,
        left: Box::new(scalar),
        right: Box::new(one.clone()),
    })
    .unwrap();
    assert_eq!(
        constant_difference(&wrapping, &add(atom(1), integer(1))),
        Ok(None)
    );
    let closed_wrapping = IntegerMathTerm::embed(ScalarTerm::WrappingIntegerAdd {
        scalar_type: carrier,
        left: Box::new(
            ScalarTerm::integer(carrier, IntegerValue::Unsigned(u64::MAX.into())).unwrap(),
        ),
        right: Box::new(one),
    })
    .unwrap();
    assert_eq!(
        constant_difference(&add(atom(1), closed_wrapping), &atom(1)),
        Ok(Some(BigInt::zero()))
    );
}

#[test]
fn normal_forms_agree_exactly_when_the_difference_is_zero() {
    let form = |term: &IntegerMathTerm| super::integer_math_normal_form(term).expect("small term");
    let cancelled = subtract(add(atom(1), atom(2)), atom(2));
    let shifted = add(atom(1), integer(1));
    for (left, right) in [
        (cancelled.clone(), atom(1)),
        (cancelled, shifted.clone()),
        (shifted, add(integer(1), atom(1))),
        (multiply(atom(1), atom(2)), multiply(atom(2), atom(1))),
        (add(integer(2), integer(3)), integer(5)),
        (atom(1), atom(2)),
    ] {
        assert_eq!(
            form(&left) == form(&right),
            constant_difference_ordering(&left, &right) == Ok(Some(Ordering::Equal)),
            "{left:?} and {right:?}"
        );
    }
}
