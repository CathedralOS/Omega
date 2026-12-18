// Tests correlated forbidden-root witness checking for safe intervals, completely forbidden intervals, and rejection of partial safety or branch/bound drift.

use super::{
    CorrelatedAffineBranch, CorrelatedAffineBranchWitness, IntegerCorrelatedForbiddenRootWitness,
    IntegerCorrelatedForbiddenRootWitnessError, IntegerSign, IntegerType, IntegerValue,
    Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId,
    check_integer_correlated_forbidden_root_witness,
};
use crate::correlated_step;

fn i8_type() -> IntegerType {
    IntegerType::new(IntegerSign::Signed, 8).expect("i8")
}

fn value(id: u64, integer_type: IntegerType) -> ScalarTerm {
    ScalarTerm::value(
        ValueId::new(id).expect("value id"),
        ScalarType::Integer(integer_type),
    )
}

fn integer(integer_type: IntegerType, value: i128) -> ScalarTerm {
    ScalarTerm::integer(integer_type, IntegerValue::Signed(value)).expect("integer")
}

fn add(
    target: ScalarTerm,
    integer_type: IntegerType,
    left: ScalarTerm,
    right: ScalarTerm,
) -> Proposition {
    Proposition::Equal(
        target,
        ScalarTerm::exact_integer_add(integer_type, left, right).expect("add"),
    )
}

fn subtract(
    target: ScalarTerm,
    integer_type: IntegerType,
    left: ScalarTerm,
    right: ScalarTerm,
) -> Proposition {
    Proposition::Equal(
        target,
        ScalarTerm::exact_integer_subtract(integer_type, left, right).expect("subtract"),
    )
}

fn multiply(
    target: ScalarTerm,
    integer_type: IntegerType,
    left: ScalarTerm,
    right: ScalarTerm,
) -> Proposition {
    Proposition::Equal(
        target,
        ScalarTerm::exact_integer_multiply(integer_type, left, right).expect("multiply"),
    )
}

fn safe_fixture() -> (
    PropositionContext,
    Vec<Proposition>,
    Vec<ValueId>,
    IntegerCorrelatedForbiddenRootWitness,
) {
    let integer_type = i8_type();
    let root = value(1, integer_type);
    let sixty_four = value(2, integer_type);
    let left_offset = value(3, integer_type);
    let negative_two = value(4, integer_type);
    let dividend = value(5, integer_type);
    let two = value(6, integer_type);
    let right_product = value(7, integer_type);
    let divisor = value(8, integer_type);
    let lower = Proposition::LessOrEqual(integer(integer_type, -1), root.clone());
    let upper = Proposition::LessOrEqual(root.clone(), integer(integer_type, 0));
    let axioms = vec![
        Proposition::Equal(sixty_four.clone(), integer(integer_type, 64)),
        add(left_offset.clone(), integer_type, root.clone(), sixty_four),
        Proposition::Equal(negative_two.clone(), integer(integer_type, -2)),
        multiply(dividend.clone(), integer_type, left_offset, negative_two),
        Proposition::Equal(two.clone(), integer(integer_type, 2)),
        multiply(right_product.clone(), integer_type, root.clone(), two),
        add(
            divisor.clone(),
            integer_type,
            right_product,
            integer(integer_type, 1),
        ),
        lower.clone(),
        upper.clone(),
    ];
    let context = PropositionContext::from_value_types((1..=8).map(|id| {
        (
            ValueId::new(id).expect("value id"),
            ScalarType::Integer(integer_type),
        )
    }))
    .expect("context");
    let witness = IntegerCorrelatedForbiddenRootWitness {
        dividend: CorrelatedAffineBranchWitness {
            root: root.clone(),
            target: dividend,
            steps: vec![correlated_step(1, Some(0)), correlated_step(3, Some(2))],
        },
        divisor: CorrelatedAffineBranchWitness {
            root: root.clone(),
            target: divisor,
            steps: vec![correlated_step(5, Some(4)), correlated_step(6, None)],
        },
        definition_axiom_count: 7,
        lower_bound_axiom: 7,
        upper_bound_axiom: 8,
        conclusion: Proposition::Conjunction(vec![lower, upper]),
    };
    (
        context,
        axioms,
        vec![ValueId::new(1).expect("root")],
        witness,
    )
}

#[test]
fn checks_complete_landed_affine_forbidden_root_family() {
    let (context, axioms, parameters, witness) = safe_fixture();
    let checked =
        check_integer_correlated_forbidden_root_witness(&context, &axioms, &parameters, &witness)
            .expect("safe correlated witness");
    assert_eq!(checked.dividend_form(), (-2, -128));
    assert_eq!(checked.divisor_form(), (2, 1));
    assert_eq!(checked.interval(), (-1, 0));
    assert!(checked.forbidden_roots().is_empty());
    assert_eq!(checked.bound_axioms(), (7, 8));
    assert_eq!(checked.conclusion(), &witness.conclusion);
}

#[test]
fn checks_when_forbidden_roots_cover_the_complete_interval() {
    let integer_type = i8_type();
    let root = value(20, integer_type);
    let left_offset = value(21, integer_type);
    let dividend = value(22, integer_type);
    let divisor = value(23, integer_type);
    let lower = Proposition::LessOrEqual(integer(integer_type, -1), root.clone());
    let upper = Proposition::LessOrEqual(root.clone(), integer(integer_type, 0));
    let axioms = vec![
        subtract(
            left_offset.clone(),
            integer_type,
            root.clone(),
            integer(integer_type, 63),
        ),
        multiply(
            dividend.clone(),
            integer_type,
            left_offset,
            integer(integer_type, 2),
        ),
        multiply(
            divisor.clone(),
            integer_type,
            root.clone(),
            integer(integer_type, 1),
        ),
        lower,
        upper,
    ];
    let context = PropositionContext::from_value_types((20..=23).map(|id| {
        (
            ValueId::new(id).expect("value id"),
            ScalarType::Integer(integer_type),
        )
    }))
    .expect("context");
    let witness = IntegerCorrelatedForbiddenRootWitness {
        dividend: CorrelatedAffineBranchWitness {
            root: root.clone(),
            target: dividend,
            steps: vec![correlated_step(0, None), correlated_step(1, None)],
        },
        divisor: CorrelatedAffineBranchWitness {
            root,
            target: divisor,
            steps: vec![correlated_step(2, None)],
        },
        definition_axiom_count: 3,
        lower_bound_axiom: 3,
        upper_bound_axiom: 4,
        conclusion: Proposition::Falsehood,
    };
    let checked = check_integer_correlated_forbidden_root_witness(
        &context,
        &axioms,
        &[ValueId::new(20).expect("root")],
        &witness,
    )
    .expect("whole interval forbidden");
    assert_eq!(checked.forbidden_roots(), &[-1, 0]);
    assert_eq!(checked.conclusion(), &Proposition::Falsehood);
}

#[test]
fn rejects_partial_safety_and_identity_order_root_or_type_drift() {
    let (context, axioms, parameters, witness) = safe_fixture();
    macro_rules! w {
        ($axioms:expr => $witness:expr) => {
            check_integer_correlated_forbidden_root_witness(
                &context,
                $axioms,
                &parameters,
                $witness,
            )
        };
    }

    let mut bound_drift = witness.clone();
    bound_drift.lower_bound_axiom = 8;
    assert_eq!(
        w!(&axioms => &bound_drift),
        Err(IntegerCorrelatedForbiddenRootWitnessError::BoundIdentityMismatch),
    );

    let mut conclusion_drift = witness.clone();
    conclusion_drift.conclusion =
        Proposition::Conjunction(vec![axioms[8].clone(), axioms[7].clone()]);
    assert_eq!(
        w!(&axioms => &conclusion_drift),
        Err(IntegerCorrelatedForbiddenRootWitnessError::ConclusionMismatch),
    );

    let mut order_drift = witness.clone();
    std::mem::swap(&mut order_drift.dividend, &mut order_drift.divisor);
    assert_eq!(
        w!(&axioms => &order_drift),
        Err(IntegerCorrelatedForbiddenRootWitnessError::BranchOrderMismatch),
    );

    let mut root_drift = witness.clone();
    root_drift.divisor.root = value(9, i8_type());
    assert!(matches!(
        w!(&axioms => &root_drift),
        Err(
            IntegerCorrelatedForbiddenRootWitnessError::RootNotSignedNative(
                CorrelatedAffineBranch::Divisor
            )
        ),
    ));

    let unsigned = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let unsigned_root = value(1, unsigned);
    let mut type_drift = witness.clone();
    type_drift.dividend.root = unsigned_root;
    assert!(matches!(
        w!(&axioms => &type_drift),
        Err(
            IntegerCorrelatedForbiddenRootWitnessError::RootNotSignedNative(
                CorrelatedAffineBranch::Dividend
            )
        ),
    ));

    let mut partial_axioms = axioms.clone();
    partial_axioms[6] = multiply(
        witness.divisor.target.clone(),
        i8_type(),
        value(7, i8_type()),
        integer(i8_type(), 1),
    );
    assert_eq!(
        w!(&partial_axioms => &witness),
        Err(IntegerCorrelatedForbiddenRootWitnessError::PartiallyUnsafeInterval),
    );
}
