use super::{IntegerBoundStep, evaluate};
use bignum::BigInt;

fn bounds(low: i64, high: i64) -> IntegerBoundStep<u32> {
    IntegerBoundStep::Bounds {
        low: BigInt::from_i64(low),
        high: BigInt::from_i64(high),
    }
}

#[test]
fn preserves_signed_products_and_intersections() {
    let steps = [
        bounds(-3, 2),
        bounds(-4, 5),
        IntegerBoundStep::Multiply,
        bounds(-10, 11),
        IntegerBoundStep::Intersect,
    ];
    let result = evaluate(&steps, &mut |_| Err("unexpected observation".into()));
    assert_eq!(result, Ok((BigInt::from_i64(-10), BigInt::from_i64(11))));
}

#[test]
fn joins_preserve_every_branch_bound() {
    let steps = [
        bounds(2, 4),
        bounds(10, 12),
        IntegerBoundStep::Union,
        bounds(3, 5),
        IntegerBoundStep::Subtract,
    ];
    let result = evaluate(&steps, &mut |_| Err("unexpected observation".into()));
    assert_eq!(result, Ok((BigInt::from_i64(-3), BigInt::from_i64(9))));
}

#[test]
fn comparison_indicators_cover_every_pair_in_the_operand_intervals() {
    use IntegerBoundStep::{Equal, LessThan};
    for (left, right, op, expected) in [
        ((2, 2), (2, 2), Equal, (1, 1)),
        ((2, 4), (4, 5), Equal, (0, 1)),
        ((2, 4), (5, 6), Equal, (0, 0)),
        ((2, 4), (4, 5), LessThan, (0, 1)),
        ((2, 4), (5, 6), LessThan, (1, 1)),
        ((4, 5), (2, 4), LessThan, (0, 0)),
    ] {
        let steps = [bounds(left.0, left.1), bounds(right.0, right.1), op];
        assert_eq!(
            evaluate(&steps, &mut |_| Err("unexpected observation".into())),
            Ok((BigInt::from_i64(expected.0), BigInt::from_i64(expected.1)))
        );
    }
}

#[test]
fn missing_observations_do_not_disappear_at_union() {
    let steps = [
        bounds(7, 7),
        IntegerBoundStep::Observation(42),
        IntegerBoundStep::Union,
    ];
    let result = evaluate(&steps, &mut |observation| {
        Err(format!("missing {observation}"))
    });
    assert_eq!(result, Err("missing 42".into()));
}

#[test]
fn mapping_changes_only_observation_identity() {
    let source = [
        IntegerBoundStep::Observation(7u32),
        bounds(1, 1),
        IntegerBoundStep::Add,
    ];
    let mapped = source
        .iter()
        .map(|step| {
            step.map_observation(&mut |observation| Ok::<_, String>(u64::from(*observation) + 100))
        })
        .collect::<Result<Vec<_>, _>>()
        .expect("mapped observation");
    let result = evaluate(&mapped, &mut |observation| {
        assert_eq!(*observation, 107);
        Ok(BigInt::from_i64(16))
    });
    assert_eq!(result, Ok((BigInt::from_i64(17), BigInt::from_i64(17))));
}

#[test]
fn malformed_stacks_and_inconsistent_bounds_refuse() {
    for steps in [
        vec![],
        vec![IntegerBoundStep::Add],
        vec![bounds(0, 0), bounds(1, 1)],
        vec![bounds(1, 0)],
        vec![bounds(0, 1), bounds(2, 3), IntegerBoundStep::Intersect],
        vec![bounds(5, 6), bounds(1, 2), IntegerBoundStep::Interval],
    ] {
        assert!(evaluate(&steps, &mut |_| Err("unexpected observation".into())).is_err());
    }
}
