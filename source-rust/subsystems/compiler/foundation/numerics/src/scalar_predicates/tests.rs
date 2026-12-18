// Support test module for `numerics::scalar_predicates`: verifies comparison
// admission, short-circuiting, cycle/mismatch refusal, and eager child mapping.

use super::*;
use bignum::BigInt;

#[test]
fn scalar_predicates_preserve_selected_comparisons_and_authority() {
    let wide = BigInt::from_u64(1).shl_bits(260);
    for (operator, expected) in [
        (PredicateOperator::Equal, false),
        (PredicateOperator::NotEqual, true),
        (PredicateOperator::Less, true),
        (PredicateOperator::LessOrEqual, true),
        (PredicateOperator::Greater, false),
        (PredicateOperator::GreaterOrEqual, false),
    ] {
        let nodes: [PredicateNode<usize, ()>; 3] = [
            PredicateNode::Value(ScalarValue::Integer(wide.negate())),
            PredicateNode::Value(ScalarValue::Integer(wide.clone())),
            PredicateNode::Binary {
                operator,
                left: 0,
                right: 1,
            },
        ];
        assert_eq!(
            evaluate_nodes(
                2,
                &mut |reference| nodes.get(reference).cloned(),
                &mut |_| None,
                &|_, _| true
            ),
            Some(ScalarValue::Boolean(expected))
        );
        assert_eq!(
            evaluate_nodes(
                2,
                &mut |reference| nodes.get(reference).cloned(),
                &mut |_| None,
                &|_, _| false
            ),
            None
        );
    }
}

#[test]
fn scalar_predicates_short_circuit_without_observing_skipped_leaves() {
    for (operator, left, skipped) in [
        (PredicateOperator::And, false, true),
        (PredicateOperator::And, true, false),
        (PredicateOperator::Or, true, true),
        (PredicateOperator::Or, false, false),
    ] {
        let nodes = [
            PredicateNode::Value(ScalarValue::Boolean(left)),
            PredicateNode::Leaf(73u32),
            PredicateNode::Binary {
                operator,
                left: 0usize,
                right: 1,
            },
        ];
        let mut observed = Vec::new();
        let result = evaluate_nodes(
            2,
            &mut |reference| nodes.get(reference).cloned(),
            &mut |leaf| {
                observed.push(leaf);
                None
            },
            &|_, _| false,
        );
        assert_eq!(observed.is_empty(), skipped);
        assert_eq!(result, skipped.then_some(ScalarValue::Boolean(left)));
    }
}

#[test]
fn scalar_predicates_do_not_infer_boolean_comparison_authority() {
    let nodes: [PredicateNode<usize, ()>; 4] = [
        PredicateNode::Value(ScalarValue::Boolean(true)),
        PredicateNode::Value(ScalarValue::Boolean(false)),
        PredicateNode::Binary {
            operator: PredicateOperator::NotEqual,
            left: 0,
            right: 1,
        },
        PredicateNode::Not(2),
    ];
    assert_eq!(
        evaluate_nodes(
            3,
            &mut |reference| nodes.get(reference).cloned(),
            &mut |_| None,
            &|_, _| true
        ),
        Some(ScalarValue::Boolean(false))
    );
    assert_eq!(
        evaluate_nodes(
            3,
            &mut |reference| nodes.get(reference).cloned(),
            &mut |_| None,
            &|_, _| false
        ),
        None
    );
}

#[test]
fn scalar_predicates_refuse_missing_cyclic_and_mismatched_values() {
    let cyclic: [PredicateNode<usize, ()>; 2] = [PredicateNode::Forward(1), PredicateNode::Not(0)];
    assert_eq!(
        evaluate_nodes(
            0,
            &mut |reference| cyclic.get(reference).cloned(),
            &mut |_| None,
            &|_, _| true
        ),
        None
    );
    assert_eq!(
        evaluate_nodes(
            7,
            &mut |reference| cyclic.get(reference).cloned(),
            &mut |_| None,
            &|_, _| true
        ),
        None
    );
    let mixed: [PredicateNode<usize, ()>; 3] = [
        PredicateNode::Value(ScalarValue::Integer(BigInt::from_u64(1))),
        PredicateNode::Value(ScalarValue::Boolean(true)),
        PredicateNode::Binary {
            operator: PredicateOperator::Equal,
            left: 0,
            right: 1,
        },
    ];
    assert_eq!(
        evaluate_nodes(
            2,
            &mut |reference| mixed.get(reference).cloned(),
            &mut |_| None,
            &|_, _| true
        ),
        None
    );
}

#[test]
fn scalar_predicate_publication_maps_both_children_before_evaluation() {
    let selected: PredicateNode<u32, ()> = PredicateNode::Binary {
        operator: PredicateOperator::And,
        left: 11,
        right: 12,
    };
    let mut mapped = Vec::new();
    let result = selected.try_map(
        &mut |child| {
            mapped.push(child);
            if child == 12 {
                Err("missing formation")
            } else {
                Ok(child + 100)
            }
        },
        &mut |leaf| {
            let _: () = *leaf;
            Ok(())
        },
    );
    assert_eq!(mapped, vec![11, 12]);
    assert_eq!(result, Err("missing formation"));
}
