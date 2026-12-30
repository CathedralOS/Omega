// Unit tests verifying leaf cloning and declaration-order traversal for `ScalarTerm`.

use crate::{
    IntegerSign, IntegerType, IntegerValue, ScalarApplicationId, ScalarTerm, ScalarType, ValueId,
};

fn integer() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
}

fn value(id: u64) -> ScalarTerm {
    ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::Integer(integer()))
}

#[test]
fn leaf_terms_and_their_parents_clone_to_equal_terms() {
    let leaves = [
        value(3),
        ScalarTerm::integer(integer(), IntegerValue::Unsigned(9)).unwrap(),
        ScalarTerm::Boolean(true),
        ScalarTerm::Application {
            application: ScalarApplicationId::new(4).unwrap(),
            scalar_type: ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
        },
    ];
    for leaf in &leaves {
        assert_eq!(&leaf.clone(), leaf);
    }
    let difference = ScalarTerm::ExactIntegerSubtract {
        scalar_type: integer(),
        left: Box::new(value(1)),
        right: Box::new(leaves[1].clone()),
    };
    let cloned = difference.clone();
    let ScalarTerm::ExactIntegerSubtract { left, right, .. } = &cloned else {
        panic!("expected subtraction")
    };
    assert_eq!((left.as_ref(), right.as_ref()), (&value(1), &leaves[1]));
}

#[test]
fn term_walks_visit_operands_in_declaration_order() {
    let sum = ScalarTerm::ExactIntegerAdd {
        scalar_type: integer(),
        left: Box::new(ScalarTerm::ExactIntegerSubtract {
            scalar_type: integer(),
            left: Box::new(value(1)),
            right: Box::new(value(2)),
        }),
        right: Box::new(value(3)),
    };
    let mut seen = Vec::new();
    sum.visit_terms(|term| {
        if let ScalarTerm::Value { id, .. } = term {
            seen.push(id.get());
        }
    });
    assert_eq!(seen, [1, 2, 3]);
    assert!(sum.validate().is_ok());
}
