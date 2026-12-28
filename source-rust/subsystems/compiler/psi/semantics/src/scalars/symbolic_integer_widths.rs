// Tests that symbolic (parameter-width) integers grant no concrete storage or recast geometry, refuse concrete casts out, and keep exact mathematical width-binder bounds in shift/division/arithmetic goals.

use crate::references::reference_storage_geometry::reference_field_representation_width;
use crate::*;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, MachineId, ScalarTerm, ScalarType, ValueId,
    WidthParameter,
};

fn parameter(sign: IntegerSign) -> IntegerType {
    IntegerType::parameterized(
        sign,
        WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(2).unwrap(),
        },
    )
}

#[test]
fn symbolic_width_grants_no_storage_or_recast_geometry() {
    let unsigned = parameter(IntegerSign::Unsigned);
    let signed = parameter(IntegerSign::Signed);
    let scalar = ScalarType::Integer(unsigned);
    assert_eq!(reference_storage_byte_width(scalar), None);
    assert_eq!(
        reference_field_representation_width(
            std::iter::empty(),
            &terminal_psi::StructuralFieldType::Scalar(scalar),
        ),
        None
    );
    assert!(!scalar_reference_view_is_total(
        scalar,
        ScalarType::Integer(signed)
    ));
    assert!(
        ScalarRepresentationViewPair::classify(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            scalar
        )
        .is_none()
    );
    assert_eq!(
        scalar_reference_view_value(
            scalar,
            scalar,
            ScalarViewValue::Integer(IntegerValue::Unsigned(0)),
        ),
        None
    );
}

#[test]
fn symbolic_endpoint_and_shift_goals_keep_symbolic_width_bounds() {
    let unsigned = parameter(IntegerSign::Unsigned);
    let signed = parameter(IntegerSign::Signed);
    let unsigned_value = ScalarTerm::Value {
        id: ValueId::new(3).unwrap(),
        scalar_type: ScalarType::Integer(unsigned),
    };
    let signed_left = ScalarTerm::Value {
        id: ValueId::new(3).unwrap(),
        scalar_type: ScalarType::Integer(signed),
    };
    let signed_right = ScalarTerm::Value {
        id: ValueId::new(4).unwrap(),
        scalar_type: ScalarType::Integer(signed),
    };
    let closed = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();

    // Casting out of a symbolic width into a closed width still refuses
    // concrete authority without a known source range.
    assert_eq!(
        CanonicalScalarGoal::ExactCastRepresentable {
            source_type: unsigned,
            target_type: closed,
            operand: unsigned_value.clone(),
        }
        .kernel_proposition(),
        Err(OperationSemanticError::UnresolvedIntegerWidth(unsigned))
    );

    // Shift counts, divisors, multiplication, and division over a symbolic
    // width state exact mathematical bounds over the width binder without
    // guessing any concrete width.
    for goal in [
        CanonicalScalarGoal::ExactShiftCount {
            value_type: unsigned,
            count_type: closed,
            count: ScalarTerm::integer(closed, IntegerValue::Unsigned(0)).unwrap(),
        },
        CanonicalScalarGoal::ExactShiftLeftRepresentable {
            value_type: signed,
            count_type: unsigned,
            value: signed_left.clone(),
            count: unsigned_value.clone(),
        },
        CanonicalScalarGoal::NonzeroDivisor {
            integer_type: unsigned,
            divisor: unsigned_value.clone(),
        },
        CanonicalScalarGoal::NonzeroDivisor {
            integer_type: signed,
            divisor: signed_right.clone(),
        },
        CanonicalScalarGoal::ExactDivisionDefined {
            integer_type: unsigned,
            left: unsigned_value.clone(),
            right: unsigned_value.clone(),
        },
        CanonicalScalarGoal::ExactDivisionDefined {
            integer_type: signed,
            left: signed_left.clone(),
            right: signed_right.clone(),
        },
        CanonicalScalarGoal::ExactArithmeticRepresentable {
            integer_type: signed,
            expression: ScalarTerm::exact_integer_multiply(signed, signed_left, signed_right)
                .unwrap(),
        },
    ] {
        let proposition = goal
            .kernel_proposition()
            .expect("symbolic width goal builds");
        proposition
            .validate()
            .expect("symbolic width proposition is valid");
    }
}

#[test]
fn closed_geometry_and_one_bit_signed_divisor_keep_their_meaning() {
    let byte = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    assert_eq!(reference_storage_byte_width(byte), Some(1));
    assert!(
        ScalarRepresentationViewPair::classify(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            byte
        )
        .is_some()
    );
    let integer = IntegerType::new(IntegerSign::Signed, 1).unwrap();
    let divisor = ScalarTerm::Value {
        id: ValueId::new(1).unwrap(),
        scalar_type: ScalarType::Integer(integer),
    };
    let proposition = CanonicalScalarGoal::NonzeroDivisor {
        integer_type: integer,
        divisor,
    }
    .kernel_proposition()
    .unwrap();
    assert!(matches!(
        proposition,
        semantic_vocabulary::Proposition::LessOrEqual(_, _)
    ));
    proposition.validate().unwrap();
}
