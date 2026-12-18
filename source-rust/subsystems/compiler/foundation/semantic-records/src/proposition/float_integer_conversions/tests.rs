// Unit tests verifying that `FloatIntegerConversion::validate` rejects
// mismatched projections, catalog commitments, and integer carriers.

use super::*;
use crate::{ScalarType, ValueId};

#[test]
fn integer_result_relation_authenticates_projection_operation_and_carrier() {
    let integer = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let source = ScalarTerm::value(
        ValueId::new(1).unwrap(),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
    );
    let result = ScalarTerm::value(ValueId::new(2).unwrap(), ScalarType::Integer(integer));
    let operation = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "to_i32",
        &[FloatSemanticValueKind::Meaning],
        FloatSemanticValueKind::Integer(FixedInteger::signed(32)),
    )
    .unwrap();
    let relation =
        FloatIntegerConversion::new(source, result, operation.contract_identity()).unwrap();
    let i8_type = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let malformed = FloatIntegerConversion {
        source: relation.source.clone(),
        result: ScalarTerm::Integer {
            scalar_type: i8_type,
            value: crate::IntegerValue::Signed(128),
        },
        projection: relation.projection,
        operation: FloatSemanticOperation::from_source_identity(
            "FloatSemantics",
            "to_i8",
            &[FloatSemanticValueKind::Meaning],
            FloatSemanticValueKind::Integer(FixedInteger::signed(8)),
        )
        .unwrap()
        .contract_identity(),
    };
    assert!(matches!(
        malformed.validate(),
        Err(FloatIntegerConversionError::Result(_))
    ));
    let mut changed = relation.clone();
    changed.operation.commitment[0] ^= 1;
    assert!(changed.validate().is_err());
    let mut changed = relation.clone();
    changed.source = ScalarTerm::value(
        ValueId::new(1).unwrap(),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
    );
    assert!(changed.validate().is_err());
    let mut changed = relation;
    changed.result = ScalarTerm::value(
        ValueId::new(2).unwrap(),
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()),
    );
    assert!(changed.validate().is_err());
}
