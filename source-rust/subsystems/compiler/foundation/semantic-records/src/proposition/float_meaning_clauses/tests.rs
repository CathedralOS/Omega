// Unit tests for `FloatMeaning` equation substitution, carrier checking, and
// value-ID remapping.

use super::*;
use crate::{Proposition, PropositionContext, ValueId};

fn equation() -> ClauseIdentity {
    use FloatSemanticValueKind::{Format, Meaning};
    let operation = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "subtract",
        &[Format, Meaning, Meaning],
        Meaning,
    )
    .unwrap();
    let scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let value = |raw| ScalarTerm::value(ValueId::new(raw).unwrap(), scalar);
    ClauseIdentity::float_result_equation(
        value(3),
        operation.contract_identity(),
        IeeeFloatFormat::Binary32,
        [value(1), value(2)],
    )
    .unwrap()
}

#[test]
fn integer_inputs_keep_their_exact_catalog_carrier_during_substitution() {
    use FloatSemanticValueKind::{Format, Integer, Meaning};
    use numerics::integer_carrier::FixedInteger;
    let carrier = FixedInteger::signed(32);
    let operation = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "from_integer",
        &[Format, Integer(carrier)],
        Meaning,
    )
    .unwrap();
    let integer = ScalarType::Integer(crate::IntegerType::from_fixed(carrier).unwrap());
    let result = ScalarTerm::value(
        ValueId::new(2).unwrap(),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
    );
    let source = ScalarTerm::value(ValueId::new(1).unwrap(), integer);
    let clause = ClauseIdentity::float_result_equation(
        result,
        operation.contract_identity(),
        IeeeFloatFormat::Binary64,
        [source],
    )
    .unwrap();
    let mapped = clause
        .map_float_sources::<&'static str>(|source| {
            Ok(if let ScalarTerm::Value { id, scalar_type } = source {
                ScalarTerm::value(ValueId::new(id.get() + 10).unwrap(), *scalar_type)
            } else {
                source.clone()
            })
        })
        .unwrap();
    assert!(mapped.float_sources().any(|source| matches!(source, ScalarTerm::Value { id, scalar_type } if id.get()==11 && *scalar_type==integer)));
    assert_eq!(mapped.float_projection_sources().count(), 1);
    assert!(
        clause
            .map_float_sources::<&'static str>(|source| Ok(if source.scalar_type() == integer {
                ScalarTerm::value(
                    ValueId::new(1).unwrap(),
                    ScalarType::Integer(
                        crate::IntegerType::from_fixed(FixedInteger::unsigned(32)).unwrap(),
                    ),
                )
            } else {
                source.clone()
            }))
            .is_err(),
        "equal widths do not make signed and unsigned inputs interchangeable"
    );
}

#[test]
fn float_meaning_remapping_reports_invalid_equations_at_every_depth() {
    let original = Proposition::DeclarationIdentity(equation());
    let renamed = original.clone();
    let renamed = renamed
        .remapped_value_ids(|id| ValueId::new(id.get() + 10).unwrap())
        .unwrap();
    let mut ids = Vec::new();
    renamed.visit_value_ids(|id| ids.push(id.get()));
    assert_eq!(ids, vec![13, 11, 12]);
    let scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let context = PropositionContext::from_value_types(
        (11..=13).map(|raw| (ValueId::new(raw).unwrap(), scalar)),
    )
    .unwrap();
    context.validate(&renamed).unwrap();
    let mut broken = equation();
    let FloatMeaningClauseValue::Projection { contract, .. } =
        broken.float_meaning_row_mut(0).unwrap()
    else {
        unreachable!()
    };
    contract.commitment[0] ^= 1;
    let broken = Proposition::DeclarationIdentity(broken);
    let mut nested = broken;
    for _ in 0..48 {
        let error = nested.clone().remapped_value_ids(|id| id).unwrap_err();
        assert_eq!(
            error,
            "float meaning projection lost its exact catalog contract"
        );
        nested = Proposition::Boxed(Box::new(nested));
    }
}
