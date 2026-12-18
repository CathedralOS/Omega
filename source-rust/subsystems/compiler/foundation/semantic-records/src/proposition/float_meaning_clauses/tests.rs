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
            Ok(match source {
                ScalarTerm::Value { id, scalar_type } => {
                    ScalarTerm::value(ValueId::new(id.get() + 10).unwrap(), *scalar_type)
                }
                _ => source.clone(),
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
fn float_meaning_equation_remapping_retains_all_sources_and_poisoned_input_rejects() {
    let original = Proposition::DeclarationIdentity(equation());
    let mut renamed = original.clone();
    renamed.remap_value_ids(|id| ValueId::new(id.get() + 10).unwrap());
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
    let mut broken = Proposition::DeclarationIdentity(broken);
    broken.remap_value_ids(|id| ValueId::new(id.get() + 10).unwrap());
    assert!(broken.validate().is_err());
    assert!(context.validate(&broken).is_err());
}
