// We verify that float-meaning clause identity encoding preserves source
// operands, contract commitments, operand order, and integer inputs.

use numerics::float_semantics::{
    FloatSemanticOperation,
    FloatSemanticValueKind::{Format, Meaning},
};
use semantic_vocabulary::{
    ClauseIdentity, FloatMeaningClauseValue, IeeeFloatFormat, Proposition, ScalarTerm, ScalarType,
    ValueId,
};

fn bytes(clause: ClauseIdentity) -> Vec<u8> {
    let mut bytes = super::unit_encoding::CanonicalBytes::collect();
    super::proposition_encoding::encode_proposition(
        &mut bytes,
        &Proposition::DeclarationIdentity(clause),
    );
    bytes.finish()
}

#[test]
fn float_meaning_identity_keeps_sources_catalogs_and_ordered_operands() {
    let format = IeeeFloatFormat::Binary32;
    let value = |id| ScalarTerm::value(ValueId::new(id).unwrap(), ScalarType::IeeeFloat(format));
    let operation = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "subtract",
        &[Format, Meaning, Meaning],
        Meaning,
    )
    .unwrap();
    let clause = ClauseIdentity::float_result_equation(
        value(3),
        operation.contract_identity(),
        format,
        [value(1), value(2)],
    )
    .unwrap();
    let original = bytes(clause.clone());
    for position in 0..clause.values.len() {
        let mut changed = clause.clone();
        match changed.float_meaning_row_mut(position).unwrap() {
            FloatMeaningClauseValue::Projection { source, .. } => {
                *source = value(30);
                assert_ne!(original, bytes(changed.clone()));
                changed = clause.clone();
                let FloatMeaningClauseValue::Projection { contract, .. } =
                    changed.float_meaning_row_mut(position).unwrap()
                else {
                    unreachable!()
                };
                contract.commitment[0] ^= 1;
            }
            FloatMeaningClauseValue::Application { contract, .. } => {
                contract.commitment[0] ^= 1;
                assert_ne!(original, bytes(changed.clone()));
                changed = clause.clone();
                let FloatMeaningClauseValue::Application { operands, .. } =
                    changed.float_meaning_row_mut(position).unwrap()
                else {
                    unreachable!()
                };
                operands.swap(1, 2);
            }
        }
        assert_ne!(original, bytes(changed));
    }
    let mut changed = clause;
    std::mem::swap(&mut changed.left, &mut changed.right);
    assert_ne!(original, bytes(changed));
}

#[test]
fn float_meaning_identity_keeps_integer_operands() {
    use numerics::{
        float_semantics::FloatSemanticValueKind::Integer, integer_carrier::FixedInteger,
    };
    let carrier = FixedInteger::signed(32);
    let integer =
        ScalarType::Integer(semantic_vocabulary::IntegerType::from_fixed(carrier).unwrap());
    let operation = FloatSemanticOperation::from_source_identity(
        "FloatSemantics",
        "from_integer",
        &[Format, Integer(carrier)],
        Meaning,
    )
    .unwrap();
    let clause = ClauseIdentity::float_result_equation(
        ScalarTerm::value(
            ValueId::new(2).unwrap(),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ),
        operation.contract_identity(),
        IeeeFloatFormat::Binary64,
        [ScalarTerm::value(ValueId::new(1).unwrap(), integer)],
    )
    .unwrap();
    let changed = clause
        .map_float_sources::<&'static str>(|source| {
            Ok(if source.scalar_type() == integer {
                ScalarTerm::value(ValueId::new(3).unwrap(), integer)
            } else {
                source.clone()
            })
        })
        .unwrap();
    assert_ne!(bytes(clause), bytes(changed));
}
