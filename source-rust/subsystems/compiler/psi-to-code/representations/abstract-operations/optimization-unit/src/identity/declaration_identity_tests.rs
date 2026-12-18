// We verify that `Proposition::DeclarationIdentity` encoding binds all clause
// values, cited supplier/member declarations, and equation sides.

use semantic_vocabulary::{
    ClauseCarrier, ClauseDeclaration, ClauseIdentity, ClauseOperand, ClauseValue, IntegerSign,
    IntegerType, Proposition, ScalarTerm, ScalarType, ValueId,
};

fn bytes(clause: &ClauseIdentity) -> Vec<u8> {
    let mut bytes = super::unit_encoding::CanonicalBytes::collect();
    super::proposition_encoding::encode_proposition(
        &mut bytes,
        &Proposition::DeclarationIdentity(clause.clone()),
    );
    bytes.finish()
}

#[test]
fn declaration_identity_binds_its_values_declarations_and_sides() {
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let value = |id| ClauseValue {
        carrier: ClauseCarrier::Scalar(scalar),
        operand: ClauseOperand::Scalar(ScalarTerm::value(ValueId::new(id).unwrap(), scalar)),
    };
    let apply = |arguments: Vec<u32>| ClauseValue {
        carrier: ClauseCarrier::Scalar(scalar),
        operand: ClauseOperand::Application {
            declaration: ClauseDeclaration::Source {
                supplier: Some((1, 2)),
                member: (3, 4),
            },
            arguments,
        },
    };
    let clause = ClauseIdentity {
        values: vec![value(1), value(2), apply(vec![0, 1]), apply(vec![1, 0])],
        left: 2,
        right: 3,
    };
    clause.validate().unwrap();
    let original = bytes(&clause);
    assert_eq!(original, bytes(&clause));

    let mut changed = clause.clone();
    changed.values[0] = value(5);
    assert_ne!(original, bytes(&changed));

    let mut changed = clause.clone();
    let ClauseOperand::Application { declaration, .. } = &mut changed.values[2].operand else {
        unreachable!()
    };
    let ClauseDeclaration::Source { supplier, .. } = declaration else {
        unreachable!()
    };
    *supplier = None;
    assert_ne!(original, bytes(&changed));

    let mut changed = clause.clone();
    let ClauseOperand::Application { declaration, .. } = &mut changed.values[2].operand else {
        unreachable!()
    };
    let ClauseDeclaration::Source { member, .. } = declaration else {
        unreachable!()
    };
    member.1 = 5;
    assert_ne!(original, bytes(&changed));

    let mut changed = clause.clone();
    changed.values[0].operand = ClauseOperand::Formal(0);
    assert_ne!(original, bytes(&changed));

    let mut changed = clause;
    std::mem::swap(&mut changed.left, &mut changed.right);
    assert_ne!(original, bytes(&changed));
}
