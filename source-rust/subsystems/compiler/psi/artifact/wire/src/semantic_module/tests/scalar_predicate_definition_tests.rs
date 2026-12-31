// Wire round-trip and canonical-order refusal tests for scalar predicate definitions and erased type-parameter projections.

use super::*;
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, ScalarQualificationSetId, ScalarTerm,
    ScalarType, ValueId,
};
use terminal_psi::{ScalarPredicateDefinition, ValueDeclaration};

fn predicate_module() -> TerminalModule {
    let mut module = TerminalModule::declarations();
    let mut identities = module.identities.into_builder();
    let declaration = identities.intern("test::predicate");
    module.identities = identities.build();
    let integer = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let scalar = ScalarType::Integer(integer);
    let formal = ValueId::new(1).unwrap();
    module
        .scalars
        .scalar_predicate_definitions
        .push(ScalarPredicateDefinition {
            declaration,
            parameters: vec![ValueDeclaration {
                id: formal,
                scalar_type: scalar,
                qualifications: ScalarQualificationSetId::ZERO,
                secrecy: Default::default(),
            }],
            type_parameters: vec![],
            body: terminal_psi::MathematicalPredicateBody::Proposition(Proposition::LessOrEqual(
                ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).unwrap(),
                ScalarTerm::value(formal, scalar),
            )),
        });
    module
}

#[test]
fn scalar_predicates_share_one_record_layout() {
    use super::proof_declaration_wire::ScalarPredicate;
    use super::wire_fields::Field;
    use terminal_psi::MathematicalPredicateBody::{Proposition as Clause, TypeParameter};

    let mut definition = ScalarPredicateDefinition {
        declaration: terminal_psi::TerminalIdentityIndex(5),
        type_parameters: vec![],
        parameters: vec![],
        body: Clause(Proposition::Truth),
    };
    let mut expected = wire::Writer::default();
    expected.u32(5);
    expected.u32(0);
    expected.u32(0);
    expected.u8(1);
    encode_proposition(&mut expected, &Proposition::Truth).unwrap();
    let mut writer = wire::Writer::default();
    ScalarPredicate::write(&mut writer, &definition).unwrap();
    assert_eq!(writer.finish(), expected.finish());

    definition.type_parameters = vec![0];
    definition.body = TypeParameter(0);
    let mut writer = wire::Writer::default();
    ScalarPredicate::write(&mut writer, &definition).unwrap();
    let mut bytes = writer.finish();
    assert_eq!(
        bytes,
        [
            5, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0
        ]
    );
    for end in 0..bytes.len() {
        assert!(ScalarPredicate::read(&mut wire::Reader::new(&bytes[..end])).is_err());
    }
    bytes[16] = 0;
    assert!(matches!(
        ScalarPredicate::read(&mut wire::Reader::new(&bytes)),
        Err(CodecError::InvalidTag("MathematicalPredicateBody", 0))
    ));
}

#[test]
fn projection_requires_a_declared_type_even_in_a_scalar_only_definition() {
    let mut module = predicate_module();
    module.scalars.scalar_predicate_definitions[0].body =
        terminal_psi::MathematicalPredicateBody::TypeParameter(0);
    assert!(encode_module(&module).is_err());
    assert!(decode_module(&module_wire::encode_raw(&module).unwrap()).is_err());
}

#[test]
fn an_erased_type_projection_roundtrips_only_in_its_declared_scope() {
    use terminal_psi::MathematicalPredicateBody::TypeParameter;
    let mut module = predicate_module();
    let definition = &mut module.scalars.scalar_predicate_definitions[0];
    definition.type_parameters = vec![1];
    definition.body = TypeParameter(1);
    assert_eq!(
        decode_module(&encode_module(&module).unwrap()).unwrap(),
        module
    );
    module.scalars.scalar_predicate_definitions[0].body = TypeParameter(0);
    assert!(decode_module(&module_wire::encode_raw(&module).unwrap()).is_err());
}

#[test]
fn scalar_predicate_definition_roundtrip_retains_body_and_formal_scope() {
    let original = predicate_module();
    let bytes = encode_module(&original).unwrap();
    assert_eq!(decode_module(&bytes).unwrap(), original);
    let mut changed = original.clone();
    changed.scalars.scalar_predicate_definitions[0].body =
        terminal_psi::MathematicalPredicateBody::Proposition(Proposition::Truth);
    assert_ne!(
        semantic_fingerprint(&original).unwrap(),
        semantic_fingerprint(&changed).unwrap()
    );

    let mut capture = original.clone();
    let terminal_psi::MathematicalPredicateBody::Proposition(body) =
        &mut capture.scalars.scalar_predicate_definitions[0].body
    else {
        unreachable!()
    };
    *body = body
        .clone()
        .remapped_value_ids(|_| ValueId::new(2).unwrap())
        .unwrap();
    assert!(matches!(
        decode_module(&encode_module(&capture).unwrap()),
        Err(CodecError::MalformedProposition(_))
    ));

    let mut duplicate_input = original.clone();
    let input = duplicate_input.scalars.scalar_predicate_definitions[0].parameters[0];
    duplicate_input.scalars.scalar_predicate_definitions[0]
        .parameters
        .push(input);
    assert!(matches!(
        decode_module(&module_wire::encode_raw(&duplicate_input).unwrap()),
        Err(CodecError::NonCanonicalOrder(
            "scalar predicate inputs by ValueId"
        ))
    ));

    let mut duplicate_declaration = original.clone();
    duplicate_declaration
        .scalars
        .scalar_predicate_definitions
        .push(duplicate_declaration.scalars.scalar_predicate_definitions[0].clone());
    assert!(matches!(
        decode_module(&module_wire::encode_raw(&duplicate_declaration).unwrap()),
        Err(CodecError::NonCanonicalOrder(
            "scalar predicate definitions by declaration identity"
        ))
    ));

    let mut unordered = original.clone();
    let mut identities = unordered.identities.into_builder();
    let mut second = unordered.scalars.scalar_predicate_definitions[0].clone();
    second.declaration = identities.intern("test::other-predicate");
    unordered.identities = identities.build();
    unordered.scalars.scalar_predicate_definitions.push(second);
    unordered.scalars.scalar_predicate_definitions.swap(0, 1);
    assert!(matches!(
        decode_module(&module_wire::encode_raw(&unordered).unwrap()),
        Err(CodecError::NonCanonicalOrder(
            "scalar predicate definitions by declaration identity"
        ))
    ));

    let mut unknown = original.clone();
    unknown.scalars.scalar_predicate_definitions[0].declaration =
        terminal_psi::TerminalIdentityIndex(u32::MAX);
    assert!(matches!(
        decode_module(&encode_module(&unknown).unwrap()),
        Err(CodecError::MalformedStructuralFoundation(_))
    ));

    let mut qualified = original;
    qualified.scalars.scalar_predicate_definitions[0].parameters[0].qualifications =
        ScalarQualificationSetId::new(1);
    assert!(matches!(
        decode_module(&encode_module(&qualified).unwrap()),
        Err(CodecError::MalformedStructuralFoundation(_))
    ));
}
