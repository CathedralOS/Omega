// Tests cast-chain normalization, carrier-interval intersection, bound conversion, and rejection of widening, non-native, or cyclic chains.

use super::super::value;
use super::{
    CheckedIntegerCastChain, IntegerCastBoundConversionError, IntegerCastChainWitness,
    IntegerCastChainWitnessError, IntegerType, Proposition, PropositionContext, ScalarTerm,
    ScalarType, check_integer_cast_bound_conversion, check_integer_cast_chain_witness,
};
use semantic_vocabulary::{IntegerSign, IntegerValue, ValueId};

fn integer_type(sign: IntegerSign, bits: u16) -> IntegerType {
    IntegerType::new(sign, bits).expect("fixed integer type")
}

fn cast_definition(
    target: ScalarTerm,
    source_type: IntegerType,
    target_type: IntegerType,
    operand: ScalarTerm,
) -> Proposition {
    Proposition::Equal(
        target,
        ScalarTerm::integer_exact_cast(source_type, target_type, operand)
            .expect("fixed exact cast term"),
    )
}

#[test]
fn normalizes_single_and_multi_cast_cores_with_exact_carrier_intersection() {
    let i64_type = integer_type(IntegerSign::Signed, 64);
    let u64_type = integer_type(IntegerSign::Unsigned, 64);
    let i32_type = integer_type(IntegerSign::Signed, 32);
    let u8_type = integer_type(IntegerSign::Unsigned, 8);
    let root = value(1, i64_type);
    let first = value(2, u64_type);
    let second = value(3, i32_type);
    let target = value(4, u8_type);
    let axioms = vec![
        cast_definition(first.clone(), i64_type, u64_type, root.clone()),
        cast_definition(second.clone(), u64_type, i32_type, first.clone()),
        cast_definition(target.clone(), i32_type, u8_type, second),
    ];
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i64_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(u64_type)),
        (ValueId::new(3).unwrap(), ScalarType::Integer(i32_type)),
        (ValueId::new(4).unwrap(), ScalarType::Integer(u8_type)),
    ])
    .unwrap();

    let single = check_integer_cast_chain_witness(
        &context,
        &axioms,
        &IntegerCastChainWitness {
            root: root.clone(),
            target: first,
            definition_axioms: vec![0],
        },
    )
    .expect("one partial cast is the shared sandwich core");
    assert_eq!(single.surviving_root_interval(), Some((0, i64::MAX.into())));

    let checked = check_integer_cast_chain_witness(
        &context,
        &axioms,
        &IntegerCastChainWitness {
            root: root.clone(),
            target: target.clone(),
            definition_axioms: vec![0, 1, 2],
        },
    )
    .expect("ordered partial cast chain");
    assert_eq!(checked.root(), &root);
    assert_eq!(checked.target(), &target);
    assert_eq!(checked.carriers(), &[i64_type, u64_type, i32_type, u8_type],);
    assert_eq!(checked.definition_axioms(), &[0, 1, 2]);
    assert_eq!(checked.surviving_root_interval(), Some((0, u8::MAX.into())));
}

#[test]
fn maps_contiguous_cast_bounds_and_rejects_shape_or_endpoint_drift() {
    let i16_type = integer_type(IntegerSign::Signed, 16);
    let i8_type = integer_type(IntegerSign::Signed, 8);
    let root = value(1, i16_type);
    let target = value(2, i8_type);
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i16_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(i8_type)),
    ])
    .unwrap();
    let chain = check_integer_cast_chain_witness(
        &context,
        &[cast_definition(
            target.clone(),
            i16_type,
            i8_type,
            root.clone(),
        )],
        &IntegerCastChainWitness {
            root: root.clone(),
            target: target.clone(),
            definition_axioms: vec![0],
        },
    )
    .expect("single partial cast");
    let i16_one = ScalarTerm::integer(i16_type, IntegerValue::Signed(1)).unwrap();
    let i8_one = ScalarTerm::integer(i8_type, IntegerValue::Signed(1)).unwrap();
    let root_bound = Proposition::LessOrEqual(i16_one, root);
    let conclusion = Proposition::LessOrEqual(i8_one.clone(), target.clone());
    assert_eq!(
        check_integer_cast_bound_conversion(&chain, &root_bound, &conclusion),
        Ok(()),
    );
    assert_eq!(
        check_integer_cast_bound_conversion(
            &chain,
            &root_bound,
            &Proposition::LessOrEqual(target, i8_one),
        ),
        Err(IntegerCastBoundConversionError::ConclusionTargetMismatch),
    );

    let i32_type = integer_type(IntegerSign::Signed, 32);
    let wide_root = value(3, i32_type);
    let middle = value(1, i16_type);
    let target = value(2, i8_type);
    let context = PropositionContext::from_value_types([
        (ValueId::new(3).unwrap(), ScalarType::Integer(i32_type)),
        (ValueId::new(1).unwrap(), ScalarType::Integer(i16_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(i8_type)),
    ])
    .unwrap();
    let chain = check_integer_cast_chain_witness(
        &context,
        &[
            cast_definition(middle.clone(), i32_type, i16_type, wide_root.clone()),
            cast_definition(target.clone(), i16_type, i8_type, middle),
        ],
        &IntegerCastChainWitness {
            root: wide_root.clone(),
            target,
            definition_axioms: vec![0, 1],
        },
    )
    .expect("two partial casts");
    let wide_bound = Proposition::LessOrEqual(
        ScalarTerm::integer(i32_type, IntegerValue::Signed(1)).unwrap(),
        wide_root,
    );
    assert_eq!(
        check_integer_cast_bound_conversion(&chain, &wide_bound, &conclusion),
        Ok(()),
    );
    assert_eq!(
        check_integer_cast_bound_conversion(
            &chain,
            &wide_bound,
            &Proposition::LessOrEqual(
                ScalarTerm::integer(i8_type, IntegerValue::Signed(2)).unwrap(),
                value(2, i8_type),
            ),
        ),
        Err(IntegerCastBoundConversionError::ConclusionLiteralMismatch),
    );
}

#[test]
fn rejects_widening_stale_reordered_reversed_and_discontinuous_claims() {
    let i16_type = integer_type(IntegerSign::Signed, 16);
    let u16_type = integer_type(IntegerSign::Unsigned, 16);
    let u8_type = integer_type(IntegerSign::Unsigned, 8);
    let i8_type = integer_type(IntegerSign::Signed, 8);
    let root = value(1, i16_type);
    let first = value(2, u16_type);
    let target = value(3, i8_type);
    let axioms = vec![
        cast_definition(first.clone(), i16_type, u16_type, root.clone()),
        cast_definition(target.clone(), u16_type, i8_type, first.clone()),
    ];
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i16_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(u16_type)),
        (ValueId::new(3).unwrap(), ScalarType::Integer(i8_type)),
        (ValueId::new(4).unwrap(), ScalarType::Integer(u8_type)),
    ])
    .unwrap();
    let witness = |definition_axioms| IntegerCastChainWitness {
        root: root.clone(),
        target: target.clone(),
        definition_axioms,
    };
    assert_eq!(
        check_integer_cast_chain_witness(&context, &axioms, &witness(vec![2])),
        Err(IntegerCastChainWitnessError::UnknownSemanticAxiom(2)),
    );
    assert_eq!(
        check_integer_cast_chain_witness(&context, &axioms, &witness(vec![1, 0])),
        Err(IntegerCastChainWitnessError::NonCanonicalDefinitionOrder),
    );
    assert_eq!(
        check_integer_cast_chain_witness(
            &context,
            &[Proposition::Equal(
                ScalarTerm::integer_exact_cast(i16_type, u16_type, root.clone(),).unwrap(),
                first.clone(),
            )],
            &IntegerCastChainWitness {
                root: root.clone(),
                target: first.clone(),
                definition_axioms: vec![0],
            },
        ),
        Err(IntegerCastChainWitnessError::DefinitionTargetNotValue(0)),
    );
    assert_eq!(
        check_integer_cast_chain_witness(
            &context,
            &[cast_definition(
                value(4, u8_type),
                i16_type,
                u8_type,
                root.clone(),
            )],
            &IntegerCastChainWitness {
                root: root.clone(),
                target: value(4, u8_type),
                definition_axioms: vec![0],
            },
        ),
        Ok(CheckedIntegerCastChain {
            root: root.clone(),
            target: value(4, u8_type),
            carriers: vec![i16_type, u8_type],
            definition_axioms: vec![0],
            surviving_root_interval: Some((0, u8::MAX.into())),
        }),
        "a narrowing edge is the intended partial core",
    );

    let u8_root = value(4, u8_type);
    let widened = value(1, i16_type);
    assert_eq!(
        check_integer_cast_chain_witness(
            &context,
            &[cast_definition(
                widened.clone(),
                u8_type,
                i16_type,
                u8_root.clone(),
            )],
            &IntegerCastChainWitness {
                root: u8_root,
                target: widened,
                definition_axioms: vec![0],
            },
        ),
        Err(IntegerCastChainWitnessError::NonPartialCastEdge {
            index: 0,
            source: u8_type,
            target: i16_type,
        }),
    );
    assert_eq!(
        check_integer_cast_chain_witness(
            &context,
            &axioms,
            &IntegerCastChainWitness {
                root,
                target,
                definition_axioms: vec![1],
            },
        ),
        Err(IntegerCastChainWitnessError::CastChainMismatch(1)),
    );
    assert_eq!(
        check_integer_cast_chain_witness(
            &context,
            &axioms,
            &IntegerCastChainWitness {
                root: value(1, i16_type),
                target: value(3, i8_type),
                definition_axioms: vec![0],
            },
        ),
        Err(IntegerCastChainWitnessError::TargetMismatch),
    );
}

#[test]
fn rejects_non_native_and_cyclic_cast_words() {
    let address_type = IntegerType::address(64).expect("address");
    let address_root = value(1, address_type);
    let address_context = PropositionContext::from_value_types([(
        ValueId::new(1).unwrap(),
        ScalarType::Integer(address_type),
    )])
    .unwrap();
    assert_eq!(
        check_integer_cast_chain_witness(
            &address_context,
            &[],
            &IntegerCastChainWitness {
                root: address_root.clone(),
                target: address_root,
                definition_axioms: vec![0],
            },
        ),
        Err(IntegerCastChainWitnessError::UnsupportedCarrier(
            address_type,
        )),
    );

    let i128_type = integer_type(IntegerSign::Signed, 128);
    let u128_type = integer_type(IntegerSign::Unsigned, 128);
    let unsupported_root = value(1, i128_type);
    let unsupported_target = value(2, u128_type);
    let unsupported_context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i128_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(u128_type)),
    ])
    .unwrap();
    assert_eq!(
        check_integer_cast_chain_witness(
            &unsupported_context,
            &[cast_definition(
                unsupported_target.clone(),
                i128_type,
                u128_type,
                unsupported_root.clone(),
            )],
            &IntegerCastChainWitness {
                root: unsupported_root,
                target: unsupported_target,
                definition_axioms: vec![0],
            },
        ),
        Err(IntegerCastChainWitnessError::UnsupportedCarrier(i128_type)),
    );

    let i16_type = integer_type(IntegerSign::Signed, 16);
    let u16_type = integer_type(IntegerSign::Unsigned, 16);
    let root = value(1, i16_type);
    let middle = value(2, u16_type);
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i16_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(u16_type)),
    ])
    .unwrap();
    assert_eq!(
        check_integer_cast_chain_witness(
            &context,
            &[
                cast_definition(middle.clone(), i16_type, u16_type, root.clone()),
                cast_definition(root.clone(), u16_type, i16_type, middle),
            ],
            &IntegerCastChainWitness {
                root: root.clone(),
                target: root,
                definition_axioms: vec![0, 1],
            },
        ),
        Err(IntegerCastChainWitnessError::CyclicValue(1)),
    );
}
