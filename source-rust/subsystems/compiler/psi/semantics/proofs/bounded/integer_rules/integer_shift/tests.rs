// Tests shift-chain witness verification across mixed directions, landed count axioms, count-reuse rejections, and out-of-range or reordered steps.

use super::super::value;
use super::{
    IntegerShiftChainWitness, IntegerShiftChainWitnessError, IntegerShiftDirection,
    IntegerShiftStepWitness, IntegerSign, IntegerType, IntegerValue, Proposition,
    PropositionContext, ScalarTerm, ScalarType, check_integer_shift_chain_witness,
};
use semantic_vocabulary::ValueId;
use std::slice::from_ref;

fn integer_type(sign: IntegerSign, bits: u16) -> IntegerType {
    IntegerType::new(sign, bits).expect("fixed integer type")
}

fn integer(integer_type: IntegerType, value: i128) -> ScalarTerm {
    let value = IntegerValue::for_sign(integer_type.sign(), value).expect("unsigned");
    ScalarTerm::integer(integer_type, value).expect("integer term")
}

fn shift_definition(
    target: ScalarTerm,
    direction: IntegerShiftDirection,
    value_type: IntegerType,
    count_type: IntegerType,
    operand: ScalarTerm,
    count: ScalarTerm,
) -> Proposition {
    let definition = match direction {
        IntegerShiftDirection::Left => {
            ScalarTerm::exact_integer_shift_left(value_type, count_type, operand, count)
        }
        IntegerShiftDirection::Right => {
            ScalarTerm::exact_integer_shift_right(value_type, count_type, operand, count)
        }
    }
    .expect("exact shift");
    Proposition::Equal(target, definition)
}

#[test]
fn normalizes_mixed_directions_and_heterogeneous_independently_landed_counts() {
    let i32_type = integer_type(IntegerSign::Signed, 32);
    let u8_type = integer_type(IntegerSign::Unsigned, 8);
    let u16_type = integer_type(IntegerSign::Unsigned, 16);
    let i8_type = integer_type(IntegerSign::Signed, 8);
    let root = value(1, i32_type);
    let left = value(2, i32_type);
    let right_count = value(3, u16_type);
    let right = value(4, i32_type);
    let final_count = value(5, i8_type);
    let target = value(6, i32_type);
    let axioms = vec![
        shift_definition(
            left.clone(),
            IntegerShiftDirection::Left,
            i32_type,
            u8_type,
            root.clone(),
            integer(u8_type, 2),
        ),
        Proposition::Equal(right_count.clone(), integer(u16_type, 1)),
        shift_definition(
            right.clone(),
            IntegerShiftDirection::Right,
            i32_type,
            u16_type,
            left,
            right_count,
        ),
        Proposition::Equal(final_count.clone(), integer(i8_type, 3)),
        shift_definition(
            target.clone(),
            IntegerShiftDirection::Left,
            i32_type,
            i8_type,
            right,
            final_count,
        ),
    ];
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i32_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(i32_type)),
        (ValueId::new(3).unwrap(), ScalarType::Integer(u16_type)),
        (ValueId::new(4).unwrap(), ScalarType::Integer(i32_type)),
        (ValueId::new(5).unwrap(), ScalarType::Integer(i8_type)),
        (ValueId::new(6).unwrap(), ScalarType::Integer(i32_type)),
    ])
    .unwrap();
    let checked = check_integer_shift_chain_witness(
        &context,
        &axioms,
        &IntegerShiftChainWitness {
            root: root.clone(),
            target: target.clone(),
            steps: vec![
                IntegerShiftStepWitness {
                    definition_axiom: 0,
                    count_axiom: None,
                },
                IntegerShiftStepWitness {
                    definition_axiom: 2,
                    count_axiom: Some(1),
                },
                IntegerShiftStepWitness {
                    definition_axiom: 4,
                    count_axiom: Some(3),
                },
            ],
        },
    )
    .expect("complete mixed shift word");
    assert_eq!(checked.root(), &root);
    assert_eq!(checked.target(), &target);
    assert_eq!(checked.value_type(), i32_type);
    assert_eq!(
        checked
            .steps()
            .iter()
            .map(|step| (step.direction(), step.count_type(), step.count()))
            .collect::<Vec<_>>(),
        vec![
            (IntegerShiftDirection::Left, u8_type, 2),
            (IntegerShiftDirection::Right, u16_type, 1),
            (IntegerShiftDirection::Left, i8_type, 3),
        ],
    );
    assert_eq!(checked.steps()[1].definition_axiom(), 2);
    assert_eq!(checked.steps()[1].count_axiom(), Some(1));
}

#[test]
fn rejects_missing_late_reversed_negative_and_out_of_range_count_facts() {
    let i32_type = integer_type(IntegerSign::Signed, 32);
    let i8_type = integer_type(IntegerSign::Signed, 8);
    let root = value(1, i32_type);
    let count = value(2, i8_type);
    let target = value(3, i32_type);
    let definition = shift_definition(
        target.clone(),
        IntegerShiftDirection::Left,
        i32_type,
        i8_type,
        root.clone(),
        count.clone(),
    );
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i32_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(i8_type)),
        (ValueId::new(3).unwrap(), ScalarType::Integer(i32_type)),
    ])
    .unwrap();
    let witness = |definition_axiom, count_axiom| IntegerShiftChainWitness {
        root: root.clone(),
        target: target.clone(),
        steps: vec![IntegerShiftStepWitness {
            definition_axiom,
            count_axiom,
        }],
    };
    assert_eq!(
        check_integer_shift_chain_witness(&context, from_ref(&definition), &witness(0, None)),
        Err(IntegerShiftChainWitnessError::MissingCountAxiom(0)),
    );
    assert_eq!(
        check_integer_shift_chain_witness(
            &context,
            &[
                definition.clone(),
                Proposition::Equal(count.clone(), integer(i8_type, 1))
            ],
            &witness(0, Some(1)),
        ),
        Err(IntegerShiftChainWitnessError::CountAxiomNotPrior {
            definition_axiom: 0,
            count_axiom: 1,
        }),
    );
    assert_eq!(
        check_integer_shift_chain_witness(
            &context,
            &[
                Proposition::Equal(integer(i8_type, 1), count.clone()),
                definition.clone(),
            ],
            &witness(1, Some(0)),
        ),
        Err(IntegerShiftChainWitnessError::CountAxiomMismatch(0)),
    );
    assert_eq!(
        check_integer_shift_chain_witness(
            &context,
            &[
                Proposition::Equal(count.clone(), integer(i8_type, -1)),
                definition.clone(),
            ],
            &witness(1, Some(0)),
        ),
        Err(IntegerShiftChainWitnessError::NegativeCount(1)),
    );
    assert_eq!(
        check_integer_shift_chain_witness(
            &context,
            &[Proposition::Equal(count, integer(i8_type, 32)), definition,],
            &witness(1, Some(0)),
        ),
        Err(IntegerShiftChainWitnessError::CountOutsideValueWidth {
            index: 1,
            count: 32,
            width: 32,
        }),
    );
}

#[test]
fn rejects_reusing_one_count_axiom_for_a_distinct_shift_count() {
    let i32_type = integer_type(IntegerSign::Signed, 32);
    let u8_type = integer_type(IntegerSign::Unsigned, 8);
    let root = value(1, i32_type);
    let first_count = value(2, u8_type);
    let middle = value(3, i32_type);
    let second_count = value(4, u8_type);
    let target = value(5, i32_type);
    let axioms = vec![
        Proposition::Equal(first_count.clone(), integer(u8_type, 1)),
        shift_definition(
            middle.clone(),
            IntegerShiftDirection::Left,
            i32_type,
            u8_type,
            root.clone(),
            first_count,
        ),
        Proposition::Equal(second_count.clone(), integer(u8_type, 2)),
        shift_definition(
            target.clone(),
            IntegerShiftDirection::Right,
            i32_type,
            u8_type,
            middle,
            second_count,
        ),
    ];
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i32_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(u8_type)),
        (ValueId::new(3).unwrap(), ScalarType::Integer(i32_type)),
        (ValueId::new(4).unwrap(), ScalarType::Integer(u8_type)),
        (ValueId::new(5).unwrap(), ScalarType::Integer(i32_type)),
    ])
    .unwrap();
    assert_eq!(
        check_integer_shift_chain_witness(
            &context,
            &axioms,
            &IntegerShiftChainWitness {
                root,
                target,
                steps: vec![
                    IntegerShiftStepWitness {
                        definition_axiom: 1,
                        count_axiom: Some(0),
                    },
                    IntegerShiftStepWitness {
                        definition_axiom: 3,
                        count_axiom: Some(0),
                    },
                ],
            },
        ),
        Err(IntegerShiftChainWitnessError::CountAxiomMismatch(0)),
    );
}

#[test]
fn rejects_reordered_discontinuous_nonexact_and_target_drifted_words() {
    let i32_type = integer_type(IntegerSign::Signed, 32);
    let u8_type = integer_type(IntegerSign::Unsigned, 8);
    let root = value(1, i32_type);
    let middle = value(2, i32_type);
    let target = value(3, i32_type);
    let axioms = vec![
        shift_definition(
            middle.clone(),
            IntegerShiftDirection::Left,
            i32_type,
            u8_type,
            root.clone(),
            integer(u8_type, 1),
        ),
        shift_definition(
            target.clone(),
            IntegerShiftDirection::Right,
            i32_type,
            u8_type,
            middle,
            integer(u8_type, 1),
        ),
    ];
    let context = PropositionContext::from_value_types([
        (ValueId::new(1).unwrap(), ScalarType::Integer(i32_type)),
        (ValueId::new(2).unwrap(), ScalarType::Integer(i32_type)),
        (ValueId::new(3).unwrap(), ScalarType::Integer(i32_type)),
    ])
    .unwrap();
    let witness = |target, steps| IntegerShiftChainWitness {
        root: root.clone(),
        target,
        steps,
    };
    assert_eq!(
        check_integer_shift_chain_witness(
            &context,
            &axioms,
            &witness(
                target.clone(),
                vec![
                    IntegerShiftStepWitness {
                        definition_axiom: 1,
                        count_axiom: None,
                    },
                    IntegerShiftStepWitness {
                        definition_axiom: 0,
                        count_axiom: None,
                    },
                ],
            ),
        ),
        Err(IntegerShiftChainWitnessError::NonCanonicalDefinitionOrder),
    );
    assert_eq!(
        check_integer_shift_chain_witness(
            &context,
            &axioms,
            &witness(
                target.clone(),
                vec![IntegerShiftStepWitness {
                    definition_axiom: 1,
                    count_axiom: None,
                }],
            ),
        ),
        Err(IntegerShiftChainWitnessError::ShiftChainMismatch(1)),
    );
    assert_eq!(
        check_integer_shift_chain_witness(
            &context,
            &[Proposition::Equal(target.clone(), root.clone())],
            &witness(
                target.clone(),
                vec![IntegerShiftStepWitness {
                    definition_axiom: 0,
                    count_axiom: None,
                }],
            ),
        ),
        Err(IntegerShiftChainWitnessError::DefinitionNotExactShift(0)),
    );
    assert_eq!(
        check_integer_shift_chain_witness(
            &context,
            &axioms,
            &witness(
                target,
                vec![IntegerShiftStepWitness {
                    definition_axiom: 0,
                    count_axiom: None,
                }],
            ),
        ),
        Err(IntegerShiftChainWitnessError::TargetMismatch),
    );
}
