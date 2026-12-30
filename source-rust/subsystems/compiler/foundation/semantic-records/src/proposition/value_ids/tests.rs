// Unit tests for `ValueId` traversal order, node-budget accounting, opaque
// completeness tracking, and in-place remapping across shallow and deep trees.

use super::{IntegerMathTerm, Proposition, ScalarTerm, ValueId};
use crate::{IntegerSign, IntegerType, IntegerValue, ScalarType};

fn identifier(index: u64) -> ValueId {
    ValueId::new(index).unwrap()
}

#[test]
fn visits_scalar_and_mathematical_values_in_occurrence_order() {
    let integer_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let proposition = Proposition::Implication {
        premise: Box::new(Proposition::Equal(
            ScalarTerm::BooleanNot {
                operand: Box::new(ScalarTerm::value(
                    identifier(1),
                    ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
                )),
            },
            ScalarTerm::value(
                identifier(2),
                ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
            ),
        )),
        conclusion: Box::new(Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::Add(
                Box::new(IntegerMathTerm::MathValue {
                    source_type: integer_type,
                    value: identifier(3),
                }),
                Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(7))),
            ),
            IntegerMathTerm::MathValue {
                source_type: integer_type,
                value: identifier(1),
            },
        )),
    };
    let mut values = Vec::new();
    assert!(proposition.visit_value_ids(|value| values.push(value)));
    assert_eq!(
        values,
        [identifier(1), identifier(2), identifier(3), identifier(1)]
    );
    let mut bounded = Vec::new();
    let mut remaining = 10;
    assert_eq!(
        proposition.visit_value_ids_bounded(&mut remaining, |value| bounded.push(value)),
        Some(true)
    );
    assert_eq!(bounded, values);
    assert_eq!(remaining, 0);
    let mut queried = Vec::new();
    assert!(proposition.any_value_id(|value| {
        queried.push(value);
        value == identifier(2)
    }));
    assert_eq!(queried, [identifier(1), identifier(2)]);
    let mut scalar_values = Vec::new();
    proposition.visit_scalar_terms(|term| {
        if let ScalarTerm::Value { id, .. } = term {
            scalar_values.push(*id);
        }
    });
    assert_eq!(scalar_values, values);
}

#[test]
fn nested_computations_survive_scalar_and_mathematical_traversal() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let partial = ScalarTerm::exact_integer_subtract(
        integer,
        ScalarTerm::integer(integer, IntegerValue::Unsigned(255)).unwrap(),
        ScalarTerm::value(identifier(1), ScalarType::Integer(integer)),
    )
    .unwrap();
    let mut nested = partial.clone();
    for _ in 0..80 {
        nested = ScalarTerm::WrappingIntegerAdd {
            scalar_type: integer,
            left: Box::new(nested),
            right: Box::new(ScalarTerm::integer(integer, IntegerValue::Unsigned(0)).unwrap()),
        };
    }
    let mut direct = 0;
    nested.visit_terms(|term| direct += usize::from(term == &partial));
    assert_eq!(direct, 1);
    let proposition = Proposition::IntegerMathLessOrEqual(
        IntegerMathTerm::embed(nested).unwrap(),
        IntegerMathTerm::literal(IntegerValue::Unsigned(255)),
    );
    let mut embedded = 0;
    proposition.visit_scalar_terms(|term| embedded += usize::from(term == &partial));
    assert_eq!(
        embedded, direct,
        "embedding must retain the inner computation"
    );
}

#[test]
fn bounded_visits_charge_literals_operators_and_repeated_values() {
    let proposition = Proposition::Equal(
        ScalarTerm::BooleanNot {
            operand: Box::new(ScalarTerm::BooleanEqual {
                left: Box::new(ScalarTerm::value(
                    identifier(1),
                    ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
                )),
                right: Box::new(ScalarTerm::value(
                    identifier(1),
                    ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
                )),
            }),
        },
        ScalarTerm::Boolean(false),
    );
    let mut values = Vec::new();
    let mut remaining = 5;
    assert_eq!(
        proposition.visit_value_ids_bounded(&mut remaining, |value| values.push(value)),
        None
    );
    assert_eq!(values, [identifier(1), identifier(1)]);
    assert_eq!(remaining, 0);
    remaining = 6;
    assert_eq!(
        proposition.visit_value_ids_bounded(&mut remaining, |_| {}),
        Some(true)
    );
    assert_eq!(remaining, 0);
    assert_eq!(
        Proposition::Truth.visit_value_ids_bounded(&mut remaining, |_| {}),
        None
    );
}

#[test]
fn bounded_visits_distinguish_opaque_identity_from_exhaustion() {
    let opaque = Proposition::Atom(crate::PropositionId::new(1).unwrap());
    assert_eq!(opaque.visit_value_ids_bounded(&mut 1, |_| {}), Some(false));
    assert_eq!(opaque.visit_value_ids_bounded(&mut 0, |_| {}), None);
}

#[test]
fn wide_propositions_stop_at_the_budget_and_keep_occurrence_order() {
    for constructor in [Proposition::Conjunction, Proposition::Disjunction] {
        let proposition = constructor(
            (1..=65_536)
                .map(|ordinal| {
                    Proposition::Equal(
                        ScalarTerm::value(
                            identifier(ordinal),
                            ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
                        ),
                        ScalarTerm::Boolean(true),
                    )
                })
                .collect(),
        );
        for (budget, expected) in [
            (1, vec![]),
            (4, vec![identifier(1)]),
            (7, vec![identifier(1), identifier(2)]),
        ] {
            let mut remaining = budget;
            let mut values = Vec::new();
            assert_eq!(
                proposition.visit_value_ids_bounded(&mut remaining, |value| values.push(value)),
                None
            );
            assert_eq!(remaining, 0);
            assert_eq!(values, expected);
        }
        let mut queried = Vec::new();
        assert!(proposition.any_value_id(|value| {
            queried.push(value);
            value == identifier(2)
        }));
        assert_eq!(queried, [identifier(1), identifier(2)]);
    }
}

#[test]
fn proposition_list_frames_do_not_change_exact_node_budgets() {
    for constructor in [Proposition::Conjunction, Proposition::Disjunction] {
        for parts in [vec![], vec![Proposition::Truth, Proposition::Falsehood]] {
            let mut remaining = 1 + parts.len();
            assert_eq!(
                constructor(parts).visit_value_ids_bounded(&mut remaining, |_| {}),
                Some(true)
            );
            assert_eq!(remaining, 0);
        }
    }
}

#[test]
fn renaming_float_comparison_operands_preserves_canonical_form_and_direction() {
    use crate::{IeeeFloatComparisonKind as Kind, IeeeFloatFormat};

    let format = IeeeFloatFormat::Binary64;
    let term = |index| ScalarTerm::value(identifier(index), ScalarType::IeeeFloat(format));
    let comparison = |kind, left, right| Proposition::ScalarIeeeFloatComparison {
        kind,
        format,
        left: term(left),
        right: term(right),
    };
    for kind in [
        Kind::Equal,
        Kind::NotEqual,
        Kind::LessThan,
        Kind::LessOrEqual,
        Kind::NotLessThan,
        Kind::NotLessOrEqual,
    ] {
        let proposition = comparison(kind, 1, 2);
        // A join gives the first operand a later identity than the second.
        let proposition = proposition
            .remapped_value_ids(|value| {
                if value == identifier(1) {
                    identifier(3)
                } else {
                    value
                }
            })
            .unwrap();
        let expected = if kind.is_symmetric() {
            comparison(kind, 2, 3)
        } else {
            comparison(kind, 3, 2)
        };
        assert_eq!(proposition, expected);
        proposition.validate().unwrap();
    }
}

#[test]
fn remap_value_ids_and_scalar_visit_handle_shallow_and_deep_trees_in_order() {
    let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let mut scalar = ScalarTerm::value(identifier(1), ScalarType::Integer(integer));
    for _ in 0..80 {
        scalar = ScalarTerm::WrappingIntegerAdd {
            scalar_type: integer,
            left: Box::new(scalar),
            right: Box::new(ScalarTerm::value(
                identifier(2),
                ScalarType::Integer(integer),
            )),
        };
    }

    let mut visited = Vec::new();
    assert!(scalar.visit_value_ids(|id| {
        visited.push(id);
        true
    }));
    assert_eq!(visited.len(), 81);
    assert_eq!(visited.last().copied(), Some(identifier(1)));

    let mut math = IntegerMathTerm::embed(scalar).unwrap();
    for _ in 0..45 {
        math = IntegerMathTerm::Add(
            Box::new(math),
            Box::new(IntegerMathTerm::MathValue {
                source_type: integer,
                value: identifier(3),
            }),
        );
    }
    let mut proposition = Proposition::IntegerMathLessOrEqual(
        math,
        IntegerMathTerm::MathValue {
            source_type: integer,
            value: identifier(4),
        },
    );
    for _ in 0..40 {
        proposition = Proposition::IsMere(Box::new(proposition));
    }

    let mut remapped_order = Vec::new();
    let proposition = proposition
        .remapped_value_ids(|id| {
            remapped_order.push(id);
            identifier(id.get() + 100)
        })
        .unwrap();
    assert_eq!(remapped_order.first().copied(), Some(identifier(1)));
    assert_eq!(remapped_order.last().copied(), Some(identifier(4)));
    assert_eq!(remapped_order.len(), 81 + 45 + 1);
    assert!(!proposition.any_value_id(|id| id.get() < 100));
    assert!(proposition.any_value_id(|id| id == identifier(101)));
    assert!(proposition.any_value_id(|id| id == identifier(104)));
}
