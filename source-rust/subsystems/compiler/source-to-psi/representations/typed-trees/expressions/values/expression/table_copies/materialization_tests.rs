use super::*;

#[test]
fn binary_equality_keeps_the_arithmetic_policy_and_prefix_negation() {
    use crate::source_state::expression::BinaryOperator;
    use numeric_literals::IntegerLiteral;
    use numerics::arithmetic::ArithmeticDomain::{Exact, Saturating, Trapping, Wrapping};

    let mut trees = crate::source_state::TypedTrees::default();
    let table = &mut trees.expression_table;
    let zero = table.insert(ExpressionNode::Integer(IntegerLiteral::zero()));
    let one = table.insert(ExpressionNode::Integer(IntegerLiteral::from_value(1)));
    let mut subtraction = |policy, negation| {
        table.insert(ExpressionNode::Binary(TableBinaryExpression {
            left: zero,
            operator: BinaryOperator::Subtract,
            right: one,
            policy,
            policy_operands: None,
            negation,
        }))
    };
    let exact = subtraction(Exact, false);
    let same = subtraction(Exact, false);
    let different = [
        subtraction(Wrapping, false),
        subtraction(Saturating, false),
        subtraction(Trapping, false),
        subtraction(Exact, true),
    ];

    assert!(table.expressions_structurally_equal(exact, same));
    for other in different {
        assert!(!table.expressions_structurally_equal(exact, other));
    }
}

#[test]
fn pattern_dependencies_retain_the_combined_condition_once() {
    use crate::source_state::expression::{
        BinaryOperator, MatchFieldAction, MatchPattern, TableDestructurePattern, TableMatchArm,
        TableMatchExpression, TableMatchField,
    };

    let mut trees = crate::source_state::TypedTrees::default();
    let table = &mut trees.expression_table;
    let head = table.insert(ExpressionNode::Boolean(true));
    let observed = table.insert(ExpressionNode::Boolean(false));
    let expected = table.insert(ExpressionNode::Boolean(true));
    let equality = table.insert(ExpressionNode::Binary(TableBinaryExpression {
        policy: numerics::arithmetic::ArithmeticDomain::Exact,
        policy_operands: None,
        negation: false,
        left: observed,
        operator: BinaryOperator::Equal,
        right: expected,
    }));
    let guard = table.insert(ExpressionNode::Boolean(true));
    let condition = table.insert(ExpressionNode::Binary(TableBinaryExpression {
        policy: numerics::arithmetic::ArithmeticDomain::Exact,
        policy_operands: None,
        negation: false,
        left: equality,
        operator: BinaryOperator::And,
        right: guard,
    }));
    let fields = table.insert_match_fields([TableMatchField {
        action: MatchFieldAction::Equal(expected),
        ..Default::default()
    }]);
    let pattern = MatchPattern::Destructure(TableDestructurePattern {
        head,
        fields,
        guard,
        condition,
        ..Default::default()
    });
    assert_eq!(
        table
            .match_pattern_dependencies(pattern)
            .collect::<Vec<_>>(),
        [head, condition]
    );
    let ExpressionNode::Binary(combined) = table.expression(condition) else {
        panic!("retained condition contains both predicate inputs");
    };
    assert_eq!([combined.left, combined.right], [equality, guard]);
    assert_eq!(
        table
            .match_pattern_dependencies(MatchPattern::Value(equality))
            .collect::<Vec<_>>(),
        [equality]
    );
    assert_eq!(
        table
            .match_pattern_dependencies(MatchPattern::Wildcard)
            .count(),
        0
    );
    assert_eq!(
        table
            .match_pattern_dependencies(MatchPattern::Destructure(Default::default()))
            .count(),
        0
    );

    let subject = table.insert(ExpressionNode::Boolean(true));
    let result = table.insert(ExpressionNode::Boolean(false));
    let capture = table.insert_match_subject(subject);
    let subjects = table.insert_match_captures([capture]);
    let patterns = table.insert_match_patterns([pattern]);
    let arms = table.insert_match_arms([TableMatchArm {
        patterns,
        value: result,
        ..Default::default()
    }]);
    let dispatch = table.insert(ExpressionNode::Match(TableMatchExpression {
        subjects,
        arms,
    }));
    let mut visited = Vec::new();
    trees.subtree_for_each(
        dispatch,
        crate::source_state::values::subtrees::SubtreeEdges {
            pattern_dependencies: true,
            ..Default::default()
        },
        |expression, _| visited.push(expression),
    );
    assert_eq!(
        visited,
        [
            dispatch, subject, head, condition, equality, observed, expected, guard, result
        ]
    );
}

/// A contract's reserved `result` is known by its owner identity,
/// not its spelling, so a stored name path must keep that owner;
/// an edited path is a different name and loses it.
#[test]
fn inserting_a_name_path_keeps_the_reserved_result_owner() {
    use crate::source_state::expression::NamePath;
    let owner = SymbolHandle::from_arena_index(7);
    let name = |text: &str| Identifier::from(text);
    let result = NamePath::unresolved(vec![name("result")]).denoting_reserved_result_of(owner);
    let mut table = ExpressionTable::default();
    let stored = table.insert_name_path(&result);
    let ExpressionNode::Name(path) = table.expression(stored) else {
        panic!("a name is stored as a name")
    };
    assert_eq!(path.reserved_result_of, owner);
    assert!(!path.symbol.is_valid());
    let copied = table.insert_copy(stored);
    let new_owner = SymbolHandle::from_arena_index(17);
    let mut prepared = crate::source_state::PreparedSymbolRebinding::default();
    assert!(prepared.insert_execution(owner, new_owner).is_none());
    table.remap_symbols_in(copied, prepared.rebinding());
    assert_eq!(
        table.name_path_node(copied).unwrap().reserved_result_of,
        new_owner
    );
    assert_eq!(
        table.name_path_node(stored).unwrap().reserved_result_of,
        owner
    );

    let plain = table.insert_name_path(&NamePath::unresolved(vec![name("result")]));
    let ExpressionNode::Name(path) = table.expression(plain) else {
        panic!("a name is stored as a name")
    };
    assert!(!path.reserved_result_of.is_valid());

    let mut edited = result;
    edited.push(name("field"));
    assert!(!edited.reserved_result_of().is_valid());
}

#[test]
fn applied_names_keep_authored_targets_and_complete_arguments_in_copies() {
    for indexed in [false, true] {
        use crate::source_state::expression::{StaticMachineArgument, StaticSymbolApplication};
        use numeric_literals::IntegerLiteral;
        let original = SymbolHandle::from_arena_index(7);
        let entry = SymbolHandle::from_arena_index(8);
        let parameter = SymbolHandle::from_arena_index(9);
        let replacement = SymbolHandle::from_arena_index(17);
        let new_entry = SymbolHandle::from_arena_index(18);
        let new_parameter = SymbolHandle::from_arena_index(19);
        let mut table = ExpressionTable::default();
        let member = table.insert_static_member(StaticMachineArgument {
            symbol: entry,
            application: Some(Box::new(StaticSymbolApplication {
                member: Default::default(),
                arguments: Box::new([StaticMachineArgument {
                    const_literal: Some(IntegerLiteral::from_value(3)),
                    ..Default::default()
                }]),
                lifetime_arguments: Box::default(),
            })),
            ..Default::default()
        });
        let application = table.insert_static_member(StaticMachineArgument {
            symbol: original,
            application: Some(Box::new(StaticSymbolApplication {
                member,
                arguments: Box::new([
                    StaticMachineArgument {
                        const_literal: Some(IntegerLiteral::from_value(7)),
                        ..Default::default()
                    },
                    StaticMachineArgument {
                        symbol: parameter,
                        ..Default::default()
                    },
                ]),
                lifetime_arguments: Box::default(),
            })),
            ..Default::default()
        });
        let mut members = HandleSpan::empty();
        table.push_name_path_member(&mut members, Identifier::generated("value"));
        let described = table.insert(ExpressionNode::Name(TableNamePath {
            static_application: application,
            ..TableNamePath::new(members, Default::default(), original, original)
        }));
        let ordinary = table.insert(ExpressionNode::Name(TableNamePath::new(
            members,
            Default::default(),
            original,
            original,
        )));
        let copied = table.insert_copy(described);
        assert!(table.expressions_structurally_equal(described, copied));
        assert!(!table.expressions_structurally_equal(described, ordinary));
        let copied_application = table.name_path_node(copied).unwrap().static_application;
        assert_ne!(application, copied_application);
        table
            .static_member_mut(copied_application)
            .unwrap()
            .application
            .as_mut()
            .unwrap()
            .arguments[0]
            .const_literal = Some(IntegerLiteral::from_value(8));
        assert!(
            !table.expressions_structurally_equal(described, copied),
            "outer arguments are part of the path"
        );
        let local_copy = table.insert_copy(described);
        let local_application = table
            .static_member(table.name_path_node(local_copy).unwrap().static_application)
            .unwrap()
            .application
            .as_ref()
            .unwrap()
            .member;
        assert_ne!(member, local_application);
        table
            .static_member_mut(local_application)
            .unwrap()
            .application
            .as_mut()
            .unwrap()
            .arguments[0]
            .const_literal = Some(IntegerLiteral::from_value(4));
        assert!(
            !table.expressions_structurally_equal(described, local_copy),
            "member arguments are part of the path"
        );
        let executable = [
            (original, replacement),
            (entry, new_entry),
            (parameter, new_parameter),
        ];
        let authored = [(parameter, new_parameter)];
        let mut prepared = crate::source_state::PreparedSymbolRebinding::default();
        for (source, target) in executable {
            assert!(prepared.insert_execution(source, target).is_none());
        }
        for (source, target) in authored {
            assert!(prepared.insert_authored(source, target).is_none());
        }
        let rebinding = if indexed {
            prepared.rebinding()
        } else {
            crate::source_state::SymbolRebinding::new(&executable, &authored)
        };
        assert_eq!(rebinding.iter().copied().collect::<Vec<_>>(), executable);
        table.remap_symbols_in(described, rebinding);
        table.remap_symbols_in(ordinary, rebinding);
        let path = table.name_path_node(described).unwrap();
        assert_eq!((path.head_symbol, path.symbol), (original, original));
        let selected = table.static_member(path.static_application).unwrap();
        assert_eq!(selected.symbol, original);
        let arguments = selected.application.as_ref().unwrap();
        assert_eq!(arguments.arguments[1].symbol, new_parameter);
        assert_eq!(table.static_member(arguments.member).unwrap().symbol, entry);
        let ordinary_path = table.name_path_node(ordinary).unwrap();
        assert_eq!(
            (ordinary_path.head_symbol, ordinary_path.symbol),
            (replacement, replacement)
        );
        assert!(!table.name_path_is_single_member(path));
        assert!(table.single_name_member(described).is_none());
        assert!(path.resolved_symbol().is_none());
        assert!(!table.names_parameter(
            described,
            &crate::source_state::signature::StateParameter {
                symbol: original,
                name: Identifier::generated("value"),
                ..Default::default()
            }
        ));
        let mut result_name = HandleSpan::empty();
        table.push_name_path_member(&mut result_name, Identifier::generated("result"));
        let result_description = table.insert(ExpressionNode::Name(TableNamePath {
            members: result_name,
            static_application: application,
            ..Default::default()
        }));
        assert!(!table.names_reserved_result(result_description));
    }
}

#[test]
fn replacing_the_computation_retains_its_original_occurrence() {
    let mut table = ExpressionTable::default();
    let authored = table.insert(ExpressionNode::Boolean(false));
    let value = table.insert(ExpressionNode::Boolean(true));
    table.retain_materialization_source(value, authored);
    table.replace_with_existing(authored, value);
    let original = table.materialization_source(authored);
    assert!(original.is_valid() && original != authored);
    assert_eq!(table.expression(authored), &ExpressionNode::Boolean(true));
    assert_eq!(table.expression(original), &ExpressionNode::Boolean(false));
}

#[test]
fn materialized_value_copy_retains_its_distinct_authored_computation() {
    let mut source = ExpressionTable::default();
    let authored = source.insert(ExpressionNode::Boolean(false));
    let value = source.insert(ExpressionNode::Boolean(true));
    source.retain_materialization_source(value, authored);
    let own = source.insert_copy(value);
    let mut destination = ExpressionTable::default();
    for _ in 0..8 {
        destination.insert(ExpressionNode::Boolean(true));
    }
    let copied = destination.copy_from(&source, value);
    for (table, copied) in [(&source, own), (&destination, copied)] {
        let authored = table.materialization_source(copied);
        assert!(authored.is_valid() && authored != copied);
        assert_eq!(table.expression(copied), &ExpressionNode::Boolean(true));
        assert_eq!(table.expression(authored), &ExpressionNode::Boolean(false));
    }
}
