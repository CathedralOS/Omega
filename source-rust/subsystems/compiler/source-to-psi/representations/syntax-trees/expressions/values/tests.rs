// Unit tests for `ExpressionTable` copy isolation, match/struct/call preservation, and shared-page updates.

use crate::expression::ExpressionNode;

#[test]
fn subtree_copy_rejoins_saved_subject_aliases_without_merging_dispatches() {
    use crate::expression::{
        MatchPattern, TableDestructurePattern, TableMatchArm, TableMatchExpression,
        TableSavedSubject,
    };
    let mut source = crate::SyntaxTrees::default();
    let subject = source.expressions.insert(ExpressionNode::Boolean(true));
    let head = source.expressions.insert(ExpressionNode::Boolean(false));
    let capture = source.expressions.insert_match_subject(subject);
    let alias = source
        .expressions
        .insert(ExpressionNode::SavedSubject(TableSavedSubject {
            component: Default::default(),
            capture,
            pattern_head: head,
        }));
    let subjects = source.expressions.insert_match_captures([capture]);
    let patterns = source
        .expressions
        .insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
            head,
            ..Default::default()
        })]);
    let arms = source.expressions.insert_match_arms([
        TableMatchArm {
            patterns,
            value: alias,
            ..Default::default()
        },
        TableMatchArm {
            value: alias,
            ..Default::default()
        },
    ]);
    let root = source
        .expressions
        .insert(ExpressionNode::Match(TableMatchExpression {
            subjects,
            arms,
        }));
    let mut destination = crate::SyntaxTrees::default();
    let first = destination.copy_expression_from(&source, root);
    let second = destination.copy_expression_from(&source, root);
    let mut captures = Vec::new();
    for copied in [first, second] {
        let ExpressionNode::Match(dispatch) = destination.expressions.expression(copied) else {
            panic!("copied dispatch");
        };
        let &[capture] = destination.expressions.match_captures(*dispatch) else {
            panic!("one copied subject");
        };
        let subject = destination.expressions.match_subject(capture).subject;
        assert!(matches!(
            destination.expressions.expression(subject),
            ExpressionNode::Boolean(true)
        ));
        let arms = destination.expressions.match_arms(dispatch.arms);
        assert_eq!(
            arms[0].value, arms[1].value,
            "one source occurrence stays one copied occurrence"
        );
        let [MatchPattern::Destructure(pattern)] =
            destination.expressions.match_patterns(arms[0].patterns)
        else {
            panic!("copied pattern");
        };
        let ExpressionNode::SavedSubject(saved) = destination.expressions.expression(arms[0].value)
        else {
            panic!("copied saved read");
        };
        assert_eq!(saved.capture, capture);
        assert_eq!(saved.pattern_head, pattern.head);
        captures.push(capture);
    }
    assert_ne!(
        captures[0], captures[1],
        "independent copy invocations define independent captures"
    );
}

#[test]
fn copying_tuple_subjects_keeps_nested_captures_separate_and_reuses_aliases() {
    use crate::expression::{TableMatchArm, TableMatchExpression, TableSavedSubject};

    let mut source = crate::SyntaxTrees::default();
    let table = &mut source.expressions;
    let value = table.insert(ExpressionNode::Boolean(true));
    let outer_capture = table.insert_match_subject(value);
    let inner_capture = table.insert_match_subject(value);
    let inner_subjects = table.insert_match_captures([inner_capture]);
    let nested = table.insert(ExpressionNode::Match(TableMatchExpression {
        subjects: inner_subjects,
        ..Default::default()
    }));
    let nested_capture = table.insert_match_subject(nested);
    let read = table.insert(ExpressionNode::SavedSubject(TableSavedSubject {
        capture: outer_capture,
        ..Default::default()
    }));
    let last_value = table.insert(ExpressionNode::Boolean(false));
    let last_capture = table.insert_match_subject(last_value);
    let subjects = table.insert_match_captures([outer_capture, nested_capture, last_capture]);
    let arms = table.insert_match_arms([TableMatchArm {
        value: read,
        ..Default::default()
    }]);
    let root = table.insert(ExpressionNode::Match(TableMatchExpression {
        subjects,
        arms,
    }));

    let mut destination = crate::SyntaxTrees::default();
    let existing = destination
        .expressions
        .insert(ExpressionNode::Boolean(false));
    destination.expressions.insert_match_subject(existing);
    let copied = destination.copy_expression_from(&source, root);
    let table = &destination.expressions;
    let ExpressionNode::Match(dispatch) = table.expression(copied) else {
        panic!("expected outer match");
    };
    let &[first, second, third] = table.match_captures(*dispatch) else {
        panic!("expected three ordered subjects");
    };
    assert_ne!(first, outer_capture);
    let ExpressionNode::Match(inner) = table.expression(table.match_subject(second).subject) else {
        panic!("expected nested match");
    };
    let &[inner] = table.match_captures(*inner) else {
        panic!("expected one nested subject");
    };
    assert_ne!(inner, first);
    assert_eq!(
        table.match_subject(inner).subject,
        table.match_subject(first).subject
    );
    assert!(matches!(
        table.expression(table.match_subject(third).subject),
        ExpressionNode::Boolean(false)
    ));
    let ExpressionNode::SavedSubject(saved) =
        table.expression(table.match_arms(dispatch.arms)[0].value)
    else {
        panic!("expected a saved read");
    };
    assert_eq!(saved.capture, first);
}

#[test]
fn copied_match_arms_keep_pattern_order_and_shared_nested_values() {
    use crate::expression::{MatchPattern, TableMatchArm, TableMatchExpression};
    use source_text::{SourceId, SourceSpan, Span};

    let mut source = crate::SyntaxTrees::default();
    let table = &mut source.expressions;
    let condition = table.insert(ExpressionNode::Boolean(true));
    let inner_patterns = table.insert_match_patterns([MatchPattern::Value(condition)]);
    let inner_arms = table.insert_match_arms([TableMatchArm {
        patterns: inner_patterns,
        value: condition,
        ..Default::default()
    }]);
    let nested = table.insert(ExpressionNode::Match(TableMatchExpression {
        arms: inner_arms,
        ..Default::default()
    }));
    let patterns = table.insert_match_patterns([
        MatchPattern::Value(condition),
        MatchPattern::Value(nested),
        MatchPattern::Wildcard,
    ]);
    let span = SourceSpan::new(SourceId(7), Span::new(14, 61));
    let arms = table.insert_match_arms([
        TableMatchArm {
            value: condition,
            ..Default::default()
        },
        TableMatchArm {
            patterns,
            guard: condition,
            value: nested,
            source_span: span,
        },
        TableMatchArm {
            value: nested,
            ..Default::default()
        },
    ]);
    let root = table.insert(ExpressionNode::Match(TableMatchExpression {
        arms,
        ..Default::default()
    }));

    let mut destination = crate::SyntaxTrees::default();
    destination
        .expressions
        .insert(ExpressionNode::Boolean(false));
    let copied = destination.copy_expression_from(&source, root);
    let table = &destination.expressions;
    let ExpressionNode::Match(dispatch) = table.expression(copied) else {
        panic!("expected outer match");
    };
    let [first, middle, last] = table.match_arms(dispatch.arms) else {
        panic!("expected three outer arms");
    };
    assert!(first.patterns.is_empty() && last.patterns.is_empty());
    assert!(!first.guard.is_valid() && !last.guard.is_valid());
    assert_eq!(middle.source_span, span);
    assert_eq!(middle.guard, first.value);
    assert_eq!(middle.value, last.value);
    assert_ne!(middle.value, nested);
    assert_eq!(
        table.match_patterns(middle.patterns),
        &[
            MatchPattern::Value(first.value),
            MatchPattern::Value(last.value),
            MatchPattern::Wildcard,
        ]
    );
    let ExpressionNode::Match(inner) = table.expression(middle.value) else {
        panic!("expected nested match");
    };
    let [only] = table.match_arms(inner.arms) else {
        panic!("expected one inner arm");
    };
    assert_eq!(only.value, first.value);
    assert_eq!(
        table.match_patterns(only.patterns),
        &[MatchPattern::Value(first.value)]
    );
}

#[test]
fn match_arms_preserve_order_source_and_nonnumeric_values() {
    use crate::expression::{MatchPattern, TableMatchArm, TableMatchExpression};
    let mut syntax = crate::SyntaxTrees::default();
    let table = &mut syntax.tables.expressions;
    let subject = table.insert(ExpressionNode::Boolean(true));
    let pattern = table.insert(ExpressionNode::Boolean(false));
    let first = table.insert(ExpressionNode::String("first".as_bytes().into()));
    let fallback = table.insert(ExpressionNode::String("fallback".as_bytes().into()));
    let source_span =
        source_text::SourceSpan::new(source_text::SourceId(7), source_text::Span::new(11, 29));
    let capture = table.insert_match_subject(subject);
    let subjects = table.insert_match_captures([capture]);
    let patterns = table.insert_match_patterns([MatchPattern::Value(pattern)]);
    let arms = table.insert_match_arms([
        TableMatchArm {
            patterns,
            guard: Default::default(),
            value: first,
            source_span,
        },
        TableMatchArm {
            patterns: Default::default(),
            guard: Default::default(),
            value: fallback,
            source_span,
        },
    ]);
    let expression = table.insert(ExpressionNode::Match(TableMatchExpression {
        subjects,
        arms,
    }));
    table.set_source_span(expression, source_span);
    assert_eq!(
        table.match_patterns(table.match_arms(arms)[0].patterns),
        &[MatchPattern::Value(pattern)]
    );
    assert!(table.match_arms(arms)[1].patterns.is_empty());
    assert_eq!(table.match_arms(arms)[0].source_span, source_span);
    assert_eq!(
        syntax.display_expression_name(expression),
        "match true { false -> \"first\", _ -> \"fallback\" }"
    );
}

#[test]
fn copied_literal_fields_keep_qualifiers_order_and_shared_values() {
    use crate::expression::{TableStructLiteral, TableStructLiteralField};
    use crate::identifier::Identifier;
    use source_text::{SourceSpan, Span};

    let mut source = crate::SyntaxTrees::default();
    let text = source.text.retain("Base::second".into());
    let qualifier =
        Identifier::source_backed(text, SourceSpan::new(source.source_id, Span::new(0, 4)));
    let name = Identifier::source_backed(text, SourceSpan::new(source.source_id, Span::new(6, 12)));
    let table = &mut source.expressions;
    let shared = table.insert(ExpressionNode::Boolean(true));
    let inner_fields = table.insert_struct_fields([TableStructLiteralField {
        name: "inside".into(),
        value: shared,
        qualifier: None,
    }]);
    let inner = table.insert_struct_literal_expression(
        TableStructLiteral {
            constructor_name: "Inner".into(),
            fields: inner_fields,
            ..Default::default()
        },
        Default::default(),
    );
    let fields = table.insert_struct_fields([
        TableStructLiteralField {
            qualifier: Some(qualifier),
            name,
            value: shared,
        },
        TableStructLiteralField {
            qualifier: None,
            name: "first".into(),
            value: inner,
        },
        TableStructLiteralField {
            qualifier: None,
            name: "last".into(),
            value: shared,
        },
    ]);
    let outer = table.insert_struct_literal_expression(
        TableStructLiteral {
            constructor_name: "Outer".into(),
            fields,
            zero_omitted_fields: true,
            ..Default::default()
        },
        Default::default(),
    );

    let mut destination = crate::SyntaxTrees::new_with_generation(source.source_id, 90);
    let copied = destination.copy_expression_from(&source, outer);
    drop(source);
    let table = &destination.expressions;
    let ExpressionNode::StructLiteral(outer_handle) = table.expression(copied) else {
        panic!("outer literal")
    };
    let outer = table.struct_literal(*outer_handle);
    assert!(outer.zero_omitted_fields);
    let [qualified, nested, last] = table.struct_fields(outer.fields) else {
        panic!("three authored fields")
    };
    assert_eq!(
        qualified.qualifier.as_ref().unwrap().as_str(&destination),
        "Base"
    );
    assert_eq!(qualified.name.as_str(&destination), "second");
    assert!(nested.qualifier.is_none());
    assert_eq!(nested.name.as_str(&destination), "first");
    assert_eq!(last.name.as_str(&destination), "last");
    assert_eq!(qualified.value, last.value);
    assert!(matches!(
        table.expression(last.value),
        ExpressionNode::Boolean(true)
    ));
    let ExpressionNode::StructLiteral(inner_handle) = table.expression(nested.value) else {
        panic!("nested literal")
    };
    let inner = table.struct_literal(*inner_handle);
    assert!(!inner.zero_omitted_fields);
    let [inside] = table.struct_fields(inner.fields) else {
        panic!("one nested field")
    };
    assert_eq!(inside.name.as_str(&destination), "inside");
    assert_eq!(inside.value, qualified.value);
}

#[test]
fn copied_arguments_keep_nested_arrays_and_repeated_values_in_order() {
    use crate::expression::{ExpressionHandle, TableCallExpression};
    use crate::identifier::Identifier;

    let mut source = crate::SyntaxTrees::default();
    let table = &mut source.expressions;
    let first = table.insert(ExpressionNode::Boolean(true));
    let last = table.insert(ExpressionNode::Boolean(false));
    let empty = table.insert(ExpressionNode::ArrayLiteral(Default::default()));
    let elements = table.insert_expression_handles([last, empty, first]);
    let array = table.insert(ExpressionNode::ArrayLiteral(elements));
    let arguments = table.insert_expression_handles([first, array, last, array]);
    let mut evidence_arguments = arena::HandleSpan::empty();
    for name in ["authenticated", "verified"] {
        table.append_identifier_path_member_to_span(
            &mut evidence_arguments,
            Identifier::generated(name),
        );
    }
    let call = table.insert(ExpressionNode::Call(std::sync::Arc::new(
        TableCallExpression {
            callee: ExpressionHandle::invalid(),
            receiver: ExpressionHandle::invalid(),
            target: Identifier::generated("combine"),
            target_is_static: true,
            is_runtime_invoke: false,
            lifetime_arguments: std::sync::Arc::from([]),
            machine_arguments: std::sync::Arc::from([]),
            arguments,
            evidence_arguments,
            operational_acknowledgement: Default::default(),
        },
    )));

    let mut destination = crate::SyntaxTrees::new_with_generation(source.source_id, 90);
    let copied = destination.copy_expression_from(&source, call);
    let table = &destination.expressions;
    let evidence = table.call(copied).evidence_arguments;
    assert_eq!(evidence.start().generation(), 90);
    assert!(
        table
            .evidence_arguments(evidence)
            .iter()
            .map(|name| name.as_str(&destination))
            .eq(["authenticated", "verified"])
    );
    let &[left, nested, right, repeated] = table.expression_handles(table.call(copied).arguments)
    else {
        panic!("four call arguments")
    };
    assert_eq!(nested, repeated);
    assert!(matches!(
        table.expression(left),
        ExpressionNode::Boolean(true)
    ));
    assert!(matches!(
        table.expression(right),
        ExpressionNode::Boolean(false)
    ));
    let ExpressionNode::ArrayLiteral(elements) = table.expression(nested) else {
        panic!("array argument")
    };
    let &[start, middle, end] = table.expression_handles(*elements) else {
        panic!("three array elements")
    };
    assert_eq!((start, end), (right, left));
    assert!(
        matches!(table.expression(middle), ExpressionNode::ArrayLiteral(values) if values.is_empty())
    );
}

#[test]
fn call_acknowledgement_preserves_shared_forest_and_call_payload() {
    use crate::expression::{ExpressionHandle, ExpressionTable, TableCallExpression};
    use crate::identifier::Identifier;
    let mut table = ExpressionTable::new();
    let argument = table.insert(ExpressionNode::Boolean(true));
    let arguments = table.insert_expression_handles([argument]);
    let name = table.append_identifier_path_member(Identifier::generated("operation"));
    let proof = table.append_identifier_path_member(Identifier::generated("evidence"));
    let callee = table.insert(ExpressionNode::Name {
        members: arena::HandleSpan::from_parts(name, 1),
        application: None,
    });
    let call = table.insert(ExpressionNode::Call(std::sync::Arc::new(
        TableCallExpression {
            callee,
            receiver: ExpressionHandle::invalid(),
            target: Identifier::generated("operation"),
            target_is_static: true,
            is_runtime_invoke: false,
            lifetime_arguments: std::sync::Arc::from([]),
            machine_arguments: std::sync::Arc::from([]),
            arguments,
            evidence_arguments: arena::HandleSpan::from_parts(proof, 1),
            operational_acknowledgement: Default::default(),
        },
    )));
    let span =
        source_text::SourceSpan::new(source_text::SourceId(7), source_text::Span::new(11, 29));
    table.set_source_span(call, span);
    table.share_pages();
    let snapshot = table.clone();
    let revision = table.expressions.revision();
    let acknowledgement = language_core::CallOperationalAcknowledgement {
        suspend_modality: language_core::OperationalModality::May,
        block_modality: language_core::OperationalModality::May,
        ..Default::default()
    };
    assert!(table.set_call_acknowledgement(call, acknowledgement));
    assert!(table.expressions.revision() > revision);
    assert_eq!(snapshot.expressions.revision(), revision);
    let ExpressionNode::Call(current) = table.expression(call) else {
        panic!("call lost")
    };
    let ExpressionNode::Call(retained) = snapshot.expression(call) else {
        panic!("snapshot call lost")
    };
    assert_eq!(current.operational_acknowledgement, acknowledgement);
    assert_eq!(retained.operational_acknowledgement, Default::default());
    let mut restored = current.clone();
    std::sync::Arc::make_mut(&mut restored).operational_acknowledgement =
        retained.operational_acknowledgement;
    assert_eq!(format!("{restored:?}"), format!("{retained:?}"));
    assert_eq!(table.expression_handles(current.arguments), &[argument]);
    assert_eq!(current.evidence_arguments, retained.evidence_arguments);
    assert!(std::ptr::eq(
        table.evidence_arguments(current.evidence_arguments),
        snapshot.evidence_arguments(retained.evidence_arguments)
    ));
    assert_eq!(current.callee, callee);
    assert_eq!(retained.callee, callee);
    assert_eq!(table.source_span(call), span);
    assert_eq!(snapshot.source_span(call), span);
}

#[test]
fn rejected_call_acknowledgement_leaves_shared_page_untouched() {
    let mut table = crate::expression::ExpressionTable::new();
    let expression = table.insert(ExpressionNode::Boolean(true));
    table.share_pages();
    let snapshot = table.clone();
    let revision = table.expressions.revision();
    assert!(!table.set_call_acknowledgement(expression, Default::default()));
    assert_eq!(table.expressions.revision(), revision);
    assert!(std::ptr::eq(
        table.expression(expression),
        snapshot.expression(expression)
    ));
    assert!(matches!(
        table.expression(expression),
        ExpressionNode::Boolean(true)
    ));
}

#[test]
fn copied_match_fields_keep_their_row_across_nested_equalities() {
    use crate::expression::{
        ExpressionHandle, ExpressionTable, MatchFieldAction, MatchPattern, TableDestructurePattern,
        TableMatchArm, TableMatchExpression, TableMatchField,
    };
    use language_core::{PatternComponent, PatternSelector};

    fn dispatch(
        table: &mut ExpressionTable,
        fields: impl IntoIterator<Item = TableMatchField>,
    ) -> ExpressionHandle {
        let fields = table.insert_match_fields(fields);
        let patterns =
            table.insert_match_patterns([MatchPattern::Destructure(TableDestructurePattern {
                fields,
                ..Default::default()
            })]);
        let arms = table.insert_match_arms([TableMatchArm {
            patterns,
            ..Default::default()
        }]);
        table.insert(ExpressionNode::Match(TableMatchExpression {
            arms,
            ..Default::default()
        }))
    }

    fn fields(table: &ExpressionTable, root: ExpressionHandle) -> &[TableMatchField] {
        let ExpressionNode::Match(dispatch) = table.expression(root) else {
            panic!("expected match");
        };
        let arm = &table.match_arms(dispatch.arms)[0];
        let [MatchPattern::Destructure(pattern)] = table.match_patterns(arm.patterns) else {
            panic!("expected destructure");
        };
        table.match_fields(pattern.fields)
    }

    let mut source = crate::SyntaxTrees::default();
    let nested = dispatch(
        &mut source.expressions,
        [TableMatchField {
            selector: PatternSelector::Position(0),
            action: MatchFieldAction::Bind("inner".into()),
            ..Default::default()
        }],
    );
    let outer = dispatch(
        &mut source.expressions,
        [
            TableMatchField {
                member: "key".into(),
                component: PatternComponent::Case,
                action: MatchFieldAction::Equal(nested),
                ..Default::default()
            },
            TableMatchField {
                member: "value".into(),
                action: MatchFieldAction::Bind("outer".into()),
                ..Default::default()
            },
            TableMatchField {
                member: "other".into(),
                action: MatchFieldAction::Equal(nested),
                ..Default::default()
            },
            TableMatchField {
                selector: PatternSelector::Rest,
                member: "..".into(),
                ..Default::default()
            },
        ],
    );
    let mut destination = crate::SyntaxTrees::default();
    destination
        .expressions
        .insert(ExpressionNode::Boolean(false));
    let copied = destination.copy_expression_from(&source, outer);
    let [key, value, other, rest] = fields(&destination.expressions, copied) else {
        panic!("the nested row must stay separate");
    };
    assert_eq!(key.component, PatternComponent::Case);
    assert_eq!(key.member.as_str(&destination), "key");
    let MatchFieldAction::Equal(operand) = key.action else {
        panic!("expected equality");
    };
    assert_ne!(operand, nested);
    assert!(matches!(other.action, MatchFieldAction::Equal(second) if second == operand));
    assert!(
        matches!(&value.action, MatchFieldAction::Bind(name) if name.as_str(&destination) == "outer")
    );
    assert_eq!(rest.selector, PatternSelector::Rest);
    assert!(matches!(rest.action, MatchFieldAction::Waive));
    let [inner] = fields(&destination.expressions, operand) else {
        panic!("expected one nested binding");
    };
    assert_eq!(inner.selector, PatternSelector::Position(0));
    assert!(
        matches!(&inner.action, MatchFieldAction::Bind(name) if name.as_str(&destination) == "inner")
    );
}
