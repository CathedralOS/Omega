// Unit tests for `ExpressionTable` match display and shared-page updates.

use crate::expression::ExpressionNode;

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
    let call = table.insert(ExpressionNode::Call(crate::expression::CallRow::new(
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
    restored.update(|row| row.operational_acknowledgement = retained.operational_acknowledgement);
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
