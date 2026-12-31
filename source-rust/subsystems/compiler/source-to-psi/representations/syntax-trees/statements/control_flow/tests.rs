// Unit tests for dispatch proof-selector exposure and `TransitionTargetNode` record round-tripping.

use crate::expression::{ExpressionNode, ExpressionTable, TableCallExpression};
use crate::identifier::Identifier;
use crate::statement::{
    StatementNode, StatementTable, TableTransition, TransitionGuardNode, TransitionTargetNode,
};
use arena::HandleSpan;

#[test]
fn only_a_single_destructure_exposes_its_proof_selector_span() {
    use crate::expression::{MatchPattern, TableDestructurePattern};
    use crate::statement::{DispatchArm, DispatchPattern};

    let selectors = HandleSpan::from_parts(arena::Handle::from_parts(7, 11), 2);
    let selected = DispatchPattern {
        pattern: MatchPattern::Destructure(TableDestructurePattern {
            proof_selectors: selectors,
            ..Default::default()
        }),
        ..Default::default()
    };
    let wildcard = DispatchPattern::default();
    let value = DispatchPattern {
        pattern: MatchPattern::Value(arena::Handle::from_parts(4, 3)),
        ..Default::default()
    };
    let mut arm = DispatchArm {
        patterns: std::sync::Arc::from([selected]),
        guard: TransitionGuardNode::Always,
        target: Default::default(),
        source_span: Default::default(),
    };
    assert_eq!(arm.proof_selectors(), selectors);
    arm.patterns = std::sync::Arc::from([selected, wildcard]);
    assert_eq!(arm.proof_selectors(), HandleSpan::empty());
    arm.patterns = std::sync::Arc::from([value]);
    assert_eq!(arm.proof_selectors(), HandleSpan::empty());
    arm.patterns = std::sync::Arc::from([wildcard]);
    assert_eq!(arm.proof_selectors(), HandleSpan::empty());
    arm.patterns = std::sync::Arc::from([]);
    assert_eq!(arm.proof_selectors(), HandleSpan::empty());
}

#[test]
fn statement_table_stores_transition_payloads_as_handles() {
    let mut statements = StatementTable::new();
    let mut expressions = ExpressionTable::new();
    let values = [1, 2].map(|value| {
        expressions.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::from_value(value),
        ))
    });
    let arguments = expressions.insert_expression_handles(values);
    let call = expressions.insert(ExpressionNode::Call(crate::expression::CallRow::new(
        TableCallExpression {
            callee: Default::default(),
            receiver: Default::default(),
            target: Identifier::generated("next"),
            target_is_static: true,
            is_runtime_invoke: false,
            arguments,
            lifetime_arguments: std::sync::Arc::from([]),
            machine_arguments: std::sync::Arc::from([]),
            evidence_arguments: Default::default(),
            operational_acknowledgement: language_core::CallOperationalAcknowledgement {
                block_modality: language_core::OperationalModality::May,
                ..Default::default()
            },
        },
    )));
    let target = statements.insert_transition_target(TransitionTargetNode::Named(call));
    let guard = expressions.insert(ExpressionNode::Boolean(true));
    let statement = statements.insert_transition_statement(TableTransition {
        patterns: Default::default(),
        target,
        continuation: crate::statement::TransitionTargetHandle::invalid(),
        guard: TransitionGuardNode::When(guard),
        proof_selectors: HandleSpan::empty(),
        exit: Default::default(),
        subject_count: 0,
        ends_dispatch: true,
        source_span: Default::default(),
    });

    let StatementNode::Transition(transition_handle) = statements.statement(statement) else {
        panic!("statement should lower to a table transition");
    };
    let transition = statements.transition(*transition_handle);
    let stored = statements.transition_target(transition.target);
    let bytes = record_storage::encode(stored, Default::default()).unwrap();
    let restored: TransitionTargetNode =
        record_storage::decode(&bytes, Default::default()).unwrap();
    let TransitionTargetNode::Named(retained) = restored else {
        panic!("record changed the named call form");
    };
    assert_eq!(retained, call);
    let call = expressions.call(retained);
    assert_eq!(expressions.expression_handles(call.arguments), values);
    assert!(
        call.operational_acknowledgement
            .block_modality
            .is_possible()
    );
    assert!(
        !call
            .operational_acknowledgement
            .suspend_modality
            .is_possible()
    );
}
