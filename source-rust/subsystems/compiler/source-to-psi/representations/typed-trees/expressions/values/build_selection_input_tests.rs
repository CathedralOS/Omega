use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::declaration_selection::AuthoredDeclarationSelectionKind;
use crate::declaration_selection::EnumExclusionRequest;
use crate::declaration_selection::ExclusionVocabulary;
use crate::source_selections::AuthoredDeclarationSelections;
use crate::source_state::expression::{
    BuildSelectionCall, BuildSelectionInputs, BuildSelectionPhase, BuildSelectionRequest,
    ExpressionNode, ExpressionTable, TableCallExpression,
};
use language_core::build_protocol::SelectionProtocolOperation as Protocol;
use record_storage::{RecordLimits, decode, encode};
use symbols::SymbolHandle;

#[test]
fn build_inputs_follow_the_exact_commit_and_shared_request_when_copied() {
    let owner = SymbolHandle::from_parts(3, 7);
    let selected = SymbolHandle::from_parts(4, 7);
    let mut ledger = AuthoredDeclarationSelections::default();
    let occurrence = ledger
        .record_resolved(
            source_text::SourceSpan::new(source_text::SourceId(0), source_text::Span::new(1, 2)),
            AuthoredDeclarationSelectionExposure::PrivateImplementation,
            AuthoredDeclarationSelectionKind::StaticArgument,
            selected,
        )
        .unwrap();
    let input = super::expression::BuildSelectionInput {
        occurrence,
        argument_ordinal: 2,
        resolved_target: Some(selected),
        target: ledger.get(occurrence).unwrap().target(),
    };
    let mut source = ExpressionTable::default();
    let declaration = BuildSelectionRequest::Exclusion(EnumExclusionRequest {
        source_span: Default::default(),
        vocabulary: ExclusionVocabulary::CrashCause,
    });
    let preparation = source.insert_build_selection_call(BuildSelectionCall {
        request: declaration.clone(),
        operation: Protocol::Prepare,
    });
    let request = source.insert_build_selection_call(BuildSelectionCall {
        request: declaration,
        operation: Protocol::Exclude,
    });
    let prepared = source.insert(ExpressionNode::Call(Box::new(TableCallExpression {
        build_selection: preparation,
        ..Default::default()
    })));
    source
        .retain_build_selection_inputs(
            prepared,
            BuildSelectionInputs {
                request: preparation,
                lexical_owner: owner,
                phase: BuildSelectionPhase::Preparation,
                inputs: Vec::new(),
            },
        )
        .unwrap();
    let arguments = source.insert_expression_handles([prepared]);
    let commit = source.insert(ExpressionNode::Call(Box::new(TableCallExpression {
        build_selection: request,
        arguments,
        ..Default::default()
    })));
    source
        .retain_build_selection_inputs(
            commit,
            BuildSelectionInputs {
                request,
                lexical_owner: owner,
                phase: BuildSelectionPhase::Commit,
                inputs: vec![input],
            },
        )
        .unwrap();
    let mut destination = ExpressionTable::default();
    destination.insert_build_selection_call(BuildSelectionCall::default());
    destination.insert(ExpressionNode::Boolean(false));
    let copied = destination.copy_graph(Some(&source), commit).root;
    let captured = destination.build_selection_inputs(copied).unwrap().unwrap();
    assert_ne!(captured.request, request);
    assert_eq!(captured.inputs, [input]);
    let copied_request = captured.request;
    let ExpressionNode::Call(call) = destination.expression(copied) else {
        panic!("copied commit")
    };
    let preparation = destination.expression_handles(call.arguments)[0];
    let prepared_inputs = destination
        .build_selection_inputs(preparation)
        .unwrap()
        .unwrap();
    assert_ne!(prepared_inputs.request, copied_request);
    assert_eq!(
        destination.build_selection_request(prepared_inputs.request),
        destination.build_selection_request(copied_request),
    );
    assert_eq!(
        destination
            .build_selection_call(prepared_inputs.request)
            .unwrap()
            .operation,
        Protocol::Prepare,
    );
    assert_eq!(
        destination
            .build_selection_call(copied_request)
            .unwrap()
            .operation,
        Protocol::Exclude,
    );
    assert_eq!(prepared_inputs.phase, BuildSelectionPhase::Preparation);
    assert!(prepared_inputs.inputs.is_empty());
    let replacement = SymbolHandle::from_parts(5, 7);
    destination.remap_symbols_in(copied, &[(owner, replacement)][..]);
    assert_eq!(
        destination
            .build_selection_inputs(copied)
            .unwrap()
            .unwrap()
            .lexical_owner,
        replacement
    );
    assert_eq!(
        destination
            .build_selection_inputs(copied)
            .unwrap()
            .unwrap()
            .inputs,
        [input]
    );
    assert_eq!(
        source
            .build_selection_inputs(commit)
            .unwrap()
            .unwrap()
            .lexical_owner,
        owner
    );
    let encoded = encode(&destination, RecordLimits::default()).unwrap();
    let restored: ExpressionTable = decode(&encoded, RecordLimits::default()).unwrap();
    assert_eq!(
        restored.build_selection_inputs(copied).unwrap(),
        destination.build_selection_inputs(copied).unwrap()
    );
    let mut old_marker = encoded;
    old_marker[8] ^= 1;
    assert!(decode::<ExpressionTable>(&old_marker, RecordLimits::default()).is_err());
}

#[test]
fn build_inputs_refuse_missing_rows_wrong_requests_and_stale_occurrences() {
    let mut table = ExpressionTable::default();
    let request = table.insert_build_selection_call(BuildSelectionCall::default());
    let call = table.insert(ExpressionNode::Call(Box::new(TableCallExpression {
        build_selection: request,
        ..Default::default()
    })));
    assert!(table.build_selection_inputs(call).is_err());
    table
        .retain_build_selection_inputs(
            call,
            BuildSelectionInputs {
                request,
                lexical_owner: SymbolHandle::from_parts(3, 1),
                phase: BuildSelectionPhase::Commit,
                inputs: Vec::new(),
            },
        )
        .unwrap();
    let stale = super::expression::ExpressionHandle::from_parts(
        call.arena_index(),
        call.generation().wrapping_add(1),
    );
    assert!(table.build_selection_inputs(stale).is_err());
    let other = table.insert_build_selection_call(BuildSelectionCall::default());
    let ExpressionNode::Call(current) = table.expression_mut(call) else {
        unreachable!()
    };
    current.build_selection = other;
    assert!(table.build_selection_inputs(call).is_err());
    table.clear();
    let current = table.insert(ExpressionNode::Boolean(true));
    assert_eq!(current.arena_index(), call.arena_index());
    assert_ne!(current.generation(), call.generation());
    assert!(table.build_selection_inputs(call).is_err());
    assert_eq!(table.build_selection_inputs(current).unwrap(), None);
    let current_request = table.insert_build_selection_call(BuildSelectionCall::default());
    assert_eq!(current_request.arena_index(), request.arena_index());
    assert_ne!(current_request.generation(), request.generation());
}
