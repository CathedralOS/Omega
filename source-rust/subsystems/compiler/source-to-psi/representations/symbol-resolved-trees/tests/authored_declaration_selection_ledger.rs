use source_text::{SourceId, SourceSpan, Span};
use symbol_resolved_trees::source_resolved::{
    AuthoredDeclarationSelectionExposure, AuthoredDeclarationSelectionKind,
    AuthoredDeclarationSelectionLateBinding, AuthoredDeclarationSelectionRecordError,
    AuthoredDeclarationSelections, SymbolResolvedTrees,
};
use symbols::SymbolHandle;

#[test]
fn authored_declaration_selection_ledger_runtime_canary() {
    let mut rows = AuthoredDeclarationSelections::default();
    let resolved_id = rows
        .record_resolved(
            SourceSpan::new(SourceId(1), Span::new(2, 8)),
            AuthoredDeclarationSelectionExposure::PrivateImplementation,
            AuthoredDeclarationSelectionKind::MemberAccess,
            SymbolHandle::from_arena_index(3),
        )
        .expect("valid symbol");
    let late_id = rows
        .record_late_bound(
            SourceSpan::new(SourceId(1), Span::new(10, 11)),
            AuthoredDeclarationSelectionExposure::PublicInterface,
            AuthoredDeclarationSelectionKind::Operator,
            AuthoredDeclarationSelectionLateBinding::CheckedOperator,
        )
        .expect("ledger capacity");

    assert_eq!(resolved_id.ordinal(), 0);
    assert_eq!(late_id.ordinal(), 1);
    assert_eq!(
        rows.get(resolved_id)
            .map(|selection| selection.occurrence_id()),
        Some(resolved_id)
    );
    assert_eq!(
        rows.get(late_id).map(|selection| selection.occurrence_id()),
        Some(late_id)
    );

    let before_rejection = rows.clone();
    assert_eq!(
        rows.record_resolved(
            SourceSpan::default(),
            AuthoredDeclarationSelectionExposure::PrivateImplementation,
            AuthoredDeclarationSelectionKind::TypeReference,
            SymbolHandle::invalid(),
        ),
        Err(AuthoredDeclarationSelectionRecordError::InvalidSelectedSymbol)
    );
    assert_eq!(rows, before_rejection);

    let mut trees = SymbolResolvedTrees::default();
    let tree_id = trees
        .record_resolved_authored_declaration_selection(
            SourceSpan::new(SourceId(1), Span::new(2, 8)),
            AuthoredDeclarationSelectionExposure::PrivateImplementation,
            AuthoredDeclarationSelectionKind::MemberAccess,
            SymbolHandle::from_arena_index(3),
        )
        .expect("valid symbol");
    trees.rebuild_tables();
    assert_eq!(
        trees
            .authored_declaration_selections()
            .get(tree_id)
            .map(|selection| selection.occurrence_id()),
        Some(tree_id)
    );
}

#[test]
fn authored_declaration_selection_ledger_works_without_cloned_trees() {
    use symbol_resolved_trees::side_table::{CallRoute, CallRouteKind, ResolvedSideTable};

    let mut rows = AuthoredDeclarationSelections::default();
    let first = rows
        .record_resolved(
            SourceSpan::new(SourceId(2), Span::new(4, 9)),
            AuthoredDeclarationSelectionExposure::PublicInterface,
            AuthoredDeclarationSelectionKind::Call,
            SymbolHandle::from_arena_index(5),
        )
        .expect("valid symbol");
    let second = rows
        .record_late_bound(
            SourceSpan::new(SourceId(2), Span::new(12, 15)),
            AuthoredDeclarationSelectionExposure::PrivateImplementation,
            AuthoredDeclarationSelectionKind::Operator,
            AuthoredDeclarationSelectionLateBinding::CheckedOperator,
        )
        .expect("valid late-bound selection");
    assert_eq!(first.ordinal(), 0);
    assert_eq!(second.ordinal(), 1);
    assert_eq!(rows.get(first).map(|row| row.occurrence_id()), Some(first));
    assert_eq!(
        rows.get(second).map(|row| row.occurrence_id()),
        Some(second)
    );

    let mut syntax = syntax_trees::SyntaxTrees::new(SourceId(2));
    let expr = syntax
        .expressions
        .insert(syntax_trees::expression::ExpressionNode::default());
    let dense_index = syntax_trees::DenseSyntaxIndex::from_trees(&syntax);
    let mut side_table = ResolvedSideTable::from_dense_index(&dense_index);
    assert!(side_table.record_call_route(
        &dense_index,
        expr,
        CallRoute {
            kind: CallRouteKind::RootPath,
            operation: 1,
        },
    ));
    let route = side_table
        .call_route_for_expression(&dense_index, expr)
        .expect("recorded call route");
    assert!(route.is_selection());
    assert!(
        side_table
            .call_route_for_expression(&dense_index, Default::default())
            .is_none()
    );
}
