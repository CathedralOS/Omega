use crate::compile_product::provider_declarations::{
    SideTableProviderSelection, collect_product_provider_selections_from_side_tables,
};
use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::ExecutedProductSelection;
use crate::declaration_selection::ProductDeclarationRequest;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`admit_product_provider_requests`]: admits
/// `BuildOperation::ProviderSelection` requests directly over frozen
/// `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
pub fn admit_product_provider_requests_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    names: crate::compile_product::ProductNames<'_>,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    collect_product_provider_selections_from_side_tables(
        syntax,
        dense_index,
        resolved,
        names,
        activation,
        declared,
        executed,
        BuildOperation::ProviderSelection,
    )
}

/// Side-table counterpart of [`product_formation_authors`]: matches every
/// declared [`ProductDeclarationRequest`] selected by `selects` to its
/// authoritative Build-scope lexical owner [`SymbolId`] directly over frozen
/// `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, failing closed if any
/// request lacks a unique Build-scope lexical author.
#[allow(dead_code)]
pub(in super::super) fn product_formation_authors_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    declared: &[Arc<ProductDeclarationRequest>],
    selects: impl Fn(&ProductDeclarationRequest) -> bool,
) -> Result<Vec<(Arc<ProductDeclarationRequest>, SymbolId)>, Vec<Diagnostic>> {
    let mut formations = Vec::new();
    for request in declared.iter().filter(|request| selects(request)) {
        let rejoined_span = sources
            .get(request.source_span.source_id)
            .and_then(|original| sources.rejoined_source_id(original))
            .map_or(request.source_span, |source| {
                source_text::SourceSpan::new(source, request.source_span.span)
            });
        let author =
            crate::compile_product::declaration_lookup::authored_requests::resolve_build_author_in_syntax(
                syntax,
                dense_index,
                resolved,
                sources,
                rejoined_span,
            )
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "Product declaration recipe lost its original authored body occurrence",
                    )
                    .with_refusal_kind(DriverRefusalKind::BuildRequestOccurrenceMissing)
                    .with_source_span(request.source_span),
                ]
            })?;
        formations.push((Arc::clone(request), author));
    }
    Ok(formations)
}

/// Side-table counterpart of [`prepare_product_applications`]: validates
/// operand roles, executed selecting-machine authors, and operand application
/// graph source anchors directly over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
#[allow(dead_code)]
pub(in super::super) fn prepare_product_applications_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    formations: &[(Arc<ProductDeclarationRequest>, SymbolId)],
    executed: &[ExecutedProductSelection],
    select: impl Fn(BuildOperation) -> bool,
) -> Result<(), Vec<Diagnostic>> {
    let applies = |request: &ProductDeclarationRequest| {
        select(request.operation) && has_product_application(request)
    };
    let validate_operands = |request: &ProductDeclarationRequest| -> Result<(), Vec<Diagnostic>> {
        for (operand_index, operand) in request.operands.iter().enumerate() {
            if request
                .operation
                .product_operand_role(operand_index)
                .is_none()
            {
                return Err(vec![
                    Diagnostic::error("Product application lost its operand role")
                        .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid)
                        .with_source_span(request.source_span),
                ]);
            }
            if let Some(graph) = &operand.application {
                let mut missing_anchor = false;
                let mut check_graph = (**graph).clone();
                check_graph.remap_source_spans(|span| {
                    if sources.get(span.source_id).is_none() {
                        missing_anchor = true;
                    }
                    span
                });
                if missing_anchor {
                    return Err(vec![
                        Diagnostic::error(
                            "Product application operand references an unloaded source file",
                        )
                        .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid)
                        .with_source_span(operand.source_span),
                    ]);
                }
            }
        }
        Ok(())
    };
    for (request, _) in formations.iter().filter(|(request, _)| applies(request)) {
        validate_operands(request)?;
    }
    for event in executed.iter().filter(|event| applies(&event.request)) {
        let selecting_span = event.selecting_machine.ok_or_else(|| {
            vec![
                Diagnostic::error("executed provider recipe lost its original author")
                    .with_refusal_kind(DriverRefusalKind::BuildRequestAuthorInvalid)
                    .with_source_span(event.request.source_span),
            ]
        })?;
        let rejoined_selecting = sources
            .get(selecting_span.source_id)
            .and_then(|original| sources.rejoined_source_id(original))
            .map_or(selecting_span, |source| {
                source_text::SourceSpan::new(source, selecting_span.span)
            });
        let author =
            crate::compile_product::declaration_lookup::authored_requests::resolve_build_author_in_syntax(
                syntax,
                dense_index,
                resolved,
                sources,
                rejoined_selecting,
            );
        if author.is_none() {
            return Err(vec![
                Diagnostic::error(
                    "executed provider recipe lost its authoritative Build-scope author",
                )
                .with_refusal_kind(DriverRefusalKind::BuildRequestAuthorInvalid)
                .with_source_span(event.request.source_span),
            ]);
        }
        validate_operands(&event.request)?;
    }
    Ok(())
}

pub(in super::super) fn has_product_application(request: &ProductDeclarationRequest) -> bool {
    matches!(
        request.operation,
        BuildOperation::ProviderSelection
            | BuildOperation::BoundaryAcceptance
            | BuildOperation::TestGroupRegistration
    ) && request
        .operands
        .iter()
        .any(|operand| operand.application.is_some())
}
