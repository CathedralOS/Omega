#[cfg(feature = "legacy-typed-trees")]
use crate::compile_product::provider_declarations::collect_product_provider_selections;
use crate::compile_product::provider_declarations::{
    ProviderPlanningContext, ProviderSelection, SideTableProviderSelection,
    collect_product_provider_selections_from_side_tables,
};
use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::ExecutedProductSelection;
use crate::declaration_selection::ProductDeclarationRequest;
use crate::declaration_selection::product_operands::ProductStaticEnvironment;
use crate::source_state::product_operand::ProductApplicationDemand;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use symbols::SymbolHandle;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::TypedTrees;

/// Side-table counterpart of [`admit_product_provider_requests`]: admits
/// `BuildOperation::ProviderSelection` requests directly over frozen
/// `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
pub fn admit_product_provider_requests_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    collect_product_provider_selections_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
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

#[cfg(feature = "legacy-typed-trees")]
pub(in super::super) fn admit_product_provider_requests(
    typed: &mut TypedTrees,
    activation: Option<SymbolHandle>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    formations: &[(Arc<ProductDeclarationRequest>, SymbolHandle)],
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
) -> Result<Vec<ProviderSelection>, Vec<Diagnostic>> {
    prepare_product_applications(typed, formations, executed, |operation| {
        operation != BuildOperation::TestGroupRegistration
    })?;
    crate::compile_product::provider_declarations::evaluate_provider_request_constants(
        typed,
        source_provenance::DependencyScope::Product,
        declared,
        executed,
        BuildOperation::ProviderSelection,
        accounting,
    )?;
    collect_product_provider_selections(
        ProviderPlanningContext::new(typed, source_provenance::DependencyScope::Product),
        activation,
        declared,
        executed,
    )
}

#[cfg(feature = "legacy-typed-trees")]
/// Form each operand in its authored scope and apply the exact executed environment.
pub(in super::super) fn prepare_product_applications(
    typed: &mut TypedTrees,
    formations: &[(Arc<ProductDeclarationRequest>, SymbolHandle)],
    executed: &[ExecutedProductSelection],
    select: impl Fn(BuildOperation) -> bool,
) -> Result<(), Vec<Diagnostic>> {
    let applies = |request: &ProductDeclarationRequest| {
        select(request.operation) && has_product_application(request)
    };
    let has_formations = formations.iter().any(|(request, _)| applies(request));
    let has_executed = executed.iter().any(|event| applies(&event.request));
    if has_formations || has_executed {
        // Applying an operand mutates the consuming program, not the extracted
        // source declaration and lexical author lookups that authorized this batch.
        let lookups = crate::source_state::product_operand::ProductSourceLookups::new(typed);
        if has_formations {
            for (request, author) in formations.iter().filter(|(request, _)| applies(request)) {
                prepare_application_request(
                    typed,
                    &lookups,
                    request,
                    *author,
                    None,
                    ProductApplicationDemand::FormationOnly,
                )?;
            }
        }
        if has_executed {
            for event in executed.iter().filter(|event| applies(&event.request)) {
                let author = lookups
                    .resolve_author(
                        &typed.symbols,
                        event.selecting_machine.ok_or_else(|| {
                            vec![
                                Diagnostic::error(
                                    "executed provider recipe lost its original author",
                                )
                                .with_refusal_kind(DriverRefusalKind::BuildRequestAuthorInvalid),
                            ]
                        })?,
                    )
                    .map_err(|reason| {
                        vec![
                            Diagnostic::error(reason)
                                .with_refusal_kind(DriverRefusalKind::BuildRequestAuthorInvalid),
                        ]
                    })?;
                prepare_application_request(
                    typed,
                    &lookups,
                    &event.request,
                    author,
                    event.static_environment.as_deref(),
                    ProductApplicationDemand::Selected,
                )?;
            }
        }
    }
    Ok(())
}

#[cfg(feature = "legacy-typed-trees")]
pub(in super::super) fn product_formation_authors(
    typed: &TypedTrees,
    declared: &[Arc<ProductDeclarationRequest>],
    selects: impl Fn(&ProductDeclarationRequest) -> bool,
) -> Result<Vec<(Arc<ProductDeclarationRequest>, SymbolHandle)>, Vec<Diagnostic>> {
    let declared = declared
        .iter()
        .filter(|request| selects(request))
        .collect::<Vec<_>>();
    if declared.is_empty() {
        return Ok(Vec::new());
    }
    // One source roster serves this policy batch. The span narrows the
    // join; the complete request still proves lexical author custody.
    let occurrences =
        crate::source_state::product_operand::collect_product_selection_occurrences(typed);
    formation_authors(typed, &declared, &occurrences)
}

#[cfg(feature = "legacy-typed-trees")]
fn prepare_application_request(
    typed: &mut TypedTrees,
    source: &crate::source_state::product_operand::ProductSourceLookups,
    request: &ProductDeclarationRequest,
    author: SymbolHandle,
    static_environment: Option<&ProductStaticEnvironment>,
    demand: ProductApplicationDemand,
) -> Result<(), Vec<Diagnostic>> {
    for (operand_index, operand) in request.operands.iter().enumerate() {
        let role = request
            .operation
            .product_operand_role(operand_index)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("Product application lost its operand role")
                        .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid),
                ]
            })?;
        typed_trees::product_operand::formation::prepare_product_operand_application(
            typed,
            source,
            operand,
            role,
            author,
            static_environment,
            demand,
        )?;
    }
    Ok(())
}

#[cfg(feature = "legacy-typed-trees")]
fn formation_authors(
    typed: &crate::source_state::TypedTrees,
    declared: &[&Arc<ProductDeclarationRequest>],
    occurrences: &[crate::source_state::product_operand::ProductSelectionOccurrence],
) -> Result<Vec<(Arc<ProductDeclarationRequest>, SymbolHandle)>, Vec<Diagnostic>> {
    if occurrences.is_empty() {
        if let Some(&first_request) = declared.first() {
            return Err(vec![
                Diagnostic::error(
                    "Product declaration recipe lost its original authored body occurrence",
                )
                .with_refusal_kind(DriverRefusalKind::BuildRequestOccurrenceMissing)
                .with_source_span(first_request.source_span),
            ]);
        }
        return Ok(Vec::new());
    }
    let source_key = |span: source_text::SourceSpan| {
        let span = typed.symbols.rejoin_product_occurrence(span);
        (span.source_id.0, span.span.start, span.span.end)
    };
    let mut occurrences = occurrences
        .iter()
        .map(|occurrence| (source_key(occurrence.request.source_span), occurrence))
        .collect::<Vec<_>>();
    if occurrences.len() > 1 && !occurrences.is_sorted_by_key(|(span, _)| *span) {
        occurrences.sort_unstable_by_key(|(span, _)| *span);
    }
    let mut formations = Vec::with_capacity(declared.len());
    for &request in declared {
        let key = source_key(request.source_span);
        let first = occurrences.partition_point(|(span, _)| *span < key);
        let mut owners = occurrences[first..]
            .iter()
            .take_while(|(span, _)| *span == key)
            .filter(|(_, occurrence)| {
                typed.same_product_request_source(&occurrence.request, request)
            })
            .map(|(_, occurrence)| typed.symbols.authored_origin(occurrence.machine));
        let owner = owners.next().ok_or_else(|| {
            vec![
                Diagnostic::error(
                    "Product declaration recipe lost its original authored body occurrence",
                )
                .with_refusal_kind(DriverRefusalKind::BuildRequestOccurrenceMissing)
                .with_source_span(request.source_span),
            ]
        })?;
        if owners.any(|other| other != owner) {
            return Err(vec![
                Diagnostic::error(
                    "Product declaration recipe has multiple original lexical owners",
                )
                .with_refusal_kind(DriverRefusalKind::BuildRequestAuthorInvalid)
                .with_source_span(request.source_span),
            ]);
        }
        formations.push((Arc::clone(request), owner));
    }
    Ok(formations)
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

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests {
    use super::*;
    use crate::declaration_selection::ProductDeclarationOperand;
    use crate::source_state::product_operand::ProductSelectionOccurrence;

    #[test]
    fn formation_authors_keep_complete_requests_and_lexical_owners() {
        let mut builder = crate::source_symbols::SymbolTableBuilder::new();
        let root = builder.insert_root(
            symbols::SymbolKind::Root,
            symbols::SymbolNameRef::Static("root"),
        );
        let owners = builder.insert_children(
            root,
            ["first", "second"].map(|name| {
                (
                    symbols::SymbolKind::Machine,
                    symbols::SymbolNameRef::Static(name),
                )
            }),
        );
        let typed = crate::source_state::TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let span =
            source_text::SourceSpan::new(source_text::SourceId(0), source_text::Span::new(4, 9));
        let request = Arc::new(ProductDeclarationRequest {
            operation: BuildOperation::ServiceAudit,
            source_span: span,
            operands: vec![ProductDeclarationOperand {
                path: "Boundary".into(),
                source_span: span,
                ..Default::default()
            }]
            .into(),
        });
        let occurrence = |request, machine| ProductSelectionOccurrence {
            request,
            machine,
            state: SymbolHandle::invalid(),
            expression: crate::source_state::expression::ExpressionHandle::invalid(),
        };
        let mut other = request.as_ref().clone();
        other.operands[0].path = "Other".into();
        let mut occurrences = vec![
            occurrence(Arc::new(other), owners.handle_at(1)),
            occurrence(Arc::clone(&request), owners.start()),
            occurrence(Arc::clone(&request), owners.start()),
        ];
        let authors = formation_authors(&typed, &[&request], &occurrences).unwrap();
        assert_eq!(authors.len(), 1);
        assert_eq!(authors[0].1, owners.start());
        occurrences.push(occurrence(Arc::clone(&request), owners.handle_at(1)));
        assert_eq!(
            formation_authors(&typed, &[&request], &occurrences).unwrap_err()[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::BuildRequestAuthorInvalid
            ))
        );
        assert_eq!(
            formation_authors(&typed, &[&request], &[]).unwrap_err()[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::BuildRequestOccurrenceMissing
            ))
        );
    }

    #[test]
    fn side_table_formation_authors_and_applications_validate_and_fail_closed() {
        use crate::declaration_selection::product_operands::{
            ProductOperandName, ProductStaticOperand, ProductStaticOperandGraph,
        };
        use source_admission::{SourceOrigin, SourceResolutionStratum};
        use source_provenance::DependencyScope;
        use source_text::{SourceId, SourceSpan, Span};

        let build_source = "machine build() {}\n";
        let mut sources = crate::source_inputs::SourceMap::default();
        let build_id = sources
            .add_checked_instance(
                "pkg/build.omg".into(),
                build_source,
                "pkg".into(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let tokens = crate::test_support::frontend_fixture::Lexer::new(build_source)
            .tokenize()
            .unwrap();
        let syntax =
            crate::test_support::frontend_fixture::parse_syntax_trees_with_id(build_id, &tokens)
                .unwrap();
        let dense_index = syntax.dense_index();
        let mut resolved = symbol_resolved_trees::side_table::ResolvedSideTable::from_counts(
            syntax.table_counts(),
        );
        let build_symbol = SymbolId::from_zero_based(0);
        resolved.bind_item_symbol(&dense_index, syntax.root_item_handles()[0], build_symbol);

        let build_span = SourceSpan::new(build_id, Span::new(8, 13));
        let mut valid_graph = ProductStaticOperandGraph::default();
        let path = valid_graph.names.insert_many([ProductOperandName {
            text: "Service".into(),
            source_span: build_span,
            declaration: Some(build_span),
            ..Default::default()
        }]);
        valid_graph.root = valid_graph.operands.insert(ProductStaticOperand {
            path,
            declaration: Some(build_span),
            ..Default::default()
        });
        let request = Arc::new(ProductDeclarationRequest {
            operation: BuildOperation::ProviderSelection,
            source_span: build_span,
            operands: vec![
                ProductDeclarationOperand {
                    path: "Service".into(),
                    source_span: build_span,
                    application: Some(Arc::new(valid_graph)),
                },
                ProductDeclarationOperand {
                    path: "Native".into(),
                    source_span: build_span,
                    application: None,
                },
            ]
            .into(),
        });

        let formations = product_formation_authors_from_side_tables(
            &syntax,
            &dense_index,
            &resolved,
            &sources,
            std::slice::from_ref(&request),
            |_| true,
        )
        .expect("valid Build request resolves its lexical owner");
        assert_eq!(formations.len(), 1);
        assert_eq!(formations[0].1, build_symbol);

        let executed = ExecutedProductSelection {
            test_group: None,
            static_environment: None,
            target: None,
            request: Arc::clone(&request),
            selecting_machine: Some(build_span),
            composition: None,
        };
        prepare_product_applications_from_side_tables(
            &syntax,
            &dense_index,
            &resolved,
            &sources,
            &formations,
            std::slice::from_ref(&executed),
            |_| true,
        )
        .expect("valid anchored application passes");

        // Negative twin 1: request pointing at an unloaded source fails closed.
        let mut missing_request = (*request).clone();
        missing_request.source_span = SourceSpan::new(SourceId(99), Span::new(0, 3));
        let err = product_formation_authors_from_side_tables(
            &syntax,
            &dense_index,
            &resolved,
            &sources,
            &[Arc::new(missing_request)],
            |_| true,
        )
        .unwrap_err();
        assert_eq!(
            err[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::BuildRequestOccurrenceMissing
            ))
        );

        // Negative twin 2: executed event without selecting_machine fails closed.
        let mut missing_author_event = executed.clone();
        missing_author_event.selecting_machine = None;
        let err = prepare_product_applications_from_side_tables(
            &syntax,
            &dense_index,
            &resolved,
            &sources,
            &formations,
            &[missing_author_event],
            |_| true,
        )
        .unwrap_err();
        assert_eq!(
            err[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::BuildRequestAuthorInvalid
            ))
        );

        // Negative twin 3: application graph referencing an unloaded source fails closed.
        let mut foreign_graph = ProductStaticOperandGraph::default();
        let foreign_span = SourceSpan::new(SourceId(77), Span::new(0, 4));
        let foreign_path = foreign_graph.names.insert_many([ProductOperandName {
            text: "Ghost".into(),
            source_span: foreign_span,
            declaration: Some(foreign_span),
            ..Default::default()
        }]);
        foreign_graph.root = foreign_graph.operands.insert(ProductStaticOperand {
            path: foreign_path,
            declaration: Some(foreign_span),
            ..Default::default()
        });
        let mut foreign_request = (*request).clone();
        foreign_request.operands[0].application = Some(Arc::new(foreign_graph));
        let err = prepare_product_applications_from_side_tables(
            &syntax,
            &dense_index,
            &resolved,
            &sources,
            &[(Arc::new(foreign_request), build_symbol)],
            &[],
            |_| true,
        )
        .unwrap_err();
        assert_eq!(
            err[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::BuildRequestOperandInvalid
            ))
        );
    }
}
