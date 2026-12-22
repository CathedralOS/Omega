// Support index that authenticates each declared Build request's enclosing Build-scope machine and matches executed events by `(source_id, start, end)`.

use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationRequest,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`DeclaredRequest`] keyed by Stage 02 [`SymbolId`].
pub struct SideTableDeclaredRequest<'request> {
    pub request: &'request ProductDeclarationRequest, // Original declared Build request.
    pub author: SymbolId, // Stage 02 symbol of the unique Build-scope machine containing `request`.
}

/// Side-table counterpart of [`AuthoredRequests`]: resolves Build request authors
/// directly from frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap` without `TypedTrees`.
pub struct SideTableAuthoredRequests<'request> {
    row_keys: Vec<OccurrenceKey>, // Sorted `(source_id, start, end)` keys parallel to `rows` for binary search.
    rows: Vec<SideTableDeclaredRequest<'request>>, // Authenticated requests in `row_keys` order.
}

impl<'request> SideTableAuthoredRequests<'request> {
    pub fn rows(&self) -> &[SideTableDeclaredRequest<'request>] {
        &self.rows
    }

    pub fn new_from_side_tables(
        syntax: &SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        sources: &crate::source_inputs::SourceMap,
        declared: &'request [Arc<ProductDeclarationRequest>],
        operation: BuildOperation,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut requests = declared
            .iter()
            .filter(|request| request.operation == operation)
            .map(|request| {
                let span = request.source_span;
                (
                    (span.source_id.0, span.span.start, span.span.end),
                    request.as_ref(),
                )
            })
            .collect::<Vec<_>>();
        if requests.is_empty() {
            return Ok(Self {
                row_keys: Vec::new(),
                rows: Vec::new(),
            });
        }
        requests.sort_unstable_by_key(|(request_key, _)| *request_key);
        let mut row_keys = Vec::with_capacity(requests.len());
        let mut rows = Vec::with_capacity(requests.len());
        for (request_key, request) in requests {
            let author = resolve_build_author_in_syntax(
                syntax,
                dense_index,
                resolved,
                sources,
                request.source_span,
            )
            .ok_or_else(|| {
                refusal(
                    request,
                    DriverRefusalKind::BuildRequestAuthorInvalid,
                    "Build request has no authoritative Build-scope machine in frozen syntax",
                )
            })?;
            row_keys.push(request_key);
            rows.push(SideTableDeclaredRequest { request, author });
        }
        Ok(Self { row_keys, rows })
    }

    pub fn lookup_executed(
        &self,
        event: &ExecutedProductSelection,
    ) -> Result<&SideTableDeclaredRequest<'request>, Vec<Diagnostic>> {
        self.executed_index(event).map(|index| &self.rows[index])
    }

    pub(in super::super) fn executed_index(
        &self,
        event: &ExecutedProductSelection,
    ) -> Result<usize, Vec<Diagnostic>> {
        let span = event.request.source_span;
        let selected = (span.source_id.0, span.span.start, span.span.end);
        let Ok(index) = self.row_keys.binary_search(&selected) else {
            return Err(refusal(
                &event.request,
                DriverRefusalKind::BuildRequestOccurrenceMissing,
                "executed Build request has no matching authored declaration",
            ));
        };
        Ok(index)
    }
}

pub(crate) fn resolve_build_author_in_syntax(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    span: source_text::SourceSpan,
) -> Option<SymbolId> {
    let file = sources.get(span.source_id)?;
    // Build evaluation and Product checking may number the same source differently.
    let span = sources.rejoined_source_id(file).map_or(span, |source| {
        source_text::SourceSpan::new(source, span.span)
    });
    let file = sources.get(span.source_id)?;
    if file.dependency_scope != source_provenance::DependencyScope::Build {
        return None;
    }
    // Executed selections name their author directly. Declared requests
    // carry the call occurrence, including calls in unexecuted arms.
    let mut author = None;
    for &handle in syntax.root_item_handles() {
        let Item::Machine(machine) = syntax.root_item(handle) else {
            continue;
        };
        let declaration = machine.name.source_span();
        if declaration.source_id != span.source_id {
            continue;
        }
        if declaration != span {
            let mut found = false;
            syntax_trees::visit::visit_machine_expressions(
                syntax,
                machine,
                None,
                &|_| None,
                &mut |expression| {
                    if syntax.expressions.source_span(expression) == span
                        && matches!(
                            syntax.expressions.expression(expression),
                            syntax_trees::expression::ExpressionNode::Call(_)
                        )
                    {
                        found = true;
                    }
                },
            );
            if !found {
                continue;
            }
        }
        // Fail closed if more than one Build-scope machine matches the span.
        if author
            .replace(resolved.item_symbol(dense_index, handle)?)
            .is_some()
        {
            return None;
        }
    }
    author
}

pub(crate) fn has_operation(
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    operation: BuildOperation,
) -> bool {
    declared
        .iter()
        .any(|request| request.operation == operation)
        || executed
            .iter()
            .any(|event| event.request.operation == operation)
}

type OccurrenceKey = (usize, usize, usize);

pub fn refusal(
    request: &ProductDeclarationRequest,
    kind: DriverRefusalKind,
    reason: impl Into<String>,
) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(kind)
            .with_source_span(request.source_span),
    ]
}

#[cfg(test)]
mod side_table_authored_requests_tests {
    use super::*;
    use crate::declaration_selection::{ProductDeclarationOperand, ProductDeclarationRequest};
    use semantic_vocabulary::PackageKeyIdentity;
    use source_text::{SourceSpan, Span};
    use std::path::Path;

    #[test]
    fn provider_call_belongs_to_the_build_helper_that_contains_it() {
        let source = "machine build(builder: @mutable BuildPlan) { configure(builder); }
machine configure(builder: @mutable BuildPlan) {
    Build::select_provider::<|filesystem|::Filesystem, |adapter|::Provider>(builder, linux_x86_64);
}";
        let mut files = crate::source_inputs::SourceMap::default();
        let source_id = files
            .add_checked_instance(
                Path::new("pkg/build.omg").to_path_buf(),
                source,
                "pkg".into(),
                Some(PackageKeyIdentity::from_digest([0xa1; 32]).unwrap()),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let files = Arc::new(files);
        let parsed = crate::ParsedStageSources::parse(files.clone(), vec![source_id], vec![])
            .expect("parse the Build and its helper");
        let mut request = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(
            Arc::unwrap_or_clone(parsed.syntax.trees),
        );
        request.sources = Some(files.clone());
        let indexed = syntax_trees_to_symbol_resolved_trees::index_product_declarations(request);
        assert!(indexed.is_ok());

        let author = |start, end| {
            resolve_build_author_in_syntax(
                &indexed.ast,
                &indexed.dense_index,
                &indexed.side_table,
                &files,
                SourceSpan::new(source_id, Span::new(start, end)),
            )
        };
        let helper_start = source.rfind("configure").unwrap();
        let helper = author(helper_start, helper_start + "configure".len()).unwrap();
        let call_start = source.find("Build::").unwrap();
        let call_end = source.rfind(';').unwrap();
        assert_eq!(author(call_start, call_end), Some(helper));
        assert_eq!(author(call_start, call_end - 1), None);
    }

    #[test]
    fn side_table_authored_requests_resolves_build_author_and_fails_closed() {
        let mut files = crate::source_inputs::SourceMap::default();
        let pkg = PackageKeyIdentity::from_digest([0xa1; 32]).unwrap();
        let build_id = files
            .add_checked_instance(
                Path::new("pkg/build.omg").to_path_buf(),
                "public machine build_entry() -> u32 { 0u32 }",
                "pkg".into(),
                Some(pkg),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let prod_id = files
            .add_checked_instance(
                Path::new("pkg/main.omg").to_path_buf(),
                "public machine app_entry() -> u32 { 0u32 }",
                "pkg".into(),
                Some(pkg),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;

        let parsed = crate::ParsedStageSources::parse(
            Arc::new(files.clone()),
            vec![build_id, prod_id],
            vec![],
        )
        .unwrap();
        let syntax = Arc::unwrap_or_clone(parsed.syntax.trees);
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        let build_occ = SourceSpan::new(build_id, Span::new(15, 26));
        assert!(
            resolve_build_author_in_syntax(
                &resolved.ast,
                &resolved.dense_index,
                &resolved.side_table,
                &files,
                SourceSpan::new(build_id, Span::new(0, 6)),
            )
            .is_none()
        );
        let declared_req = Arc::new(ProductDeclarationRequest {
            operation: BuildOperation::ServiceExclusion,
            operands: vec![ProductDeclarationOperand {
                path: "Clock".to_owned(),
                source_span: build_occ,
                application: None,
            }]
            .into_boxed_slice(),
            source_span: build_occ,
        });

        // Positive: Build-scope request resolves author and lookup_executed matches.
        let declared_slice = [declared_req.clone()];
        let authored = SideTableAuthoredRequests::new_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            &declared_slice,
            BuildOperation::ServiceExclusion,
        )
        .expect("Build-scope authored request succeeds");
        assert_eq!(authored.rows().len(), 1);
        let found = authored
            .lookup_executed(&ExecutedProductSelection {
                request: declared_req,
                test_group: None,
                static_environment: None,
                target: None,
                selecting_machine: None,
                composition: None,
            })
            .expect("matching executed event resolves");
        assert_eq!(found.request.source_span, build_occ);

        // Negative twin 1: undeclared executed event refused fail-closed.
        let missing_exec = ExecutedProductSelection {
            request: Arc::new(ProductDeclarationRequest {
                operation: BuildOperation::ServiceExclusion,
                operands: Vec::new().into_boxed_slice(),
                source_span: SourceSpan::new(build_id, Span::new(20, 26)),
            }),
            test_group: None,
            static_environment: None,
            target: None,
            selecting_machine: None,
            composition: None,
        };
        let missing_err = authored
            .lookup_executed(&missing_exec)
            .err()
            .expect("unmatched executed event must be refused");
        assert_eq!(
            missing_err[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::BuildRequestOccurrenceMissing
            ))
        );

        // Negative twin 2: Product-scope request author refused fail-closed.
        let prod_req = Arc::new(ProductDeclarationRequest {
            operation: BuildOperation::ServiceExclusion,
            operands: Vec::new().into_boxed_slice(),
            source_span: SourceSpan::new(prod_id, Span::new(0, 6)),
        });
        let prod_err = SideTableAuthoredRequests::new_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            &[prod_req],
            BuildOperation::ServiceExclusion,
        )
        .err()
        .expect("Product-scope author must be refused");
        assert_eq!(
            prod_err[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::BuildRequestAuthorInvalid
            ))
        );
    }
}
