//! Match completed Build requests to their original occurrence and lexical author.

use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationRequest,
};
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
use crate::source_state::product_operand::{
    ProductRequestAuthors, ProductSelectionOccurrence, collect_product_selection_occurrences,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use symbols::SymbolHandle;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`DeclaredRequest`] keyed by Stage 02 [`SymbolId`].
pub struct SideTableDeclaredRequest<'request> {
    pub request: &'request ProductDeclarationRequest,
    pub author: SymbolId,
}

/// Side-table counterpart of [`AuthoredRequests`]: resolves Build request authors
/// directly from frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap` without `TypedTrees`.
pub struct SideTableAuthoredRequests<'request> {
    row_keys: Vec<OccurrenceKey>,
    rows: Vec<SideTableDeclaredRequest<'request>>,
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
            let rejoined_span = sources
                .get(request.source_span.source_id)
                .and_then(|original| sources.rejoined_source_id(original))
                .map_or(request.source_span, |source| {
                    source_text::SourceSpan::new(source, request.source_span.span)
                });
            let author = resolve_build_author_in_syntax(
                syntax,
                dense_index,
                resolved,
                sources,
                rejoined_span,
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
        let span = event.request.source_span;
        let selected = (span.source_id.0, span.span.start, span.span.end);
        let Ok(index) = self.row_keys.binary_search(&selected) else {
            return Err(refusal(
                &event.request,
                DriverRefusalKind::BuildRequestOccurrenceMissing,
                "executed Build request has no matching authored declaration",
            ));
        };
        Ok(&self.rows[index])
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
    if file.dependency_scope != source_provenance::DependencyScope::Build {
        return None;
    }
    let mut matching_machines = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Machine(machine) = syntax.root_item(handle) else {
                return None;
            };
            if machine.name.source_span().source_id != span.source_id {
                return None;
            }
            resolved.item_symbol(dense_index, handle)
        });
    // Prefer an exact span match on a machine name; otherwise fall back to the
    // single Build machine in the file.
    for &handle in syntax.root_item_handles() {
        let Item::Machine(machine) = syntax.root_item(handle) else {
            continue;
        };
        if machine.name.source_span() == span {
            return resolved.item_symbol(dense_index, handle);
        }
    }
    match (matching_machines.next(), matching_machines.next()) {
        (Some(author), None) => Some(author),
        _ => None,
    }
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

#[cfg(feature = "legacy-typed-trees")]
fn key(typed: &TypedTrees, request: &ProductDeclarationRequest) -> OccurrenceKey {
    let span = typed.symbols.rejoin_product_occurrence(request.source_span);
    (span.source_id.0, span.span.start, span.span.end)
}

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

#[cfg(feature = "legacy-typed-trees")]
fn authored_owner(
    typed: &TypedTrees,
    occurrences: &[(OccurrenceKey, ProductSelectionOccurrence)],
    selected: OccurrenceKey,
    request: &ProductDeclarationRequest,
) -> Result<SymbolHandle, Vec<Diagnostic>> {
    let start = occurrences.partition_point(|(row_key, _)| *row_key < selected);
    let mut owners = occurrences[start..]
        .iter()
        .take_while(|(row_key, _)| *row_key == selected)
        .filter(|(_, row)| typed.same_product_request_source(&row.request, request))
        .map(|(_, row)| typed.symbols.authored_origin(row.machine));
    let owner = owners.next().ok_or_else(|| {
        refusal(
            request,
            DriverRefusalKind::BuildRequestOccurrenceMissing,
            "internal compiler error: Build request has no source location",
        )
    })?;
    if owners.any(|other| other != owner) {
        return Err(refusal(
            request,
            DriverRefusalKind::BuildRequestAuthorInvalid,
            "Build request has ambiguous lexical authors",
        ));
    }
    if !typed
        .symbols
        .symbol_is_in_dependency_scope(owner, source_provenance::DependencyScope::Build)
    {
        return Err(refusal(
            request,
            DriverRefusalKind::BuildRequestAuthorInvalid,
            "Build request author is not Build source",
        ));
    }
    Ok(owner)
}

#[cfg(feature = "legacy-typed-trees")]
pub struct DeclaredRequest<'request> {
    pub request: &'request ProductDeclarationRequest,
    pub author: SymbolHandle,
}

#[cfg(feature = "legacy-typed-trees")]
pub struct AuthoredRequests<'program, 'request> {
    typed: &'program TypedTrees,
    authors: ProductRequestAuthors<'program>,
    row_keys: Vec<OccurrenceKey>,
    pub(super) rows: Vec<DeclaredRequest<'request>>,
}

#[cfg(feature = "legacy-typed-trees")]
impl<'program, 'request> AuthoredRequests<'program, 'request> {
    pub fn rows(&self) -> &[DeclaredRequest<'request>] {
        &self.rows
    }

    pub fn new(
        typed: &'program TypedTrees,
        declared: &'request [Arc<ProductDeclarationRequest>],
        operation: BuildOperation,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut requests = declared
            .iter()
            .filter(|request| request.operation == operation)
            .map(|request| (key(typed, request), request.as_ref()))
            .collect::<Vec<_>>();
        if requests.is_empty() {
            return Ok(Self {
                typed,
                authors: ProductRequestAuthors::new(typed),
                row_keys: Vec::new(),
                rows: Vec::new(),
            });
        }
        requests.sort_unstable_by_key(|(request_key, _)| *request_key);
        let mut occurrences = collect_product_selection_occurrences(typed)
            .into_iter()
            .filter(|row| row.request.operation == operation)
            .map(|row| (key(typed, &row.request), row))
            .collect::<Vec<_>>();
        occurrences.sort_unstable_by_key(|(occurrence_key, _)| *occurrence_key);
        let mut row_keys = Vec::with_capacity(requests.len());
        let mut rows = Vec::with_capacity(requests.len());
        for (request_key, request) in requests {
            let author = authored_owner(typed, &occurrences, request_key, request)?;
            row_keys.push(request_key);
            rows.push(DeclaredRequest { request, author });
        }
        Ok(Self {
            typed,
            authors: ProductRequestAuthors::new(typed),
            row_keys,
            rows,
        })
    }

    pub fn execution(
        &self,
        activation: Option<SymbolHandle>,
        event: &ExecutedProductSelection,
    ) -> Result<(usize, SymbolHandle, SymbolHandle), Vec<Diagnostic>> {
        let request = &event.request;
        let typed = self.typed;
        let activation = activation
            .filter(|symbol| {
                typed.machine_by_symbol(*symbol).is_some()
                    && typed.symbols.symbol_is_in_dependency_scope(
                        *symbol,
                        source_provenance::DependencyScope::Build,
                    )
            })
            .ok_or_else(|| {
                refusal(
                    request,
                    DriverRefusalKind::BuildRequestActivationMissing,
                    "executed Build request has no original Build activation",
                )
            })?;
        let author = self
            .authors
            .resolve(event.selecting_machine.ok_or_else(|| {
                refusal(
                    request,
                    DriverRefusalKind::BuildRequestAuthorInvalid,
                    "executed Build request lost its lexical author",
                )
            })?)
            .map_err(|reason| {
                refusal(
                    request,
                    DriverRefusalKind::BuildRequestAuthorInvalid,
                    reason,
                )
            })?;
        let selected = key(typed, request);
        let start = self.row_keys.partition_point(|row_key| *row_key < selected);
        let index = self.row_keys[start..]
            .iter()
            .zip(&self.rows[start..])
            .take_while(|(row_key, _)| **row_key == selected)
            .position(|(_, row)| {
                row.author == author && typed.same_product_request_source(row.request, request)
            })
            .map(|index| start + index)
            .ok_or_else(|| {
                refusal(
                    request,
                    DriverRefusalKind::BuildRequestOccurrenceMissing,
                    "executed Build request does not match its declared source occurrence and author",
                )
            })?;
        Ok((index, author, activation))
    }
}

#[cfg(test)]
mod side_table_authored_requests_tests {
    use super::*;
    use crate::declaration_selection::{ProductDeclarationOperand, ProductDeclarationRequest};
    use semantic_vocabulary::PackageKeyIdentity;
    use source_text::{SourceSpan, Span};
    use std::path::Path;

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

        let build_occ = SourceSpan::new(build_id, Span::new(0, 6));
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
