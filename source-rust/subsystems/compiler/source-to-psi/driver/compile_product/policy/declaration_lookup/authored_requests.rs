//! Match completed Build requests to their original occurrence and lexical author.

use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationRequest,
};
use crate::source_state::TypedTrees;
use crate::source_state::product_operand::{
    ProductRequestAuthors, ProductSelectionOccurrence, collect_product_selection_occurrences,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbols::SymbolHandle;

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

pub struct DeclaredRequest<'request> {
    pub request: &'request ProductDeclarationRequest,
    pub author: SymbolHandle,
}

pub struct AuthoredRequests<'program, 'request> {
    typed: &'program TypedTrees,
    authors: ProductRequestAuthors<'program>,
    row_keys: Vec<OccurrenceKey>,
    pub(super) rows: Vec<DeclaredRequest<'request>>,
}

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
