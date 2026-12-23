// Captures and rejoins package-retained provider selections and static operand applications against receiving-stage side-tables.

use super::record::SideTableProviderSelection;
use crate::compile_product::retained_application;
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::{RetainedProviderSelection, RetainedProviderSubject};
use source_admission::RetainedDeclaration;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`rejoin_provider_defaults`]: rejoins retained
/// dependency default provider selections directly over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees` dependency.
pub fn rejoin_provider_defaults_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    retained: &[RetainedProviderSelection],
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    rejoin_in_scope_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        retained,
        source_provenance::DependencyScope::Product,
        false,
    )
}

/// Side-table counterpart of [`rejoin_in_scope`]: rejoins retained provider
/// selections in `scope` directly over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`. When `defaults` is `true`, entries whose
/// subject source file is not loaded in `scope` are skipped; otherwise every
/// retained entry must resolve cleanly and re-anchor any retained applications.
pub(crate) fn rejoin_in_scope_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    retained: &[RetainedProviderSelection],
    scope: source_provenance::DependencyScope,
    defaults: bool,
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    if retained.is_empty() {
        return Ok(Vec::new());
    }
    // Index exact declaration occurrences once. Equal keys must remain
    // separate so a duplicate declaration still fails the uniqueness check.
    use symbols::SymbolKind;
    use syntax_trees::item::Item;
    let occurrence = |&handle: &syntax_trees::item::ItemHandle| {
        let (span, kind) = match syntax.root_item(handle) {
            Item::Trait(definition) if definition.is_boundary => {
                (definition.name.source_span(), SymbolKind::Trait)
            }
            Item::Machine(machine) => (machine.name.source_span(), SymbolKind::Machine),
            Item::Conformance(record) => (
                record.alias.as_ref()?.source_span(),
                SymbolKind::Conformance,
            ),
            Item::Const(constant) => (constant.declaration.name.source_span(), SymbolKind::Const),
            Item::Data(data) => (data.name.source_span(), SymbolKind::Data),
            Item::Trait(_)
            | Item::Use(_)
            | Item::TypeAlias(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Domain(_)
            | Item::Capability(_) => return None,
        };
        Some((
            (span.source_id.0, span.span.start, span.span.end),
            kind,
            resolved.item_symbol(dense_index, handle)?,
        ))
    };
    let roots = syntax.root_item_handles();
    let mut occurrences: Vec<_> = if roots.len() > 4096 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        roots.par_iter().filter_map(occurrence).collect()
    } else {
        roots.iter().filter_map(occurrence).collect()
    };
    occurrences.sort_unstable_by_key(|row| row.0);
    let mut rejoined = Vec::with_capacity(if defaults { 0 } else { retained.len() });
    for entry in retained {
        // Dependency defaults are optional until their subject enters this scope,
        // so we skip unloaded subjects instead of failing closed.
        if defaults {
            let loaded = entry.subject.declarations().any(|member| {
                sources
                    .selected_files()
                    .any(|file| file.dependency_scope == scope && file.path == member.source().path)
            });
            if !loaded {
                continue;
            }
        }
        let (subject_path, subject_application_graph) = match &entry.subject {
            RetainedProviderSubject::Declaration {
                identity,
                application,
                ..
            } => {
                let graph = if let Some(application) = application {
                    Some(Box::new(
                        retained_application::reanchor_retained_application_for_receiving_sources(
                            application,
                            sources,
                            identity,
                            scope,
                        )
                        .map_err(|diagnostic| vec![diagnostic])?,
                    ))
                } else {
                    None
                };
                (identity.as_str(), graph)
            }
            RetainedProviderSubject::OperatorFamily(family) => {
                (family.canonical_path.as_str(), None)
            }
        };
        let provider_application_graph = if let Some(application) = &entry.provider_application {
            Some(Box::new(
                retained_application::reanchor_retained_application_for_receiving_sources(
                    application,
                    sources,
                    &entry.provider_identity,
                    scope,
                )
                .map_err(|diagnostic| vec![diagnostic])?,
            ))
        } else {
            None
        };
        let rejoin = |declaration: &RetainedDeclaration,
                      path: &str,
                      application: Option<String>,
                      application_graph: Option<
            Box<crate::declaration_selection::product_operands::ProductStaticOperandGraph>,
        >| {
            let source =
                retained_application::receiving_file(sources, declaration.source(), scope)?
                    .source_id;
            if !sources.source_is_selected(source) || sources.get(source)?.dependency_scope != scope
            {
                return None;
            }
            let span = declaration.span();
            let key = (source.0, span.start, span.end);
            let first = occurrences.partition_point(|row| row.0 < key);
            let mut matches = occurrences[first..]
                .iter()
                .take_while(|row| row.0 == key)
                .filter(|row| row.1 == declaration.kind())
                .map(|row| row.2);
            // Require a unique match in this scope; ambiguous spans fail closed.
            let symbol = matches.next()?;
            matches
                .next()
                .is_none()
                .then(|| super::record::SideTableProviderSelectionIdentity {
                    path: path.to_owned(),
                    symbol,
                    application,
                    application_graph,
                })
        };
        let Some(subject) = (match &entry.subject {
            RetainedProviderSubject::Declaration {
                declaration,
                application,
                ..
            } => rejoin(
                declaration,
                subject_path,
                application.as_ref().map(|app| app.identity.clone()),
                subject_application_graph,
            ),
            RetainedProviderSubject::OperatorFamily(_) => {
                super::record::resolve_provider_operand_in_scope(
                    syntax,
                    dense_index,
                    resolved,
                    sources,
                    scope,
                    subject_path,
                    true,
                )
            }
        }) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "retained default provider subject `{subject_path}` is absent from {:?} sources",
                    scope
                ))
                .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing),
            ]);
        };
        let Some(provider) = rejoin(
            &entry.provider,
            &entry.provider_identity,
            entry
                .provider_application
                .as_ref()
                .map(|app| app.identity.clone()),
            provider_application_graph,
        ) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "retained default provider `{}` is absent from {:?} sources",
                    entry.provider_identity, scope
                ))
                .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing),
            ]);
        };
        rejoined.push(SideTableProviderSelection {
            subject,
            provider,
            target: entry.target,
            composition_mode: entry.composition_mode,
            source_span: source_text::SourceSpan::default(),
        });
    }
    Ok(rejoined)
}

/// Side-table counterpart of [`capture_provider_selection`]: captures a
/// [`SideTableProviderSelection`] (and optional static operand application
/// graphs) into a [`RetainedProviderSelection`] directly over frozen
/// `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn capture_provider_selection_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    selection: &SideTableProviderSelection,
    subject_application: Option<(
        crate::declaration_selection::product_operands::ProductStaticOperandGraph,
        String,
    )>,
    provider_application: Option<(
        crate::declaration_selection::product_operands::ProductStaticOperandGraph,
        String,
    )>,
    composition_mode: super::CompositionMode,
    origin: crate::declaration_selection::BuildSelectionOrigin,
) -> Result<RetainedProviderSelection, String> {
    let scope_index =
        super::record::ScopeItemIndex::build(syntax, dense_index, resolved, sources, scope);
    capture_provider_selection_from_side_tables_indexed(
        syntax,
        sources,
        scope,
        &scope_index,
        selection,
        subject_application,
        provider_application,
        composition_mode,
        origin,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn capture_provider_selection_from_side_tables_indexed(
    syntax: &SyntaxTrees,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    scope_index: &super::record::ScopeItemIndex<'_>,
    selection: &SideTableProviderSelection,
    subject_application: Option<(
        crate::declaration_selection::product_operands::ProductStaticOperandGraph,
        String,
    )>,
    provider_application: Option<(
        crate::declaration_selection::product_operands::ProductStaticOperandGraph,
        String,
    )>,
    composition_mode: super::CompositionMode,
    origin: crate::declaration_selection::BuildSelectionOrigin,
) -> Result<RetainedProviderSelection, String> {
    let anchor = |symbol: symbol_resolved_trees::side_table::SymbolId,
                  label: &str|
     -> Result<RetainedDeclaration, String> {
        let Some((handle, span)) = scope_index.item_in_scope(symbol) else {
            return Err(format!(
                "provider selection `{label}` lost its declaration in {:?} sources",
                scope
            ));
        };
        let file = sources
            .get(span.source_id)
            .ok_or_else(|| format!("provider selection `{label}` lost its source file"))?;
        let kind = match syntax.root_item(handle) {
            syntax_trees::item::Item::Trait(_) => symbols::SymbolKind::Trait,
            syntax_trees::item::Item::Conformance(_) => symbols::SymbolKind::Conformance,
            syntax_trees::item::Item::Machine(_) => symbols::SymbolKind::Machine,
            syntax_trees::item::Item::Const(_) => symbols::SymbolKind::Const,
            syntax_trees::item::Item::Data(_) => symbols::SymbolKind::Data,
            _ => {
                return Err(format!(
                    "provider selection `{label}` does not name a retainable declaration"
                ));
            }
        };
        RetainedDeclaration::from_retained_parts(file.clone(), span.span, kind)
            .map_err(str::to_owned)
    };
    let subject_anchor = anchor(selection.subject.symbol, &selection.subject.path)?;
    let provider_anchor = anchor(selection.provider.symbol, &selection.provider.path)?;
    let captured_subject_app = subject_application
        .map(|(graph, identity)| {
            retained_application::capture_from_side_tables(graph, sources, identity)
        })
        .transpose()?;
    let captured_provider_app = provider_application
        .map(|(graph, identity)| {
            retained_application::capture_from_side_tables(graph, sources, identity)
        })
        .transpose()?;
    Ok(RetainedProviderSelection {
        subject: RetainedProviderSubject::Declaration {
            declaration: subject_anchor,
            identity: selection.subject.path.clone(),
            application: captured_subject_app,
        },
        provider: provider_anchor,
        record_constants: Vec::new(),
        provider_identity: selection.provider.path.clone(),
        provider_application: captured_provider_app,
        target: selection.target,
        composition_mode,
        origin,
    })
}
