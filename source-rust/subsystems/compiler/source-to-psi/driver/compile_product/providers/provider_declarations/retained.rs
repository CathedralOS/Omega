// Captures and rejoins package-retained provider selections and static operand applications against receiving-stage side-tables.

use super::record::SideTableProviderSelection;
use crate::compile_product::retained_application;
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::{RetainedProviderSelection, RetainedProviderSubject};
use source_admission::RetainedDeclaration;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

pub(crate) type RootOccurrence = (
    (usize, usize, usize),
    symbols::SymbolKind,
    symbol_resolved_trees::side_table::SymbolId,
);

pub(crate) fn index_root_occurrences(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
) -> Vec<RootOccurrence> {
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
    let mut occurrences: Vec<_> = syntax
        .root_item_handles()
        .iter()
        .filter_map(occurrence)
        .collect();
    occurrences.sort_unstable_by_key(|row| row.0);
    occurrences
}

/// Rejoins retained dependency default provider selections using pre-built
/// `occurrences` and `receiving_index` tables so callers avoid repeated scans.
pub(in crate::driver::compile_product) fn rejoin_provider_defaults_with_index(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    retained: &[RetainedProviderSelection],
    occurrences: &[RootOccurrence],
    receiving_index: &retained_application::ReceivingFileIndex<'_>,
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    rejoin_in_scope_with_occurrences(
        syntax,
        dense_index,
        resolved,
        sources,
        retained,
        source_provenance::DependencyScope::Product,
        false,
        Some(occurrences),
        Some(receiving_index),
    )
}

/// Rejoins retained dependency default provider selections over frozen
/// `SyntaxTrees`, `ResolvedSideTable`, and `SourceMap`.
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

/// Rejoins retained provider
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
    rejoin_in_scope_with_occurrences(
        syntax,
        dense_index,
        resolved,
        sources,
        retained,
        scope,
        defaults,
        None,
        None,
    )
}

#[allow(clippy::too_many_arguments)]
fn rejoin_in_scope_with_occurrences(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    retained: &[RetainedProviderSelection],
    scope: source_provenance::DependencyScope,
    defaults: bool,
    shared_occurrences: Option<&[RootOccurrence]>,
    shared_receiving_index: Option<&retained_application::ReceivingFileIndex<'_>>,
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    if retained.is_empty() {
        return Ok(Vec::new());
    }
    // Index exact declaration occurrences once. Equal keys must remain
    // separate so a duplicate declaration still fails the uniqueness check.
    let owned_occurrences;
    let occurrences = match shared_occurrences {
        Some(shared) => shared,
        None => {
            owned_occurrences = index_root_occurrences(syntax, dense_index, resolved);
            &owned_occurrences
        }
    };
    let owned_receiving_index;
    let receiving_index = match shared_receiving_index {
        Some(shared) => shared,
        None => {
            owned_receiving_index = retained_application::ReceivingFileIndex::new(sources);
            &owned_receiving_index
        }
    };
    let scope_paths: Vec<&std::path::Path> = if defaults {
        let mut paths: Vec<&std::path::Path> = sources
            .selected_files()
            .filter(|file| file.dependency_scope == scope)
            .map(|file| file.path.as_ref())
            .collect();
        paths.sort_unstable();
        paths.dedup();
        paths
    } else {
        Vec::new()
    };
    let mut rejoined = Vec::with_capacity(if defaults { 0 } else { retained.len() });
    for entry in retained {
        // Dependency defaults are optional until their subject enters this scope,
        // so we skip unloaded subjects instead of failing closed.
        if defaults {
            let loaded = entry.subject.declarations().any(|member| {
                scope_paths
                    .binary_search(&member.source().path.as_ref())
                    .is_ok()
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
                    Some(std::sync::Arc::new(
                        retained_application::reanchor_retained_application_with_index(
                            application,
                            receiving_index,
                            identity,
                            scope,
                        )
                        .map_err(|diagnostic| vec![diagnostic])?,
                    ))
                } else {
                    None
                };
                (identity.as_ref(), graph)
            }
            RetainedProviderSubject::OperatorFamily(family) => {
                (family.canonical_path.as_ref(), None)
            }
        };
        let provider_application_graph = if let Some(application) = &entry.provider_application {
            Some(std::sync::Arc::new(
                retained_application::reanchor_retained_application_with_index(
                    application,
                    receiving_index,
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
                      application: Option<Box<str>>,
                      application_graph: Option<
            std::sync::Arc<
                crate::declaration_selection::product_operands::ProductStaticOperandGraph,
            >,
        >| {
            let source = receiving_index.find(declaration.source(), scope)?.source_id;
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
                    path: Box::from(path),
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

/// Captures a [`SideTableProviderSelection`] (and optional static operand
/// application graphs) into a [`RetainedProviderSelection`] over frozen
/// `SyntaxTrees`, `ResolvedSideTable`, and `SourceMap`.
pub(crate) fn capture_provider_selection_from_side_tables(
    scope_ctx: super::SideTableProviderScope<'_>,
    selection: SideTableProviderSelection,
    composition_mode: super::CompositionMode,
    origin: crate::declaration_selection::BuildSelectionOrigin,
) -> Result<RetainedProviderSelection, String> {
    let super::SideTableProviderScope {
        syntax,
        dense_index,
        resolved,
        sources,
        scope,
        scope_index,
    } = scope_ctx;
    let built_index;
    let scope_index = match scope_index {
        Some(index) => index,
        None => {
            built_index =
                super::record::ScopeItemIndex::build(syntax, dense_index, resolved, sources, scope);
            &built_index
        }
    };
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
    let (subject_identity, captured_subject_app) = selection.subject.into_retained(sources)?;
    let (provider_identity, captured_provider_app) = selection.provider.into_retained(sources)?;
    Ok(RetainedProviderSelection {
        subject: RetainedProviderSubject::Declaration {
            declaration: subject_anchor,
            identity: subject_identity,
            application: captured_subject_app,
        },
        provider: provider_anchor,
        record_constants: Vec::new(),
        provider_identity,
        provider_application: captured_provider_app,
        target: selection.target,
        composition_mode,
        origin,
    })
}

impl super::record::SideTableProviderSelectionIdentity {
    /// Validation has finished. Reuse the operand storage while renumbering
    /// spans, preserving any independent readers of the original application.
    pub(crate) fn into_retained(
        self,
        sources: &crate::source_inputs::SourceMap,
    ) -> Result<
        (
            Box<str>,
            Option<retained_product_selections::RetainedProductApplication>,
        ),
        String,
    > {
        let application = match (self.application_graph, self.application) {
            (Some(graph), Some(name)) => Some(retained_application::capture_from_side_tables(
                std::sync::Arc::unwrap_or_clone(graph),
                sources,
                name.into_string(),
            )?),
            (None, None) => None,
            _ => {
                return Err(format!(
                    "provider selection `{}` has an incomplete static application",
                    self.path
                ));
            }
        };
        Ok((self.path, application))
    }
}
