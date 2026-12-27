// Support lookup helpers that resolve Build provider slots and implementations in scope and ensure every provider is a named conformance.

use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::source_selections::ProductTarget;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Provider selection identity keyed by Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableProviderSelectionIdentity {
    pub symbol: SymbolId, // Stage 02 symbol of the resolved subject or provider declaration.
    pub path: Box<str>,   // Authored Build operand path preserved for diagnostics.
    pub application: Option<Box<str>>, // Canonical generic application identity when parameterized.
    pub application_graph: Option<
        std::sync::Arc<crate::declaration_selection::product_operands::ProductStaticOperandGraph>,
    >, // Anchored static argument graph when parameterized.
}

impl SideTableProviderSelectionIdentity {
    pub(crate) fn from_operand(
        symbol: SymbolId,
        path: Box<str>,
        captured: Option<(
            crate::declaration_selection::product_operands::ProductStaticOperandGraph,
            String,
        )>,
    ) -> Self {
        let (application_graph, application) = captured
            .map(|(graph, identity)| (std::sync::Arc::new(graph), identity.into_boxed_str()))
            .unzip();
        Self {
            symbol,
            path,
            application,
            application_graph,
        }
    }

    /// Returns true when both identities name the same provider slot, including
    /// any canonical generic type/const arguments.
    pub fn same_slot(&self, other: &Self) -> bool {
        self.symbol == other.symbol && self.application == other.application
    }
}

/// Provider selection keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableProviderSelection {
    pub subject: SideTableProviderSelectionIdentity, // Target boundary trait, requirement, or operator family.
    pub provider: SideTableProviderSelectionIdentity, // Named conformance supplying the subject.
    pub target: Option<ProductTarget>, // Target qualifier, or `None` when target-agnostic.
    pub composition_mode: semantic_vocabulary::source_selections::CompositionMode, // Selected composition mode (`Fused` or `Independent`).
    pub source_span: source_text::SourceSpan, // Build selection call span.
}

/// Resolve a provider slot (boundary trait) or provider implementation
/// (conformance / data / machine) from frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
pub(crate) fn resolve_provider_operand_in_syntax(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    names: crate::compile_product::ProductNames<'_>,
    operand: &crate::declaration_selection::ProductDeclarationOperand,
    is_subject: bool,
) -> Result<Option<SideTableProviderSelectionIdentity>, Vec<Diagnostic>> {
    let Ok((source, name)) = names.resolve(operand.source_span.source_id, &operand.path) else {
        return Ok(None);
    };
    let Some(mut found) = resolve_provider(
        syntax,
        dense_index,
        resolved,
        names.sources,
        source_provenance::DependencyScope::Product,
        name,
        is_subject,
        source,
    ) else {
        return Ok(None);
    };
    found.path = operand.path.clone();
    if let Some(graph) = &operand.application
        && let Some((handle, _)) = item_in_scope(
            syntax,
            dense_index,
            resolved,
            names.sources,
            source_provenance::DependencyScope::Product,
            found.symbol,
        )
    {
        let (captured_graph, application) =
            crate::compile_product::package_selections::canonicalize_applied_provider_operand_with_graph(
                syntax,
                dense_index,
                resolved,
                names.sources,
                source_provenance::DependencyScope::Product,
                handle,
                name,
                &operand.path,
                operand.source_span.source_id,
                graph,
            )?;
        found.application = Some(application.into_boxed_str());
        found.application_graph = Some(std::sync::Arc::new(captured_graph));
    }
    Ok(Some(found))
}

/// Scope-parameterized side-table operand lookup over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`.
pub(crate) fn resolve_provider_operand_in_scope(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    path: &str,
    is_subject: bool,
) -> Option<SideTableProviderSelectionIdentity> {
    resolve_provider(
        syntax,
        dense_index,
        resolved,
        sources,
        scope,
        path,
        is_subject,
        None,
    )
}

fn resolve_provider(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    path: &str,
    is_subject: bool,
    target: Option<source_text::SourceId>,
) -> Option<SideTableProviderSelectionIdentity> {
    let requested_member = semantic_vocabulary::SourceLocator::parse(path)
        .filter(|locator| locator.alias.is_none())
        .and_then(|locator| locator.direct_member());
    let owns_member = |owner: SymbolId, name: &str, machines| {
        requested_member.is_some_and(|(requested_owner, member)| {
            name == requested_owner
                && syntax
                    .items
                    .state_signatures(machines)
                    .iter()
                    .any(|&signature| {
                        syntax.items.state_signature(signature).name.as_str(syntax) == member
                            && resolved
                                .boundary_member(signature)
                                .and_then(|symbol| resolved.trait_method(symbol))
                                .is_some_and(|(selected, _)| selected == owner)
                    })
        })
    };
    let mut matches = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let symbol = resolved.item_symbol(dense_index, handle)?;
            let span = match syntax.root_item(handle) {
                Item::Trait(definition)
                    if is_subject
                        && definition.is_boundary
                        && (definition.name.as_str(syntax) == path
                            || owns_member(
                                symbol,
                                definition.name.as_str(syntax),
                                definition.machines,
                            )) =>
                {
                    definition.name.source_span()
                }
                Item::Machine(machine)
                    if is_subject
                        && (machine.boundary || machine.bodyless)
                        && machine.name.as_str(syntax) == path =>
                {
                    machine.name.source_span()
                }
                Item::Conformance(conformance) if !is_subject => {
                    let alias = conformance
                        .alias
                        .as_ref()
                        .filter(|alias| alias.as_str(syntax) == path)?;
                    alias.source_span()
                }
                Item::Const(constant)
                    if !is_subject && constant.declaration.name.as_str(syntax) == path =>
                {
                    constant.declaration.name.source_span()
                }
                Item::Data(data) if !is_subject && data.name.as_str(syntax) == path => {
                    data.name.source_span()
                }
                Item::Machine(machine) if !is_subject && machine.name.as_str(syntax) == path => {
                    machine.name.source_span()
                }
                _ => return None,
            };
            let file = sources.get(span.source_id)?;
            if target.is_some_and(|source| source != span.source_id)
                || !sources.source_is_selected(span.source_id)
                || file.dependency_scope != scope
            {
                return None;
            }
            Some(SideTableProviderSelectionIdentity {
                symbol,
                path: Box::from(path),
                application: None,
                application_graph: None,
            })
        });
    match (matches.next(), matches.next()) {
        (Some(found), None) => Some(found),
        _ => None,
    }
}

/// Pre-indexed lookup tables over `syntax.root_item_handles()` for one
/// `(syntax, dense_index, resolved, sources, scope)` view, turning repeated
/// `item_in_scope` and provider-operand queries from O(N) scans into O(1) / O(log N).
pub(crate) struct ScopeItemIndex<'syntax> {
    by_symbol: Vec<Option<(syntax_trees::item::ItemHandle, source_text::SourceSpan)>>,
    subjects: Vec<(
        (&'syntax str, usize),
        (syntax_trees::item::ItemHandle, SymbolId),
    )>,
    implementations: Vec<(
        (&'syntax str, usize),
        (syntax_trees::item::ItemHandle, SymbolId),
    )>,
}

impl<'syntax> ScopeItemIndex<'syntax> {
    pub(crate) fn build(
        syntax: &'syntax SyntaxTrees,
        dense_index: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        sources: &crate::source_inputs::SourceMap,
        scope: source_provenance::DependencyScope,
    ) -> Self {
        let mut by_symbol = Vec::new();
        let mut subjects = Vec::new();
        let mut implementations = Vec::new();
        for &handle in syntax.root_item_handles() {
            let Some(symbol) = resolved.item_symbol(dense_index, handle) else {
                continue;
            };
            let span = match syntax.root_item(handle) {
                Item::Trait(definition) => definition.name.source_span(),
                Item::Conformance(conformance) => conformance.alias.as_ref().map_or_else(
                    || conformance.trait_name.source_span(),
                    |alias| alias.source_span(),
                ),
                Item::Machine(machine) => machine.name.source_span(),
                Item::Data(data) => data.name.source_span(),
                Item::Const(constant) => constant.declaration.name.source_span(),
                Item::TypeAlias(alias) => alias.name.source_span(),
                Item::Domain(domain) => domain.name.source_span(),
                Item::Capability(capability) => capability.name.source_span(),
                Item::Measure(_) | Item::Package(_) | Item::Use(_) => continue,
            };
            let Some(file) = sources.get(span.source_id) else {
                continue;
            };
            if !sources.source_is_selected(span.source_id) || file.dependency_scope != scope {
                continue;
            }
            let symbol_index = symbol.zero_based_index();
            if by_symbol.len() <= symbol_index {
                by_symbol.resize(symbol_index + 1, None);
            }
            if by_symbol[symbol_index].is_none() {
                by_symbol[symbol_index] = Some((handle, span));
            }
            match syntax.root_item(handle) {
                Item::Trait(definition) if definition.is_boundary => {
                    subjects.push((
                        (definition.name.as_str(syntax), span.source_id.0),
                        (handle, symbol),
                    ));
                }
                Item::Machine(machine) if machine.boundary => {
                    subjects.push((
                        (machine.name.as_str(syntax), span.source_id.0),
                        (handle, symbol),
                    ));
                }
                Item::Conformance(conformance) => {
                    if let Some(alias) = &conformance.alias {
                        implementations.push((
                            (alias.as_str(syntax), alias.source_span().source_id.0),
                            (handle, symbol),
                        ));
                    }
                }
                Item::Const(_)
                | Item::Data(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_)
                | Item::Domain(_)
                | Item::Capability(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_) => {}
            }
        }
        subjects.sort_unstable_by_key(|&(key, _)| key);
        implementations.sort_unstable_by_key(|&(key, _)| key);
        Self {
            by_symbol,
            subjects,
            implementations,
        }
    }

    #[inline]
    pub(crate) fn item_in_scope(
        &self,
        symbol: SymbolId,
    ) -> Option<(syntax_trees::item::ItemHandle, source_text::SourceSpan)> {
        self.by_symbol
            .get(symbol.zero_based_index())
            .copied()
            .flatten()
    }

    pub(crate) fn unique_provider_item(
        &self,
        target: Option<source_text::SourceId>,
        name: &str,
        subject: bool,
    ) -> Option<(syntax_trees::item::ItemHandle, SymbolId)> {
        let table = if subject {
            &self.subjects
        } else {
            &self.implementations
        };
        let mut found = None;
        if let Some(expected_source) = target {
            let target_key = (name, expected_source.0);
            let start = table.partition_point(|&(key, _)| key < target_key);
            for &(key, value) in &table[start..] {
                if key != target_key {
                    break;
                }
                if found.replace(value).is_some() {
                    return None;
                }
            }
        } else {
            let start = table.partition_point(|&((candidate_name, _), _)| candidate_name < name);
            for &((candidate_name, _), value) in &table[start..] {
                if candidate_name != name {
                    break;
                }
                if found.replace(value).is_some() {
                    return None;
                }
            }
        }
        found
    }
}

/// Find the root item handle and source span for `symbol` within `scope`.
pub(crate) fn item_in_scope(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    symbol: SymbolId,
) -> Option<(syntax_trees::item::ItemHandle, source_text::SourceSpan)> {
    for &handle in syntax.root_item_handles() {
        if resolved.item_symbol(dense_index, handle) != Some(symbol) {
            continue;
        }
        let span = match syntax.root_item(handle) {
            Item::Trait(definition) => definition.name.source_span(),
            Item::Conformance(conformance) => conformance.alias.as_ref().map_or_else(
                || conformance.trait_name.source_span(),
                |alias| alias.source_span(),
            ),
            Item::Machine(machine) => machine.name.source_span(),
            Item::Data(data) => data.name.source_span(),
            Item::Const(constant) => constant.declaration.name.source_span(),
            Item::TypeAlias(alias) => alias.name.source_span(),
            Item::Domain(domain) => domain.name.source_span(),
            Item::Capability(capability) => capability.name.source_span(),
            Item::Measure(_) | Item::Package(_) | Item::Use(_) => return None,
        };
        let file = sources.get(span.source_id)?;
        if sources.source_is_selected(span.source_id) && file.dependency_scope == scope {
            return Some((handle, span));
        }
    }
    None
}

/// Verifies that `provider` resolves to
/// a named conformance in `scope` (never a `data` declaration, and never a
/// `const` carrying static arguments) and returns its conformance item handle.
pub(super) fn validate_provider_for_slot_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    scope_index: Option<&ScopeItemIndex<'_>>,
    provider: &SideTableProviderSelectionIdentity,
    provider_is_applied: bool,
) -> Result<syntax_trees::item::ItemHandle, Diagnostic> {
    let resolved_item = match scope_index {
        Some(index) => index.item_in_scope(provider.symbol),
        None => item_in_scope(
            syntax,
            dense_index,
            resolved,
            sources,
            scope,
            provider.symbol,
        ),
    };
    let Some((handle, _)) = resolved_item else {
        return Err(Diagnostic::error(format!(
            "provider selection `{}` is outside the {:?} planning context",
            provider.path, scope
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    };
    // Only a named conformance is directly selectable here; `const` records
    // require prior compile-time evaluation (and reject static args), while
    // `data` declarations are never provider values.
    match syntax.root_item(handle) {
        Item::Conformance(conformance) if conformance.alias.is_some() => Ok(handle),
        Item::Const(_) => {
            if provider_is_applied {
                Err(
                    Diagnostic::error("a provider constant takes no static arguments")
                        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid),
                )
            } else {
                Ok(handle)
            }
        }
        _ => Err(Diagnostic::error(format!(
            "provider selection `{}` is not a static operation record from a named implementation; a data type is not a provider value",
            provider.path
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderNotNamedImplementation)),
    }
}
