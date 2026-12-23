// We rejoin Build-selected provider slots and named conformances to their exact
// frozen `SyntaxTrees` declarations and Stage 02 `SymbolId`s. `record` handles
// scope-bounded operand lookup and verifies that the provider is a named
// conformance (never a `data` type or an unevaluated `const`);
// `form_provider_selection_from_side_tables` classifies each slot as a
// `BoundaryTrait`, `BoundaryRequirement`, or `BoundaryOperatorFamily` (via
// `operator_family_from_side_tables`), requires complete static applications
// for generic traits and conformances, and verifies that non-generic
// conformances spell all trait lifetime arguments from their own lifetime
// parameters. `requests` and `retained` handle Build request collection and
// cross-package capture/rejoining.

// Scope boundary: this module validates declaration identity, slot
// classification, and static application presence only. Conformance body
// satisfaction and native ABI provider planning happen downstream.

mod record;
mod requests;
mod retained;
pub(crate) use record::ScopeItemIndex;
pub use record::{SideTableProviderSelection, SideTableProviderSelectionIdentity};
pub use retained::rejoin_provider_defaults_from_side_tables;
pub(crate) use retained::{
    capture_provider_selection_from_side_tables,
    capture_provider_selection_from_side_tables_indexed, rejoin_in_scope_from_side_tables,
};

use diagnostics::{Diagnostic, DriverRefusalKind};
pub use provider_choice_inputs::{
    ProviderApplicationId, ProviderOperatorFamilyCoordinate, ProviderOperatorFamilySelection,
    ProviderSelection, ProviderSelectionIdentity, ProviderSelectionSubject,
};
pub use requests::collect_product_provider_selections_from_side_tables;
pub use semantic_vocabulary::source_selections::CompositionMode;
use semantic_vocabulary::source_selections::ProductTarget;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`ProviderOperatorFamilyCoordinate`] keyed by
/// Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableOperatorFamilyCoordinate {
    pub symbol: SymbolId, // Stage 02 symbol of one bodyless boundary operator overload.
    pub requirement_name: String, // Shared operator name across the family.
    pub static_parameter_count: usize, // Combined lifetime + type parameter count of this overload.
}

/// Side-table classification of an admitted provider selection subject.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SideTableProviderSubjectKind {
    BoundaryTrait,       // `boundary trait` declaration.
    BoundaryRequirement, // Single bodyless top-level machine requirement.
    BoundaryOperatorFamily(Vec<SideTableOperatorFamilyCoordinate>), // Same-package family of bodyless boundary operator overloads.
}

/// Side-table counterpart of a fully formed [`ProviderSelection`], retaining
/// its validated subject classification and composition mode without
/// `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableFormedProviderSelection {
    pub selection: SideTableProviderSelection, // Validated subject/provider symbol pair and target.
    pub subject_kind: SideTableProviderSubjectKind, // Classification of `selection.subject`.
    pub composition_mode: CompositionMode,     // Selected composition mode (`Fused`, etc.).
}

/// Side-table counterpart of [`operator_family`]: collects every boundary
/// operator/token-requirement overload matching `slot` within `scope` and the
/// same package instance, refusing non-boundary or non-requirement members
/// fail-closed.
pub(crate) fn operator_family_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    slot: &SideTableProviderSelectionIdentity,
) -> Result<Vec<SideTableOperatorFamilyCoordinate>, Diagnostic> {
    let Some((rep_handle, rep_span)) =
        record::item_in_scope(syntax, dense_index, resolved, sources, scope, slot.symbol)
    else {
        return Err(Diagnostic::error(format!(
            "selected operator `{}` is outside the {:?} planning context",
            slot.path, scope
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    };
    let Item::Machine(rep_machine) = syntax.root_item(rep_handle) else {
        return Err(
            Diagnostic::error("selected operator has no authored declaration")
                .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid),
        );
    };
    if !rep_machine.boundary || rep_machine.spelling.is_none() {
        return Err(Diagnostic::error(format!(
            "selected operator `{}` is not a boundary operator declaration",
            slot.path
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    }
    let rep_package = sources
        .get(rep_span.source_id)
        .and_then(|file| file.package_identity);
    let rep_name = rep_machine.name.as_str(syntax);
    let mut coordinates = Vec::new();
    for &handle in syntax.root_item_handles() {
        let Item::Machine(machine) = syntax.root_item(handle) else {
            continue;
        };
        if !machine.boundary
            || machine.spelling.is_none()
            || machine.name.as_str(syntax) != rep_name
        {
            continue;
        }
        let span = machine.name.source_span();
        let Some(file) = sources.get(span.source_id) else {
            continue;
        };
        if !sources.source_is_selected(span.source_id)
            || file.dependency_scope != scope
            || file.package_identity != rep_package
        {
            continue;
        }
        if !machine.bodyless {
            return Err(Diagnostic::error(format!(
                "boundary-operator family `{rep_name}` contains a token machine without requirement supply"
            ))
            .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
        }
        let Some(member_symbol) = resolved.item_symbol(dense_index, handle) else {
            continue;
        };
        coordinates.push(SideTableOperatorFamilyCoordinate {
            symbol: member_symbol,
            requirement_name: rep_name.to_owned(),
            static_parameter_count: machine.lifetime_parameters.len()
                + machine.type_parameters.len(),
        });
    }
    if coordinates.is_empty() {
        return Err(Diagnostic::error(format!(
            "boundary-operator family `{rep_name}` has no admitted coordinates"
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    }
    Ok(coordinates)
}

/// Side-table counterpart of [`form`]: classifies the boundary slot, verifies
/// the provider is a named conformance in `scope`, enforces generic static
/// application requirements, and checks non-generic conformance lifetime
/// spelling directly over frozen `SyntaxTrees` + `ResolvedSideTable` +
/// `SourceMap`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn form_provider_selection_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    slot: SideTableProviderSelectionIdentity,
    slot_application_identity: Option<&str>,
    provider: SideTableProviderSelectionIdentity,
    provider_application_identity: Option<&str>,
    target: Option<ProductTarget>,
    composition_mode: CompositionMode,
    source_span: source_text::SourceSpan,
) -> Result<SideTableFormedProviderSelection, Diagnostic> {
    form_provider_selection_from_side_tables_indexed(
        syntax,
        dense_index,
        resolved,
        sources,
        scope,
        None,
        slot,
        slot_application_identity,
        provider,
        provider_application_identity,
        target,
        composition_mode,
        source_span,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn form_provider_selection_from_side_tables_indexed(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    scope_index: Option<&ScopeItemIndex<'_>>,
    slot: SideTableProviderSelectionIdentity,
    slot_application_identity: Option<&str>,
    provider: SideTableProviderSelectionIdentity,
    provider_application_identity: Option<&str>,
    target: Option<ProductTarget>,
    composition_mode: CompositionMode,
    source_span: source_text::SourceSpan,
) -> Result<SideTableFormedProviderSelection, Diagnostic> {
    let slot_item = match scope_index {
        Some(index) => index.item_in_scope(slot.symbol),
        None => record::item_in_scope(syntax, dense_index, resolved, sources, scope, slot.symbol),
    };
    let Some((slot_handle, _)) = slot_item else {
        return Err(Diagnostic::error(format!(
            "provider selection subject `{}` is outside the {:?} planning context",
            slot.path, scope
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    };
    let conformance_handle = record::validate_provider_for_slot_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        scope,
        scope_index,
        &provider,
        provider_application_identity.is_some(),
    )?;
    let subject_kind = match syntax.root_item(slot_handle) {
        Item::Trait(definition) if definition.is_boundary => {
            if slot_application_identity.is_none() && !definition.type_parameters.is_empty() {
                return Err(Diagnostic::error(format!(
                    "no product route yet: provider slot `{}` requires its complete static application",
                    slot.path,
                ))
                .with_refusal_kind(DriverRefusalKind::ProviderApplicationMismatch));
            }
            SideTableProviderSubjectKind::BoundaryTrait
        }
        Item::Machine(machine)
            if machine.spelling.is_none() && machine.bodyless && machine.boundary =>
        {
            SideTableProviderSubjectKind::BoundaryRequirement
        }
        Item::Machine(machine) if machine.spelling.is_none() && machine.bodyless => {
            SideTableProviderSubjectKind::BoundaryRequirement
        }
        Item::Machine(machine) if machine.boundary && machine.spelling.is_some() => {
            let coordinates = operator_family_from_side_tables(
                syntax,
                dense_index,
                resolved,
                sources,
                scope,
                &slot,
            )?;
            SideTableProviderSubjectKind::BoundaryOperatorFamily(coordinates)
        }
        _ => {
            return Err(Diagnostic::error(format!(
                "provider selection subject `{}` does not resolve to an exact boundary trait, top-level boundary requirement, or boundary-operator family",
                slot.path
            ))
            .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
        }
    };
    let conformance = match syntax.root_item(conformance_handle) {
        Item::Conformance(conformance) => conformance,
        Item::Const(_) => {
            return Ok(SideTableFormedProviderSelection {
                selection: SideTableProviderSelection {
                    subject: slot,
                    provider,
                    target,
                    composition_mode,
                    source_span,
                },
                subject_kind,
                composition_mode,
            });
        }
        _ => {
            return Err(Diagnostic::error(format!(
                "provider selection `{}` is not a static operation record from a named implementation; a data type is not a provider value",
                provider.path
            ))
            .with_refusal_kind(DriverRefusalKind::ProviderNotNamedImplementation));
        }
    };
    if provider_application_identity.is_none() && !conformance.type_parameters.is_empty() {
        return Err(Diagnostic::error(format!(
            "no product route yet: provider `{}` requires its complete static application",
            provider.path,
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderApplicationMismatch));
    }
    if let Some(selected) = slot_application_identity {
        let satisfied =
            crate::compile_product::package_selections::format_conformance_satisfied_application(
                syntax,
                dense_index,
                resolved,
                sources,
                scope,
                conformance,
                provider.symbol,
                provider.application_graph.as_deref(),
            );
        if satisfied.as_ref().is_none_or(|(declaration, application)| {
            *declaration != slot.symbol || application != selected
        }) {
            return Err(Diagnostic::error(format!(
                "provider `{}` does not satisfy the selected application of `{}`: it satisfies `{}` and the choice selects `{selected}`",
                provider.path,
                slot.path,
                satisfied.map_or_else(|| "no complete application".to_owned(), |(_, text)| text),
            ))
            .with_refusal_kind(DriverRefusalKind::ProviderApplicationMismatch));
        }
    }
    crate::compile_product::package_selections::validate_native_access_provider_arguments(
        syntax,
        dense_index,
        resolved,
        sources,
        conformance,
        provider.application_graph.as_deref(),
    )?;
    if conformance.type_parameters.is_empty() && !conformance.trait_lifetime_arguments.is_empty() {
        let own_lifetimes: Vec<&str> = conformance
            .lifetime_parameters
            .iter()
            .map(|lifetime| lifetime.as_str(syntax))
            .collect();
        let all_spelled = conformance
            .trait_lifetime_arguments
            .iter()
            .all(|argument| own_lifetimes.contains(&argument.as_str(syntax)));
        if !all_spelled {
            return Err(Diagnostic::error(format!(
                "named provider `{}` requires an unsupported inherited declaring-trait lifetime application; the exact parent substitution is not retained",
                provider.path,
            ))
            .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
        }
    }
    Ok(SideTableFormedProviderSelection {
        selection: SideTableProviderSelection {
            subject: slot,
            provider,
            target,
            composition_mode,
            source_span,
        },
        subject_kind,
        composition_mode,
    })
}
