//! Normalize executed Build provider policy while its exact source is present.
//! This chooses source records; their full contracts are still questions of the
//! ordinary lowered judgment. No native/ABI ProviderPlan is fabricated here.

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests;

mod authored_defaults;
#[allow(unused_imports)]
#[cfg(feature = "legacy-typed-trees")]
pub use authored_defaults::retain_provider_defaults;
pub use authored_defaults::{
    SideTableTargetProviderDefaults, retain_provider_defaults_from_side_tables,
};

use crate::compile_product::provider_declarations::SideTableProviderSelection;
use crate::source_state::provider_declarations::ProviderPlanningContext;
use crate::source_state::service_declarations::projection;
use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationEnvironment};
use crate::source_state::{FrozenTypedTrees, TypedTrees};
use checked_program_to_psi::{
    ProviderSupply, SupplyAuthority, SupplySelection, UnchosenSupply, choose_supply,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use provider_choice_inputs::{ProviderSelection, ProviderSelectionSubject, TargetProviderDefaults};
use std::sync::Arc;
use symbol_resolved_trees::side_table::SymbolId;
use symbols::SymbolHandle;

/// Side-table counterpart of [`PreparedProviderChoices`] keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct SideTablePreparedProviderChoices {
    pub selections: Vec<SideTableProviderSelection>,
    pub declaration_roots: Vec<SymbolId>,
}

/// Side-table provider-choice normalizer: selects target-matching explicit
/// providers and non-conflicting fallback defaults with fail-closed duplicate
/// slot refusal, completely decoupled from `TypedTrees`.
pub fn prepare_provider_choices_from_side_tables(
    explicit: &[SideTableProviderSelection],
    defaults: &[SideTableProviderSelection],
    target: Option<&str>,
) -> Result<SideTablePreparedProviderChoices, Vec<Diagnostic>> {
    let matches_target = |selection: &SideTableProviderSelection| {
        selection.target.is_none_or(|choice_target| {
            target.is_none_or(|name| choice_target.canonical_name() == name)
        })
    };
    let mut selections: Vec<SideTableProviderSelection> = Vec::new();
    let mut declaration_roots: Vec<SymbolId> = Vec::new();

    for selection in explicit.iter().filter(|choice| matches_target(choice)) {
        if let Some(existing) = selections
            .iter()
            .find(|existing| existing.subject.symbol == selection.subject.symbol)
        {
            if existing.provider.symbol != selection.provider.symbol {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    format!(
                        "provider slot `{}` has conflicting selections `{}` and `{}`",
                        selection.subject.path, existing.provider.path, selection.provider.path
                    ),
                ));
            }
            continue;
        }
        selections.push(selection.clone());
        for sym in [selection.subject.symbol, selection.provider.symbol] {
            if !declaration_roots.contains(&sym) {
                declaration_roots.push(sym);
            }
        }
    }
    for default_selection in defaults.iter().filter(|choice| matches_target(choice)) {
        if selections
            .iter()
            .any(|existing| existing.subject.symbol == default_selection.subject.symbol)
        {
            continue;
        }
        selections.push(default_selection.clone());
        for sym in [
            default_selection.subject.symbol,
            default_selection.provider.symbol,
        ] {
            if !declaration_roots.contains(&sym) {
                declaration_roots.push(sym);
            }
        }
    }
    Ok(SideTablePreparedProviderChoices {
        selections,
        declaration_roots,
    })
}

/// Side-table counterpart of [`prepare_export`]: validates supplier-exported
/// provider selections directly over Stage 02 [`SymbolId`]s, refusing targeted
/// exports and conflicting duplicate slot exports fail-closed.
#[allow(dead_code)]
pub fn prepare_export_from_side_tables(
    exports: &[SideTableProviderSelection],
) -> Result<SideTablePreparedProviderChoices, Vec<Diagnostic>> {
    let mut selections: Vec<SideTableProviderSelection> = Vec::with_capacity(exports.len());
    let mut declaration_roots: Vec<SymbolId> = Vec::new();
    for export in exports {
        if export.target.is_some() {
            return Err(diagnostic(
                DriverRefusalKind::ProviderSelectionInvalid,
                "a supplier export does not choose its receiver or target",
            ));
        }
        if let Some(existing) = selections
            .iter()
            .find(|existing| existing.subject.symbol == export.subject.symbol)
        {
            if existing.provider.symbol != export.provider.symbol {
                return Err(diagnostic(
                    DriverRefusalKind::ConflictingProviders,
                    format!(
                        "conflicting exported providers for slot `{}`: `{}` and `{}`",
                        export.subject.path, existing.provider.path, export.provider.path
                    ),
                ));
            }
            continue;
        }
        selections.push(export.clone());
        for sym in [export.subject.symbol, export.provider.symbol] {
            if !declaration_roots.contains(&sym) {
                declaration_roots.push(sym);
            }
        }
    }
    declaration_roots.sort_unstable();
    declaration_roots.dedup();
    Ok(SideTablePreparedProviderChoices {
        selections,
        declaration_roots,
    })
}

/// Side-table counterpart of [`prepare_with_source_defaults`]: normalizes
/// explicit Build overrides, dependency defaults, and authored source defaults
/// across all requested and declared targets directly over Stage 02
/// [`SymbolId`]s, failing closed on conflicting overrides or competing
/// defaults with [`DriverRefusalKind::ConflictingProviders`].
#[allow(dead_code)]
pub fn prepare_with_source_defaults_from_side_tables(
    targets: &[&str],
    overrides: &[SideTableProviderSelection],
    defaults: &[SideTableProviderSelection],
    source_defaults: &[SideTableTargetProviderDefaults],
) -> Result<SideTablePreparedProviderChoices, Vec<Diagnostic>> {
    let mut seen_targets = SeenTargetSet::default();
    let mut selections: Vec<SideTableProviderSelection> = Vec::new();
    let mut declaration_roots: Vec<SymbolId> = Vec::new();

    let source_default_targets = source_defaults
        .iter()
        .filter_map(|row| row.target.as_deref());
    let declared_targets = defaults
        .iter()
        .chain(overrides)
        .filter_map(|row| row.target.map(|target| target.canonical_name()))
        .chain(source_default_targets);

    for target in targets.iter().copied().chain(declared_targets) {
        if !seen_targets.insert(target) {
            continue;
        }
        let matches_target = |selection: &SideTableProviderSelection,
                              outer_target: Option<&str>|
         -> Result<bool, Vec<Diagnostic>> {
            let inner_target = selection.target.map(|choice| choice.canonical_name());
            if outer_target
                .zip(inner_target)
                .is_some_and(|(outer, inner)| outer != inner)
            {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    "provider default changed its exact source target",
                ));
            }
            Ok(outer_target
                .or(inner_target)
                .is_none_or(|selected| selected == target))
        };

        let mut target_overrides: Vec<&SideTableProviderSelection> = Vec::new();
        for selection in overrides {
            if !matches_target(selection, None)? {
                continue;
            }
            if let Some(existing) = target_overrides
                .iter()
                .find(|existing| existing.subject.symbol == selection.subject.symbol)
            {
                if existing.provider.symbol != selection.provider.symbol {
                    return Err(diagnostic(
                        DriverRefusalKind::ConflictingProviders,
                        format!(
                            "conflicting providers on target `{target}`: the Build declares `{}` and `{}`",
                            existing.provider.path, selection.provider.path
                        ),
                    ));
                }
                continue;
            }
            target_overrides.push(selection);
        }

        let mut target_defaults: Vec<&SideTableProviderSelection> = Vec::new();
        for wrapper in source_defaults {
            for selection in &wrapper.selections {
                if !matches_target(selection, wrapper.target.as_deref())? {
                    continue;
                }
                if target_overrides
                    .iter()
                    .any(|override_row| override_row.subject.symbol == selection.subject.symbol)
                {
                    continue;
                }
                if let Some(existing) = target_defaults
                    .iter()
                    .find(|existing| existing.subject.symbol == selection.subject.symbol)
                {
                    if existing.provider.symbol != selection.provider.symbol {
                        return Err(diagnostic(
                            DriverRefusalKind::ConflictingProviders,
                            format!(
                                "conflicting providers on target `{target}`: the target package declares `{}` and `{}`",
                                existing.provider.path, selection.provider.path
                            ),
                        ));
                    }
                    continue;
                }
                target_defaults.push(selection);
            }
        }
        for selection in defaults {
            if !matches_target(selection, None)? {
                continue;
            }
            if target_overrides
                .iter()
                .any(|override_row| override_row.subject.symbol == selection.subject.symbol)
            {
                continue;
            }
            if let Some(existing) = target_defaults
                .iter()
                .find(|existing| existing.subject.symbol == selection.subject.symbol)
            {
                if existing.provider.symbol != selection.provider.symbol {
                    return Err(diagnostic(
                        DriverRefusalKind::ConflictingProviders,
                        format!(
                            "conflicting providers on target `{target}`: the target package declares `{}` and `{}`",
                            existing.provider.path, selection.provider.path
                        ),
                    ));
                }
                continue;
            }
            target_defaults.push(selection);
        }

        for selection in target_overrides.into_iter().chain(target_defaults) {
            if !selections.contains(selection) {
                selections.push(selection.clone());
            }
            for sym in [selection.subject.symbol, selection.provider.symbol] {
                if !declaration_roots.contains(&sym) {
                    declaration_roots.push(sym);
                }
            }
        }
    }
    declaration_roots.sort_unstable();
    declaration_roots.dedup();
    Ok(SideTablePreparedProviderChoices {
        selections,
        declaration_roots,
    })
}

use lowered_source_publication::provider_selections::{
    ProviderSchemaInput, ProviderSelectionInput,
};

type Slot = ((u32, u32), Option<String>);
type Provider = ((u32, u32), Option<String>);

fn key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}
fn diagnostic(kind: DriverRefusalKind, reason: impl Into<String>) -> Vec<Diagnostic> {
    vec![Diagnostic::error(reason).with_refusal_kind(kind)]
}
#[cfg(feature = "legacy-typed-trees")]
fn application(
    typed: &TypedTrees,
    scope: &AppliedTraitScope<'_>,
) -> Result<String, Vec<Diagnostic>> {
    scope
        .portable_application_identity(typed)
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|identity| !identity.is_empty())
        .ok_or_else(|| {
            diagnostic(
                DriverRefusalKind::ProviderSelectionInvalid,
                "provider schema has no complete application identity",
            )
        })
}

/// Source-normalized choices and their exact declaration/calling dependencies.
/// These inputs must be bound to this same typed owner before judgment.
#[cfg(feature = "legacy-typed-trees")]
pub struct PreparedProviderChoices {
    pub selections: Vec<ProviderSelectionInput>,
    pub declaration_roots: Vec<SymbolHandle>,
    pub calling_applications: Vec<TraitApplicationEnvironment>,
}

/// A runtime-selected record and a Build-selected record need the same
/// signatures. Only schemas with a Calling policy have a calling plan.
#[cfg(feature = "legacy-typed-trees")]
pub(in super::super) fn include_calling_application(
    source: &FrozenTypedTrees,
    schema: &TraitApplicationEnvironment,
    applications: &mut Vec<TraitApplicationEnvironment>,
) -> Result<(), Vec<Diagnostic>> {
    let scope = schema.scope(source).ok_or_else(|| {
        diagnostic(
            DriverRefusalKind::ProviderSelectionInvalid,
            "provider schema scope became stale",
        )
    })?;
    if source
        .boundary_signatures()
        .calling()
        .requests()
        .any(|r| r.boundary == scope.declaration.symbol)
        && !applications.contains(schema)
    {
        applications.push(schema.clone());
    }
    Ok(())
}

/// A supplier names its implementation directly. No target precedence or
/// search through the other implementations of this requirement is involved.
#[cfg(feature = "legacy-typed-trees")]
pub(in super::super) fn prepare_export(
    typed: &TypedTrees,
    export: &ProviderSelection,
) -> Result<ProviderSelectionInput, Vec<Diagnostic>> {
    let ProviderSelectionSubject::BoundaryTrait(slot) = &export.subject else {
        return Err(diagnostic(
            DriverRefusalKind::ProviderSelectionInvalid,
            "a provider export requires a closed operation record",
        ));
    };
    let provider = &export.provider_type;
    let provider_application = provider
        .applied
        .then(|| provider_choice_inputs::source_application(provider.application));
    let root = if let Some(application) = provider_application {
        typed
            .product_operand_applications
            .get(application)
            .scope
            .scope(typed)
    } else {
        typed
            .conformance_by_symbol(provider.symbol)
            .and_then(|record| AppliedTraitScope::from_conformance(typed, record))
    }
    .ok_or_else(|| {
        diagnostic(
            DriverRefusalKind::ProviderSelectionInvalid,
            "exported provider has no closed satisfaction",
        )
    })?;
    let scope = root.declaring_scope(typed, slot.symbol).ok_or_else(|| {
        diagnostic(
            DriverRefusalKind::ProviderCoverageIncomplete,
            "exported provider does not satisfy the requested requirement",
        )
    })?;
    if let Some(expected) = &slot.application_identity
        && application(typed, &scope)? != *expected
    {
        return Err(diagnostic(
            DriverRefusalKind::ProviderApplicationMismatch,
            "exported provider satisfies a different requirement application",
        ));
    }
    Ok(ProviderSelectionInput {
        use_as: lowered_source_publication::provider_selections::ProviderUse::Export,
        schema: ProviderSchemaInput::BoundaryTrait(scope.environment()),
        provider: provider.symbol,
        provider_application,
    })
}

struct SourceCandidate {
    slot: Slot,
    provider_key: Provider,
    provider: SymbolHandle,
    scope: TraitApplicationEnvironment,
    target: String,
    complete: bool,
    boundary_receivers: Vec<String>,
}
fn shares_source_receiver(left: &[String], right: &[String]) -> bool {
    left.iter().any(|left_row| right.contains(left_row))
}

fn has_calling_policy(
    source: &FrozenTypedTrees,
    schema: &TraitApplicationEnvironment,
) -> Result<bool, Vec<Diagnostic>> {
    let scope = schema.scope(source).ok_or_else(|| {
        diagnostic(
            DriverRefusalKind::ProviderSelectionInvalid,
            "provider schema scope became stale",
        )
    })?;
    let scopes = projection::inherited_scopes(source, scope).map_err(|error| vec![error])?;
    Ok(scopes.iter().any(|inherited| {
        inherited.declaration.is_boundary
            && source
                .boundary_signatures()
                .calling()
                .requests()
                .any(|request| request.boundary == inherited.declaration.symbol)
    }))
}

enum SourceSubjectKind {
    Trait,
    OperatorFamily(Vec<SymbolHandle>),
    StandaloneRequirement(SymbolHandle),
}

struct SourceDeclaration<'a> {
    source: &'a ProviderSelection,
    kind: SourceSubjectKind,
    slot: (u32, u32),
    application: Option<String>,
    target: Option<String>,
    provider: Provider,
    provider_symbol: SymbolHandle,
}
fn expand_slots(slot: (u32, u32), application: Option<&str>, available: &[Slot]) -> Vec<Slot> {
    match application {
        Some(application) => vec![(slot, Some(application.to_owned()))],
        None => {
            let start = available.partition_point(|candidate| candidate.0 < slot);
            let end = available[start..].partition_point(|candidate| candidate.0 == slot) + start;
            if start == end {
                vec![(slot, None)]
            } else {
                available[start..end].to_vec()
            }
        }
    }
}

fn slot_matches_declaration(
    slot: (u32, u32),
    application: Option<&str>,
    available: &[Slot],
    target_slot: &Slot,
) -> bool {
    if slot != target_slot.0 {
        return false;
    }
    match (application, target_slot.1.as_deref()) {
        (Some(application), Some(target_application)) => application == target_application,
        (Some(_), None) => false,
        (None, None) => {
            let start = available.partition_point(|candidate| candidate.0 < slot);
            available
                .get(start)
                .is_none_or(|candidate| candidate.0 != slot)
        }
        (None, Some(_)) => available.binary_search(target_slot).is_ok(),
    }
}

impl SourceDeclaration<'_> {
    fn slots(&self, available: &[Slot]) -> Vec<Slot> {
        expand_slots(self.slot, self.application.as_deref(), available)
    }

    fn matches_slot(&self, available: &[Slot], target_slot: &Slot) -> bool {
        slot_matches_declaration(
            self.slot,
            self.application.as_deref(),
            available,
            target_slot,
        )
    }
}

#[cfg(feature = "legacy-typed-trees")]
fn validate_operand_application(
    typed: &TypedTrees,
    identity: &provider_choice_inputs::ProviderSelectionIdentity,
    role: crate::declaration_selection::ProductOperandRole,
) -> Result<(), Vec<Diagnostic>> {
    if identity.applied {
        if !typed
            .product_operand_applications
            .is_valid(provider_choice_inputs::source_application(
                identity.application,
            ))
        {
            return Err(diagnostic(
                DriverRefusalKind::ProviderSelectionInvalid,
                "provider policy lost its exact complete static application",
            ));
        }
        let retained =
            typed
                .product_operand_applications
                .get(provider_choice_inputs::source_application(
                    identity.application,
                ));
        let actual = typed
            .product_operand_application_identity(provider_choice_inputs::source_application(
                identity.application,
            ))
            .map_err(|reason| diagnostic(DriverRefusalKind::ProviderSelectionInvalid, reason))?;
        if retained.role != Some(role)
            || retained.declaration != identity.symbol
            || retained.argument.symbol != identity.symbol
            || actual.is_none()
            || actual != identity.application_identity
            || retained.scope.scope(typed).is_none()
        {
            return Err(diagnostic(
                DriverRefusalKind::ProviderSelectionInvalid,
                "provider policy changed its retained declaration or complete static application",
            ));
        }
    } else if identity.application.is_valid() || identity.application_identity.is_some() {
        return Err(diagnostic(
            DriverRefusalKind::ProviderSelectionInvalid,
            "bare provider policy retains conflicting application metadata",
        ));
    }
    Ok(())
}

#[cfg(feature = "legacy-typed-trees")]
fn declaration<'a>(
    typed: &TypedTrees,
    source: &'a ProviderSelection,
    retained_target: Option<&str>,
) -> Result<SourceDeclaration<'a>, Vec<Diagnostic>> {
    let authored_target = source.target.map(|target| target.canonical_name());
    if retained_target
        .zip(authored_target)
        .is_some_and(|(outer, inner)| outer != inner)
    {
        return Err(diagnostic(
            DriverRefusalKind::ProviderSelectionInvalid,
            "provider default changed its exact source target",
        ));
    }
    if !typed
        .symbols
        .symbols()
        .nodes()
        .is_valid(source.provider_type.symbol)
    {
        return Err(diagnostic(
            DriverRefusalKind::ProviderSelectionInvalid,
            "provider policy retains a missing or stale source declaration",
        ));
    }
    validate_operand_application(
        typed,
        &source.provider_type,
        crate::declaration_selection::ProductOperandRole::Provider,
    )?;
    let provider = typed.implementation_value_head(source.provider_type.symbol);
    if typed.conformance_by_symbol(provider).is_none() {
        return Err(diagnostic(
            DriverRefusalKind::ProviderNotNamedImplementation,
            "provider position is not a complete named implementation record",
        ));
    }
    let target = retained_target.or(authored_target).map(str::to_owned);
    let provider_key = (
        key(provider),
        source.provider_type.application_identity.clone(),
    );
    match &source.subject {
        ProviderSelectionSubject::BoundaryTrait(subject) => {
            if !typed.symbols.symbols().nodes().is_valid(subject.symbol) {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    "provider policy retains a missing or stale source declaration",
                ));
            }
            if !typed
                .trait_definition_by_symbol(subject.symbol)
                .is_some_and(|owner| owner.is_boundary)
            {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    "provider selection subject is not its exact boundary schema",
                ));
            }
            validate_operand_application(
                typed,
                subject,
                crate::declaration_selection::ProductOperandRole::BoundarySubject,
            )?;
            Ok(SourceDeclaration {
                source,
                kind: SourceSubjectKind::Trait,
                slot: key(subject.symbol),
                application: subject.application_identity.clone(),
                target,
                provider: provider_key,
                provider_symbol: provider,
            })
        }
        ProviderSelectionSubject::BoundaryRequirement(subject) => {
            if !typed.symbols.symbols().nodes().is_valid(subject.symbol) {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    "provider policy retains a missing or stale source declaration",
                ));
            }
            if !typed
                .machine_by_symbol(subject.symbol)
                .is_some_and(|machine| {
                    !machine.body_is_present
                        && machine.supply_mode
                            == source_declarations::MachineSupplyMode::TopLevelRequirement
                })
            {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    "source provider choice needs an admitted standalone boundary requirement",
                ));
            }
            validate_operand_application(
                typed,
                subject,
                crate::declaration_selection::ProductOperandRole::BoundarySubject,
            )?;
            let supply = crate::source_state::trait_definition::Supply {
                slot: subject.symbol,
                provider,
            };
            supply
                .realization(typed, subject.symbol)
                .map_err(|reason| {
                    diagnostic(
                        DriverRefusalKind::ProviderCoverageIncomplete,
                        format!(
                            "provider `{}` cannot cover boundary requirement `{}`: {reason}",
                            source.provider_type.authored_path, subject.authored_path,
                        ),
                    )
                })?;
            Ok(SourceDeclaration {
                source,
                kind: SourceSubjectKind::StandaloneRequirement(subject.symbol),
                slot: key(subject.symbol),
                application: subject.application_identity.clone(),
                target,
                provider: provider_key,
                provider_symbol: provider,
            })
        }
        ProviderSelectionSubject::BoundaryOperatorFamily(family) => {
            let Some(first) = family.coordinates().first() else {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    "boundary-operator family selection has no overload coordinates",
                ));
            };
            let mut coordinates = Vec::with_capacity(family.coordinates().len());
            for coordinate in family.coordinates() {
                if !typed.symbols.symbols().nodes().is_valid(coordinate.symbol)
                    || !(typed
                        .boundary_token_requirement(coordinate.symbol)
                        .is_some()
                        || crate::source_state::operator::declaration_by_symbol(
                            typed,
                            coordinate.symbol,
                        )
                        .is_some_and(|operator| operator.is_boundary))
                {
                    return Err(diagnostic(
                        DriverRefusalKind::ProviderSelectionInvalid,
                        "boundary-operator family retains a missing or non-boundary coordinate",
                    ));
                }
                let supply = crate::source_state::trait_definition::Supply {
                    slot: coordinate.symbol,
                    provider,
                };
                supply.realization(typed, coordinate.symbol).map_err(|reason| {
                    diagnostic(
                        DriverRefusalKind::ProviderCoverageIncomplete,
                        format!(
                            "provider `{}` cannot cover boundary-operator family `{}` at coordinate `{}`: {reason}",
                            source.provider_type.authored_path,
                            family.authored_path,
                            coordinate.requirement_identity,
                        ),
                    )
                })?;
                coordinates.push(coordinate.symbol);
            }
            Ok(SourceDeclaration {
                source,
                kind: SourceSubjectKind::OperatorFamily(coordinates),
                slot: key(first.symbol),
                application: Some(family.canonical_path.clone()),
                target,
                provider: provider_key,
                provider_symbol: provider,
            })
        }
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub fn prepare_with_source_defaults(
    source: &Arc<FrozenTypedTrees>,
    targets: &[&str],
    overrides: &[ProviderSelection],
    defaults: &[ProviderSelection],
    source_defaults: &[TargetProviderDefaults],
) -> Result<PreparedProviderChoices, Vec<Diagnostic>> {
    prepare_in_scope(
        source,
        targets,
        overrides,
        defaults,
        source_defaults,
        source_provenance::DependencyScope::Product,
    )
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn prepare_in_scope(
    source: &Arc<FrozenTypedTrees>,
    targets: &[&str],
    overrides: &[ProviderSelection],
    defaults: &[ProviderSelection],
    source_defaults: &[TargetProviderDefaults],
    scope: source_provenance::DependencyScope,
) -> Result<PreparedProviderChoices, Vec<Diagnostic>> {
    let typed: &TypedTrees = source;
    let context = ProviderPlanningContext::new(typed, scope);
    let defaults = source_defaults
        .iter()
        .flat_map(|wrapper| {
            wrapper
                .selections
                .iter()
                .map(move |selection| declaration(typed, selection, wrapper.target.as_deref()))
        })
        .chain(
            defaults
                .iter()
                .map(|selection| declaration(typed, selection, None)),
        )
        .collect::<Result<Vec<_>, _>>()?;
    let overrides = overrides
        .iter()
        .map(|row| declaration(typed, row, None))
        .collect::<Result<Vec<_>, _>>()?;
    let mut subjects = defaults
        .iter()
        .chain(&overrides)
        .filter(|row| matches!(row.kind, SourceSubjectKind::Trait))
        .map(|row| row.slot)
        .collect::<Vec<_>>();
    if subjects.len() > 1 {
        if !subjects.is_sorted() {
            subjects.sort_unstable();
        }
        subjects.dedup();
    }
    let mut providers = Vec::new();
    for provider in typed.conformances() {
        if !context.contains(provider.symbol)
            || !provider.type_parameters.is_empty()
            || !provider.lifetime_parameters.is_empty()
        {
            continue;
        }
        let scope = AppliedTraitScope::from_conformance(typed, provider).ok_or_else(|| {
            diagnostic(
                DriverRefusalKind::ProviderSelectionInvalid,
                "provider declaration has no complete source schema application",
            )
        })?;
        providers.push((provider, scope, None));
    }
    // A generic declaration has a candidate only for a tuple that a Build
    // actually selected. Keep the private arguments even when two different
    // providers satisfy the same public trait and target.
    let mut applied = Vec::new();
    for row in defaults.iter().chain(&overrides) {
        let identity = &row.source.provider_type;
        if !identity.applied || applied.contains(&row.provider) {
            continue;
        }
        let handle = provider_choice_inputs::source_application(identity.application);
        let selected = typed.product_operand_applications.get(handle);
        let provider = typed
            .conformance_by_symbol(identity.symbol)
            .filter(|provider| context.contains(provider.symbol))
            .ok_or_else(|| {
                diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    "selected provider lost its visible implementation",
                )
            })?;
        let scope = selected.scope.scope(typed).ok_or_else(|| {
            diagnostic(
                DriverRefusalKind::ProviderSelectionInvalid,
                "selected provider lost the trait application that it satisfies",
            )
        })?;
        applied.push(row.provider.clone());
        providers.push((provider, scope, identity.application_identity.clone()));
    }
    let mut candidates = Vec::new();
    let has_boundary_provider = providers
        .iter()
        .any(|(_, root, _)| root.declaration.is_boundary);
    let mut subject_schemas = Vec::new();
    if has_boundary_provider && !subjects.is_empty() {
        subject_schemas.reserve(subjects.len());
        for &subject in &subjects {
            let mut matches = typed
                .traits()
                .iter()
                .filter(|schema| key(schema.symbol) == subject);
            let Some(schema) = matches.next() else {
                continue;
            };
            if matches.next().is_some() {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    "provider policy has an ambiguous source schema declaration",
                ));
            }
            subject_schemas.push(schema);
        }
    }
    for (provider, root, provider_application) in providers {
        if !root.declaration.is_boundary {
            continue;
        }
        for &schema in &subject_schemas {
            let Some(scope) = root.declaring_scope(typed, schema.symbol) else {
                continue;
            };
            let projection = projection::from_typed_application(context, scope.clone())
                .map_err(|error| vec![error])?;
            projection
                .validate_correspondence()
                .map_err(|error| vec![error])?;
            let mut complete = true;
            for requirement in &projection.requirements {
                let mut rows = provider.rows.iter().filter(|row| {
                    row.declaring_trait == requirement.declaring_trait
                        && row.requirement == requirement.symbol
                });
                let row = match (rows.next(), rows.next()) {
                    (Some(row), None) => row,
                    _ => {
                        complete = false;
                        continue;
                    }
                };
                let machine = typed
                    .machine_by_symbol(row.realization_machine)
                    .ok_or_else(|| {
                        diagnostic(
                            DriverRefusalKind::ProviderSelectionInvalid,
                            "provider operation lost its exact realization declaration",
                        )
                    })?;
                let states = typed.machine_states(machine);
                if states.len() != 1 || states[0].symbol != row.realization_state {
                    return Err(diagnostic(
                        DriverRefusalKind::ProviderSelectionInvalid,
                        "provider operation lost its exact entry state",
                    ));
                }
            }
            let provider_symbol = typed.implementation_value_head(provider.symbol);
            let boundary_receivers = projection::inherited_scopes(typed, scope.clone())
                .map_err(|error| vec![error])?
                .into_iter()
                .filter(|inherited| inherited.declaration.is_boundary)
                .map(|inherited| application(typed, &inherited))
                .collect::<Result<Vec<_>, _>>()?;
            candidates.push(SourceCandidate {
                slot: (key(schema.symbol), Some(application(typed, &scope)?)),
                provider_key: (key(provider_symbol), provider_application.clone()),
                provider: provider_symbol,
                scope: scope.environment(),
                target: String::new(),
                complete,
                boundary_receivers,
            });
        }
    }
    let mut available = candidates
        .iter()
        .map(|row| row.slot.clone())
        .collect::<Vec<_>>();
    if available.len() > 1 {
        if !available.is_sorted() {
            available.sort_unstable();
        }
        available.dedup();
    }
    let mut selections = Vec::new();
    let mut roots = Vec::new();
    let mut applications = Vec::new();
    let mut seen_targets = SeenTargetSet::default();
    // A deployment runs only its requested targets. The source checker still
    // needs each provider application that the Build names for another target.
    let declared_targets = defaults
        .iter()
        .chain(&overrides)
        .filter_map(|row| row.target.as_deref());
    for target in targets.iter().copied().chain(declared_targets) {
        if !seen_targets.insert(target) {
            continue;
        }
        let applies = |row: &&SourceDeclaration<'_>| {
            row.target
                .as_deref()
                .is_none_or(|selected| selected == target)
        };
        let mut slots = defaults
            .iter()
            .chain(&overrides)
            .filter(applies)
            .flat_map(|row| row.slots(&available))
            .collect::<Vec<_>>();
        if slots.len() > 1 {
            if !slots.is_sorted() {
                slots.sort_unstable();
            }
            slots.dedup();
        }
        let mut selected_candidates = Vec::<usize>::new();
        for slot in slots {
            let declarations = defaults
                .iter()
                .map(|row| (SupplyAuthority::TargetDefault, row))
                .chain(overrides.iter().map(|row| (SupplyAuthority::Build, row)))
                .filter(|(_, row)| applies(row) && row.matches_slot(&available, &slot))
                .collect::<Vec<_>>();
            let supplies = declarations
                .iter()
                .map(|(authority, row)| ProviderSupply {
                    authority: *authority,
                    selection: SupplySelection::Checked(row.source.clone()),
                })
                .collect::<Vec<_>>();
            let selected = choose_supply(&supplies).map_err(|reason| match reason {
                UnchosenSupply::Unsupplied => diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    format!(
                        "source provider selection for {target}: explicit source slot has no provider supply"
                    ),
                ),
                // Name who made the competing choices and which providers they chose.
                UnchosenSupply::Competing(rows) => {
                    let declarer = match rows[0].authority {
                        SupplyAuthority::Build => "the Build",
                        SupplyAuthority::TargetDefault => "the target package",
                        SupplyAuthority::NativeBinding => "native binding suppliers",
                    };
                    let providers = rows
                        .iter()
                        .map(|row| row.description())
                        .collect::<Vec<_>>()
                        .join(" and ");
                    diagnostic(
                        DriverRefusalKind::ConflictingProviders,
                        format!(
                            "conflicting providers on target `{target}`: {declarer} declares {providers}"
                        ),
                    )
                }
            })?;
            let origin = declarations
                .iter()
                .zip(&supplies)
                .find_map(|((_, row), supply)| std::ptr::eq(supply, selected).then_some(*row))
                .ok_or_else(|| {
                    diagnostic(
                        DriverRefusalKind::ProviderSelectionInvalid,
                        "canonical provider supply lost its source declaration",
                    )
                })?;
            match &origin.kind {
                SourceSubjectKind::OperatorFamily(coordinates) => {
                    let provider_application = origin.source.provider_type.applied.then(|| {
                        provider_choice_inputs::source_application(
                            origin.source.provider_type.application,
                        )
                    });
                    for &coordinate in coordinates {
                        selections.push(ProviderSelectionInput {
                            use_as:
                                lowered_source_publication::provider_selections::ProviderUse::Selection {
                                    target: target.to_owned(),
                                    composition_mode: origin.source.composition_mode,
                                },
                            schema: ProviderSchemaInput::BoundaryOperator(coordinate),
                            provider: origin.provider_symbol,
                            provider_application,
                        });
                    }
                    if !origin.source.provider_type.applied {
                        roots.push(origin.provider_symbol);
                    }
                    continue;
                }
                SourceSubjectKind::StandaloneRequirement(requirement) => {
                    let provider_application = origin.source.provider_type.applied.then(|| {
                        provider_choice_inputs::source_application(
                            origin.source.provider_type.application,
                        )
                    });
                    selections.push(ProviderSelectionInput {
                        use_as:
                            lowered_source_publication::provider_selections::ProviderUse::Selection {
                                target: target.to_owned(),
                                composition_mode: origin.source.composition_mode,
                            },
                        schema: ProviderSchemaInput::BoundaryRequirement(*requirement),
                        provider: origin.provider_symbol,
                        provider_application,
                    });
                    if !origin.source.provider_type.applied {
                        roots.push(origin.provider_symbol);
                    }
                    continue;
                }
                SourceSubjectKind::Trait => {}
            }
            if available.binary_search(&slot).is_err() {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    format!("source provider selection for {target}: UnknownSlot"),
                ));
            }
            let mut matching = candidates.iter().enumerate().filter(|(_, candidate)| {
                candidate.slot == slot
                    && candidate.provider_key == origin.provider
                    && (candidate.target.is_empty() || candidate.target == target)
            });
            let (Some((index, candidate)), None) = (matching.next(), matching.next()) else {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderSelectionInvalid,
                    format!(
                        "source provider selection for {target} has no unique exact candidate for `{}`",
                        origin.source.provider_type.authored_path
                    ),
                ));
            };
            if !candidate.complete {
                return Err(diagnostic(
                    DriverRefusalKind::ProviderCoverageIncomplete,
                    "selected provider does not cover its complete source schema",
                ));
            }
            let mut candidate_has_calling_policy: Option<bool> = None;
            for &previous in &selected_candidates {
                let previous = &candidates[previous];
                if previous.slot != candidate.slot
                    && shares_source_receiver(
                        &previous.boundary_receivers,
                        &candidate.boundary_receivers,
                    )
                    && !has_calling_policy(source, &previous.scope)?
                {
                    let candidate_calling = match candidate_has_calling_policy {
                        Some(present) => present,
                        None => {
                            let present = has_calling_policy(source, &candidate.scope)?;
                            candidate_has_calling_policy = Some(present);
                            present
                        }
                    };
                    if !candidate_calling {
                        return Err(diagnostic(
                            DriverRefusalKind::ConflictingProviders,
                            format!(
                                "conflicting providers on target `{target}`: selected slots share an inherited boundary receiver under the default calling convention",
                            ),
                        ));
                    }
                }
            }
            selected_candidates.push(index);
            selections.push(ProviderSelectionInput {
                use_as: lowered_source_publication::provider_selections::ProviderUse::Selection {
                    target: target.to_owned(),
                    composition_mode: origin.source.composition_mode,
                },
                schema: ProviderSchemaInput::BoundaryTrait(candidate.scope.clone()),
                provider: candidate.provider,
                provider_application: origin.source.provider_type.applied.then(|| {
                    provider_choice_inputs::source_application(
                        origin.source.provider_type.application,
                    )
                }),
            });
            if !origin.source.provider_type.applied {
                roots.push(candidate.provider);
            }
            include_calling_application(source, &candidate.scope, &mut applications)?;
        }
    }
    if roots.len() > 1 {
        if !roots.is_sorted_by_key(|symbol| key(*symbol)) {
            roots.sort_unstable_by_key(|symbol| key(*symbol));
        }
        roots.dedup();
    }
    Ok(PreparedProviderChoices {
        selections,
        declaration_roots: roots,
        calling_applications: applications,
    })
}

const SEEN_TARGET_INLINE_LIMIT: usize = 16;

fn target_name_hash(target_name: &str) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, target_name)
}

#[derive(Default)]
struct SeenTargetSet<'a> {
    entries: Vec<&'a str>,
    slots: Option<Box<[Option<usize>]>>,
}

impl<'a> SeenTargetSet<'a> {
    fn contains(&self, target_name: &str) -> bool {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.contains(&target_name);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (target_name_hash(target_name) as usize) & slot_mask;
        while let Some(entry_index) = slots[slot_position] {
            if self.entries[entry_index] == target_name {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
        false
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, target_name) in self.entries.iter().copied().enumerate() {
            let mut slot_position = (target_name_hash(target_name) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn insert(&mut self, target_name: &'a str) -> bool {
        if self.contains(target_name) {
            return false;
        }
        let entry_index = self.entries.len();
        self.entries.push(target_name);
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (target_name_hash(target_name) as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > SEEN_TARGET_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
        true
    }
}

#[cfg(test)]
mod slot_matching_tests {
    use super::{
        SeenTargetSet, Slot, expand_slots, shares_source_receiver, slot_matches_declaration,
    };

    #[test]
    fn matches_slot_agrees_with_slots_contains_for_applied_and_bare_declarations() {
        let mut available: Vec<Slot> = vec![
            ((1, 1), Some("AppA".to_owned())),
            ((1, 1), Some("AppB".to_owned())),
            ((3, 1), Some("AppC".to_owned())),
        ];
        available.sort();

        let declarations: [((u32, u32), Option<&str>); 3] =
            [((1, 1), None), ((2, 1), None), ((1, 1), Some("AppB"))];
        let probes: Vec<Slot> = vec![
            ((1, 1), None),
            ((1, 1), Some("AppA".to_owned())),
            ((1, 1), Some("AppB".to_owned())),
            ((1, 1), Some("AppZ".to_owned())),
            ((2, 1), None),
            ((2, 1), Some("AppA".to_owned())),
            ((3, 1), Some("AppC".to_owned())),
        ];
        for (slot, application) in declarations {
            let expanded = expand_slots(slot, application, &available);
            for probe in &probes {
                assert_eq!(
                    slot_matches_declaration(slot, application, &available, probe),
                    expanded.contains(probe),
                    "mismatch for probe {probe:?}"
                );
            }
        }
        assert!(shares_source_receiver(
            &["RecvA".to_owned(), "RecvB".to_owned()],
            &["RecvB".to_owned()],
        ));
        assert!(!shares_source_receiver(
            &["RecvA".to_owned()],
            &["RecvC".to_owned()],
        ));

        let target_names: Vec<String> = (0..32).map(|step| format!("target-{step}")).collect();
        let mut seen = SeenTargetSet::default();
        for name in &target_names {
            assert!(seen.insert(name.as_str()));
            assert!(!seen.insert(name.as_str()));
        }
        assert!(seen.slots.is_some());
        for name in target_names.iter().rev() {
            assert!(!seen.insert(name.as_str()));
        }
    }
}
