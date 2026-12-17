//! Rejoin the provider declarations selected by Build to their exact source and closed operands.

mod record;
mod requests;
mod retained;
pub use record::{SideTableProviderSelection, SideTableProviderSelectionIdentity};
#[allow(unused_imports)]
pub(crate) use record::{
    collect_provider_request_constants_from_side_tables, resolve_provider_operand_in_scope,
};
#[cfg(feature = "legacy-typed-trees")]
#[allow(unused_imports)]
pub(crate) use record::{
    evaluate_computed_provider_constants, evaluate_provider_request_constants,
};
pub use retained::rejoin_provider_defaults_from_side_tables;
#[cfg(feature = "legacy-typed-trees")]
#[allow(unused_imports)]
pub(crate) use retained::{capture_provider_selection, rejoin_in_scope, rejoin_provider_defaults};
#[allow(unused_imports)]
pub(crate) use retained::{
    capture_provider_selection_from_side_tables, rejoin_in_scope_from_side_tables,
};
#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests;

#[cfg(feature = "legacy-typed-trees")]
#[allow(unused_imports)]
pub use crate::compile_product::provider_choices::retain_provider_defaults;
#[allow(unused_imports)]
pub use crate::compile_product::provider_choices::{
    SideTableTargetProviderDefaults, retain_provider_defaults_from_side_tables,
};
use crate::declaration_selection::BuildSelectionOrigin;
pub use crate::source_state::provider_declarations::ProviderPlanningContext;
use diagnostics::{Diagnostic, DriverRefusalKind};
#[cfg(feature = "legacy-typed-trees")]
use provider_choice_inputs::application_id;
#[cfg(feature = "legacy-typed-trees")]
pub use provider_choice_inputs::source_application;
pub use provider_choice_inputs::{
    ProviderApplicationId, ProviderOperatorFamilyCoordinate, ProviderOperatorFamilySelection,
    ProviderSelection, ProviderSelectionIdentity, ProviderSelectionSubject, TargetProviderDefaults,
};
#[cfg(feature = "legacy-typed-trees")]
pub use requests::collect_product_provider_selections;
pub use requests::collect_product_provider_selections_from_side_tables;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) use requests::collect_provider_records;
pub use semantic_vocabulary::source_selections::CompositionMode;
use semantic_vocabulary::source_selections::ProductTarget;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`ProviderOperatorFamilyCoordinate`] keyed by
/// Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableOperatorFamilyCoordinate {
    pub symbol: SymbolId,
    pub requirement_name: String,
    pub static_parameter_count: usize,
}

/// Side-table classification of an admitted provider selection subject.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SideTableProviderSubjectKind {
    BoundaryTrait,
    BoundaryRequirement,
    BoundaryOperatorFamily(Vec<SideTableOperatorFamilyCoordinate>),
}

/// Side-table counterpart of a fully formed [`ProviderSelection`], retaining
/// its validated subject classification and composition mode without
/// `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableFormedProviderSelection {
    pub selection: SideTableProviderSelection,
    pub subject_kind: SideTableProviderSubjectKind,
    pub composition_mode: CompositionMode,
}

/// Side-table counterpart of [`operator_family`]: collects every boundary
/// operator/token-requirement overload matching `slot` within `scope` and the
/// same package instance, refusing non-boundary or non-requirement members
/// fail-closed.
#[allow(dead_code)]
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
#[allow(dead_code, clippy::too_many_arguments)]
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
    let Some((slot_handle, _)) =
        record::item_in_scope(syntax, dense_index, resolved, sources, scope, slot.symbol)
    else {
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
    let Item::Conformance(conformance) = syntax.root_item(conformance_handle) else {
        return Err(Diagnostic::error(format!(
            "provider selection `{}` is not a static operation record from a named implementation; a data type is not a provider value",
            provider.path
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderNotNamedImplementation));
    };
    if provider_application_identity.is_none() && !conformance.type_parameters.is_empty() {
        return Err(Diagnostic::error(format!(
            "no product route yet: provider `{}` requires its complete static application",
            provider.path,
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderApplicationMismatch));
    }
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
            source_span,
        },
        subject_kind,
        composition_mode,
    })
}

pub(crate) fn identity(
    context: ProviderPlanningContext<'_>,
    symbol: symbols::SymbolHandle,
    authored_path: &str,
) -> ProviderSelectionIdentity {
    let symbols = &context.typed.symbols;
    ProviderSelectionIdentity {
        symbol,
        application: Default::default(),
        applied: false,
        application_identity: None,
        package: symbols.symbol_package_identity(symbol),
        canonical_path: symbols.display_path(symbol, "::"),
        authored_path: authored_path.to_owned(),
    }
}

/// Classifies the slot and checks the supported static declaration form.
/// Defaults, explicit Build choices and retained dependency choices share
/// this validation; a default's namespace grants no provider value.
#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn form(
    context: ProviderPlanningContext<'_>,
    slot: ProviderSelectionIdentity,
    provider: ProviderSelectionIdentity,
    origin: BuildSelectionOrigin,
    target: Option<ProductTarget>,
    composition_mode: CompositionMode,
) -> Result<ProviderSelection, Diagnostic> {
    use symbols::SymbolKind;
    let typed = context.typed;
    if !slot.symbol.is_valid() || !provider.symbol.is_valid() {
        return Err(Diagnostic::error(format!(
            "provider selection `{}` for `{}` does not resolve to declarations",
            provider.authored_path, slot.authored_path
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    }
    if !context.contains(slot.symbol) || !context.contains(provider.symbol) {
        return Err(Diagnostic::error(format!(
            "provider selection subject or provider is outside the {:?} planning context",
            context.scope
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    }
    let (provider, record_constants) = record::for_slot(context, &slot, provider)?;
    let slot_kind = typed.symbols.get(slot.symbol).kind;
    let slot_trait = if slot_kind == SymbolKind::Trait {
        typed.trait_definition_by_symbol(slot.symbol)
    } else {
        None
    };
    // A slot or provider with parameters is selected only as one
    // closed application of them, which its identity then states.
    if slot.application_identity.is_none()
        && slot_trait.is_some_and(|definition| !definition.type_parameters.is_empty())
    {
        return Err(Diagnostic::error(format!(
            "no product route yet: provider slot `{}` requires its complete static application",
            slot.authored_path,
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderApplicationMismatch));
    }
    let subject = if slot_trait.is_some_and(|definition| definition.is_boundary) {
        ProviderSelectionSubject::BoundaryTrait(slot)
    } else if slot_kind == SymbolKind::Machine
        && typed.machine(slot.symbol).is_some_and(|requirement| {
            requirement.spelling.is_none()
                && requirement.supply_mode
                    == source_declarations::MachineSupplyMode::TopLevelRequirement
        })
    {
        ProviderSelectionSubject::BoundaryRequirement(slot)
    } else if typed.boundary_token_requirement(slot.symbol).is_some()
        || slot_kind == SymbolKind::Operator
        || typed
            .machine_token_bindings()
            .iter()
            .any(|binding| binding.is_boundary && binding.symbol == slot.symbol)
    {
        ProviderSelectionSubject::BoundaryOperatorFamily(operator_family(context, slot)?)
    } else {
        return Err(Diagnostic::error(format!(
            "provider selection subject `{}` does not resolve to an exact boundary trait, top-level boundary requirement, or boundary-operator family",
            slot.authored_path
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
    };
    let implementation = typed.conformance_by_symbol(provider.symbol);
    if implementation.is_none() {
        return Err(Diagnostic::error(format!(
            "provider selection `{}` is not a static operation record from a named implementation; a data type is not a provider value",
            provider.authored_path
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderNotNamedImplementation));
    }
    if provider.application_identity.is_none()
        && implementation.is_some_and(|implementation| !implementation.type_parameters.is_empty())
    {
        return Err(Diagnostic::error(format!(
            "no product route yet: provider `{}` requires its complete static application",
            provider.authored_path,
        ))
        .with_refusal_kind(DriverRefusalKind::ProviderApplicationMismatch));
    }
    // A named implementation with lifetime parameters provides a
    // requirement its parent trait declares only when the parent's
    // lifetimes are spelled by the implementation's own.
    if let Some(implementation) =
        implementation.filter(|definition| definition.type_parameters.is_empty())
    {
        let root = typed.trait_definition_by_symbol(implementation.trait_symbol);
        let arguments = implementation.trait_lifetime_arguments.as_slice();
        let own = implementation.lifetime_parameters.len();
        let spelled = root.is_some_and(|root| {
            arguments.len() == root.lifetime_parameters.len()
                && arguments
                    .iter()
                    .all(|ordinal| usize::try_from(*ordinal).is_ok_and(|ordinal| ordinal < own))
        });
        if !spelled {
            if let Some(row) = implementation.rows.first() {
                return Err(Diagnostic::error(format!(
                    "named provider `{}` requires an unsupported inherited declaring-trait lifetime application for `{}`; the exact parent substitution is not retained",
                    provider.authored_path, row.requirement_name,
                ))
                .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
            }
        } else {
            for row in &implementation.rows {
                let direct = root.is_some_and(|root| root.symbol == row.declaring_trait);
                if direct {
                    continue;
                }
                let inherited_without_lifetimes = typed
                    .trait_definition_by_symbol(row.declaring_trait)
                    .is_some_and(|declaring| declaring.lifetime_parameters.is_empty());
                if !inherited_without_lifetimes {
                    return Err(Diagnostic::error(format!(
                        "named provider `{}` requires an unsupported inherited declaring-trait lifetime application for `{}`; the exact parent substitution is not retained",
                        provider.authored_path, row.requirement_name,
                    ))
                    .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
                }
            }
        }
    }
    Ok(ProviderSelection {
        target,
        subject,
        provider_type: provider,
        record_constants,
        composition_mode,
        origin,
    })
}

/// One visible representative selects the complete family in that package and
/// Product instance. A particular choice cannot omit an overload.
fn operator_family(
    context: ProviderPlanningContext<'_>,
    slot: ProviderSelectionIdentity,
) -> Result<ProviderOperatorFamilySelection, Diagnostic> {
    let typed = context.typed;
    let symbols = &typed.symbols;
    if let Some((owner, selected)) = typed.boundary_token_requirement(slot.symbol) {
        let path = symbols.display_path(selected.symbol, "::");
        let coordinates = typed
            .trait_machine_signatures(owner)
            .iter()
            .filter(|member| member.name == selected.name && member.spelling.is_some())
            .map(|member| ProviderOperatorFamilyCoordinate {
                symbol: member.symbol,
                requirement_identity: typed.trait_requirement_callable_identity_text(owner, member),
                static_parameter_count: member.lifetime_parameters.len()
                    + typed.state_signature_type_parameters(member).len(),
            })
            .collect();
        return ProviderOperatorFamilySelection::new(
            slot.package,
            path,
            slot.authored_path,
            coordinates,
        )
        .map_err(|reason| {
            Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid)
        });
    }
    let representative = crate::source_state::operator::declaration_by_symbol(typed, slot.symbol)
        .ok_or_else(|| {
        Diagnostic::error("selected operator has no authored declaration")
            .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid)
    })?;
    let path = typed.operator_path_string(representative.name);
    let mut coordinates = Vec::new();
    for operator in typed.all_operators().chain(typed.machine_token_bindings()) {
        let member = operator.symbol;
        if !operator.is_boundary
            || !context.contains(member)
            || symbols.symbol_package_identity(member) != slot.package
            || !symbols.same_symbol_source_package(member, slot.symbol)
            || typed.operator_path_string(operator.name) != path
        {
            continue;
        }
        if typed.machine(member).is_some_and(|machine| {
            machine.supply_mode != source_declarations::MachineSupplyMode::TopLevelRequirement
        }) {
            return Err(Diagnostic::error(format!(
                "boundary-operator family `{path}` contains a token machine without requirement supply",
            ))
            .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
        }
        let coordinate = typed.boundary_operator_requirement_callable_identity(operator);
        if !coordinate.is_valid() {
            return Err(Diagnostic::error(format!(
                "boundary-operator family `{path}` has a coordinate without a complete callable identity",
            ))
            .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid));
        }
        coordinates.push(ProviderOperatorFamilyCoordinate {
            symbol: member,
            requirement_identity: typed.callable_identity_text(coordinate),
            static_parameter_count: operator.lifetime_parameters.len()
                + typed.operator_type_parameters(operator).len(),
        });
    }
    ProviderOperatorFamilySelection::new(slot.package, path, slot.authored_path, coordinates)
        .map_err(|reason| {
            Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid)
        })
}
