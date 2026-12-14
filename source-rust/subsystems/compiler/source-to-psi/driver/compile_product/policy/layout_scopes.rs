use super::super::bindings::native_binding_declarations::NativeBindingSelection;
use super::super::entries::entry_contracts::selected_program_entry_schema_symbol;
use super::super::entries::source_targets::{SourceTarget, target_named, target_owner};
use super::super::providers::provider_settlement::ChosenDefaultLayout;
use crate::RootBinding;
use crate::compile_time_invocations::FixedLayoutTargetScope;
use diagnostics::{Diagnostic, DriverRefusalKind};
use provider_choice_inputs::ProviderSelection;
use typed_trees::source_state::TypedTrees;

/// The targets whose layouts this source prepares, each with the exact roots
/// whose storage it lays out: the entries bound for that target, the Build's
/// own provider selections for it, and the dependency defaults that target
/// chose (`chosen_defaults`). A default no target chose is never a root, so
/// an imported default cannot request geometry, or add its target, before a
/// target chooses it (wiki/spec/layouts/plans.md#layout-demand-and-validation).
/// `claimed` are the native bindings this compilation claims: each is a
/// layout root on its own target, because its requirement's signature is
/// read in full (`prepare_and_judge`) and a type there laid out by a policy
/// (`[CLayout<DarwinTimespec>; 2]`) has a layout only for the target the
/// binding names.
pub fn layout_target_scopes(
    typed: &TypedTrees,
    root_bindings: &[RootBinding],
    provider_selections: &[ProviderSelection],
    chosen_defaults: &[ChosenDefaultLayout],
    claimed: &[&NativeBindingSelection],
    targets: &[SourceTarget],
    checked_targets: &[&str],
) -> Result<Vec<FixedLayoutTargetScope>, Vec<Diagnostic>> {
    // Fill each scope as its roots are resolved. The same target can be
    // requested by several kinds of root, in first-demand order.
    let mut scopes = Vec::with_capacity(targets.len());
    for binding in root_bindings {
        let (owner, _) = binding.slot.rsplit_once("::").ok_or_else(|| {
            vec![
                Diagnostic::error("fixed representation scope has an invalid Build root slot")
                    .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid),
            ]
        })?;
        let profile = target_owner(targets, owner).map_err(|error| vec![error])?;
        let scope = include_profile(&mut scopes, profile, checked_targets);
        include_entry(scope, binding.implementation_symbol);
        if scope.checks_subject {
            let boundary_schema = profile
                .entry_slot_for_binding(&binding.slot)
                .and_then(|slot| slot.boundary_schema);
            if let Some(schema) =
                selected_program_entry_schema_symbol(typed, profile, boundary_schema)
            {
                include_entry(scope, schema);
            }
        }
    }
    for choice in provider_selections {
        if let Some(target) = choice.target {
            let profile =
                target_named(targets, target.canonical_name()).map_err(|error| vec![error])?;
            include_profile(&mut scopes, profile, checked_targets);
        }
    }
    for chosen in chosen_defaults {
        let profile = target_named(targets, &chosen.target).map_err(|error| vec![error])?;
        include_profile(&mut scopes, profile, checked_targets);
    }
    for selection in claimed {
        let profile = target_named(targets, selection.target.canonical_name())
            .map_err(|error| vec![error])?;
        let scope = include_profile(&mut scopes, profile, checked_targets);
        include_entry(scope, selection.subject);
        include_entry(scope, selection.requirement);
    }
    if scopes.is_empty() {
        scopes.extend(
            targets
                .iter()
                .filter(|profile| profile.layout.is_some())
                .map(|profile| new_scope(profile, checked_targets)),
        );
    }
    for target in checked_targets {
        let profile = target_named(targets, target).map_err(|error| vec![error])?;
        include_profile(&mut scopes, profile, checked_targets);
    }
    // Untargeted Build choices apply to each selected profile, without
    // demanding a profile of their own. Only defaults are deduplicated.
    for scope in &mut scopes {
        let providers = &mut scope.provider_declarations;
        providers.extend(
            provider_selections
                .iter()
                .filter(|choice| {
                    choice
                        .target
                        .is_none_or(|target| target.canonical_name() == scope.target)
                })
                .cloned(),
        );
        for chosen in chosen_defaults {
            if chosen.target == scope.target && !providers.contains(&chosen.selection) {
                providers.push(chosen.selection.clone());
            }
        }
    }
    Ok(scopes)
}

fn include_entry(scope: &mut FixedLayoutTargetScope, symbol: symbols::SymbolHandle) {
    if !scope.entry_declarations.contains(&symbol) {
        scope.entry_declarations.push(symbol);
    }
}

fn new_scope(profile: &SourceTarget, checked_targets: &[&str]) -> FixedLayoutTargetScope {
    FixedLayoutTargetScope {
        target: profile.name.to_owned(),
        facts: profile.layout.clone(),
        checks_subject: checked_targets.contains(&profile.name),
        entry_declarations: Vec::new(),
        provider_declarations: Vec::new(),
    }
}

fn include_profile<'scopes>(
    scopes: &'scopes mut Vec<FixedLayoutTargetScope>,
    profile: &SourceTarget,
    checked_targets: &[&str],
) -> &'scopes mut FixedLayoutTargetScope {
    if let Some(index) = scopes.iter().position(|scope| scope.target == profile.name) {
        return &mut scopes[index];
    }
    scopes.push(new_scope(profile, checked_targets));
    scopes.last_mut().expect("just added the target scope")
}
