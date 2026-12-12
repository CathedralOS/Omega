//! Select the exact contract source that discovery chose for a target entry.
//! This nominates source to check; package policy still admits its schema.

use crate::compile_product::source_targets::SourceTarget;
use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationEnvironment};
use crate::source_state::{FrozenTypedTrees, ProductSourceIdentity};
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;

#[derive(Debug, Clone)]
pub struct SelectedProgramEntryContractSource {
    owner: ProductSourceIdentity,
    application: TraitApplicationEnvironment,
}

impl SelectedProgramEntryContractSource {
    pub fn require_owner(&self, source: &Arc<FrozenTypedTrees>) -> Result<(), Diagnostic> {
        if !self.owner.is_for(source) {
            return Err(Diagnostic::error(
                "entry contract selection belongs to another frozen source owner",
            )
            .with_refusal_kind(DriverRefusalKind::EntryContractInvalid));
        }
        Ok(())
    }
    pub fn application(&self) -> &TraitApplicationEnvironment {
        &self.application
    }
}

pub(crate) fn selected_program_entry_schema_symbol(
    typed: &crate::source_state::TypedTrees,
    profile: &SourceTarget,
    boundary_schema: Option<&str>,
) -> Option<symbols::SymbolHandle> {
    let contract = profile.entry_contract.as_ref()?;
    let default_schema = boundary_schema.or(profile.boundary_schema)?;
    let sources = typed.symbols.source_map()?;
    let mut matches = sources.selected_files().filter(|file| contract.owns(file));
    let (Some(file), None) = (matches.next(), matches.next()) else {
        return None;
    };
    let mut declarations = typed.traits().iter().filter(|declaration| {
        if !declaration.is_boundary
            || !typed
                .symbols
                .symbol_source_span(declaration.symbol)
                .is_some_and(|span| span.source_id == file.source_id)
        {
            return false;
        }
        let path = typed.trait_declaration_path(declaration);
        let parent = typed.symbols.get(declaration.symbol).parent;
        path == default_schema
            && parent.is_valid()
            && matches!(
                typed.symbols.get(parent).kind,
                symbols::SymbolKind::Root | symbols::SymbolKind::Module
            )
    });
    let (Some(schema), None) = (declarations.next(), declarations.next()) else {
        return None;
    };
    Some(schema.symbol)
}

pub fn select_program_entry_contract(
    typed: &Arc<FrozenTypedTrees>,
    profile: &SourceTarget,
    boundary_schema: Option<&str>,
) -> Result<SelectedProgramEntryContractSource, Vec<Diagnostic>> {
    let refuse = |reason: String| {
        vec![Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::EntryContractInvalid)]
    };
    let contract = profile.entry_contract.as_ref().ok_or_else(|| {
        refuse(format!(
            "target `{}` has no physical entry contract",
            profile.name,
        ))
    })?;
    let default_schema = boundary_schema
        .or(profile.boundary_schema)
        .ok_or_else(|| refuse("selected target entry has no boundary schema".into()))?;
    let sources = typed
        .symbols
        .source_map()
        .ok_or_else(|| refuse("entry contract selection has no source inventory".into()))?;
    let mut matches = sources.selected_files().filter(|file| contract.owns(file));
    let (Some(file), None) = (matches.next(), matches.next()) else {
        return Err(refuse(format!(
            "target `{}` entry contract does not have one exact selected source occurrence",
            profile.name
        )));
    };
    let mut declarations = typed.traits().iter().filter(|declaration| {
        if !declaration.is_boundary
            || !typed
                .symbols
                .symbol_source_span(declaration.symbol)
                .is_some_and(|span| span.source_id == file.source_id)
        {
            return false;
        }
        let path = typed.trait_declaration_path(declaration);
        let parent = typed.symbols.get(declaration.symbol).parent;
        path == default_schema
            && parent.is_valid()
            && matches!(
                typed.symbols.get(parent).kind,
                symbols::SymbolKind::Root | symbols::SymbolKind::Module
            )
    });
    let (Some(schema), None) = (declarations.next(), declarations.next()) else {
        return Err(refuse(
            "selected entry contract source does not declare one exact boundary schema".into(),
        ));
    };
    let application = AppliedTraitScope::abstract_scope(schema);
    let environment = application.environment();
    Ok(SelectedProgramEntryContractSource {
        owner: ProductSourceIdentity::new(typed),
        application: environment,
    })
}

fn physical_entry_contract(
    profile: &SourceTarget,
) -> Result<&super::source_targets::SourceEntryContract, Vec<Diagnostic>> {
    profile.entry_contract.as_ref().ok_or_else(|| {
        vec![
            Diagnostic::error(format!(
                "selected target `{}` has no source physical entry contract",
                profile.name
            ))
            .with_refusal_kind(DriverRefusalKind::EntryContractInvalid),
        ]
    })
}

impl super::super::ProductSourceInputs<'_> {
    /// Admit the target's binding and installed contract before the shared source
    /// projects physical entry calls. Its semantic binding remains mandatory.
    pub(crate) fn deployment_entry(&self, target: &str) -> Result<(), Vec<Diagnostic>> {
        let profile = super::source_targets::target_named(self.targets, target)
            .map_err(|error| vec![error])?;
        let allow_private_callback_slots = !self.policy.native_exports.is_empty();
        let entry_slots = self
            .root_binding_requests
            .iter()
            .map(|row| row.slot.as_str())
            .filter(|slot| {
                !allow_private_callback_slots
                    || crate::compile_product::bindings::native_export_data::is_program_entry_slot(
                        slot,
                        self.targets,
                    )
            });
        let selected = selected_entry_slot(entry_slots, profile, self.targets)?;
        if selected.is_some() {
            physical_entry_contract(profile)?;
        }
        Ok(())
    }
}

/// Resolve the selected target entry schema inside its admitted contract
/// source without projecting unrelated boundary declarations, conformances, or
/// calling ABIs.
pub fn selected_program_entry_boundary(
    typed: &crate::source_state::TypedTrees,
    exact_sources: &[(source_text::SourceId, [u8; 32])],
    profile: &SourceTarget,
    boundary_schema: Option<&str>,
) -> Result<symbols::SymbolHandle, Vec<diagnostics::Diagnostic>> {
    use crate::source_state::service_declarations::{
        exact_identity, projection, provider_declarations::ProviderPlanningContext,
    };
    let failure = |message| {
        vec![Diagnostic::error(message).with_refusal_kind(DriverRefusalKind::EntryContractInvalid)]
    };
    let context = ProviderPlanningContext::new(typed, source_provenance::DependencyScope::Product);
    let contract = physical_entry_contract(profile)?;
    let schema = boundary_schema
        .or(profile.boundary_schema)
        .ok_or_else(|| failure("selected target has no calling boundary schema"))?;
    let mut matching: Option<symbols::SymbolHandle> = None;
    for definition in typed
        .traits()
        .iter()
        .filter(|definition| definition.is_boundary && context.contains(definition.symbol))
    {
        if typed.trait_declaration_path(definition) != schema {
            continue;
        }
        let symbol = definition.symbol;
        let package = typed.symbols.symbol_package_identity(symbol);
        let owns = typed
            .symbols
            .symbol_provenance_source_span(symbol)
            .and_then(|span| typed.symbols.source_file(span))
            .is_some_and(|file| {
                contract.owns(file)
                    && package == file.package_identity
                    && (file.package_identity.is_some()
                        || exact_sources
                            .iter()
                            .any(|(source, _)| *source == file.source_id))
            });
        if !owns {
            continue;
        }
        exact_identity(typed, symbol, exact_sources).map_err(|error| vec![error])?;
        let projected = projection::from_typed(context, definition).map_err(|error| vec![error])?;
        projected
            .validate_correspondence()
            .map_err(|error| vec![error])?;
        if matching.replace(symbol).is_some() {
            return Err(failure(
                "selected entry source publishes competing target boundary declarations",
            ));
        }
    }
    matching.ok_or_else(|| {
        failure("selected entry source does not publish its exact target boundary schema")
    })
}

pub(in super::super) fn selected_program_entry(
    root_bindings: &[crate::RootBinding],
    selected_profile: &SourceTarget,
    targets: &[SourceTarget],
) -> Result<Option<usize>, Vec<Diagnostic>> {
    selected_entry_slot(
        root_bindings.iter().map(|row| row.slot.as_str()),
        selected_profile,
        targets,
    )
}

/// Find this deployment's exact row before projecting its calling contract.
/// Authored bindings remain in the shared source roster regardless of the result.
fn selected_entry_slot<'a>(
    slots: impl Iterator<Item = &'a str>,
    selected_profile: &SourceTarget,
    targets: &[SourceTarget],
) -> Result<Option<usize>, Vec<Diagnostic>> {
    let mut saw_any = false;
    let mut diagnostics = Vec::new();
    let mut first_match: Option<(usize, &'a str)> = None;
    let mut duplicate_slot_names: Vec<&'a str> = Vec::new();
    for (ordinal, binding) in slots.enumerate() {
        saw_any = true;
        let Some((profile, slot_name)) = binding.rsplit_once("::") else {
            diagnostics.push(
                Diagnostic::error(format!(
                    "root slot `{}` is not target-qualified; expected `target::ProgramEntry`",
                    binding
                ))
                .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid),
            );
            continue;
        };
        let profile = match crate::compile_product::source_targets::target_owner(targets, profile) {
            Ok(profile) => profile,
            Err(_) => {
                diagnostics.push(
                    Diagnostic::error(format!(
                        "root slot `{}` belongs to unknown target profile `{profile}`",
                        binding
                    ))
                    .with_refusal_kind(DriverRefusalKind::UnknownTargetProfile),
                );
                continue;
            }
        };
        if profile.entry_slot_named(slot_name).is_none() {
            diagnostics.push(
                Diagnostic::error(format!(
                    "target profile `{}` declares no required root slot `{}`",
                    profile.name, binding
                ))
                .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid),
            );
            continue;
        };
        if profile.name == selected_profile.name {
            match first_match {
                None => first_match = Some((ordinal, slot_name)),
                Some((_, first_name)) => {
                    if duplicate_slot_names.is_empty() {
                        duplicate_slot_names.push(first_name);
                    }
                    duplicate_slot_names.push(slot_name);
                }
            }
        }
    }
    if !saw_any {
        return Ok(None);
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }

    let slot = &selected_profile.entry;
    if !duplicate_slot_names.is_empty() {
        let distinct = duplicate_slot_names
            .iter()
            .any(|name| *name != duplicate_slot_names[0]);
        let message = if distinct {
            format!(
                "selected target `{}` binds mutually exclusive entry root slots ({})",
                selected_profile.name,
                duplicate_slot_names
                    .iter()
                    .map(|name| format!("`{}::{name}`", slot.owner))
                    .collect::<Vec<_>>()
                    .join(", "),
            )
        } else {
            format!(
                "selected target `{}` has more than one bound required root slot `{}::{}`",
                selected_profile.name, slot.owner, duplicate_slot_names[0]
            )
        };
        return Err(vec![
            Diagnostic::error(message).with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid),
        ]);
    }
    match first_match {
        Some((ordinal, _)) => Ok(Some(ordinal)),
        None => Err(vec![
            Diagnostic::error(format!(
                "selected target `{}` has no bound required root slot `{}::{}`",
                selected_profile.name, slot.owner, slot.slot_name
            ))
            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid),
        ]),
    }
}
