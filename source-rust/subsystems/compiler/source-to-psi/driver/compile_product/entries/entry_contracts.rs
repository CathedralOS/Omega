//! Select the exact contract source that discovery chose for a target entry.
//! This nominates source to check; package policy still admits its schema.

use crate::compile_product::source_targets::SourceTarget;
use crate::source_state::trait_definition::{AppliedTraitScope, TraitApplicationEnvironment};
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::{FrozenTypedTrees, ProductSourceIdentity};
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::{Item, ItemHandle};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Source-free entry contract boundary schema selected directly from frozen
/// `SyntaxTrees` + `ResolvedSideTable`, without `TypedTrees` or `FrozenTypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableEntryContractSchema {
    pub schema_item: ItemHandle,
    pub schema_symbol: SymbolId,
    pub source_id: source_text::SourceId,
    pub schema_name: String,
}

fn trait_name_matches_schema(trait_name: &str, expected_schema: &str) -> bool {
    trait_name == expected_schema
        || expected_schema
            .rsplit_once("::")
            .is_some_and(|(_, unqualified_name)| unqualified_name == trait_name)
}

pub(crate) fn find_entry_contract_schema_in_syntax(
    syntax: &SyntaxTrees,
    owned_source_id: source_text::SourceId,
    default_schema: &str,
) -> Option<ItemHandle> {
    let mut matching_handles = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter(|&handle| {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                return false;
            };
            definition.is_boundary
                && definition.name.source_span().source_id == owned_source_id
                && trait_name_matches_schema(definition.name.as_str(syntax), default_schema)
        });
    match (matching_handles.next(), matching_handles.next()) {
        (Some(schema_handle), None) => Some(schema_handle),
        _ => None,
    }
}

/// Resolve the selected target's entry boundary schema symbol directly from
/// frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap` without `TypedTrees`.
pub(crate) fn selected_program_entry_schema_symbol_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    profile: &SourceTarget,
    boundary_schema: Option<&str>,
) -> Option<SymbolId> {
    let contract = profile.entry_contract.as_ref()?;
    let default_schema = boundary_schema.or(profile.boundary_schema)?;
    let mut matching_files = sources.selected_files().filter(|file| contract.owns(file));
    let (Some(file), None) = (matching_files.next(), matching_files.next()) else {
        return None;
    };
    let schema_item = find_entry_contract_schema_in_syntax(syntax, file.source_id, default_schema)?;
    resolved.item_symbol(dense_index, schema_item)
}

/// Select the exact entry contract boundary schema directly from frozen
/// `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, without `TypedTrees`.
pub fn select_program_entry_contract_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    profile: &SourceTarget,
    boundary_schema: Option<&str>,
) -> Result<SideTableEntryContractSchema, Vec<Diagnostic>> {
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
    let mut matching_files = sources.selected_files().filter(|file| contract.owns(file));
    let (Some(file), None) = (matching_files.next(), matching_files.next()) else {
        return Err(refuse(format!(
            "target `{}` entry contract does not have one exact selected source occurrence",
            profile.name
        )));
    };
    let schema_item = find_entry_contract_schema_in_syntax(syntax, file.source_id, default_schema)
        .ok_or_else(|| {
            refuse(
                "selected entry contract source does not declare one exact boundary schema".into(),
            )
        })?;
    let schema_symbol = resolved
        .item_symbol(dense_index, schema_item)
        .ok_or_else(|| {
            refuse(
                "selected entry contract boundary schema has no Stage 02 symbol assignment".into(),
            )
        })?;
    let Item::Trait(definition) = syntax.root_item(schema_item) else {
        return Err(refuse(
            "selected entry contract item is not a boundary trait declaration".into(),
        ));
    };
    Ok(SideTableEntryContractSchema {
        schema_item,
        schema_symbol,
        source_id: file.source_id,
        schema_name: definition.name.as_str(syntax).to_owned(),
    })
}

#[derive(Debug, Clone)]
#[cfg(feature = "legacy-typed-trees")]
pub struct SelectedProgramEntryContractSource {
    owner: ProductSourceIdentity,
    application: TraitApplicationEnvironment,
}

#[cfg(feature = "legacy-typed-trees")]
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

#[cfg(feature = "legacy-typed-trees")]
fn find_entry_contract_schema<'program>(
    typed: &'program crate::source_state::TypedTrees,
    owned_source_id: source_text::SourceId,
    default_schema: &str,
) -> Option<&'program crate::source_state::trait_definition::TraitDefinition> {
    let mut declarations = typed.traits().iter().filter(|declaration| {
        if !declaration.is_boundary
            || !typed
                .symbols
                .symbol_source_span(declaration.symbol)
                .is_some_and(|span| span.source_id == owned_source_id)
        {
            return false;
        }
        let parent = typed.symbols.get(declaration.symbol).parent;
        if !parent.is_valid()
            || !matches!(
                typed.symbols.get(parent).kind,
                symbols::SymbolKind::Root | symbols::SymbolKind::Module
            )
        {
            return false;
        }
        typed.trait_declaration_path(declaration) == default_schema
    });
    match (declarations.next(), declarations.next()) {
        (Some(schema), None) => Some(schema),
        _ => None,
    }
}

#[cfg(feature = "legacy-typed-trees")]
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
    find_entry_contract_schema(typed, file.source_id, default_schema).map(|schema| schema.symbol)
}

#[cfg(feature = "legacy-typed-trees")]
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
    let schema =
        find_entry_contract_schema(typed, file.source_id, default_schema).ok_or_else(|| {
            refuse(
                "selected entry contract source does not declare one exact boundary schema".into(),
            )
        })?;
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
/// Side-table counterpart of `selected_program_entry_boundary`: selects the
/// unique product-scoped boundary trait [`SymbolId`] owned by `profile`'s
/// physical entry contract over frozen `SyntaxTrees` + `ResolvedSideTable` +
/// `SourceMap`, with zero `TypedTrees` dependency.
#[allow(dead_code)]
pub fn selected_program_entry_boundary_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    exact_sources: &[(source_text::SourceId, [u8; 32])],
    profile: &SourceTarget,
    boundary_schema: Option<&str>,
) -> Result<SymbolId, Vec<Diagnostic>> {
    let failure = |message: &str| {
        vec![Diagnostic::error(message).with_refusal_kind(DriverRefusalKind::EntryContractInvalid)]
    };
    let contract = physical_entry_contract(profile)?;
    let schema = boundary_schema
        .or(profile.boundary_schema)
        .ok_or_else(|| failure("selected target has no calling boundary schema"))?;
    let schema_leaf = schema.rsplit("::").next().unwrap_or(schema);
    let mut matching = Vec::new();
    for &handle in syntax.root_item_handles() {
        let Item::Trait(definition) = syntax.root_item(handle) else {
            continue;
        };
        if !definition.is_boundary || definition.name.as_str(syntax) != schema_leaf {
            continue;
        }
        let span = definition.name.source_span();
        let Some(file) = sources.get(span.source_id) else {
            continue;
        };
        if file.package_identity != contract.package_owner
            || file.dependency_scope != source_provenance::DependencyScope::Product
            || file.resolution_stratum != source_admission::SourceResolutionStratum::Base
        {
            continue;
        }
        if file.package_identity.is_none()
            && !exact_sources
                .iter()
                .any(|(source, _)| *source == file.source_id)
        {
            continue;
        }
        if !contract.owns(file) {
            continue;
        }
        if let Some(symbol) = resolved.item_symbol(dense_index, handle) {
            matching.push(symbol);
        }
    }
    match matching.as_slice() {
        [only] => Ok(*only),
        [] => Err(vec![
            Diagnostic::error(format!(
                "selected target `{}` requires boundary schema `{schema}` from its owning package",
                profile.name
            ))
            .with_refusal_kind(DriverRefusalKind::EntryContractInvalid),
        ]),
        _ => Err(vec![
            Diagnostic::error(format!(
                "selected target `{}` matched multiple boundary schemas named `{schema}`",
                profile.name
            ))
            .with_refusal_kind(DriverRefusalKind::EntryContractInvalid),
        ]),
    }
}

#[cfg(feature = "legacy-typed-trees")]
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
    let mut matching = Vec::new();
    for definition in typed
        .traits()
        .iter()
        .filter(|definition| definition.is_boundary && context.contains(definition.symbol))
    {
        let symbol = definition.symbol;
        let Some(file) = typed
            .symbols
            .symbol_provenance_source_span(symbol)
            .and_then(|span| typed.symbols.source_file(span))
        else {
            continue;
        };
        if file.package_identity != contract.package_owner
            || file.dependency_scope != source_provenance::DependencyScope::Product
            || file.resolution_stratum != source_admission::SourceResolutionStratum::Base
        {
            continue;
        }
        let package = typed.symbols.symbol_package_identity(symbol);
        if package != file.package_identity
            || (file.package_identity.is_none()
                && !exact_sources
                    .iter()
                    .any(|(source, _)| *source == file.source_id))
        {
            continue;
        }
        if typed.trait_declaration_path(definition) != schema || !contract.owns(file) {
            continue;
        }
        exact_identity(typed, symbol, exact_sources).map_err(|error| vec![error])?;
        let projected = projection::from_typed(context, definition).map_err(|error| vec![error])?;
        projected
            .validate_correspondence()
            .map_err(|error| vec![error])?;
        matching.push(symbol);
    }
    match matching.as_slice() {
        [symbol] => Ok(*symbol),
        [] => Err(failure(
            "selected entry source does not publish its exact target boundary schema",
        )),
        _ => Err(failure(
            "selected entry source publishes competing target boundary declarations",
        )),
    }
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
    let mut saw_any_slot = false;
    let mut diagnostics = Vec::new();
    let mut selected_ordinals = Vec::new();
    let mut selected_slot_names = Vec::new();
    for (ordinal, binding) in slots.enumerate() {
        saw_any_slot = true;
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
            selected_ordinals.push(ordinal);
            selected_slot_names.push(slot_name);
        }
    }
    if !saw_any_slot {
        return Ok(None);
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }

    let slot = &selected_profile.entry;
    match selected_ordinals.as_slice() {
        [ordinal] => Ok(Some(*ordinal)),
        [] => Err(vec![
            Diagnostic::error(format!(
                "selected target `{}` has no bound required root slot `{}::{}`",
                selected_profile.name, slot.owner, slot.slot_name
            ))
            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid),
        ]),
        _ => {
            let distinct = selected_slot_names
                .iter()
                .any(|name| *name != selected_slot_names[0]);
            let message = if distinct {
                format!(
                    "selected target `{}` binds mutually exclusive entry root slots ({})",
                    selected_profile.name,
                    selected_slot_names
                        .iter()
                        .map(|name| format!("`{}::{name}`", slot.owner))
                        .collect::<Vec<_>>()
                        .join(", "),
                )
            } else {
                format!(
                    "selected target `{}` has more than one bound required root slot `{}::{}`",
                    selected_profile.name, slot.owner, selected_slot_names[0]
                )
            };
            Err(vec![Diagnostic::error(message).with_refusal_kind(
                DriverRefusalKind::RootBindingSlotInvalid,
            )])
        }
    }
}

#[cfg(test)]
mod tests {
    use super::selected_entry_slot;
    use crate::compile_product::source_targets::{SourceEntrySlot, SourceTarget};
    use diagnostics::DriverRefusalKind;
    use semantic_vocabulary::{ProgramEntrySchema, ProgramEntrySourceContract};

    fn sample_target(
        name: &'static str,
        owner: &'static str,
        slot_name: &'static str,
        alternate_slot_name: Option<&'static str>,
    ) -> SourceTarget {
        let entry = ProgramEntrySourceContract {
            owner,
            slot_name,
            schema: ProgramEntrySchema::HostedApplication,
            semantic_arrival_requirement: "core::ProgramEntry::run",
            visible_parameters: &[],
        };
        let alternate_entries = alternate_slot_name
            .map(|alt_name| {
                vec![SourceEntrySlot {
                    entry: ProgramEntrySourceContract {
                        owner,
                        slot_name: alt_name,
                        schema: ProgramEntrySchema::HostedApplication,
                        semantic_arrival_requirement: "core::ProgramEntry::run",
                        visible_parameters: &[],
                    },
                    boundary_schema: None,
                }]
            })
            .unwrap_or_default();
        SourceTarget {
            name,
            entry,
            boundary_schema: None,
            alternate_entries,
            entry_contract: None,
            layout: None,
            address_model: None,
            cpu_feature_policies: None,
            numeric_support: language_core::float_operations::NumericTargetCapabilities {
                target: name,
                operations: Vec::new(),
            },
        }
    }

    #[test]
    fn selected_entry_slot_validates_selection_and_refusals() {
        let targets = vec![
            sample_target(
                "macos_arm64",
                "macos_arm64",
                "ProgramEntry",
                Some("GuiEntry"),
            ),
            sample_target("linux_x86_64", "linux_x86_64", "ProgramEntry", None),
        ];

        assert_eq!(
            selected_entry_slot(std::iter::empty(), &targets[0], &targets).unwrap(),
            None
        );

        let selected = selected_entry_slot(
            ["linux_x86_64::ProgramEntry", "macos_arm64::ProgramEntry"].into_iter(),
            &targets[0],
            &targets,
        )
        .unwrap();
        assert_eq!(selected, Some(1));

        let missing = selected_entry_slot(
            ["linux_x86_64::ProgramEntry"].into_iter(),
            &targets[0],
            &targets,
        )
        .unwrap_err();
        assert_eq!(
            missing[0].refusal_kind,
            Some(DriverRefusalKind::RootBindingSlotInvalid.into())
        );

        let unknown_owner = selected_entry_slot(
            ["unknown_target::ProgramEntry"].into_iter(),
            &targets[0],
            &targets,
        )
        .unwrap_err();
        assert_eq!(
            unknown_owner[0].refusal_kind,
            Some(DriverRefusalKind::UnknownTargetProfile.into())
        );

        let exclusive = selected_entry_slot(
            ["macos_arm64::ProgramEntry", "macos_arm64::GuiEntry"].into_iter(),
            &targets[0],
            &targets,
        )
        .unwrap_err();
        assert!(exclusive[0].message.contains("mutually exclusive"));

        let duplicate = selected_entry_slot(
            ["macos_arm64::ProgramEntry", "macos_arm64::ProgramEntry"].into_iter(),
            &targets[0],
            &targets,
        )
        .unwrap_err();
        assert!(duplicate[0].message.contains("more than one bound"));
    }

    #[test]
    fn select_program_entry_contract_from_side_tables_resolves_unique_boundary_schema() {
        use super::{
            select_program_entry_contract_from_side_tables,
            selected_program_entry_schema_symbol_from_side_tables,
        };
        use crate::compile_product::source_targets::SourceEntryContract;
        use std::path::PathBuf;
        use std::sync::Arc;

        let contract_source =
            "public boundary trait EntryBoundary {\n    machine run() reaches none;\n}\n";
        let installed_root = PathBuf::from("toolchain/targets");
        let relative_source = "entry.omg";
        let manifest_identity = "test_target";
        let digest = source_provenance::entry_contract_digest(
            manifest_identity,
            relative_source,
            contract_source.as_bytes(),
        );

        let mut sources = crate::source_inputs::SourceMap::from_files(Vec::new());
        let source_id = sources
            .add_with_metadata(
                installed_root.join(relative_source),
                contract_source.to_owned(),
                installed_root.clone(),
                None,
                source_admission::SourceOrigin::ToolchainContract,
            )
            .source_id;

        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        let lexed = source_lexer::lex_unit_reusing(contract_source, &mut scratch)
            .expect("lex contract source");
        source_parser::parse_with_origin(
            &mut syntax,
            source_id,
            Arc::from(contract_source),
            Some(true),
            &lexed,
        )
        .expect("parse contract source");

        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok(), "unexpected Stage 02 refusals");

        let mut target = sample_target("linux_x86_64", "linux_x86_64", "ProgramEntry", None);
        target.boundary_schema = Some("linux_x86_64::EntryBoundary");
        target.entry_contract = Some(SourceEntryContract {
            manifest_identity,
            relative_source,
            package_owner: None,
            installed_root,
            source_digest: digest,
        });

        let selected = select_program_entry_contract_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            &target,
            None,
        )
        .expect("unique boundary trait should be admitted");
        assert_eq!(selected.schema_name, "EntryBoundary");
        assert_eq!(selected.source_id, source_id);
        assert_eq!(
            selected_program_entry_schema_symbol_from_side_tables(
                &resolved.ast,
                &resolved.dense_index,
                &resolved.side_table,
                &sources,
                &target,
                None,
            ),
            Some(selected.schema_symbol)
        );

        let missing = select_program_entry_contract_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            &target,
            Some("linux_x86_64::MissingBoundary"),
        )
        .unwrap_err();
        assert_eq!(
            missing[0].refusal_kind,
            Some(DriverRefusalKind::EntryContractInvalid.into())
        );
    }

    #[test]
    fn selected_program_entry_boundary_from_side_tables_refuses_missing_schema() {
        let mut files = crate::source_inputs::SourceMap::default();
        let source_id = files
            .add_checked_instance(
                std::path::Path::new("product/main.omg").to_path_buf(),
                "public machine main() {}",
                "product".into(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed = crate::ParsedStageSources::parse(
            std::sync::Arc::new(files.clone()),
            vec![source_id],
            vec![],
        )
        .unwrap();
        let syntax = std::sync::Arc::unwrap_or_clone(parsed.syntax.trees);
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        let mut target = sample_target("linux_x86_64", "linux_x86_64", "ProgramEntry", None);
        target.entry_contract = Some(
            crate::compile_product::source_targets::SourceEntryContract {
                manifest_identity: "test_target",
                relative_source: "main.omg",
                package_owner: None,
                installed_root: std::path::PathBuf::from("product"),
                source_digest: [0u8; 32],
            },
        );
        let err = super::selected_program_entry_boundary_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            &[(source_id, [0u8; 32])],
            &target,
            Some("ProgramEntry"),
        )
        .expect_err("missing boundary schema must fail closed");
        assert!(
            err.iter()
                .any(|d| d.message.contains("requires boundary schema")),
            "{err:?}"
        );
    }
}
