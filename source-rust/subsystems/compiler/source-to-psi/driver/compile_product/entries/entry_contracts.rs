// Selects and validates target entry contract boundary schemas and their physical arrival/calling-policy parents from side-tables.

use crate::compile_product::source_targets::SourceTarget;
use diagnostics::{Diagnostic, DriverRefusalKind};
use prepared_typed_trees_to_lowered_program::side_table_lowering::{
    PhysicalEntry, PhysicalEntryType, SideTableCallingPolicySpec, calling_policy_spec_for_trait,
};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::{Item, ItemHandle};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
use typed_trees::side_table::TypedSideTable;

/// Source-free entry contract boundary schema selected from frozen
/// `SyntaxTrees` and `ResolvedSideTable`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableEntryContractSchema {
    pub schema_item: ItemHandle,
    pub schema_symbol: SymbolId,
    pub source_id: source_text::SourceId,
    pub schema_name: Box<str>,
}

#[derive(Default)]
pub(crate) struct EntryParents {
    pub policy: Option<SideTableCallingPolicySpec>, // Unique `CallingPolicy` conformance declared in the entry contract's own source.
    pub arrival: Option<PhysicalEntry>, // Target-prefixed physical arrival requirement name, if declared.
    pub parameters: Vec<PhysicalEntryType>,
    pub result: Option<PhysicalEntryType>,
}

impl SideTableEntryContractSchema {
    /// Resolve the physical entry and calling policy from the exact parent
    /// references of the selected schema. Only the published label is textual.
    #[deny(clippy::wildcard_enum_match_arm)]
    pub(crate) fn parents(
        &self,
        syntax: &SyntaxTrees,
        dense: &DenseSyntaxIndex,
        resolved: &ResolvedSideTable,
        typed: &TypedSideTable,
        schema_path: &str,
        entry: semantic_vocabulary::ProgramEntrySourceContract,
    ) -> Result<EntryParents, &'static str> {
        use prepared_typed_trees_to_lowered_program::side_table_lowering::DeclaredBoundaryMethod;
        use syntax_trees::types::TypeReferenceNode;
        let Item::Trait(schema) = syntax.root_item(self.schema_item) else {
            return Err("selected entry schema is not a trait");
        };
        let mut parents = EntryParents::default();
        let policy = calling_policy_spec_for_trait(
            syntax,
            dense,
            resolved,
            self.schema_symbol.raw(),
            schema,
        )?;
        let policy_symbol = match policy {
            Some(spec) => Some((
                spec,
                SymbolId::new(spec.policy_conformance_symbol)
                    .ok_or("invalid entry calling policy")?,
            )),
            None => None,
        };
        let parent_refs = syntax
            .type_references
            .type_reference_handles(schema.parents);
        let mut needed_items: Vec<(SymbolId, Option<ItemHandle>)> =
            Vec::with_capacity(parent_refs.len() + usize::from(policy_symbol.is_some()));
        if let Some((_, symbol)) = policy_symbol {
            needed_items.push((symbol, None));
        }
        for &reference in parent_refs {
            if let Some(symbol) = resolved.type_symbol(dense, reference)
                && !needed_items.iter().any(|&(existing, _)| existing == symbol)
            {
                needed_items.push((symbol, None));
            }
        }
        let mut remaining = needed_items.len();
        if remaining > 0 {
            for &handle in syntax.root_item_handles() {
                if let Some(symbol) = resolved.item_symbol(dense, handle)
                    && let Some((_, slot)) = needed_items
                        .iter_mut()
                        .find(|(wanted, slot)| *wanted == symbol && slot.is_none())
                {
                    *slot = Some(handle);
                    remaining -= 1;
                    if remaining == 0 {
                        break;
                    }
                }
            }
        }
        let item_for = |symbol| {
            needed_items
                .iter()
                .find_map(|&(wanted, handle)| (wanted == symbol).then_some(handle)?)
                .map(|handle| syntax.root_item(handle))
        };
        if let Some((spec, policy)) = policy_symbol {
            let Some(Item::Conformance(conformance)) = item_for(policy) else {
                return Err("invalid entry calling policy");
            };
            if conformance.trait_name.source_span().source_id != self.source_id {
                return Err("entry calling policy belongs to another source");
            }
            parents.policy = Some(spec);
        }
        for &reference in parent_refs {
            let Some(symbol) = resolved.type_symbol(dense, reference) else {
                continue;
            };
            let Some(Item::Trait(parent)) = item_for(symbol) else {
                continue;
            };
            match syntax.type_references.type_reference(reference) {
                TypeReferenceNode::Named(_)
                    if parent.is_boundary
                        && parent.name.source_span().source_id == self.source_id =>
                {
                    let mut methods =
                        DeclaredBoundaryMethod::for_trait(syntax, symbol, parent)?.into_iter();
                    let (Some(method), None) = (methods.next(), methods.next()) else {
                        return Err("expected one physical arrival method");
                    };
                    let prefix = semantic_vocabulary::RequirementName::parse(schema_path)
                        .map_or_else(String::new, |schema| format!("{}::", schema.owner));
                    let requirement = format!("{prefix}{}", method.requirement_name);
                    if matches!(
                        entry.schema,
                        semantic_vocabulary::ProgramEntrySchema::LinuxCliApplication
                            | semantic_vocabulary::ProgramEntrySchema::ProgramStorageApplication
                    ) && requirement == entry.semantic_arrival_requirement
                    {
                        continue;
                    }
                    if parents
                        .arrival
                        .replace(PhysicalEntry {
                            method: method.requirement,
                            owner: std::sync::Arc::from(format!(
                                "{prefix}{}",
                                method.requirement_owner
                            )),
                            requirement: std::sync::Arc::from(requirement),
                        })
                        .is_some()
                    {
                        return Err("ambiguous physical arrival");
                    }
                    (parents.parameters, parents.result) =
                        method.physical_types(syntax, dense, resolved, typed)?;
                }
                TypeReferenceNode::Generic { .. }
                | TypeReferenceNode::Named(_)
                | TypeReferenceNode::Reference { .. }
                | TypeReferenceNode::Constrained { .. }
                | TypeReferenceNode::FixedArray { .. }
                | TypeReferenceNode::Slice { .. }
                | TypeReferenceNode::StaticSelection(_)
                | TypeReferenceNode::ConstructorCarrier(_)
                | TypeReferenceNode::Callable { .. }
                | TypeReferenceNode::ConstExpression(_)
                | TypeReferenceNode::SomeOpening(_)
                | TypeReferenceNode::Unit => {}
            }
        }
        Ok(parents)
    }
}

/// Target profiles own a namespace and the exact set of installed schemas.
pub(super) fn target_member<'path>(profile: &SourceTarget, path: &'path str) -> Option<&'path str> {
    let locator = semantic_vocabulary::SourceLocator::parse(path)?;
    if locator.alias.is_some() {
        return None;
    }
    let local = match locator.namespace() {
        Some(("targets", member)) => semantic_vocabulary::SourceLocator::parse(member)?,
        _ => locator,
    };
    match local.namespace() {
        Some((owner, member)) if owner == profile.entry.owner => Some(member),
        None => Some(local.declaration),
        _ => None,
    }
}

pub(crate) fn find_entry_contract_schema_in_syntax(
    syntax: &SyntaxTrees,
    owned_source_id: source_text::SourceId,
    profile: &SourceTarget,
    default_schema: &str,
) -> Option<ItemHandle> {
    if !profile.owns_boundary_schema(default_schema) {
        return None;
    }
    let schema = target_member(profile, default_schema)?;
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
                && definition.name.as_str(syntax) == schema
        });
    match (matching_handles.next(), matching_handles.next()) {
        (Some(schema_handle), None) => Some(schema_handle),
        _ => None,
    }
}

/// Resolve the selected target's entry boundary schema symbol from frozen
/// `SyntaxTrees`, `ResolvedSideTable`, and `SourceMap`.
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
    let schema_item =
        find_entry_contract_schema_in_syntax(syntax, file.source_id, profile, default_schema)?;
    resolved.item_symbol(dense_index, schema_item)
}

/// Select the exact entry contract boundary schema from frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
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
    let schema_item =
        find_entry_contract_schema_in_syntax(syntax, file.source_id, profile, default_schema)
            .ok_or_else(|| {
                refuse(
                    "selected entry contract source does not declare one exact boundary schema"
                        .into(),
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
        schema_name: Box::from(definition.name.as_str(syntax)),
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
            .map(|row| row.slot.as_ref())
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
/// Selects the unique product-scoped boundary trait [`SymbolId`] owned by
/// `profile`'s physical entry contract over frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
#[cfg(test)]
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
    let declared_schema =
        target_member(profile, schema).filter(|_| profile.owns_boundary_schema(schema));
    let mut matching = Vec::new();
    for &handle in syntax.root_item_handles() {
        let Item::Trait(definition) = syntax.root_item(handle) else {
            continue;
        };
        if !definition.is_boundary || Some(definition.name.as_str(syntax)) != declared_schema {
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
        let Some(semantic_vocabulary::ProgramEntrySlotName {
            owner: profile,
            name: slot_name,
        }) = semantic_vocabulary::ProgramEntrySlotName::parse(binding)
        else {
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
        source_parser::parse_with_shared_source(
            &mut syntax,
            source_id,
            source_admission::SlabStr::from(contract_source),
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
            installed_root: installed_root.into_boxed_path(),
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
        assert_eq!(selected.schema_name.as_ref(), "EntryBoundary");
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
                installed_root: Box::from(std::path::Path::new("product")),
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
                .any(|diagnostic| diagnostic.message.contains("requires boundary schema")),
            "{err:?}"
        );
    }
}
