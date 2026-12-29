// Support projection that resolves each Build-bound entry slot to its arrival trait signature and visible formals.
use super::entry_roots::SideTableRootBinding;
use diagnostics::{Diagnostic, DriverRefusalKind};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::{Item, ItemHandle, StateSignature};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Parameter occurrence projected from a frozen `SyntaxTrees` arrival signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableParameterOccurrence {
    pub ordinal: usize, // Zero-based index into the arrival requirement's formal parameter list.
    pub name: Box<str>, // Declared formal name from frozen `SyntaxTrees`.
}

/// Source-free bound entry shape projected from frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableBoundCallableShape {
    pub slot: Box<str>, // Target-qualified entry slot `<owner>::<slot_name>`.
    pub arrival_description: &'static str, // Human-readable arrival contract summary for errors.
    pub source_span: Option<source_text::SourceSpan>, // Build binding site, if any.
    pub implementation_symbol: SymbolId, // Stage 02 symbol of the bound entry machine.
    pub semantic_schema_symbol: SymbolId, // Stage 02 symbol of the owning arrival boundary trait.
    pub requirement_name: Box<str>, // Method name on the arrival trait (e.g. `run`, `start`).
    pub visible_parameters: Vec<SideTableParameterOccurrence>, // Host-supplied parameters in slot order.
    pub address_model: Option<semantic_vocabulary::ScalarAddressModel>, // Target address width carrier.
}

/// Resolves every bound slot's owner and arrival requirement from frozen
/// `SyntaxTrees`, `ResolvedSideTable`, and `SourceMap`.
pub fn bound_program_entry_shapes_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    bindings: &[SideTableRootBinding],
    targets: &[crate::compile_product::source_targets::SourceTarget],
) -> Result<Vec<SideTableBoundCallableShape>, Vec<Diagnostic>> {
    if bindings.is_empty() {
        return Ok(Vec::new());
    }
    let mut boundary_traits =
        crate::compile_product::policy::declaration_lookup::RootNameIndex::new();
    let mut machines_by_symbol = arena::FlatFnvMap::<u32, ItemHandle>::new();
    for &handle in syntax.root_item_handles() {
        match syntax.root_item(handle) {
            Item::Trait(definition) if definition.is_boundary => {
                boundary_traits.insert(definition.name.as_str(syntax), handle);
            }
            Item::Machine(_) => {
                if let Some(symbol) = resolved.item_symbol(dense_index, handle) {
                    machines_by_symbol.insert(symbol.raw(), handle);
                }
            }
            Item::Capability(_)
            | Item::Conformance(_)
            | Item::Const(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_)
            | Item::Trait(_)
            | Item::TypeAlias(_) => {}
        }
    }
    let mut shapes = Vec::with_capacity(bindings.len());
    for binding in bindings {
        let resolved_shape = (|| -> Result<_, Diagnostic> {
            let semantic_vocabulary::ProgramEntrySlotName { owner, name } =
                semantic_vocabulary::ProgramEntrySlotName::parse(&binding.slot).ok_or_else(
                    || {
                        Diagnostic::error("root binding has no target-qualified slot")
                            .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
                    },
                )?;
            let profile = crate::compile_product::source_targets::target_owner(targets, owner)
                .map_err(|_| {
                    Diagnostic::error(format!("unknown root slot owner `{owner}`"))
                        .with_refusal_kind(DriverRefusalKind::UnknownTargetProfile)
                })?;
            let slot_declaration = profile.entry_slot_named(name).ok_or_else(|| {
                Diagnostic::error(format!("unsupported program root slot `{}`", binding.slot))
                    .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
            })?;
            let slot = &slot_declaration.entry;
            // Target-owned entry schemas (`UefiPhysicalImage`, `LinuxCliApplication`,
            // `ProgramStorageApplication`) resolve their arrival trait from the target's
            // authenticated `SourceEntryContract` file; hosted schemas with a target
            // contract resolve `HostedProgramEntry` from the companion
            // `entry/entry_shapes.omg` file in that same contract package, while
            // contract-less standalone test targets fall back to core.
            let (requirement_owner_item, requirement_signature) = match slot.schema {
                semantic_vocabulary::ProgramEntrySchema::UefiPhysicalImage
                | semantic_vocabulary::ProgramEntrySchema::LinuxCliApplication
                | semantic_vocabulary::ProgramEntrySchema::ProgramStorageApplication => {
                    target_arrival_requirement_in_syntax(
                        syntax,
                        &boundary_traits,
                        sources,
                        profile,
                        slot.semantic_arrival_requirement,
                    )
                }
                semantic_vocabulary::ProgramEntrySchema::HostedApplication
                    if profile.entry_contract.is_some() =>
                {
                    hosted_arrival_requirement_in_syntax(
                        syntax,
                        &boundary_traits,
                        sources,
                        profile,
                        slot.semantic_arrival_requirement,
                    )
                }
                semantic_vocabulary::ProgramEntrySchema::HostedApplication => {
                    core_arrival_requirement_in_syntax(
                        syntax,
                        &boundary_traits,
                        sources,
                        slot.semantic_arrival_requirement,
                    )
                }
            }
            .map_err(|reason| {
                Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::EntryContractInvalid)
            })?;
            let semantic_schema_symbol = resolved
                .item_symbol(dense_index, requirement_owner_item)
                .ok_or_else(|| {
                    Diagnostic::error(format!(
                        "arrival requirement `{}` has no Stage 02 symbol assignment",
                        slot.semantic_arrival_requirement
                    ))
                    .with_refusal_kind(DriverRefusalKind::EntryContractInvalid)
                })?;
            let parameters = syntax
                .tables
                .items
                .state_parameters(requirement_signature.parameters);
            let mut visible_parameters = Vec::with_capacity(slot.visible_parameters.len());
            for argument in slot.visible_parameters {
                let ordinal = argument.requirement_parameter;
                let parameter_handle = parameters.get(ordinal).copied().ok_or_else(|| {
                    Diagnostic::error(format!(
                        "installed entry `{}` names missing parameter {ordinal} on `{}`",
                        binding.slot, slot.semantic_arrival_requirement
                    ))
                    .with_refusal_kind(DriverRefusalKind::EntryContractInvalid)
                })?;
                let parameter = syntax.tables.items.state_parameter(parameter_handle);
                visible_parameters.push(SideTableParameterOccurrence {
                    ordinal,
                    name: Box::from(parameter.name.as_str(syntax)),
                });
            }
            let arrival_description = if slot.visible_parameters.is_empty() {
                "hosted `ProgramEntry` exposes no arrival parameters"
            } else {
                "the installed entry supplies its declared arrival parameters"
            };
            // Count authored formals before erasure. The host cannot supply a
            // proof argument any more than it can supply an extra runtime value.
            if visible_parameters.is_empty()
                && let Some(&item) = machines_by_symbol.get(binding.implementation_symbol.raw())
                && let Item::Machine(machine) = syntax.root_item(item)
                && let Some(&entry) = syntax.items.state_handles(machine.states).first()
            {
                let entry_state = syntax.items.state(entry);
                let parameters = entry_state.parameters;
                if !parameters.is_empty() {
                    return Err(Diagnostic::error(format!(
                        "{arrival_description}, but `{}` declares {} visible parameters",
                        machine.name.as_str(syntax),
                        parameters.len()
                    ))
                    .with_refusal_kind(DriverRefusalKind::EntryContractInvalid));
                }
                if !matches!(
                    slot.schema,
                    semantic_vocabulary::ProgramEntrySchema::UefiPhysicalImage
                ) && entry_state.return_type.is_valid()
                    && !matches!(
                        syntax
                            .type_references
                            .type_reference(entry_state.return_type),
                        syntax_trees::types::TypeReferenceNode::Unit
                    )
                {
                    return Err(Diagnostic::error(format!(
                        "entry machine `{}` returns a value, but hosted `ProgramEntry` requires `Unit`",
                        machine.name.as_str(syntax),
                    ))
                    .with_refusal_kind(DriverRefusalKind::EntryContractInvalid));
                }
            }
            Ok(SideTableBoundCallableShape {
                slot: binding.slot.clone(),
                arrival_description,
                source_span: binding.source_span,
                implementation_symbol: binding.implementation_symbol,
                semantic_schema_symbol,
                requirement_name: Box::from(requirement_signature.name.as_str(syntax)),
                visible_parameters,
                address_model: profile.address_model.clone(),
            })
        })();
        match resolved_shape {
            Ok(shape) => shapes.push(shape),
            Err(mut diagnostic) => {
                if let Some(span) = binding.source_span {
                    diagnostic = diagnostic.with_source_span(span);
                }
                return Err(vec![diagnostic]);
            }
        }
    }
    Ok(shapes)
}

fn core_arrival_requirement_in_syntax<'syntax>(
    syntax: &'syntax SyntaxTrees,
    boundary_traits: &crate::compile_product::policy::declaration_lookup::RootNameIndex,
    sources: &crate::source_inputs::SourceMap,
    requirement: &str,
) -> Result<(ItemHandle, &'syntax StateSignature), String> {
    let (owner_name, method) = semantic_vocabulary::SourceLocator::parse(requirement)
        .filter(|locator| locator.alias.is_none())
        .and_then(|locator| match locator.namespace() {
            Some(("core", local)) => {
                semantic_vocabulary::SourceLocator::parse(local)?.direct_member()
            }
            _ => locator.direct_member(),
        })
        .ok_or_else(|| "target semantic arrival has no requirement owner".to_owned())?;
    let mut matching_traits = boundary_traits.iter_named(owner_name).filter_map(|handle| {
        let Item::Trait(definition) = syntax.root_item(handle) else {
            return None;
        };
        if !definition.is_boundary || definition.name.as_str(syntax) != owner_name {
            return None;
        }
        let file = sources.get(definition.name.source_span().source_id)?;
        let is_product_core = file.dependency_scope == source_provenance::DependencyScope::Product
            && file.origin == source_admission::SourceOrigin::Toolchain;
        is_product_core.then_some((handle, definition))
    });
    let (trait_handle, definition) = matching_traits.next().ok_or_else(|| {
        format!("target semantic arrival `{requirement}` has no exact core declaration")
    })?;
    if matching_traits.next().is_some() {
        return Err(format!(
            "target semantic arrival `{requirement}` has multiple core declaration instances"
        ));
    }
    let signature =
        unique_trait_machine_signature(syntax, definition, method, requirement, "semantic")?;
    Ok((trait_handle, signature))
}

fn target_arrival_requirement_in_syntax<'syntax>(
    syntax: &'syntax SyntaxTrees,
    boundary_traits: &crate::compile_product::policy::declaration_lookup::RootNameIndex,
    sources: &crate::source_inputs::SourceMap,
    profile: &crate::compile_product::source_targets::SourceTarget,
    requirement: &str,
) -> Result<(ItemHandle, &'syntax StateSignature), String> {
    let contract = profile.entry_contract.as_ref().ok_or_else(|| {
        format!(
            "target `{}` has no authenticated physical entry contract",
            profile.name
        )
    })?;
    let (owner_name, method) = super::entry_contracts::target_member(profile, requirement)
        .and_then(semantic_vocabulary::SourceLocator::parse)
        .and_then(semantic_vocabulary::SourceLocator::direct_member)
        .ok_or_else(|| "target physical arrival has no requirement owner".to_owned())?;
    let mut matching_files = sources.selected_files().filter(|file| contract.owns(file));
    let (Some(file), None) = (matching_files.next(), matching_files.next()) else {
        return Err(format!(
            "target `{}` entry contract does not have one exact selected source occurrence",
            profile.name
        ));
    };
    let mut matching_traits = boundary_traits.iter_named(owner_name).filter_map(|handle| {
        let Item::Trait(definition) = syntax.root_item(handle) else {
            return None;
        };
        let matches_contract = definition.is_boundary
            && definition.name.source_span().source_id == file.source_id
            && definition.name.as_str(syntax) == owner_name;
        matches_contract.then_some((handle, definition))
    });
    let (trait_handle, definition) = matching_traits.next().ok_or_else(|| {
        format!("target physical arrival `{requirement}` has no exact declaration")
    })?;
    if matching_traits.next().is_some() {
        return Err(format!(
            "target physical arrival `{requirement}` has multiple declaration instances"
        ));
    }
    let signature =
        unique_trait_machine_signature(syntax, definition, method, requirement, "physical")?;
    Ok((trait_handle, signature))
}

fn hosted_arrival_requirement_in_syntax<'syntax>(
    syntax: &'syntax SyntaxTrees,
    boundary_traits: &crate::compile_product::policy::declaration_lookup::RootNameIndex,
    sources: &crate::source_inputs::SourceMap,
    profile: &crate::compile_product::source_targets::SourceTarget,
    requirement: &str,
) -> Result<(ItemHandle, &'syntax StateSignature), String> {
    let contract = profile.entry_contract.as_ref().ok_or_else(|| {
        format!(
            "target `{}` has no authenticated physical entry contract",
            profile.name
        )
    })?;
    let (owner_name, method) = semantic_vocabulary::SourceLocator::parse(requirement)
        .filter(|locator| locator.alias.is_none())
        .and_then(|locator| locator.direct_member())
        .ok_or_else(|| "hosted semantic arrival has no requirement owner".to_owned())?;
    let mut matching_files = sources
        .selected_files()
        .filter(|file| contract.owns_companion(file, "entry/entry_shapes.omg"));
    let (Some(file), None) = (matching_files.next(), matching_files.next()) else {
        return Err(format!(
            "target `{}` hosted entry shapes helper does not have one exact selected source occurrence",
            profile.name
        ));
    };
    let mut matching_traits = boundary_traits.iter_named(owner_name).filter_map(|handle| {
        let Item::Trait(definition) = syntax.root_item(handle) else {
            return None;
        };
        let matches_companion = definition.is_boundary
            && definition.name.source_span().source_id == file.source_id
            && definition.name.as_str(syntax) == owner_name;
        matches_companion.then_some((handle, definition))
    });
    let (trait_handle, definition) = matching_traits.next().ok_or_else(|| {
        format!("hosted semantic arrival `{requirement}` has no exact declaration")
    })?;
    if matching_traits.next().is_some() {
        return Err(format!(
            "hosted semantic arrival `{requirement}` has multiple declaration instances"
        ));
    }
    let signature =
        unique_trait_machine_signature(syntax, definition, method, requirement, "semantic")?;
    Ok((trait_handle, signature))
}

fn unique_trait_machine_signature<'syntax>(
    syntax: &'syntax SyntaxTrees,
    definition: &syntax_trees::item::TraitDefinition,
    method: &str,
    requirement: &str,
    kind_label: &str,
) -> Result<&'syntax StateSignature, String> {
    let mut signatures = syntax
        .tables
        .items
        .state_signatures(definition.machines)
        .iter()
        .map(|&handle| syntax.tables.items.state_signature(handle))
        .filter(|signature| signature.name.as_str(syntax) == method);
    let signature = signatures.next().ok_or_else(|| {
        format!("target {kind_label} arrival `{requirement}` has no exact machine declaration")
    })?;
    if signatures.next().is_some() {
        return Err(format!(
            "target {kind_label} arrival `{requirement}` has multiple machine declarations"
        ));
    }
    Ok(signature)
}

#[cfg(test)]
mod tests {
    use super::bound_program_entry_shapes_from_side_tables;
    use crate::compile_product::entries::entry_roots::SideTableRootBinding;
    use crate::compile_product::source_targets::{SourceEntryContract, SourceTarget};
    use diagnostics::DriverRefusalKind;
    use semantic_vocabulary::{
        ProgramEntryArgument, ProgramEntrySchema, ProgramEntrySourceContract,
        ProgramStorageEntryRootRole,
    };
    use std::path::PathBuf;
    use symbol_resolved_trees::side_table::SymbolId;

    fn parse_and_resolve(
        sources: &crate::source_inputs::SourceMap,
    ) -> symbol_resolved_trees::side_table::ResolvedSyntaxProgram {
        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        for file in sources.files() {
            let lexed = source_lexer::lex_unit_reusing(&file.source, &mut scratch)
                .expect("lex test source");
            source_parser::parse_with_shared_source(
                &mut syntax,
                file.source_id,
                file.source.clone(),
                &lexed,
            )
            .expect("parse test source");
        }
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok(), "unexpected Stage 02 refusals");
        resolved
    }

    #[test]
    fn bound_program_entry_shapes_from_side_tables_projects_core_and_target_arrivals() {
        static VISIBLE_ARGS: &[ProgramEntryArgument] = &[ProgramEntryArgument {
            requirement_parameter: 0,
            role: ProgramStorageEntryRootRole::ProcessArguments,
        }];

        let core_source = "public boundary trait ProgramEntry {\n    machine run() reaches none;\n}\nmachine launch(proof [erased]: u64) {}\n";
        let linux_contract_source = "public boundary trait LinuxCliEntry {\n    machine start(argc: i32) reaches none;\n}\n";
        let installed_root = PathBuf::from("toolchain/targets");
        let relative_source = "linux_cli.omg";
        let manifest_identity = "linux_x86_64";
        let digest = source_provenance::entry_contract_digest(
            manifest_identity,
            relative_source,
            linux_contract_source.as_bytes(),
        );

        let mut sources = crate::source_inputs::SourceMap::from_files(Vec::new());
        sources.add_with_metadata(
            PathBuf::from("core/entry.omg"),
            core_source.to_owned(),
            PathBuf::from("core"),
            None,
            source_admission::SourceOrigin::Toolchain,
        );
        sources.add_with_metadata(
            installed_root.join(relative_source),
            linux_contract_source.to_owned(),
            installed_root.clone(),
            None,
            source_admission::SourceOrigin::ToolchainContract,
        );

        let resolved = parse_and_resolve(&sources);
        let targets = vec![
            SourceTarget {
                name: "macos_arm64",
                entry: ProgramEntrySourceContract {
                    owner: "macos_arm64",
                    slot_name: "ProgramEntry",
                    schema: ProgramEntrySchema::HostedApplication,
                    semantic_arrival_requirement: "core::ProgramEntry::run",
                    visible_parameters: &[],
                },
                boundary_schema: None,
                alternate_entries: Vec::new(),
                entry_contract: None,
                layout: None,
                address_model: None,
                cpu_feature_policies: None,
                numeric_support: language_core::float_operations::NumericTargetCapabilities {
                    target: "macos_arm64",
                    operations: Vec::new(),
                },
            },
            SourceTarget {
                name: "linux_x86_64",
                entry: ProgramEntrySourceContract {
                    owner: "linux_x86_64",
                    slot_name: "CliEntry",
                    schema: ProgramEntrySchema::LinuxCliApplication,
                    semantic_arrival_requirement: "linux_x86_64::LinuxCliEntry::start",
                    visible_parameters: VISIBLE_ARGS,
                },
                boundary_schema: Some("linux_x86_64::LinuxCliEntry"),
                alternate_entries: Vec::new(),
                entry_contract: Some(SourceEntryContract {
                    manifest_identity,
                    relative_source,
                    package_owner: None,
                    installed_root: installed_root.into_boxed_path(),
                    source_digest: digest,
                }),
                layout: None,
                address_model: None,
                cpu_feature_policies: None,
                numeric_support: language_core::float_operations::NumericTargetCapabilities {
                    target: "linux_x86_64",
                    operations: Vec::new(),
                },
            },
        ];

        let impl_symbol = SymbolId::new(42).expect("non-zero symbol id");
        let bindings = vec![
            SideTableRootBinding {
                slot: Box::from("macos_arm64::ProgramEntry"),
                implementation: Box::from("app::main"),
                implementation_symbol: impl_symbol,
                source_span: None,
            },
            SideTableRootBinding {
                slot: Box::from("linux_x86_64::CliEntry"),
                implementation: Box::from("app::cli_main"),
                implementation_symbol: impl_symbol,
                source_span: None,
            },
        ];

        let shapes = bound_program_entry_shapes_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            &bindings,
            &targets,
        )
        .expect("both core and physical arrivals should project cleanly");
        assert_eq!(shapes.len(), 2);
        assert_eq!(shapes[0].requirement_name.as_ref(), "run");
        assert!(shapes[0].visible_parameters.is_empty());
        assert_eq!(shapes[1].requirement_name.as_ref(), "start");
        assert_eq!(shapes[1].visible_parameters.len(), 1);
        assert_eq!(shapes[1].visible_parameters[0].ordinal, 0);
        assert_eq!(shapes[1].visible_parameters[0].name.as_ref(), "argc");

        let mut erased = bindings[0].clone();
        erased.implementation_symbol = resolved
            .side_table
            .item_symbol(&resolved.dense_index, resolved.ast.root_item_handles()[1])
            .unwrap();
        let errors = bound_program_entry_shapes_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            &[erased],
            &targets,
        )
        .unwrap_err();
        assert!(
            errors[0]
                .message
                .contains("`launch` declares 1 visible parameters"),
            "{errors:?}"
        );

        let bad_binding = vec![SideTableRootBinding {
            slot: Box::from("unknown::ProgramEntry"),
            implementation: Box::from("app::main"),
            implementation_symbol: impl_symbol,
            source_span: None,
        }];
        let error = bound_program_entry_shapes_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            &bad_binding,
            &targets,
        )
        .unwrap_err();
        assert_eq!(
            error[0].refusal_kind,
            Some(DriverRefusalKind::UnknownTargetProfile.into())
        );
    }
}
