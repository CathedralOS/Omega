// Source entry nomination belongs before the frozen source frontier, rather
// than in canonical provider planning. This reads declarations and proves no body.
use super::entry_roots::SideTableRootBinding;
use crate::RootBinding;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
use crate::source_state::callable_signature_shapes::{BoundCallableShape, ParameterOccurrence};
use crate::source_state::product_operand::core_arrival_requirement;
use diagnostics::{Diagnostic, DriverRefusalKind};
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::{Item, ItemHandle, StateSignature};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Parameter occurrence projected from a frozen `SyntaxTrees` arrival signature.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableParameterOccurrence {
    pub ordinal: usize,
    pub name: String,
}

/// Source-free bound entry shape projected directly from frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`, without `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableBoundCallableShape {
    pub slot: String,
    pub arrival_description: &'static str,
    pub source_span: Option<source_text::SourceSpan>,
    pub implementation_symbol: SymbolId,
    pub semantic_schema_symbol: SymbolId,
    pub requirement_name: String,
    pub visible_parameters: Vec<SideTableParameterOccurrence>,
    pub address_model: Option<semantic_vocabulary::ScalarAddressModel>,
}

/// Side-table counterpart of [`bound_program_entry_shapes`]: resolves every
/// bound slot's owner and arrival requirement directly from frozen
/// `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
pub fn bound_program_entry_shapes_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    bindings: &[SideTableRootBinding],
    targets: &[crate::compile_product::source_targets::SourceTarget],
) -> Result<Vec<SideTableBoundCallableShape>, Vec<Diagnostic>> {
    let mut shapes = Vec::with_capacity(bindings.len());
    for binding in bindings {
        let resolved_shape = (|| -> Result<_, Diagnostic> {
            let (owner, name) = binding.slot.rsplit_once("::").ok_or_else(|| {
                Diagnostic::error("root binding has no target-qualified slot")
                    .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
            })?;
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
            let (requirement_owner_item, requirement_signature) = if matches!(
                slot.schema,
                semantic_vocabulary::ProgramEntrySchema::UefiPhysicalImage
                    | semantic_vocabulary::ProgramEntrySchema::LinuxCliApplication
            ) {
                target_arrival_requirement_in_syntax(
                    syntax,
                    sources,
                    profile,
                    slot.semantic_arrival_requirement,
                )
            } else {
                core_arrival_requirement_in_syntax(
                    syntax,
                    sources,
                    slot.semantic_arrival_requirement,
                )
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
                    name: parameter.name.as_str(syntax).to_owned(),
                });
            }
            Ok(SideTableBoundCallableShape {
                slot: binding.slot.clone(),
                arrival_description: if slot.visible_parameters.is_empty() {
                    "hosted `ProgramEntry` exposes no arrival parameters"
                } else {
                    "the installed entry supplies its declared arrival parameters"
                },
                source_span: binding.source_span,
                implementation_symbol: binding.implementation_symbol,
                semantic_schema_symbol,
                requirement_name: requirement_signature.name.as_str(syntax).to_owned(),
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
    sources: &crate::source_inputs::SourceMap,
    requirement: &str,
) -> Result<(ItemHandle, &'syntax StateSignature), String> {
    let (owner_path, method) = requirement
        .rsplit_once("::")
        .ok_or_else(|| "target semantic arrival has no requirement owner".to_owned())?;
    let owner_name = owner_path.rsplit("::").next().unwrap_or(owner_path);
    let mut matching_traits = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                return None;
            };
            if !definition.is_boundary || definition.name.as_str(syntax) != owner_name {
                return None;
            }
            let file = sources.get(definition.name.source_span().source_id)?;
            let is_product_core = file.dependency_scope
                == source_provenance::DependencyScope::Product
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
    let (owner_path, method) = requirement
        .rsplit_once("::")
        .ok_or_else(|| "target physical arrival has no requirement owner".to_owned())?;
    let owner_name = owner_path.rsplit("::").next().unwrap_or(owner_path);
    let mut matching_files = sources.selected_files().filter(|file| contract.owns(file));
    let (Some(file), None) = (matching_files.next(), matching_files.next()) else {
        return Err(format!(
            "target `{}` entry contract does not have one exact selected source occurrence",
            profile.name
        ));
    };
    let mut matching_traits = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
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

#[cfg(feature = "legacy-typed-trees")]
/// Resolve every bound slot's owner and name, and project each bound entry's
/// calling shape and address model onto the semantic arrival requirement, so
/// that the checker proves every row's arrival requirement, not only the
/// requested target's. build/configuration.md, "Multi-target compilation":
/// "an explicit `--target` selection narrows realization only and never
/// narrows checking", and "A row for a target outside the realization set is
/// checked and retained, not realized."
pub fn bound_program_entry_shapes(
    typed: &TypedTrees,
    bindings: &[RootBinding],
    targets: &[crate::compile_product::source_targets::SourceTarget],
) -> Result<Vec<BoundCallableShape>, Vec<Diagnostic>> {
    let mut shapes = Vec::with_capacity(bindings.len());
    for binding in bindings {
        let resolved = (|| -> Result<_, Diagnostic> {
            let (owner, name) = binding.slot.rsplit_once("::").ok_or_else(|| {
                Diagnostic::error("root binding has no target-qualified slot")
                    .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid)
            })?;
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
            let (requirement_owner, requirement) = if matches!(
                slot.schema,
                semantic_vocabulary::ProgramEntrySchema::UefiPhysicalImage
                    | semantic_vocabulary::ProgramEntrySchema::LinuxCliApplication
            ) {
                target_arrival_requirement(typed, profile, slot.semantic_arrival_requirement)
            } else {
                core_arrival_requirement(typed, slot.semantic_arrival_requirement)
            }
            .map_err(|reason| {
                Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::EntryContractInvalid)
            })?;
            let parameters = typed.state_signature_parameters(requirement);
            let mut visible_parameters = Vec::with_capacity(slot.visible_parameters.len());
            for argument in slot.visible_parameters {
                let ordinal = argument.requirement_parameter;
                let parameter = parameters.get(ordinal).ok_or_else(|| {
                    Diagnostic::error(format!(
                        "installed entry `{}` names missing parameter {ordinal} on `{}`",
                        binding.slot, slot.semantic_arrival_requirement
                    ))
                    .with_refusal_kind(DriverRefusalKind::EntryContractInvalid)
                })?;
                visible_parameters.push(ParameterOccurrence {
                    ordinal,
                    symbol: parameter.symbol,
                });
            }
            let implementation = binding.implementation_symbol;
            Ok(BoundCallableShape {
                slot: binding.slot.clone(),
                arrival_description: if slot.visible_parameters.is_empty() {
                    "hosted `ProgramEntry` exposes no arrival parameters"
                } else {
                    "the installed entry supplies its declared arrival parameters"
                },
                source_span: binding.source_span,
                implementation,
                semantic_schema_symbol: requirement_owner.symbol,
                requirement_symbol: requirement.symbol,
                semantic_schema: crate::source_symbols::retain_declaration(
                    &typed.symbols,
                    requirement_owner.symbol,
                )
                .map_err(|reason| {
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::EntryContractInvalid)
                })?,
                requirement: crate::source_symbols::retain_declaration(
                    &typed.symbols,
                    requirement.symbol,
                )
                .map_err(|reason| {
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::EntryContractInvalid)
                })?,
                visible_parameters,
                address_model: profile.address_model.clone(),
            })
        })();
        match resolved {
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

#[cfg(feature = "legacy-typed-trees")]
fn target_arrival_requirement<'program>(
    typed: &'program TypedTrees,
    profile: &crate::compile_product::source_targets::SourceTarget,
    requirement: &str,
) -> Result<
    (
        &'program crate::source_state::trait_definition::TraitDefinition,
        &'program crate::source_state::signature::StateSignature,
    ),
    String,
> {
    let contract = profile.entry_contract.as_ref().ok_or_else(|| {
        format!(
            "target `{}` has no authenticated physical entry contract",
            profile.name
        )
    })?;
    let (owner, method) = requirement
        .rsplit_once("::")
        .ok_or_else(|| "target physical arrival has no requirement owner".to_owned())?;
    let sources = typed
        .symbols
        .source_map()
        .ok_or_else(|| "target physical arrival has no source inventory".to_owned())?;
    let mut files = sources.selected_files().filter(|file| contract.owns(file));
    let (Some(file), None) = (files.next(), files.next()) else {
        return Err(format!(
            "target `{}` entry contract does not have one exact selected source occurrence",
            profile.name
        ));
    };
    let mut declarations = typed.traits().iter().filter(|definition| {
        definition.is_boundary
            && typed
                .symbols
                .symbol_source_span(definition.symbol)
                .is_some_and(|span| span.source_id == file.source_id)
            && typed.trait_declaration_path(definition) == owner
    });
    let definition = declarations.next().ok_or_else(|| {
        format!("target physical arrival `{requirement}` has no exact declaration")
    })?;
    if declarations.next().is_some() {
        return Err(format!(
            "target physical arrival `{requirement}` has multiple declaration instances"
        ));
    }
    let mut signatures = typed
        .trait_machine_signatures(definition)
        .iter()
        .filter(|signature| signature.name.as_str() == method);
    let signature = signatures.next().ok_or_else(|| {
        format!("target physical arrival `{requirement}` has no exact machine declaration")
    })?;
    if signatures.next().is_some() {
        return Err(format!(
            "target physical arrival `{requirement}` has multiple machine declarations"
        ));
    }
    Ok((definition, signature))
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
    use std::sync::Arc;
    use symbol_resolved_trees::side_table::SymbolId;

    fn parse_and_resolve(
        sources: &crate::source_inputs::SourceMap,
    ) -> symbol_resolved_trees::side_table::ResolvedSyntaxProgram {
        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        for file in sources.files() {
            let lexed = source_lexer::lex_unit_reusing(&file.source, &mut scratch)
                .expect("lex test source");
            source_parser::parse_with_origin(
                &mut syntax,
                file.source_id,
                Arc::from(file.source.as_ref()),
                Some(true),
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

        let core_source =
            "public boundary trait ProgramEntry {\n    machine run() reaches none;\n}\n";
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
                    installed_root,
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
                slot: "macos_arm64::ProgramEntry".to_owned(),
                implementation: "app::main".to_owned(),
                implementation_symbol: impl_symbol,
                source_span: None,
            },
            SideTableRootBinding {
                slot: "linux_x86_64::CliEntry".to_owned(),
                implementation: "app::cli_main".to_owned(),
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
        assert_eq!(shapes[0].requirement_name, "run");
        assert!(shapes[0].visible_parameters.is_empty());
        assert_eq!(shapes[1].requirement_name, "start");
        assert_eq!(shapes[1].visible_parameters.len(), 1);
        assert_eq!(shapes[1].visible_parameters[0].ordinal, 0);
        assert_eq!(shapes[1].visible_parameters[0].name, "argc");

        let bad_binding = vec![SideTableRootBinding {
            slot: "unknown::ProgramEntry".to_owned(),
            implementation: "app::main".to_owned(),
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
