use super::super::bindings::native_binding_declarations::NativeBindingSelection;
#[cfg(feature = "legacy-typed-trees")]
use super::super::entries::entry_contracts::selected_program_entry_schema_symbol;
use super::super::entries::entry_contracts::selected_program_entry_schema_symbol_from_side_tables;
use super::super::entries::entry_roots::SideTableRootBinding;
use super::super::entries::source_targets::{SourceTarget, target_named, target_owner};
use super::super::providers::provider_settlement::ChosenDefaultLayout;
use crate::RootBinding;
use crate::compile_time_invocations::FixedLayoutTargetScope;
use diagnostics::{Diagnostic, DriverRefusalKind};
use provider_choice_inputs::ProviderSelection;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::source_state::TypedTrees;

/// Side-table counterpart of [`FixedLayoutTargetScope`] keyed by Stage 02 [`SymbolId`]s,
/// decoupled from `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableFixedLayoutTargetScope {
    pub target: String,
    pub facts: Option<layout_plans::LayoutTargetFacts>,
    /// Check geometry consumed by subject declarations for this requested output.
    pub checks_subject: bool,
    pub entry_declarations: Vec<SymbolId>,
    pub provider_declarations: Vec<ProviderSelection>,
}

/// Side-table native binding layout root pairing a target with its Stage 02 subject
/// and requirement [`SymbolId`]s.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SideTableClaimedNativeRoot {
    pub target: semantic_vocabulary::source_selections::ProductTarget,
    pub subject: SymbolId,
    pub requirement: SymbolId,
}

/// Shared `TypedTrees`-free target-scope builder parameterized by declaration
/// symbol type (`SymbolHandle` on the legacy path, [`SymbolId`] on the side-table path).
fn collect_layout_target_scopes<Symbol: Copy + PartialEq>(
    root_bindings: &[(&str, Symbol)],
    provider_selections: &[ProviderSelection],
    chosen_defaults: &[ChosenDefaultLayout],
    claimed: &[(
        semantic_vocabulary::source_selections::ProductTarget,
        Symbol,
        Symbol,
    )],
    targets: &[SourceTarget],
    checked_targets: &[&str],
    resolve_entry_schema: impl Fn(&SourceTarget, Option<&str>) -> Option<Symbol>,
) -> Result<
    Vec<(
        String,
        Option<layout_plans::LayoutTargetFacts>,
        bool,
        Vec<Symbol>,
        Vec<ProviderSelection>,
    )>,
    Vec<Diagnostic>,
> {
    type ScopeRow<S> = (
        String,
        Option<layout_plans::LayoutTargetFacts>,
        bool,
        Vec<S>,
        Vec<ProviderSelection>,
    );

    fn include_entry<S: Copy + PartialEq>(entries: &mut Vec<S>, symbol: S) {
        if !entries.contains(&symbol) {
            entries.push(symbol);
        }
    }

    fn new_scope<S>(profile: &SourceTarget, checked_targets: &[&str]) -> ScopeRow<S> {
        (
            profile.name.to_owned(),
            profile.layout.clone(),
            checked_targets.contains(&profile.name),
            Vec::new(),
            Vec::new(),
        )
    }

    fn include_profile<'scopes, S>(
        scopes: &'scopes mut Vec<ScopeRow<S>>,
        profile: &SourceTarget,
        checked_targets: &[&str],
    ) -> &'scopes mut ScopeRow<S> {
        if let Some(index) = scopes.iter().position(|scope| scope.0 == profile.name) {
            return &mut scopes[index];
        }
        scopes.push(new_scope(profile, checked_targets));
        scopes.last_mut().expect("just added the target scope")
    }

    let mut scopes: Vec<ScopeRow<Symbol>> = Vec::with_capacity(targets.len());
    for &(slot, implementation_symbol) in root_bindings {
        let (owner, _) = slot.rsplit_once("::").ok_or_else(|| {
            vec![
                Diagnostic::error("fixed representation scope has an invalid Build root slot")
                    .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid),
            ]
        })?;
        let profile = target_owner(targets, owner).map_err(|error| vec![error])?;
        let scope = include_profile(&mut scopes, profile, checked_targets);
        include_entry(&mut scope.3, implementation_symbol);
        if scope.2 {
            let boundary_schema = profile
                .entry_slot_for_binding(slot)
                .and_then(|entry_slot| entry_slot.boundary_schema);
            if let Some(schema) = resolve_entry_schema(profile, boundary_schema) {
                include_entry(&mut scope.3, schema);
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
    for &(target, subject, requirement) in claimed {
        let profile =
            target_named(targets, target.canonical_name()).map_err(|error| vec![error])?;
        let scope = include_profile(&mut scopes, profile, checked_targets);
        include_entry(&mut scope.3, subject);
        include_entry(&mut scope.3, requirement);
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
    for scope in &mut scopes {
        let providers = &mut scope.4;
        providers.extend(
            provider_selections
                .iter()
                .filter(|choice| {
                    choice
                        .target
                        .is_none_or(|target| target.canonical_name() == scope.0)
                })
                .cloned(),
        );
        for chosen in chosen_defaults {
            if chosen.target == scope.0 && !providers.contains(&chosen.selection) {
                providers.push(chosen.selection.clone());
            }
        }
    }
    Ok(scopes)
}

/// Side-table counterpart of [`layout_target_scopes`]: computes per-target layout
/// scopes directly from frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`,
/// with zero `TypedTrees` dependency.
#[allow(clippy::too_many_arguments)]
pub fn layout_target_scopes_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    root_bindings: &[SideTableRootBinding],
    provider_selections: &[ProviderSelection],
    chosen_defaults: &[ChosenDefaultLayout],
    claimed: &[SideTableClaimedNativeRoot],
    targets: &[SourceTarget],
    checked_targets: &[&str],
) -> Result<Vec<SideTableFixedLayoutTargetScope>, Vec<Diagnostic>> {
    let root_rows: Vec<(&str, SymbolId)> = root_bindings
        .iter()
        .map(|binding| (binding.slot.as_str(), binding.implementation_symbol))
        .collect();
    let claimed_rows: Vec<_> = claimed
        .iter()
        .map(|root| (root.target, root.subject, root.requirement))
        .collect();
    let scopes = collect_layout_target_scopes(
        &root_rows,
        provider_selections,
        chosen_defaults,
        &claimed_rows,
        targets,
        checked_targets,
        |profile, boundary_schema| {
            selected_program_entry_schema_symbol_from_side_tables(
                syntax,
                dense_index,
                resolved,
                sources,
                profile,
                boundary_schema,
            )
        },
    )?;
    Ok(scopes
        .into_iter()
        .map(
            |(target, facts, checks_subject, entry_declarations, provider_declarations)| {
                SideTableFixedLayoutTargetScope {
                    target,
                    facts,
                    checks_subject,
                    entry_declarations,
                    provider_declarations,
                }
            },
        )
        .collect())
}

#[cfg(feature = "legacy-typed-trees")]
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
    let root_rows: Vec<(&str, symbols::SymbolHandle)> = root_bindings
        .iter()
        .map(|binding| (binding.slot.as_str(), binding.implementation_symbol))
        .collect();
    let claimed_rows: Vec<_> = claimed
        .iter()
        .map(|selection| (selection.target, selection.subject, selection.requirement))
        .collect();
    let scopes = collect_layout_target_scopes(
        &root_rows,
        provider_selections,
        chosen_defaults,
        &claimed_rows,
        targets,
        checked_targets,
        |profile, boundary_schema| {
            selected_program_entry_schema_symbol(typed, profile, boundary_schema)
        },
    )?;
    Ok(scopes
        .into_iter()
        .map(
            |(target, facts, checks_subject, entry_declarations, provider_declarations)| {
                FixedLayoutTargetScope {
                    target,
                    facts,
                    checks_subject,
                    entry_declarations,
                    provider_declarations,
                }
            },
        )
        .collect())
}

#[cfg(test)]
mod tests {
    use super::{SideTableClaimedNativeRoot, layout_target_scopes_from_side_tables};
    use crate::compile_product::entries::entry_roots::SideTableRootBinding;
    use crate::compile_product::entries::source_targets::{SourceEntryContract, SourceTarget};
    use diagnostics::DriverRefusalKind;
    use semantic_vocabulary::source_selections::ProductTarget;
    use semantic_vocabulary::{ProgramEntrySchema, ProgramEntrySourceContract};
    use std::path::PathBuf;
    use std::sync::Arc;
    use symbol_resolved_trees::side_table::SymbolId;

    #[test]
    fn layout_target_scopes_from_side_tables_collects_entries_schemas_and_claimed_roots() {
        let contract_source =
            "public boundary trait EntryBoundary {\n    machine run() reaches none;\n}\n";
        let installed_root = PathBuf::from("toolchain/targets");
        let relative_source = "entry.omg";
        let manifest_identity = "linux_x86_64";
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

        let targets = vec![SourceTarget {
            name: "linux_x86_64",
            entry: ProgramEntrySourceContract {
                owner: "linux_x86_64",
                slot_name: "ProgramEntry",
                schema: ProgramEntrySchema::HostedApplication,
                semantic_arrival_requirement: "core::ProgramEntry::run",
                visible_parameters: &[],
            },
            boundary_schema: Some("linux_x86_64::EntryBoundary"),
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
        }];

        let entry_sym = SymbolId::new(11).expect("non-zero symbol id");
        let native_subject = SymbolId::new(22).expect("non-zero symbol id");
        let native_requirement = SymbolId::new(33).expect("non-zero symbol id");

        let scopes = layout_target_scopes_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            &[SideTableRootBinding {
                slot: "linux_x86_64::ProgramEntry".to_owned(),
                implementation: "app::main".to_owned(),
                implementation_symbol: entry_sym,
                source_span: None,
            }],
            &[],
            &[],
            &[SideTableClaimedNativeRoot {
                target: ProductTarget::LinuxX86_64,
                subject: native_subject,
                requirement: native_requirement,
            }],
            &targets,
            &["linux_x86_64"],
        )
        .expect("layout scopes should build from side-tables");

        assert_eq!(scopes.len(), 1);
        assert_eq!(scopes[0].target, "linux_x86_64");
        assert!(scopes[0].checks_subject);
        assert!(scopes[0].entry_declarations.contains(&entry_sym));
        assert!(scopes[0].entry_declarations.contains(&native_subject));
        assert!(scopes[0].entry_declarations.contains(&native_requirement));
        // Entry boundary schema symbol is also included because `checks_subject` is true.
        assert_eq!(scopes[0].entry_declarations.len(), 4);

        let invalid = layout_target_scopes_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            &[SideTableRootBinding {
                slot: "unqualified_slot".to_owned(),
                implementation: "app::main".to_owned(),
                implementation_symbol: entry_sym,
                source_span: None,
            }],
            &[],
            &[],
            &[],
            &targets,
            &["linux_x86_64"],
        )
        .unwrap_err();
        assert_eq!(
            invalid[0].refusal_kind,
            Some(DriverRefusalKind::RootBindingSlotInvalid.into())
        );
    }
}
