// Assemble per-target layout demand from resolved Product roots and provider selections.

use super::super::entries::entry_contracts::selected_program_entry_schema_symbol_from_side_tables;
use super::super::entries::entry_roots::SideTableRootBinding;
use super::super::entries::source_targets::{SourceTarget, target_named, target_owner};
use super::super::{SideTableProviderSelection, prepare_provider_choices_from_side_tables};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::source_selections::ProductTarget;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Source declarations which can demand target layout. Defaults supply reached
/// slots. They do not independently make a library body reachable.
#[derive(Default)]
pub struct LayoutRoots<'a> {
    pub entries: &'a [SideTableRootBinding],
    pub providers: &'a [SideTableProviderSelection],
    pub defaults: &'a [SideTableProviderSelection],
    pub native_bindings: &'a [SideTableClaimedNativeRoot],
    pub native_exports: &'a [(ProductTarget, SymbolId)],
    pub callbacks: &'a [SymbolId],
}

/// Layout facts, roots and resolved provider slots for one target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LayoutTargetScope {
    pub target: Box<str>,
    pub facts: Option<layout_plans::LayoutTargetFacts>,
    pub checks_subject: bool,
    pub entry_declarations: Vec<SymbolId>,
    pub providers: Vec<SideTableProviderSelection>,
}

impl LayoutTargetScope {
    fn include(&mut self, declaration: SymbolId) {
        if !self.entry_declarations.contains(&declaration) {
            self.entry_declarations.push(declaration);
        }
    }
}

/// A native binding demands both the owning boundary trait and its requirement.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SideTableClaimedNativeRoot {
    pub target: ProductTarget,
    pub subject: SymbolId,
    pub requirement: SymbolId,
}

/// Build the scope once from the resolved Product roster. A target-keyed row
/// still demands validation outside the requested set of outputs.
pub fn layout_target_scopes_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    roots: LayoutRoots<'_>,
    targets: &[SourceTarget],
    checked_targets: &[&str],
) -> Result<Vec<LayoutTargetScope>, Vec<Diagnostic>> {
    fn include_profile<'a>(
        scopes: &'a mut Vec<LayoutTargetScope>,
        profile: &SourceTarget,
        checked_targets: &[&str],
    ) -> &'a mut LayoutTargetScope {
        if let Some(index) = scopes
            .iter()
            .position(|scope| scope.target.as_ref() == profile.name)
        {
            return &mut scopes[index];
        }
        scopes.push(LayoutTargetScope {
            target: Box::from(profile.name),
            facts: profile.layout.clone(),
            checks_subject: checked_targets.contains(&profile.name),
            entry_declarations: Vec::new(),
            providers: Vec::new(),
        });
        scopes.last_mut().expect("just added the target scope")
    }

    let mut scopes = Vec::with_capacity(targets.len());
    for binding in roots.entries {
        let semantic_vocabulary::ProgramEntrySlotName { owner, .. } =
            semantic_vocabulary::ProgramEntrySlotName::parse(&binding.slot).ok_or_else(|| {
                vec![
                    Diagnostic::error("fixed representation scope has an invalid Build root slot")
                        .with_refusal_kind(DriverRefusalKind::RootBindingSlotInvalid),
                ]
            })?;
        let profile = target_owner(targets, owner).map_err(|error| vec![error])?;
        let scope = include_profile(&mut scopes, profile, checked_targets);
        scope.include(binding.implementation_symbol);
        if scope.checks_subject {
            let boundary_schema = profile
                .entry_slot_for_binding(&binding.slot)
                .and_then(|entry_slot| entry_slot.boundary_schema);
            if let Some(schema) = selected_program_entry_schema_symbol_from_side_tables(
                syntax,
                dense_index,
                resolved,
                sources,
                profile,
                boundary_schema,
            ) {
                scope.include(schema);
            }
        }
    }
    let named = |name: &str| target_named(targets, name).map_err(|error| vec![error]);
    for binding in roots.native_bindings {
        let profile = named(binding.target.canonical_name())?;
        let scope = include_profile(&mut scopes, profile, checked_targets);
        scope.include(binding.subject);
        scope.include(binding.requirement);
    }
    // Entryless packages can check subject geometry while leaving the
    // declaration roots empty. Imported bodies stay deferred.
    if scopes.is_empty() {
        for profile in targets.iter().filter(|profile| profile.layout.is_some()) {
            include_profile(&mut scopes, profile, checked_targets);
        }
    }
    for &name in checked_targets {
        include_profile(&mut scopes, named(name)?, checked_targets);
    }
    for selection in roots.providers {
        if let Some(target) = selection.target {
            include_profile(
                &mut scopes,
                named(target.canonical_name())?,
                checked_targets,
            );
        }
    }
    // A dependency default only introduces its target when it can supply
    // a slot. An explicit target already has its own scope above.
    for selection in roots.defaults {
        if let Some(target) = selection.target
            && !roots.providers.iter().any(|explicit| {
                explicit.target.is_none() && explicit.subject.same_slot(&selection.subject)
            })
            && let Some(profile) = targets
                .iter()
                .find(|profile| profile.name == target.canonical_name())
        {
            include_profile(&mut scopes, profile, checked_targets);
        }
    }
    for &(target, declaration) in roots.native_exports {
        let profile = named(target.canonical_name())?;
        include_profile(&mut scopes, profile, checked_targets).include(declaration);
    }
    for scope in &mut scopes {
        if !scope.entry_declarations.is_empty() {
            for &callback in roots.callbacks {
                scope.include(callback);
            }
        }
        scope.providers = prepare_provider_choices_from_side_tables(
            roots.providers,
            roots.defaults,
            Some(&scope.target),
        )?
        .selections;
    }
    Ok(scopes)
}

#[cfg(test)]
mod tests {
    use super::{LayoutRoots, SideTableClaimedNativeRoot, layout_target_scopes_from_side_tables};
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
        source_parser::parse_with_shared_source(
            &mut syntax,
            source_id,
            Arc::from(contract_source),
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
        }];

        let entry_sym = SymbolId::new(11).expect("non-zero symbol id");
        let native_subject = SymbolId::new(22).expect("non-zero symbol id");
        let native_requirement = SymbolId::new(33).expect("non-zero symbol id");

        let scopes = layout_target_scopes_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            LayoutRoots {
                entries: &[SideTableRootBinding {
                    slot: Box::from("linux_x86_64::ProgramEntry"),
                    implementation: Box::from("app::main"),
                    implementation_symbol: entry_sym,
                    source_span: None,
                }],
                native_bindings: &[SideTableClaimedNativeRoot {
                    target: ProductTarget::LinuxX86_64,
                    subject: native_subject,
                    requirement: native_requirement,
                }],
                ..Default::default()
            },
            &targets,
            &["linux_x86_64"],
        )
        .expect("layout scopes should build from side-tables");

        assert_eq!(scopes.len(), 1);
        assert_eq!(scopes[0].target.as_ref(), "linux_x86_64");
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
            LayoutRoots {
                entries: &[SideTableRootBinding {
                    slot: Box::from("unqualified_slot"),
                    implementation: Box::from("app::main"),
                    implementation_symbol: entry_sym,
                    source_span: None,
                }],
                ..Default::default()
            },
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
