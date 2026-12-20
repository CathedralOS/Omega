// Support assembly step that gathers layout scopes, external roots, entry shapes, and provider choices for one Product judgment.
use super::bindings::native_bindings::SideTableNativeBuildSupply;
use super::entries::entry_roots::SideTableRootBinding;
use super::entries::entry_shapes::{
    SideTableBoundCallableShape, bound_program_entry_shapes_from_side_tables,
};
use super::layout_scopes::{
    SideTableClaimedNativeRoot, SideTableFixedLayoutTargetScope,
    layout_target_scopes_from_side_tables,
};
use super::providers::provider_choices::{
    SideTablePreparedProviderChoices, prepare_provider_choices_from_side_tables,
};
use super::providers::provider_declarations::SideTableProviderSelection;
use diagnostics::Diagnostic;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`program_roots`]: returns deduplicated Stage 02
/// [`SymbolId`]s for every direct root binding.
pub fn program_roots_from_side_tables(bindings: &[SideTableRootBinding]) -> Vec<SymbolId> {
    if bindings.len() <= 1 {
        return bindings
            .iter()
            .map(|binding| binding.implementation_symbol)
            .collect();
    }
    let mut roots: Vec<SymbolId> = bindings
        .iter()
        .map(|binding| binding.implementation_symbol)
        .collect();
    roots.sort_unstable();
    roots.dedup();
    roots
}

/// Prepared Product roster assembled entirely from frozen `SyntaxTrees` +
/// Stage 02 `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
#[derive(Debug, Clone)]
pub struct SideTablePreparedProductRoster {
    pub layout_scopes: Vec<SideTableFixedLayoutTargetScope>, // Per-target layout facts and declaration roots.
    pub external_roots: Vec<SymbolId>, // Deduplicated Stage 02 symbols of all direct root bindings.
    pub entry_shapes: Vec<SideTableBoundCallableShape>, // Arrival trait shapes for each bound entry slot.
    pub provider_choices: SideTablePreparedProviderChoices, // Normalized explicit + default provider records.
}

/// Side-table counterpart of [`prepare_roster`]: computes layout target scopes,
/// entry callable shapes, external root symbols, and normalized provider choices
/// directly from frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`.
pub fn prepare_roster_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    direct_bindings: &[SideTableRootBinding],
    explicit_providers: &[SideTableProviderSelection],
    default_providers: &[SideTableProviderSelection],
    all_default_providers: &[SideTableProviderSelection],
    native_supplies: &[SideTableNativeBuildSupply],
    native_export_roots: &[(
        semantic_vocabulary::source_selections::ProductTarget,
        SymbolId,
    )],
    callback_roots: &[SymbolId],
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    targets: &[super::entries::source_targets::SourceTarget],
    calling_targets: &[&str],
    primary_target: Option<&str>,
) -> Result<SideTablePreparedProductRoster, Vec<Diagnostic>> {
    let claimed_roots: Vec<SideTableClaimedNativeRoot> = native_supplies
        .iter()
        .filter(|supply| subject.is_none_or(|root| supply.selection.supplier_package == Some(root)))
        .map(|supply| SideTableClaimedNativeRoot {
            target: supply.selection.target,
            subject: supply.selection.resolved.requirement.owner,
            requirement: supply.selection.resolved.member,
        })
        .collect();
    let mut layout_scopes = layout_target_scopes_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        direct_bindings,
        &[],
        &[],
        &claimed_roots,
        targets,
        calling_targets,
    )?;
    // Ensure every target named by an explicit selection or unoverridden dependency
    // default has a layout scope (even when outside `--target`, per wiki/spec/layouts/plans.md).
    let ensure_scope = |scopes: &mut Vec<SideTableFixedLayoutTargetScope>,
                        target_name: &str|
     -> Result<(), Vec<Diagnostic>> {
        if scopes.iter().any(|scope| scope.target == target_name) {
            return Ok(());
        }
        let profile = super::entries::source_targets::target_named(targets, target_name)
            .map_err(|error| vec![error])?;
        scopes.push(SideTableFixedLayoutTargetScope {
            target: profile.name.to_owned(),
            facts: profile.layout.clone(),
            checks_subject: calling_targets.contains(&profile.name),
            entry_declarations: Vec::new(),
            provider_declarations: Vec::new(),
            side_table_providers: Vec::new(),
        });
        Ok(())
    };
    for explicit in explicit_providers {
        if let Some(target) = explicit.target {
            ensure_scope(&mut layout_scopes, target.canonical_name())?;
        }
    }
    for default in all_default_providers {
        if let Some(target) = default.target {
            let target_name = target.canonical_name();
            if !targets.iter().any(|profile| profile.name == target_name) {
                continue;
            }
            let overridden = explicit_providers.iter().any(|explicit| {
                explicit.subject.symbol == default.subject.symbol
                    && explicit
                        .target
                        .is_none_or(|t| t.canonical_name() == target_name)
            });
            if !overridden {
                ensure_scope(&mut layout_scopes, target_name)?;
            }
        }
    }
    for &(target, symbol) in native_export_roots {
        let target_name = target.canonical_name();
        ensure_scope(&mut layout_scopes, target_name)?;
        if let Some(scope) = layout_scopes
            .iter_mut()
            .find(|scope| scope.target == target_name)
            && !scope.entry_declarations.contains(&symbol)
        {
            scope.entry_declarations.push(symbol);
        }
    }
    if !callback_roots.is_empty() {
        for scope in &mut layout_scopes {
            if !scope.entry_declarations.is_empty() {
                for &symbol in callback_roots {
                    if !scope.entry_declarations.contains(&symbol) {
                        scope.entry_declarations.push(symbol);
                    }
                }
            }
        }
    }
    for scope in &mut layout_scopes {
        for explicit in explicit_providers {
            if explicit
                .target
                .is_none_or(|t| t.canonical_name() == scope.target)
                && !scope.side_table_providers.contains(explicit)
            {
                scope.side_table_providers.push(explicit.clone());
            }
        }
        for default in all_default_providers {
            if default
                .target
                .is_none_or(|t| t.canonical_name() == scope.target)
            {
                let overridden = explicit_providers.iter().any(|explicit| {
                    explicit.subject.symbol == default.subject.symbol
                        && explicit
                            .target
                            .is_none_or(|t| t.canonical_name() == scope.target)
                });
                if !overridden && !scope.side_table_providers.contains(default) {
                    scope.side_table_providers.push(default.clone());
                }
            }
        }
    }
    let external_roots = program_roots_from_side_tables(direct_bindings);
    let entry_shapes = bound_program_entry_shapes_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        direct_bindings,
        targets,
    )?;
    let provider_choices = prepare_provider_choices_from_side_tables(
        explicit_providers,
        default_providers,
        primary_target,
    )?;
    Ok(SideTablePreparedProductRoster {
        layout_scopes,
        external_roots,
        entry_shapes,
        provider_choices,
    })
}

#[cfg(test)]
pub(super) fn program_roots(bindings: &[crate::RootBinding]) -> Vec<symbols::SymbolHandle> {
    if bindings.len() <= 1 {
        return bindings
            .iter()
            .map(|binding| binding.implementation_symbol)
            .collect();
    }
    let mut roots = bindings
        .iter()
        .map(|binding| binding.implementation_symbol)
        .collect::<Vec<_>>();
    roots.sort_unstable_by_key(|root| (root.arena_index(), root.generation()));
    roots.dedup();
    roots
}

pub(super) struct LoweringTargets {
    pub address_model: Option<semantic_vocabulary::ScalarAddressModel>, // Shared address carrier; width must agree across all targets.
    pub cpu_feature_policies: Vec<Option<language_core::cpu_features::TargetCpuFeaturePolicies>>, // Deduplicated policies across calling and realization targets.
}

/// One lowering pass shares a single address carrier across all bound entries and outputs.
pub(super) fn lowering_targets(
    build: &super::ProductSourceInputs<'_>,
) -> Result<LoweringTargets, Vec<Diagnostic>> {
    let mut cpu_feature_policies = Vec::new();
    let mut address_model: Option<semantic_vocabulary::ScalarAddressModel> = None;
    for name in build
        .calling_targets
        .iter()
        .chain(build.realization_targets.iter())
    {
        let profile = crate::compile_product::source_targets::target_named(build.targets, name)
            .map_err(|error| vec![error])?;
        if !cpu_feature_policies.contains(&profile.cpu_feature_policies) {
            cpu_feature_policies.push(profile.cpu_feature_policies);
        }
        if let Some(model) = &profile.address_model {
            match &address_model {
                Some(existing) if existing.carrier.bits() != model.carrier.bits() => {
                    return Err(vec![Diagnostic::error(format!(
                        "source compilation cannot mix {}-bit and {}-bit target address widths in one lowering pass",
                        existing.carrier.bits(),
                        model.carrier.bits(),
                    ))]);
                }
                Some(_) => {}
                None => address_model = Some(model.clone()),
            }
        }
    }
    Ok(LoweringTargets {
        address_model,
        cpu_feature_policies,
    })
}

#[cfg(test)]
mod tests {
    use super::program_roots;
    use crate::RootBinding;
    use symbols::SymbolHandle;

    fn binding(slot: &str, symbol: SymbolHandle) -> RootBinding {
        RootBinding {
            slot: slot.to_owned(),
            implementation: slot.to_owned(),
            implementation_symbol: symbol,
            source_span: None,
        }
    }

    #[test]
    fn program_roots_fast_paths_empty_and_single_and_dedups_sorted_multi() {
        assert!(program_roots(&[]).is_empty());

        let single_symbol = SymbolHandle::from_parts(4, 1);
        assert_eq!(
            program_roots(&[binding("main", single_symbol)]),
            vec![single_symbol]
        );

        let symbol_a = SymbolHandle::from_parts(2, 1);
        let symbol_b = SymbolHandle::from_parts(5, 1);
        let symbol_c = SymbolHandle::from_parts(5, 2);
        assert_eq!(
            program_roots(&[
                binding("c", symbol_c),
                binding("a", symbol_a),
                binding("b", symbol_b),
                binding("a_dup", symbol_a),
            ]),
            vec![symbol_a, symbol_b, symbol_c]
        );
    }
}
