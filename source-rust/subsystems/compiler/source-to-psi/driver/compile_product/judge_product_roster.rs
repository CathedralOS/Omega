// Support assembly step that gathers layout scopes, external roots, entry shapes, and provider choices for one Product judgment.
use super::bindings::native_bindings::SideTableNativeBuildSupply;
use super::entries::entry_roots::SideTableRootBinding;
use super::entries::entry_shapes::{
    SideTableBoundCallableShape, bound_program_entry_shapes_from_side_tables,
};
use super::layout_scopes::{
    LayoutRoots, LayoutTargetScope, SideTableClaimedNativeRoot,
    layout_target_scopes_from_side_tables,
};
use super::providers::provider_choices::{
    SideTablePreparedProviderChoices, prepare_provider_choices_from_side_tables,
};
use super::providers::provider_declarations::SideTableProviderSelection;
use diagnostics::Diagnostic;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Direct Product root symbols in declaration order, without duplicates.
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
    pub layout_scopes: Vec<LayoutTargetScope>, // Per-target layout facts and declaration roots.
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
    let layout_scopes = layout_target_scopes_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        LayoutRoots {
            entries: direct_bindings,
            providers: explicit_providers,
            defaults: all_default_providers,
            native_bindings: &claimed_roots,
            native_exports: native_export_roots,
            callbacks: callback_roots,
        },
        targets,
        calling_targets,
    )?;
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
    use super::{SideTableRootBinding, SymbolId, program_roots_from_side_tables};

    fn binding(slot: &str, symbol: SymbolId) -> SideTableRootBinding {
        SideTableRootBinding {
            slot: slot.to_owned(),
            implementation: slot.to_owned(),
            implementation_symbol: symbol,
            source_span: None,
        }
    }

    #[test]
    fn program_roots_fast_paths_empty_and_single_and_dedups_sorted_multi() {
        assert!(program_roots_from_side_tables(&[]).is_empty());

        let single_symbol = SymbolId::new(4).unwrap();
        assert_eq!(
            program_roots_from_side_tables(&[binding("main", single_symbol)]),
            vec![single_symbol]
        );

        let symbol_a = SymbolId::new(2).unwrap();
        let symbol_b = SymbolId::new(5).unwrap();
        let symbol_c = SymbolId::new(6).unwrap();
        assert_eq!(
            program_roots_from_side_tables(&[
                binding("c", symbol_c),
                binding("a", symbol_a),
                binding("b", symbol_b),
                binding("a_dup", symbol_a),
            ]),
            vec![symbol_a, symbol_b, symbol_c]
        );
    }
}
