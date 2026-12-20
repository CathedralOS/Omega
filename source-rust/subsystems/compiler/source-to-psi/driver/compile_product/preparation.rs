use super::{
    Diagnostic, ProductNames, ProductSourceInputs, SideTableAdmittedProductPolicy,
    SideTableNativeBuildSupply, SideTablePreparedProductRoster,
    SideTablePrivateCallbackSlotBinding, SideTableProviderSelection, SideTableRootBinding,
    admit_product_policy_from_side_tables, admit_product_provider_requests_from_side_tables,
    collect_root_bindings_from_side_tables, native_binding_declarations,
    partition_root_and_callback_bindings_from_side_tables, prepare_roster_from_side_tables,
    providers, rejoin_provider_defaults_from_side_tables,
};

/// End-to-end Product front-end preparation result assembled entirely from
/// frozen `SyntaxTrees` + Stage 02 `ResolvedSideTable` + `SourceMap`, with
/// zero `TypedTrees` dependency.
#[derive(Debug, Clone)]
pub struct SideTablePreparedProduct {
    pub policy: SideTableAdmittedProductPolicy,
    pub native_supplies: Vec<SideTableNativeBuildSupply>,
    pub providers: Vec<SideTableProviderSelection>,
    /// Independently published supplier records, distinct from receiver slot choices.
    pub provider_exports: Vec<SideTableProviderSelection>,
    pub default_providers: Vec<SideTableProviderSelection>,
    pub root_bindings: Vec<SideTableRootBinding>,
    pub callback_bindings: Vec<SideTablePrivateCallbackSlotBinding>,
    pub roster: SideTablePreparedProductRoster,
}

/// End-to-end zero-`TypedTrees` Product preparation pipeline composing policy
/// admission, provider selection & defaults rejoining, native supply resolution,
/// root & callback binding partitioning, entry shape projection, and layout
/// target scope planning directly over frozen `SyntaxTrees` + `ResolvedSideTable`.
pub fn prepare_product_from_side_tables(
    syntax: &syntax_trees::SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    inputs: &ProductSourceInputs<'_>,
) -> Result<SideTablePreparedProduct, Vec<Diagnostic>> {
    let names = ProductNames { sources, resolved };
    let mut services =
        native_binding_declarations::BoundaryServices::new(syntax, dense_index, resolved, sources);
    let policy = admit_product_policy_from_side_tables(
        &mut services,
        activation,
        inputs.subject,
        &inputs.policy,
    )?;
    let providers = admit_product_provider_requests_from_side_tables(
        syntax,
        dense_index,
        resolved,
        names,
        activation,
        inputs.policy.declared,
        inputs.policy.executed,
    )?;
    let provider_exports = providers::provider_choices::prepare_export_from_side_tables(
        &providers::provider_declarations::collect_product_provider_selections_from_side_tables(
            syntax,
            dense_index,
            resolved,
            names,
            activation,
            inputs.policy.declared,
            inputs.policy.executed,
            crate::declaration_selection::BuildOperation::ProviderExport,
        )?,
    )?
    .selections;
    let defaults = inputs
        .default_provider_selections
        .iter()
        .filter(|choice| {
            choice.target.is_none_or(|target| {
                inputs.realization_targets.is_empty()
                    || inputs
                        .realization_targets
                        .contains(&target.canonical_name())
            }) && choice.subject.declarations().any(|subject| {
                sources.selected_files().any(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Product
                        && file.path == subject.source().path
                })
            })
        })
        .cloned()
        .collect::<Vec<_>>();
    let all_defaults = inputs
        .default_provider_selections
        .iter()
        .filter(|choice| {
            let target_in_product = choice.target.is_none_or(|target| {
                inputs
                    .targets
                    .iter()
                    .any(|profile| profile.name == target.canonical_name())
            });
            let subject_loaded = choice.subject.declarations().any(|subject| {
                sources.selected_files().any(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Product
                        && file.path == subject.source().path
                })
            });
            let provider_loaded = sources.selected_files().any(|file| {
                file.dependency_scope == source_provenance::DependencyScope::Product
                    && file.path == choice.provider.source().path
            });
            target_in_product && subject_loaded && provider_loaded
        })
        .cloned()
        .collect::<Vec<_>>();
    let default_providers = rejoin_provider_defaults_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        &defaults,
    )?;
    let all_default_providers = rejoin_provider_defaults_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        &all_defaults,
    )?;
    let native_supplies = inputs
        .native_bindings
        .resolve_from_side_tables(&mut services, policy.native_bindings.clone())?;
    let allow_private_callback_slots = !inputs.policy.native_exports.is_empty();
    let (program_entry_requests, callback_bindings) =
        partition_root_and_callback_bindings_from_side_tables(
            syntax,
            dense_index,
            resolved,
            names,
            inputs.root_binding_requests,
            inputs.targets,
            allow_private_callback_slots,
        )?;
    let root_bindings = collect_root_bindings_from_side_tables(
        syntax,
        dense_index,
        resolved,
        names,
        &program_entry_requests,
    )?;
    let mut native_export_roots = Vec::with_capacity(
        policy.native_export_machines.len() + policy.native_export_constants.len(),
    );
    for export in &policy.native_export_machines {
        native_export_roots.push((export.target, export.symbol));
    }
    for export in &policy.native_export_constants {
        native_export_roots.push((export.target, export.symbol));
    }
    let callback_roots: Vec<symbol_resolved_trees::side_table::SymbolId> = callback_bindings
        .iter()
        .map(|binding| binding.implementation_symbol)
        .collect();
    let primary_target = inputs.realization_targets.first().copied();
    let roster = prepare_roster_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        &root_bindings,
        &providers,
        &default_providers,
        &all_default_providers,
        &native_supplies,
        &native_export_roots,
        &callback_roots,
        inputs.subject,
        inputs.targets,
        inputs.calling_targets,
        primary_target,
    )?;
    Ok(SideTablePreparedProduct {
        policy,
        native_supplies,
        providers,
        provider_exports,
        default_providers,
        root_bindings,
        callback_bindings,
        roster,
    })
}
