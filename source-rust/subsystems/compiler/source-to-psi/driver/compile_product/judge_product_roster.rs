//! Prepare the exact entries, target contracts and provider declarations that
//! one Product judgment needs. The Product driver owns any subsequent work.
use super::ProductEntry;
use super::bindings::native_bindings::SideTableNativeBuildSupply;
use super::entries::entry_roots::SideTableRootBinding;
use super::entries::entry_shapes::{
    SideTableBoundCallableShape, bound_program_entry_shapes_from_side_tables,
};
use super::entry_contracts::selected_program_entry;
#[cfg(feature = "legacy-typed-trees")]
use super::layout_scopes::layout_target_scopes;
use super::layout_scopes::{
    SideTableClaimedNativeRoot, SideTableFixedLayoutTargetScope,
    layout_target_scopes_from_side_tables,
};
use super::providers::provider_choices::{
    SideTablePreparedProviderChoices, prepare_provider_choices_from_side_tables,
};
use super::providers::provider_declarations::SideTableProviderSelection;
#[cfg(feature = "legacy-typed-trees")]
use super::{PreparedProduct, ProductSourcePass};
use crate::driver::prepare_typed_source;
use crate::source_state::service_declarations::provider_declarations::ProviderPlanningContext;
use diagnostics::{Diagnostic, DriverRefusalKind};
use lowered_source_publication::source_roster;
use std::borrow::Cow;
use std::sync::Arc;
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
    pub layout_scopes: Vec<SideTableFixedLayoutTargetScope>,
    pub external_roots: Vec<SymbolId>,
    pub entry_shapes: Vec<SideTableBoundCallableShape>,
    pub provider_choices: SideTablePreparedProviderChoices,
}

/// Side-table counterpart of [`prepare_roster`]: computes layout target scopes,
/// entry callable shapes, external root symbols, and normalized provider choices
/// directly from frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`.
#[allow(clippy::too_many_arguments)]
pub fn prepare_roster_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    direct_bindings: &[SideTableRootBinding],
    explicit_providers: &[SideTableProviderSelection],
    default_providers: &[SideTableProviderSelection],
    native_supplies: &[SideTableNativeBuildSupply],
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
            subject: supply.selection.subject,
            requirement: supply.selection.subject,
        })
        .collect();
    let layout_scopes = layout_target_scopes_from_side_tables(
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
    pub address_model: Option<semantic_vocabulary::ScalarAddressModel>,
    cpu_feature_policies: Vec<Option<language_core::cpu_features::TargetCpuFeaturePolicies>>,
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

#[cfg(feature = "legacy-typed-trees")]
pub(super) fn prepare_roster(
    pass: &mut ProductSourcePass<'_, '_>,
    typed: crate::source_state::TypedTrees,
    chosen_defaults: &[crate::compile_product::provider_settlement::ChosenDefaultLayout],
) -> Result<PreparedProduct, Vec<Diagnostic>> {
    let build = &pass.inputs;
    let nominees = pass.roots.layout_origins(&typed)?;
    // A library is judged where it is demanded, not wholesale. Every native
    // supply this package's own Build declares needs its exact boundary and
    // signature for calling-policy validation and trust disclosure, even
    // when its target or requirement is unused, so those declarations are
    // claimed here. A dependency's bindings are not: like its provider
    // defaults, they are reached only through the supplies a target chooses
    // for this package's entries (`next_provider_work`), where the
    // provider's own calls read each requirement it uses.
    let root = pass.inputs.subject;
    let claimed = pass
        .native_supplies
        .iter()
        .filter(|supply| root.is_none_or(|root| supply.selection.supplier_package == root))
        .collect::<Vec<_>>();
    let claimed_selections = claimed
        .iter()
        .map(|supply| &supply.selection)
        .collect::<Vec<_>>();
    let mut layout_scopes = layout_target_scopes(
        &typed,
        &nominees,
        &pass.explicit_providers,
        chosen_defaults,
        &claimed_selections,
        build.targets,
        build.calling_targets,
    )?;
    let has_native_exports =
        !pass.native_export_machines.is_empty() || !pass.native_export_constants.is_empty();
    for scope in &mut layout_scopes {
        scope
            .provider_declarations
            .extend(pass.exported_providers.iter().cloned());
        if !has_native_exports {
            continue;
        }
        let target_name = scope.target.as_str();
        let mut target_has_native_export = false;
        for export in &pass.native_export_machines {
            if target_name == export.target.canonical_name() {
                target_has_native_export = true;
                if !scope.entry_declarations.contains(&export.symbol) {
                    scope.entry_declarations.push(export.symbol);
                }
            }
        }
        for export in &pass.native_export_constants {
            if target_name == export.target.canonical_name() {
                target_has_native_export = true;
                if !scope.entry_declarations.contains(&export.symbol) {
                    scope.entry_declarations.push(export.symbol);
                }
            }
        }
        if target_has_native_export {
            for binding in &pass.callback_bindings {
                for symbol in [binding.slot_symbol, binding.implementation_symbol] {
                    if !scope.entry_declarations.contains(&symbol) {
                        scope.entry_declarations.push(symbol);
                    }
                }
            }
        }
    }
    let direct = pass.roots.direct();
    let external_roots = program_roots(direct);
    let bindings = crate::compile_product::entry_shapes::bound_program_entry_shapes(
        &typed,
        direct,
        build.targets,
    )?;
    // The normalized provider application below carries the selected trait arguments.
    let mut selected = Vec::new();
    for scope in &layout_scopes {
        selected.extend(scope.entry_declarations.iter().copied().filter(|&symbol| {
            !typed.symbols.symbols().nodes().is_valid(symbol)
                || typed.symbols.get(symbol).kind != symbols::SymbolKind::Const
        }));
    }
    let subject = pass.inputs.subject;
    let claimed_declarations = || {
        claimed
            .iter()
            .flat_map(|supply| [supply.selection.subject, supply.selection.requirement])
    };
    selected.extend(claimed_declarations());
    for export in &pass.native_export_machines {
        if !selected.contains(&export.symbol) {
            selected.push(export.symbol);
        }
    }
    for binding in &pass.callback_bindings {
        for symbol in [binding.slot_symbol, binding.implementation_symbol] {
            if !selected.contains(&symbol) {
                selected.push(symbol);
            }
        }
    }
    if let Some(anchor) = pass.data_export_anchor
        && !selected.contains(&anchor)
    {
        selected.push(anchor);
    }
    for exclusion in &pass.exclusions {
        if let build_model::behavior_exclusions::AuthoredBehaviorExclusionKind::Service {
            service_symbol,
            ..
        } = exclusion.kind
        {
            selected.push(service_symbol);
        }
    }
    // Opaque representations enter the source frontier when a value requires them.

    let deferred_subject_machines = if matches!(pass.entry, ProductEntry::PackageReview) {
        None
    } else {
        crate::registered_tests::deferred_subject_machines(&typed, &pass.declarations.test_groups)?
    };
    let source_admission = prepare_typed_source::SourceAdmission {
        invocation_sources: None,
        entry_applications: pass.roots.applications(),
        layout_scopes: &layout_scopes,
        constant_providers: crate::compile_time_invocations::ConstantProviderInputs {
            targets: build.realization_targets,
            build: &pass.explicit_providers,
            defaults: &pass.source_defaults,
            native_bindings: &pass.native_supplies,
        },
        layout_selection_authority: build.declaration_scope.clone(),
        representations: &pass.representations,
        deferred_subject_machines: deferred_subject_machines.as_deref(),
    };

    let inspection_root = match pass.entry {
        ProductEntry::Inspection(name) => Some(inspection_root(&typed, subject, name)?),
        ProductEntry::BuildBindings
        | ProductEntry::PackageReview
        | ProductEntry::RegisteredTest { .. }
        | ProductEntry::RegisteredTestCohort { .. } => None,
    };
    // Entry policies are executable dependencies of the selected targets.
    // Inactive bindings still identify real slots but need no physical contract.
    let exact_sources = typed
        .symbols
        .toolchain_source_identities()
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::EntryContractInvalid),
            ]
        })?;
    let mut declaration_metadata = Vec::new();
    for name in build.calling_targets {
        let profile = crate::compile_product::source_targets::target_named(build.targets, name)
            .map_err(|error| vec![error])?;
        let Some(selected_slot) = nominees
            .iter()
            .find_map(|binding| profile.entry_slot_for_binding(&binding.slot))
        else {
            continue;
        };
        let declaration = crate::compile_product::entry_contracts::selected_program_entry_boundary(
            &typed,
            exact_sources,
            profile,
            selected_slot.boundary_schema,
        )?;
        if !declaration_metadata.contains(&declaration) {
            declaration_metadata.push(declaration);
        }
    }
    if inspection_root.is_some() {
        // The artifact names the inspected machine. Still check the Build's
        // bound entries and arrivals, and settle supply from those entries.
        selected.extend(external_roots.iter().copied());
    }
    let mut exported_machines = Vec::new();
    for export in &pass.native_export_machines {
        if !exported_machines.contains(&export.symbol) {
            exported_machines.push(export.symbol);
        }
    }
    for binding in &pass.callback_bindings {
        if !exported_machines.contains(&binding.implementation_symbol) {
            exported_machines.push(binding.implementation_symbol);
        }
    }
    let LoweringTargets {
        address_model,
        cpu_feature_policies,
    } = lowering_targets(build)?;
    let mut roster = source_roster::SourceCompilationRoster {
        declaration_metadata,
        entries: external_roots,
        inspection_root,
        subject,
        deferred_subject_machines: deferred_subject_machines.clone(),
        selected,
        bindings,
        supplies: Vec::new(),
        normalization: Default::default(),
        exported_data: Vec::new(),
        exported_machines,
        address_model,
        cpu_feature_policies,
    };
    let mut preparation_compilation = roster.preparation_compilation()?;
    let mut review_metadata = Vec::new();
    if matches!(pass.entry, ProductEntry::PackageReview) {
        review_metadata.extend_from_slice(preparation_compilation.declaration_metadata);
        // Review needs effective issuance even when values are only passed whole.
        for domain in typed
            .domain_definitions()
            .iter()
            .filter(|domain| domain.is_public)
        {
            if crate::source_state::source_subjects::contains(
                &typed,
                domain.symbol,
                preparation_compilation.subjects,
                preparation_compilation.purpose,
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::DomainAccessPlanInvalid),
                ]
            })? {
                review_metadata.push(domain.symbol);
            }
        }
        preparation_compilation.declaration_metadata = &review_metadata;
    }
    let mut details = if pass.timings.is_enabled() {
        crate::CompileTimings::enabled()
    } else {
        Default::default()
    };
    let typed_nodes = pass.timings.is_enabled().then(|| {
        (typed.expression_table.expression_count()
            + typed.statement_table.statement_count()
            + typed.type_reference_table.type_reference_count()) as u64
    });
    let source = pass.timings.record_result_counted(
        artifacts::compile_timings::source::PREPARE,
        || {
            prepare_typed_source::SourcePreparationRequest {
                program: typed,
                admission: source_admission,
                compilation: preparation_compilation,
                accounting: pass.initial_accounting.clone(),
            }
            .prepare_with_timings(&mut details)
        },
        |result| {
            let input = typed_nodes.unwrap_or(0);
            match result {
                Ok(source) => artifacts::compile_timings::BoundaryCounts::new(
                    input,
                    "typed_nodes",
                    source.program.trees().machines().len() as u64,
                    "prepared_bodies",
                ),
                Err(_) => artifacts::compile_timings::BoundaryCounts::input(input, "typed_nodes"),
            }
        },
    );
    pass.timings.extend(&details);
    let prepared = match source {
        Ok(source) => {
            pass.accounting.append(source.accounting);
            source.program
        }
        Err(failure) => {
            pass.accounting.append(failure.accounting);
            return Err(failure.diagnostics);
        }
    };
    let program = prepared.trees();
    if !pass.native_export_constants.is_empty() {
        let (exported_data, callback_roots) =
            crate::compile_product::bindings::native_export_data::materialize_exported_constants(
                program,
                &pass.native_export_constants,
                &pass.explicit_providers,
                &pass.callback_bindings,
            )?;
        roster.exported_data = exported_data;
        for callback in callback_roots {
            if !roster.selected.contains(&callback) {
                roster.selected.push(callback);
            }
            if !roster.exported_machines.contains(&callback) {
                roster.exported_machines.push(callback);
            }
        }
    }
    let specialized = pass.roots.specialized(&prepared)?;
    let (root_bindings, cohort_entries, cohort_applied_checks) =
        if let Some((entry, applied_checks, all_cohort_entries)) = specialized {
            // Preparation needs both authored bodies' constants and layouts. The
            // executable closure follows the closed entry's actual calls.
            roster.selected.clear();
            roster.selected.extend(claimed_declarations());
            for &sym in all_cohort_entries.iter().skip(1) {
                if !roster.selected.contains(&sym) {
                    roster.selected.push(sym);
                }
                if !roster.exported_machines.contains(&sym) {
                    roster.exported_machines.push(sym);
                }
            }
            let bindings = std::slice::from_ref(&entry);
            roster.entries = program_roots(bindings);
            roster.bindings = crate::compile_product::entry_shapes::bound_program_entry_shapes(
                program,
                bindings,
                build.targets,
            )?;
            if !pass.roots.direct().is_empty()
                && !roster.selected.contains(&entry.implementation_symbol)
            {
                roster.selected.push(entry.implementation_symbol);
            }
            (Cow::Owned(vec![entry]), all_cohort_entries, applied_checks)
        } else {
            (Cow::Borrowed(direct), program_roots(direct), Vec::new())
        };
    let provider_defaults = product_provider_defaults(program, &pass.default_provider_selections)?;
    // Keep every available default for settlement. Only actual target choices
    // become normalized provider records and concrete body judgments here;
    // those choices already entered this pass's exact layout scopes above.
    // Subject declarations and explicit Build supplies are judged separately.
    let prepared_provider_defaults = chosen_defaults
        .iter()
        .map(|chosen| provider_choice_inputs::TargetProviderDefaults {
            target: Some(chosen.target.clone()),
            machines: Vec::new(),
            selections: vec![chosen.selection.clone()],
        })
        .collect::<Vec<_>>();
    let crate::compile_product::provider_choices::PreparedProviderChoices {
        selections: mut provider_inputs,
        declaration_roots,
        mut calling_applications,
    } = crate::compile_product::provider_choices::prepare_with_source_defaults(
        program,
        build.calling_targets,
        &pass.explicit_providers,
        &[],
        &prepared_provider_defaults,
    )?;
    roster.selected.extend(declaration_roots);
    for export in &pass.exported_providers {
        let record = crate::compile_product::provider_choices::prepare_export(program, export)?;
        if let lowered_source_publication::provider_selections::ProviderSchemaInput::BoundaryTrait(
            schema,
        ) = &record.schema
        {
            crate::compile_product::provider_choices::include_calling_application(
                program,
                schema,
                &mut calling_applications,
            )?;
        }
        if record.provider_application.is_none() && !roster.selected.contains(&record.provider) {
            roster.selected.push(record.provider);
        }
        provider_inputs.push(record);
    }
    let mut entry_inputs = Vec::with_capacity(build.calling_targets.len());
    for name in build.calling_targets {
        let profile = crate::compile_product::source_targets::target_named(build.targets, name)
            .map_err(|error| vec![error])?;
        if entry_inputs
            .iter()
            .any(|entry: &source_roster::SourceProgramEntryInput| entry.target == profile.name)
        {
            continue;
        }
        let Some(selected) = selected_program_entry(&root_bindings, profile, build.targets)? else {
            // Checking source permits a declaration-only product. Normalize
            // each actual selection here; executable consumers require its
            // checked entry contract when they prepare execution.
            continue;
        };
        // Selection returns the original authored row, including inactive rows
        // in its numbering. Only selected rows have projected calling shapes.
        let binding = &root_bindings[selected];
        let implementation = binding.implementation_symbol;
        let boundary_schema = profile
            .entry_slot_for_binding(&binding.slot)
            .and_then(|slot| slot.boundary_schema);
        let nomination = crate::compile_product::entry_contracts::select_program_entry_contract(
            program,
            profile,
            boundary_schema,
        )?;
        nomination
            .require_owner(program)
            .map_err(|diagnostic| vec![diagnostic])?;
        let contract = profile.entry_contract.as_ref().ok_or_else(|| {
            vec![
                Diagnostic::error("selected entry has no physical contract package")
                    .with_refusal_kind(DriverRefusalKind::EntryContractInvalid),
            ]
        })?;
        entry_inputs.push(source_roster::SourceProgramEntryInput {
            target: profile.name.to_owned(),
            application: nomination.application().clone(),
            physical_source_digest: contract.source_digest,
            implementation,
        });
    }
    let calling_inputs = source_roster::SourceCallingInputs {
        applications: calling_applications,
        entries: entry_inputs,
    };
    roster.normalization = Arc::new(source_roster::SourceNormalizationInputs {
        calling: calling_inputs,
        providers: provider_inputs,
    });
    let dependencies =
        Arc::new(crate::source_state::references::ComputationDependencyRows::of(program));
    let mut selected_with_exports = Cow::Borrowed(roster.selected.as_slice());
    for &symbol in &roster.exported_machines {
        if !selected_with_exports.contains(&symbol) {
            selected_with_exports.to_mut().push(symbol);
        }
    }
    if let Some(inspection) = roster.inspection_root
        && !selected_with_exports.contains(&inspection)
    {
        selected_with_exports.to_mut().push(inspection);
    }
    let demanded = {
        let calling = roster.normalization.calling.borrow(program);
        let compilation = lowered_source_publication::Compilation {
            declaration_metadata: &roster.declaration_metadata,
            entries: roster.publication_entries(),
            subjects: std::slice::from_ref(&roster.subject),
            purpose: source_provenance::DependencyScope::Product,
            selected: &selected_with_exports,
            bindings: &roster.bindings,
            supplies: &roster.supplies,
            calling: calling.selection(),
            providers: roster.normalization.providers(program),
        };
        crate::compile_time_invocations::demanded_declarations(
            program,
            compilation,
            &layout_scopes,
            &dependencies,
            roster.deferred_subject_machines.as_deref(),
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
            ]
        })?
    };
    Ok(PreparedProduct {
        source: prepared,
        roster,
        provider_defaults,
        dependencies,
        demanded: Some(Arc::new(demanded)),
        cohort_entries,
        cohort_applied_checks,
    })
}

#[cfg(feature = "legacy-typed-trees")]
/// Every default a target may choose: the source's own `provider_defaults`
/// machines, then the defaults dependency Builds retained, one row each.
pub(super) fn product_provider_defaults(
    program: &crate::source_state::TypedTrees,
    retained: &[provider_choice_inputs::ProviderSelection],
) -> Result<Vec<provider_choice_inputs::TargetProviderDefaults>, Vec<Diagnostic>> {
    let mut defaults = crate::compile_product::provider_choices::retain_provider_defaults(
        ProviderPlanningContext::new(program, source_provenance::DependencyScope::Product),
    )?;
    defaults.reserve(retained.len());
    defaults.extend(retained.iter().map(|selection| {
        provider_choice_inputs::TargetProviderDefaults {
            target: selection
                .target
                .map(|target| target.canonical_name().to_owned()),
            machines: Vec::new(),
            selections: vec![selection.clone()],
        }
    }));
    Ok(defaults)
}

#[cfg(feature = "legacy-typed-trees")]
/// Resolve the exact authored Product path before preparing or judging its body.
fn inspection_root(
    typed: &crate::source_state::TypedTrees,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    path: &str,
) -> Result<symbols::SymbolHandle, Vec<Diagnostic>> {
    let symbols = &typed.symbols;
    let leaf = path.rsplit("::").next().unwrap_or(path);
    let mut selected = None;
    for machine in typed.machines() {
        let symbol = machine.symbol;
        if symbols.name(symbol) != leaf
            || symbols.authored_origin(symbol) != symbol
            || symbols.display_path(symbol, "::") != path
            || !crate::source_state::source_subjects::contains(
                typed,
                symbol,
                &[subject],
                source_provenance::DependencyScope::Product,
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::InspectionTargetInvalid),
                ]
            })?
        {
            continue;
        }
        if selected.replace(symbol).is_some() {
            return Err(vec![
                Diagnostic::error(format!(
                    "cannot inspect machine `{path}`: the source name is ambiguous"
                ))
                .with_refusal_kind(DriverRefusalKind::InspectionTargetInvalid),
            ]);
        }
    }
    selected.ok_or_else(|| {
        vec![
            Diagnostic::error(format!(
                "cannot inspect machine `{path}`: no declaration has that source name"
            ))
            .with_refusal_kind(DriverRefusalKind::InspectionTargetInvalid),
        ]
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
