use super::calling_locations::{
    build_side_table_calling_locations, build_side_table_dependency_calls,
};
use super::declaration_scope_checks::validate_side_table_typed_member_scope;
use super::dependency_reach::{ceiling_applications, resolve_deferred_services};
use super::layout_demand::{LayoutRoots, collect_demanded_layout_storage_types_for_scope};
use super::native_supplies::{complete_native_supplies, validate_foreign_crash_routes};
use super::package_review::in_contract;
use super::provider_binding::resolve_provider_application_type_args;
use super::publication::{
    authored_root_grant_from_side_table, publish_side_table_behavior_exclusion,
};
use super::resolution::resolve_product;
use super::root_selection::{is_subject_root_file, unselected_test_only_helper_symbols};
use super::{
    Arc, Diagnostic, DriverRefusalKind, LoweredExport, PackageDeclarations,
    SideTableCompiledProduct, collect_user_providers, declarations, judge_product_roster,
    materialize_exported_data_objects_from_side_tables, member_identities,
    native_binding_declarations, prepare_product_from_side_tables,
    select_program_entry_contract_from_side_tables, stages,
};

use artifacts::compile_timings::{BoundaryCounts, StageMeta};
use std::time::Instant;

// The work between numbered stages spans fallible statements whose results
// borrow each other. Close the active interval even on an early return.
struct ProductStep<'a> {
    timings: &'a mut crate::CompileTimings,
    stage: StageMeta,
    start: Option<Instant>,
}

impl<'a> ProductStep<'a> {
    fn begin(timings: &'a mut crate::CompileTimings, stage: StageMeta) -> Self {
        let start = timings.is_enabled().then(Instant::now);
        Self {
            timings,
            stage,
            start,
        }
    }

    fn next(&mut self, stage: StageMeta) {
        if let Some(start) = self.start {
            let now = Instant::now();
            self.timings
                .add_completed(self.stage, (now - start).as_micros());
            self.start = Some(now);
            self.stage = stage;
        }
    }
}

impl Drop for ProductStep<'_> {
    fn drop(&mut self) {
        if let Some(start) = self.start {
            self.timings
                .add_completed(self.stage, start.elapsed().as_micros());
        }
    }
}

pub(super) fn compile_product_for_extent_target(
    source: &crate::StageSource<'_>,
    explicit_entry_machine: Option<&str>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
    review_declarations: Option<&mut Option<PackageDeclarations>>,
    test_bindings: &[crate::registered_tests::TestBinding],
    extent_target_override: Option<&str>,
    imported_interfaces: &[symbol_resolved_trees::side_table::ImportedInterfaceSummary],
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    let started = Instant::now();
    let request = timings.record_scope(
        StageMeta::new(
            "Product/assemble",
            "ParsedStageSources",
            "ResolutionRequest",
        ),
        |timings| {
            crate::driver::side_table_pipeline::side_table_request_from_stage_source(
                &source.parsed,
                &source.product,
                explicit_entry_machine,
                timings,
                None,
            )
        },
    )?;
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let entry_specialization = request.entry_specialization;
    let entry_machine_name = request.entry_machine_name.clone();
    let selected_binding = request.entry_binding;
    let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();

    let resolved = resolve_product(
        request.resolution,
        source,
        test_bindings,
        imported_interfaces,
        timings,
        &mut stats,
    )?;

    let mut prepared_product = timings.record_scope(stages::ADMIT_POLICY, |_| {
        prepare_product_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &source.parsed.files,
            &source.product,
        )
    })?;

    let resolved_symbols = stats.resolved.symbol_count;
    let mut typed = timings.record_scope_counted(
        stages::TYPE,
        |_| symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved),
        |typed| {
            artifacts::compile_timings::BoundaryCounts::new(
                resolved_symbols,
                "symbols",
                crate::driver::frontend_stats::TypedStageCounts::from_side_table(&typed.typed)
                    .total_node_count,
                "typed_nodes",
            )
        },
    );
    timings.record_scope(
        StageMeta::new(
            "Product/count typed nodes",
            "TypedTrees",
            "TypedStageCounts",
        ),
        |_| stats.record_typed_side_table(&typed.typed),
    );
    if !typed.is_ok() {
        let diagnostics = timings.record_scope_counted(
            StageMeta::new("Product/type diagnostics", "TypeRefusals", "Diagnostics"),
            |_| {
                let mut diagnostics = typed.typing_diagnostics_with_source_names(|source_id| {
                    source
                        .parsed
                        .files
                        .get(source_id)
                        .and_then(|file| file.path.file_stem())
                        .and_then(|stem| stem.to_str())
                });
                if review_declarations.is_some() {
                    for (diagnostic, refusal) in diagnostics.iter_mut().zip(typed.refusals()) {
                        if refusal.kind == typed_trees::side_table::TypeRefusalKind::TypeMismatch
                            && in_contract(&typed.ast, refusal.span)
                        {
                            *diagnostic = Diagnostic::error("clause operand types differ")
                                .with_source_span(refusal.span);
                        }
                    }
                }
                diagnostics
            },
            |rows| {
                BoundaryCounts::new(
                    typed.refusals().len() as u64,
                    "refusals",
                    rows.len() as u64,
                    "diagnostics",
                )
            },
        );
        timings.record_scope(
            StageMeta::new(
                "Product/release rejected syntax",
                "TypedSyntax",
                "Diagnostics",
            ),
            |_| drop((typed, prepared_product)),
        );
        return Err(diagnostics);
    }

    timings.record_result(
        StageMeta::new("Product/member scope", "TypedSyntax", "VisibleMembers"),
        || {
            validate_side_table_typed_member_scope(
                &typed,
                &source.parsed.files,
                source.product.declaration_scope.as_deref(),
                source.product.policy.activation_scope,
            )
        },
    )?;

    let inputs = ProductStep::begin(
        timings,
        StageMeta::new(
            "Product/prepare bindings",
            "TypedTrees",
            "PreparationOptions",
        ),
    );
    // Stage 04 can close a provider-dependent constant only if every
    // realized target selects the same implementation. Keep target-varying
    // choices in the existing per-target supply work below.
    let mut extent_providers = Vec::new();
    let mut has_target_varying_providers = false;
    let selections = || {
        prepared_product
            .providers
            .iter()
            .chain(&prepared_product.default_providers)
    };
    let override_slice = extent_target_override.map(|target| [target]);
    let targets: &[&str] = match override_slice.as_ref() {
        Some(slice) => slice.as_slice(),
        None => source.product.realization_targets,
    };
    for selection in selections() {
        let subject = selection.subject.symbol;
        let provider = selection.provider.symbol;
        let consistent = if targets.is_empty() {
            selections()
                .filter(|row| row.subject.symbol == subject)
                .all(|row| row.provider.symbol == provider)
        } else {
            targets.iter().all(|target| {
                selections()
                    .find(|row| {
                        row.subject.symbol == subject
                            && row
                                .target
                                .is_none_or(|chosen| chosen.canonical_name() == *target)
                    })
                    .is_some_and(|row| row.provider.symbol == provider)
            })
        };
        let binding = typed_trees_to_prepared_typed_trees::ExplicitProviderBinding {
            requirement_symbol_id: subject.raw(),
            provider_symbol_id: provider.raw(),
            kind: prepared_source::side_table::ProviderBindingKind::BoundaryRequirement,
        };
        if consistent {
            if !extent_providers.contains(&binding) {
                extent_providers.push(binding);
            }
        } else {
            has_target_varying_providers = true;
        }
    }
    let typed_nodes = stats.typed.total_node_count;
    let resolved_tests = test_bindings
        .iter()
        .map(|binding| binding.resolve(&typed, &source.parsed.files))
        .collect::<Result<Vec<_>, _>>()?;
    let adapters = resolved_tests
        .iter()
        .filter_map(|test| test.adapter_request())
        .collect::<Vec<_>>();
    drop(inputs);
    let mut prepared_side_table = timings.record_scope_counted(
        stages::PREPARE,
        |_| {
            typed_trees_to_prepared_typed_trees::prepare_syntax_side_table_with_adapters(
                &typed.ast,
                &typed.dense_index,
                &typed.resolved,
                &typed.typed,
                typed_trees_to_prepared_typed_trees::PreparationOptions {
                    specialization_requests: &request.specialization_requests,
                    explicit_provider_bindings: &extent_providers,
                },
                &adapters,
            )
        },
        |prepared| {
            artifacts::compile_timings::BoundaryCounts::new(
                typed_nodes,
                "typed_nodes",
                crate::driver::frontend_stats::PreparedStageCounts::from_side_table(prepared)
                    .machine_count,
                "prepared_bodies",
            )
        },
    );
    let mut preparation = ProductStep::begin(
        timings,
        StageMeta::new(
            "Product/settle constants",
            "PreparedTypedTrees",
            "SettledConstants",
        ),
    );
    // Pure initializer calls are deferred by scalar folding. Execute them as
    // checked Psi before product reachability can treat them as runtime calls.
    let settle_result =
        crate::driver::prepare_typed_source::settle_stage04_side_table_constants_with_providers(
            &typed,
            &mut prepared_side_table,
            &request.compile_time_requests,
            crate::compile_time_invocations::ConstantProviderInputs {
                targets,
                explicit: &prepared_product.providers,
                defaults: &prepared_product.default_providers,
            },
        );
    if let Err(ref diagnostics) = settle_result
        && diagnostics.iter().any(|diagnostic| {
            diagnostic.refusal_kind
                == Some(diagnostics::RefusalKind::Driver(
                    diagnostics::DriverRefusalKind::ConstantProviderInvalid,
                ))
        })
    {
        return Err(settle_result.unwrap_err());
    }
    let has_unresolved_array_extent = typed.typed.type_pool.array_extents.iter().any(|extent| {
        matches!(
            extent,
            typed_trees::side_table::FixedArrayExtent::Expression {
                expression_slot,
                ..
            } if prepared_side_table
                .expression_const_value(*expression_slot)
                .is_none()
        )
    });
    if extent_target_override.is_none()
        && has_target_varying_providers
        && (settle_result.is_err() || has_unresolved_array_extent)
    {
        let candidate_targets: Vec<&str> = if targets.len() > 1 {
            targets.to_vec()
        } else if targets.is_empty() {
            let mut inferred = Vec::new();
            for row in selections() {
                if let Some(chosen) = row.target {
                    let target_name = chosen.canonical_name();
                    if !inferred.contains(&target_name) {
                        inferred.push(target_name);
                    }
                }
            }
            inferred
        } else {
            Vec::new()
        };
        // Deduplicate targets that share the exact same `(subject, provider)`
        // binding profile so we only re-run the pipeline once per distinct
        // provider cohort instead of once per target.
        let mut seen_profile_entries: Vec<(u32, u32)> = Vec::new();
        let mut seen_profile_ranges: Vec<(usize, usize)> = Vec::new();
        let mut profile_scratch: Vec<(u32, u32)> = Vec::new();
        let mut cohort_targets: Vec<&str> = Vec::new();
        for target_name in candidate_targets {
            profile_scratch.clear();
            profile_scratch.extend(
                selections()
                    .filter(|row| {
                        row.target
                            .is_none_or(|chosen| chosen.canonical_name() == target_name)
                    })
                    .map(|row| (row.subject.symbol.raw(), row.provider.symbol.raw())),
            );
            profile_scratch.sort_unstable();
            profile_scratch.dedup();
            let already_seen = seen_profile_ranges.iter().any(|&(start, end)| {
                &seen_profile_entries[start..end] == profile_scratch.as_slice()
            });
            if !already_seen {
                let start = seen_profile_entries.len();
                seen_profile_entries.extend_from_slice(&profile_scratch);
                seen_profile_ranges.push((start, seen_profile_entries.len()));
                cohort_targets.push(target_name);
            }
        }
        if cohort_targets.len() > 1 {
            drop(preparation);
            let mut declaration_usage = declaration_usage;
            let mut review_declarations = review_declarations;
            let mut final_compiled = None;
            let last_index = cohort_targets.len() - 1;
            for (cohort_index, &cohort_target) in cohort_targets.iter().enumerate() {
                let compiled = compile_product_for_extent_target(
                    source,
                    explicit_entry_machine,
                    if cohort_index == last_index {
                        declaration_usage.take()
                    } else {
                        None
                    },
                    timings,
                    if cohort_index == last_index {
                        review_declarations.take()
                    } else {
                        None
                    },
                    test_bindings,
                    Some(cohort_target),
                    imported_interfaces,
                )?;
                final_compiled = Some(compiled);
            }
            return Ok(final_compiled.expect("cohort_targets has at least two entries"));
        }
    }
    settle_result?;
    preparation.next(StageMeta::new(
        "Product/declaration usage",
        "PreparedTypedTrees",
        "DeclarationUsage",
    ));
    let mut layout_targets: Vec<layout_plans::LayoutTargetFacts> = prepared_product
        .roster
        .layout_scopes
        .iter()
        .filter_map(|scope| scope.facts.clone())
        .collect();
    layout_targets.sort_by(|left, right| left.profile.cmp(&right.profile));
    layout_targets.dedup_by(|left, right| left.profile == right.profile);
    if let Some(usage) = declaration_usage {
        usage.observe_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &prepared_side_table,
            &source.parsed.files,
            crate::driver::declaration_usage::AdvisoryRoots::Product {
                entry: entry_machine_name.as_deref(),
                bindings: &prepared_product.root_bindings,
                subject: source.product.subject,
            },
        );
    }

    preparation.next(StageMeta::new(
        "Product/select roots",
        "PreparedTypedTrees",
        "EntryContracts",
    ));
    let find_spec_by_machine_name = |name: &str| {
        prepared_side_table
            .specs
            .iter()
            .enumerate()
            .find_map(|(slot_index, spec)| {
                if spec.is_nested {
                    return None;
                }
                let handle = typed
                    .ast
                    .root_item_handles()
                    .iter()
                    .copied()
                    .find(|&handle| {
                        typed.dense_index.item_slot(handle) == Some(spec.declaration_index)
                    })?;
                let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle) else {
                    return None;
                };
                let span = machine.name.source_span();
                let is_user_product = source.parsed.files.get(span.source_id).is_some_and(|file| {
                    file.origin == source_admission::SourceOrigin::User
                        && file.dependency_scope == source_provenance::DependencyScope::Product
                });
                (is_user_product && machine.name.as_str(&typed.ast) == name)
                    .then(|| prepared_source::side_table::SpecId::from_zero_based(slot_index))
            })
    };
    let test_specs = resolved_tests
        .iter()
        .map(|test| test.entry_spec(&prepared_side_table))
        .collect::<Result<Vec<_>, _>>()?;
    let entry_specialization = test_specs
        .first()
        .copied()
        .or(entry_specialization)
        .or_else(|| explicit_entry_machine.and_then(find_spec_by_machine_name));
    let entry_specialization = if entry_specialization.is_none()
        && let Some(binding) = prepared_product.root_bindings.iter().find(|binding| {
            selected_binding
                .as_ref()
                .is_none_or(|selected| binding.slot == selected.slot)
        }) {
        Some(
            crate::driver::side_table_pipeline::entry_specialization_for_symbol(
                &prepared_side_table,
                binding.implementation_symbol,
            )?,
        )
    } else {
        entry_specialization
    };

    struct PreparedSideTableEntryContract<'a> {
        target_name: &'a str,
        entry_symbol_id: u32,
        boundary_schema: &'a str,
        semantic_arrival_requirement: &'a str,
        physical_arrival_requirement: Option<String>,
        physical_parameters: Vec<String>,
        physical_result: Option<String>,
        physical_source_digest: [u8; 32],
        policy_symbol_id: Option<u32>,
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    }

    let mut prepared_entry_contracts: Vec<PreparedSideTableEntryContract<'_>> = Vec::new();
    let mut extra_root_symbols: Vec<u32> = prepared_product
        .policy
        .native_export_machines
        .iter()
        .map(|export| export.symbol.raw())
        .collect();
    for test in &resolved_tests {
        extra_root_symbols.push(test.test.raw());
        if let Some(adapter) = test.adapter
            && !extra_root_symbols.contains(&adapter.raw())
        {
            extra_root_symbols.push(adapter.raw());
        }
    }
    for binding in &prepared_product.callback_bindings {
        if !extra_root_symbols.contains(&binding.implementation_symbol.raw()) {
            extra_root_symbols.push(binding.implementation_symbol.raw());
        }
    }
    for binding in &prepared_product.root_bindings {
        if !extra_root_symbols.contains(&binding.implementation_symbol.raw()) {
            extra_root_symbols.push(binding.implementation_symbol.raw());
        }
        let Some((profile, slot)) = source.product.targets.iter().find_map(|profile| {
            profile
                .entry_slot_for_binding(&binding.slot)
                .map(|slot| (profile, slot))
        }) else {
            continue;
        };
        source.product.deployment_entry(profile.name)?;
        if !source.product.calling_targets.is_empty()
            && !source.product.calling_targets.contains(&profile.name)
        {
            continue;
        }
        let (Some(contract), Some(boundary_schema)) = (
            profile.entry_contract.as_ref(),
            slot.boundary_schema.or(profile.boundary_schema),
        ) else {
            continue;
        };
        if prepared_entry_contracts
            .iter()
            .any(|entry| entry.target_name == profile.name)
        {
            continue;
        }
        let custody = match contract.package_owner {
            Some(owner) => {
                semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(owner)
            }
            None => semantic_vocabulary::compiler_evaluation::DeclarationCustody::ToolchainContract,
        };
        let parents = select_program_entry_contract_from_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &source.parsed.files,
            profile,
            Some(boundary_schema),
        )?
        .parents(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            boundary_schema,
        )
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
        let policy_symbol_id = parents.policy.map(|policy| policy.raw());
        if let Some(policy) = policy_symbol_id
            && !extra_root_symbols.contains(&policy)
        {
            extra_root_symbols.push(policy);
        }
        let physical_arrival_requirement = parents.arrival;
        let physical_parameters = parents.parameters;
        let physical_result = parents.result;

        prepared_entry_contracts.push(PreparedSideTableEntryContract {
            target_name: profile.name,
            entry_symbol_id: binding.implementation_symbol.raw(),
            boundary_schema,
            semantic_arrival_requirement: slot.entry.semantic_arrival_requirement,
            physical_arrival_requirement,
            physical_parameters,
            physical_result,
            physical_source_digest: contract.source_digest,
            policy_symbol_id,
            custody,
        });
    }

    let opaque_representations = prepared_product
        .policy
        .representations
        .iter()
        .map(|selection| {
            let application = member_identities::opaque_representation_application(
                &typed,
                &source.parsed.files,
                selection,
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid)
                        .with_source_span(selection.source_span),
                ]
            })?;
            Ok(
                prepared_typed_trees_to_lowered_program::SideTableOpaqueRepresentationInput {
                    opaque_symbol_id: selection.opaque_symbol.raw(),
                    carrier_symbol_id: selection.carrier_symbol.raw(),
                    carrier_type_reference: selection.carrier_type_reference,
                    application,
                },
            )
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;

    let targets = judge_product_roster::lowering_targets(&source.product)?;
    let numeric_support: Vec<_> = source
        .product
        .targets
        .iter()
        .map(|target| &target.numeric_support)
        .collect();
    let target = prepared_typed_trees_to_lowered_program::SideTableTarget {
        numeric_support: &numeric_support,
        address_type: targets.address_model.map_or_else(
            semantic_vocabulary::IntegerType::supported_address_representation,
            |model| model.carrier.as_checking(),
        ),
        cpu_feature_policies: &targets.cpu_feature_policies,
        opaque_representations: &opaque_representations,
        native_services: &[],
    };
    let mut entry_specialization = entry_specialization;
    let review_all = review_declarations.is_some();
    let declaration_only =
        entry_specialization.is_none() && prepared_product.policy.native_export_machines.is_empty();
    let root_purpose = if explicit_entry_machine.is_some() || review_all || declaration_only {
        terminal_check_tables::RootPurpose::Inspection
    } else {
        terminal_check_tables::RootPurpose::Execution
    };
    let inspection_start = extra_root_symbols.len();
    if review_all || declaration_only {
        // Ordinary declaration products own roots only in their selected
        // subject. Dependency machines enter through calls and selected providers.
        // Explicit package review retains the entire selected graph.
        let user_product_sources: Vec<source_text::SourceId> = source
            .parsed
            .files
            .selected_files()
            .filter(|file| is_subject_root_file(file, source.product.subject, review_all))
            .map(|file| file.source_id)
            .collect();
        if !user_product_sources.is_empty() {
            for &handle in typed.ast.root_item_handles() {
                // A declaration-only product has no entry to pull its witnesses
                // into the call graph. Check each concrete member on its own.
                if let syntax_trees::item::Item::Conformance(implementation) =
                    typed.ast.root_item(handle)
                    && implementation.type_parameters.is_empty()
                    && user_product_sources
                        .contains(&implementation.trait_name.source_span().source_id)
                    && let Some(owner) = typed.resolved.item_symbol(&typed.dense_index, handle)
                {
                    for (ordinal, member) in typed
                        .ast
                        .items
                        .conformance_members(implementation.members)
                        .iter()
                        .enumerate()
                    {
                        if matches!(member, syntax_trees::item::ConformanceMember::Machine(machine) if machine.type_parameters.is_empty())
                            && let Some(symbol) = typed
                                .resolved
                                .conformance_member_symbol(owner.raw(), ordinal)
                            && !extra_root_symbols.contains(&symbol.raw())
                        {
                            extra_root_symbols.push(symbol.raw());
                        }
                    }
                }
                if let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle)
                    && machine.type_parameters.is_empty()
                    && user_product_sources.contains(&machine.name.source_span().source_id)
                    && let Some(sym) = typed.resolved.item_symbol(&typed.dense_index, handle)
                    && !extra_root_symbols.contains(&sym.raw())
                {
                    extra_root_symbols.push(sym.raw());
                    // With no authored entry, Stage 05 otherwise takes the
                    // primary file, which may be the already executed Build.
                    // Anchor its implicit root in the reviewed Product so
                    // boundary lookup uses the correct declaration scope.
                    if review_declarations.is_some()
                        && entry_specialization.is_none()
                        && prepared_product.policy.native_export_machines.is_empty()
                        && !machine.bodyless
                        && !machine.boundary
                        && machine.satisfies.is_empty()
                        && source
                            .parsed
                            .files
                            .get(machine.name.source_span().source_id)
                            .is_some_and(|file| {
                                file.package_identity == source.product.subject
                                    && source.parsed.files.source_is_selected(file.source_id)
                            })
                    {
                        entry_specialization =
                            prepared_side_table.find_monomorphic_specialization(sym.raw());
                    }
                }
            }
        }
    } else if explicit_entry_machine.is_none() {
        // Check uncalled monomorphic runtime machines authored in the subject
        // package so unreachable proof/domain violations still fail closed.
        let user_product_sources: Vec<source_text::SourceId> = source
            .parsed
            .files
            .selected_files()
            .filter(|file| is_subject_root_file(file, source.product.subject, false))
            .map(|file| file.source_id)
            .collect();
        if !user_product_sources.is_empty() {
            let excluded_test_helpers = unselected_test_only_helper_symbols(
                &typed,
                &prepared_side_table,
                &source.parsed.files,
                &source.parsed.imports,
                &source.product,
                entry_specialization,
                &extra_root_symbols,
                &user_product_sources,
            );
            for &handle in typed.ast.root_item_handles() {
                if let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle)
                    && !machine.boundary
                    && !machine.bodyless
                    && machine.satisfies.is_empty()
                    && machine.type_parameters.is_empty()
                    && user_product_sources.contains(&machine.name.source_span().source_id)
                    && let Some(sym) = typed.resolved.item_symbol(&typed.dense_index, handle)
                    && !typed.resolved.deferred_body_symbols.contains(&sym)
                    && !excluded_test_helpers.contains(&sym.raw())
                    && !extra_root_symbols.contains(&sym.raw())
                {
                    extra_root_symbols.push(sym.raw());
                }
            }
        }
    }
    let inspected_subject_roots = inspection_start..extra_root_symbols.len();

    use prepared_typed_trees_to_lowered_program::side_table_lowering::{
        DeclaredBoundaryMethod, PreparedProviderSelection, SideTableCallingPolicySpec,
        calling_policy_spec_for_trait,
    };

    let mut fallback_targets: Vec<&str> = source
        .product
        .calling_targets
        .iter()
        .chain(source.product.realization_targets.iter())
        .copied()
        .collect();
    fallback_targets.sort_unstable();
    fallback_targets.dedup();

    preparation.next(StageMeta::new(
        "Product/select providers",
        "EntryContracts",
        "ProviderSelections",
    ));
    let mut provider_conformance_symbols: Vec<(u32, bool)> = Vec::new();
    let mut calling_policy_specs: Vec<SideTableCallingPolicySpec> = Vec::new();
    let mut prepared_provider_selections: Vec<PreparedProviderSelection> = Vec::new();
    for selection in prepared_product
        .providers
        .iter()
        .chain(prepared_product.default_providers.iter())
        .chain(prepared_product.provider_exports.iter())
    {
        let exported = prepared_product.provider_exports.iter().any(|candidate| {
            candidate.subject.same_slot(&selection.subject)
                && candidate.provider.symbol == selection.provider.symbol
        });
        let Some(trait_def) = typed.ast.root_item_handles().iter().find_map(|&handle| {
            if typed.resolved.item_symbol(&typed.dense_index, handle)
                != Some(selection.subject.symbol)
            {
                return None;
            }
            let syntax_trees::item::Item::Trait(trait_def) = typed.ast.root_item(handle) else {
                return None;
            };
            trait_def.is_boundary.then_some(trait_def)
        }) else {
            continue;
        };
        let selected_operator_member: Option<&str> = selection
            .subject
            .path
            .rsplit_once("::")
            .and_then(|(owner, member)| {
                let owner_leaf = owner.rsplit("::").next().unwrap_or(owner);
                (owner_leaf == trait_def.name.as_str(&typed.ast)).then_some(member)
            });
        let Some(provider_item_handle) =
            typed
                .ast
                .root_item_handles()
                .iter()
                .copied()
                .find(|&handle| {
                    typed.resolved.item_symbol(&typed.dense_index, handle)
                        == Some(selection.provider.symbol)
                })
        else {
            continue;
        };
        let mut member_overrides: Vec<(String, u32)> = Vec::new();
        let (conf_sym, provider_name, provider_source_id, is_conformance_provider) = match typed
            .ast
            .root_item(provider_item_handle)
        {
            syntax_trees::item::Item::Conformance(conformance) => {
                let Some(provider_trait) =
                    typed.resolved.conformance_trait(selection.provider.symbol)
                else {
                    let msg = if selected_operator_member.is_some() {
                        format!(
                            "provider `{}` cannot cover boundary-operator family `{}`",
                            selection.provider.path, selection.subject.path
                        )
                    } else {
                        "selected provider does not implement the resolved boundary service"
                            .to_owned()
                    };
                    return Err(vec![Diagnostic::error(msg)]);
                };
                if !typed
                    .typed
                    .qualifications
                    .provides_service(provider_trait.raw(), selection.subject.symbol.raw())
                {
                    let msg = if selected_operator_member.is_some() {
                        format!(
                            "provider `{}` cannot cover boundary-operator family `{}`",
                            selection.provider.path, selection.subject.path
                        )
                    } else {
                        "selected provider does not implement the resolved boundary service"
                            .to_owned()
                    };
                    return Err(vec![Diagnostic::error(msg)]);
                }
                let name = conformance
                    .alias
                    .as_ref()
                    .map(|alias| alias.as_str(&typed.ast))
                    .unwrap_or(&selection.provider.path)
                    .to_owned();
                (
                    selection.provider.symbol.raw(),
                    name,
                    conformance.trait_name.source_span().source_id,
                    true,
                )
            }
            syntax_trees::item::Item::Const(constant) => {
                let check_const_schema = |const_item: &syntax_trees::item::ConstDefinition| -> Result<(), Vec<Diagnostic>> {
                        let Some(const_trait) = typed
                            .resolved
                            .type_symbol(&typed.dense_index, const_item.declaration.type_reference)
                        else {
                            return Err(vec![Diagnostic::error(format!(
                                "provider constant `{}` has a different schema than `{}`",
                                const_item.declaration.name.as_str(&typed.ast),
                                trait_def.name.as_str(&typed.ast),
                            ))]);
                        };
                        if !typed
                            .typed
                            .qualifications
                            .provides_service(const_trait.raw(), selection.subject.symbol.raw())
                        {
                            return Err(vec![Diagnostic::error(format!(
                                "provider constant `{}` has a different schema than `{}`",
                                const_item.declaration.name.as_str(&typed.ast),
                                trait_def.name.as_str(&typed.ast),
                            ))]);
                        }
                        Ok(())
                    };
                check_const_schema(constant)?;
                // Follow direct forwarding chains (`const Pick: Service = Native; const Forward: Service = Pick;`).
                let mut forwarded_conformance: Option<(
                    symbol_resolved_trees::side_table::SymbolId,
                    &syntax_trees::item::ConformanceItem,
                )> = None;
                let mut cur_const_handle = provider_item_handle;
                let mut cur_const = constant;
                for _ in 0..32 {
                    let Some(init_sym) = typed
                        .resolved
                        .expression_symbol(&typed.dense_index, cur_const.initializer)
                    else {
                        break;
                    };
                    let Some(target_handle) =
                        typed.ast.root_item_handles().iter().copied().find(|&h| {
                            typed.resolved.item_symbol(&typed.dense_index, h) == Some(init_sym)
                        })
                    else {
                        break;
                    };
                    match typed.ast.root_item(target_handle) {
                        syntax_trees::item::Item::Conformance(conf) => {
                            forwarded_conformance = Some((init_sym, conf));
                            break;
                        }
                        syntax_trees::item::Item::Const(next_const) => {
                            check_const_schema(next_const)?;
                            cur_const_handle = target_handle;
                            cur_const = next_const;
                        }
                        _ => break,
                    }
                }
                if let Some((target_sym, conformance)) = forwarded_conformance {
                    let Some(provider_trait) = typed.resolved.conformance_trait(target_sym) else {
                        return Err(vec![Diagnostic::error(
                            "provider belongs to a different schema than declared",
                        )]);
                    };
                    if !typed
                        .typed
                        .qualifications
                        .provides_service(provider_trait.raw(), selection.subject.symbol.raw())
                    {
                        return Err(vec![Diagnostic::error(
                            "provider belongs to a different schema than declared",
                        )]);
                    }
                    let name = conformance
                        .alias
                        .as_ref()
                        .map(|alias| alias.as_str(&typed.ast))
                        .unwrap_or(&selection.provider.path)
                        .to_owned();
                    (
                        target_sym.raw(),
                        name,
                        conformance.trait_name.source_span().source_id,
                        true,
                    )
                } else {
                    let side_table_ctx =
                        crate::compile_time_invocations::side_table::SideTableContext {
                            syntax: &typed.ast,
                            dense_index: &typed.dense_index,
                            resolved: &typed.resolved,
                            typed: &typed.typed,
                            prepared: &prepared_side_table,
                        };
                    let evaluated_fields =
                        crate::compile_time_invocations::evaluate_provider_constant_fields(
                            &side_table_ctx,
                            cur_const_handle,
                        )?;
                    for (field_name, decl_span) in evaluated_fields {
                        let target_sym = typed.ast.root_item_handles().iter().find_map(|&h| {
                            match typed.ast.root_item(h) {
                                syntax_trees::item::Item::Machine(machine)
                                    if machine.name.source_span() == decl_span =>
                                {
                                    typed.resolved.item_symbol(&typed.dense_index, h)
                                }
                                syntax_trees::item::Item::Conformance(conf) => {
                                    let csym = typed.resolved.item_symbol(&typed.dense_index, h)?;
                                    typed
                                        .ast
                                        .items
                                        .conformance_members(conf.members)
                                        .iter()
                                        .enumerate()
                                        .find_map(|(ordinal, member)| match member {
                                            syntax_trees::item::ConformanceMember::Machine(m)
                                                if m.name.source_span() == decl_span =>
                                            {
                                                typed
                                                    .resolved
                                                    .conformance_member_symbol(csym.raw(), ordinal)
                                            }
                                            _ => None,
                                        })
                                }
                                _ => None,
                            }
                        });
                        let Some(sym) = target_sym else {
                            return Err(vec![Diagnostic::error(format!(
                                "provider constant `{}` field `{field_name}` did not resolve to a declared machine",
                                selection.provider.path
                            ))]);
                        };
                        member_overrides.push((field_name, sym.raw()));
                    }
                    (
                        selection.provider.symbol.raw(),
                        constant.declaration.name.as_str(&typed.ast).to_owned(),
                        constant.declaration.name.source_span().source_id,
                        false,
                    )
                }
            }
            syntax_trees::item::Item::Data(_)
            | syntax_trees::item::Item::Trait(_)
            | syntax_trees::item::Item::Machine(_)
            | syntax_trees::item::Item::TypeAlias(_)
            | syntax_trees::item::Item::Domain(_)
            | syntax_trees::item::Item::Capability(_)
            | syntax_trees::item::Item::Measure(_)
            | syntax_trees::item::Item::Package(_)
            | syntax_trees::item::Item::Use(_) => continue,
        };
        if is_conformance_provider {
            let rooted = prepared_product.providers.contains(selection) || exported;
            if let Some((_, prior_rooted)) = provider_conformance_symbols
                .iter_mut()
                .find(|(symbol, _)| *symbol == conf_sym)
            {
                *prior_rooted |= rooted;
            } else {
                provider_conformance_symbols.push((conf_sym, rooted));
            }
        }
        let schema_name = trait_def.name.as_str(&typed.ast).to_owned();
        let package = source
            .parsed
            .files
            .get(provider_source_id)
            .and_then(|file| file.package_identity)
            .or(source.product.subject);
        let custody = match package {
            Some(pkg) => semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(pkg),
            None => semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
        };
        let mut methods = DeclaredBoundaryMethod::for_trait_with_parents(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            selection.subject.symbol,
            trait_def,
        )
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
        if let Some(member_name) = selected_operator_member {
            methods.retain(|method| {
                method.method_name == member_name
                    && typed
                        .ast
                        .items
                        .state_signature(method.requirement.signature)
                        .spelling
                        .is_some()
            });
        }
        if methods.is_empty() {
            continue;
        }
        if let Some(policy_spec) = calling_policy_spec_for_trait(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            selection.subject.symbol.raw(),
            trait_def,
        )
        .map_err(|reason| {
            vec![Diagnostic::error(reason).with_source_span(trait_def.name.source_span())]
        })? && !calling_policy_specs
            .iter()
            .any(|existing| existing.owner_trait_symbol == policy_spec.owner_trait_symbol)
        {
            calling_policy_specs.push(policy_spec);
        }
        let trait_source_id = trait_def.name.source_span().source_id;
        let target_names: Vec<&str> = match selection.target {
            Some(target) => vec![target.canonical_name()],
            None if fallback_targets.is_empty() && exported => {
                vec![source.product.build_host.canonical_name()]
            }
            None => fallback_targets.clone(),
        };
        for target_name in target_names {
            let selected_for_static_slot = prepared_product
                .providers
                .iter()
                .chain(prepared_product.default_providers.iter())
                .any(|candidate| {
                    candidate.subject.same_slot(&selection.subject)
                        && candidate.provider.symbol == selection.provider.symbol
                        && candidate
                            .target
                            .is_none_or(|target| target.canonical_name() == target_name)
                });
            if prepared_provider_selections.iter().any(|row| {
                row.selected == selected_for_static_slot
                    && row.target_name == target_name
                    && row.trait_symbol_id == selection.subject.symbol.raw()
                    && row.schema_application == selection.subject.application
                    && row.conformance_symbol_id == conf_sym
                    && row.provider_application == selection.provider.application
            }) {
                continue;
            }
            let trait_file = source.parsed.files.get(trait_source_id);
            let trait_package = trait_file.and_then(|file| file.package_identity);
            let trait_is_toolchain = prepared_entry_contracts.iter().any(|entry| {
                entry.target_name == target_name
                    && match entry.custody {
                        semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(
                            owner,
                        ) => trait_package == Some(owner),
                        semantic_vocabulary::compiler_evaluation::DeclarationCustody::ToolchainContract
                        | semantic_vocabulary::compiler_evaluation::DeclarationCustody::Toolchain => {
                            trait_file.is_some_and(|file| {
                                !matches!(file.origin, source_files::SourceOrigin::User)
                            })
                        }
                        _ => false,
                    }
            });
            let (subject_type_args, _, subject_type_arg_domains) = selection
                .subject
                .application_graph
                .as_deref()
                .map(|graph| resolve_provider_application_type_args(&mut typed, graph))
                .unwrap_or_default();
            let (provider_type_args, provider_type_arg_refs, _) = selection
                .provider
                .application_graph
                .as_deref()
                .map(|graph| resolve_provider_application_type_args(&mut typed, graph))
                .unwrap_or_default();
            prepared_provider_selections.push(PreparedProviderSelection {
                composition_mode: selection.composition_mode,
                target_name: target_name.to_owned(),
                schema_name: schema_name.clone(),
                schema_application: selection.subject.application.clone(),
                trait_symbol_id: selection.subject.symbol.raw(),
                provider_name: provider_name.clone(),
                provider_application: selection.provider.application.clone(),
                conformance_symbol_id: conf_sym,
                subject_type_args,
                subject_type_arg_domains,
                provider_type_args,
                provider_type_arg_refs,
                package,
                custody,
                selected: selected_for_static_slot,
                trait_is_toolchain,
                exported,
                methods: methods.clone(),
                member_overrides: member_overrides.clone(),
            });
        }
    }

    // Reject distinct selected providers on the same target that share an inherited boundary receiver.
    for (first_idx, first) in prepared_provider_selections.iter().enumerate() {
        if !first.selected {
            continue;
        }
        for second in &prepared_provider_selections[first_idx + 1..] {
            if !second.selected
                || first.target_name != second.target_name
                || first.conformance_symbol_id == second.conformance_symbol_id
                || first.trait_symbol_id == second.trait_symbol_id
            {
                continue;
            }
            for method_a in &first.methods {
                let inherited = method_a.requirement.owner.raw() != first.trait_symbol_id
                    || method_a.requirement.owner.raw() != second.trait_symbol_id;
                if inherited
                    && second
                        .methods
                        .iter()
                        .any(|method_b| method_b.requirement == method_a.requirement)
                {
                    return Err(vec![Diagnostic::error(format!(
                        "selected providers `{}` and `{}` on target `{}` share an inherited boundary receiver `{}`",
                        first.provider_name,
                        second.provider_name,
                        first.target_name,
                        method_a.requirement_name,
                    ))]);
                }
            }
        }
    }

    collect_user_providers(
        &typed,
        &source.parsed.files,
        review_all,
        source.product.subject,
        &mut provider_conformance_symbols,
        &mut prepared_provider_selections,
    )?;

    // Record native bindings targeting requirements with default bodies before
    // target filtering so reached dependency bindings are still judged against
    // the lowered requirement set.
    let default_body_native_bindings: Vec<(
        prepared_typed_trees_to_lowered_program::side_table_lowering::BoundaryRequirement,
        String,
        source_text::SourceSpan,
    )> = prepared_product
        .native_supplies
        .iter()
        .filter(|supply| supply.selection.resolved.has_default_body)
        .map(|supply| {
            (
                supply.selection.resolved.requirement,
                supply.selection.resolved.identity().to_owned(),
                supply.selection.source_span,
            )
        })
        .collect();

    // Full package review retains declarations for every admitted target, including
    // their callback registration sites. Keep the same ABI and supply evidence
    // for those sites. Executable products still select their requested targets.
    if !review_all && !fallback_targets.is_empty() {
        prepared_product
            .native_supplies
            .retain(|supply| fallback_targets.contains(&supply.selection.target.canonical_name()));
    }
    let mut native_services = Vec::new();
    if !prepared_product.native_supplies.is_empty() {
        use prepared_typed_trees_to_lowered_program::side_table_lowering::{
            NativeServiceInput, native_calling_policy,
        };
        // Local Build bindings need checked declarations even without a source
        // call. Captured bindings carry their producer's checked commitment.
        for supply in &prepared_product.native_supplies {
            if matches!(
                supply.selection.origin,
                native_binding_declarations::NativeBindingOrigin::Local { .. }
            ) {
                let member = supply.selection.resolved.member.raw();
                if !extra_root_symbols.contains(&member) {
                    extra_root_symbols.push(member);
                }
            }
        }
        for &handle in typed.ast.root_item_handles() {
            let syntax_trees::item::Item::Trait(definition) = typed.ast.root_item(handle) else {
                continue;
            };
            let Some(symbol) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
                continue;
            };
            let selected = prepared_product
                .native_supplies
                .iter()
                .filter(|supply| supply.selection.resolved.requirement.owner == symbol)
                .map(|supply| &supply.selection.resolved)
                .collect::<Vec<_>>();
            if selected.is_empty() {
                continue;
            }
            let span = definition.name.source_span();
            let refusal = |reason| vec![Diagnostic::error(reason).with_source_span(span)];
            let policy =
                native_calling_policy(&typed.ast, &typed.dense_index, &typed.resolved, definition)
                    .map_err(refusal)?;
            if let Some(plan) = policy
                && !extra_root_symbols.contains(&plan.raw())
            {
                extra_root_symbols.push(plan.raw());
            }
            use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
            let custody = source
                .parsed
                .files
                .get(span.source_id)
                .and_then(|file| file.package_identity)
                .or(source.product.subject)
                .map_or(DeclarationCustody::UnownedUser, DeclarationCustody::Package);
            native_services.push(NativeServiceInput {
                custody,
                service: &selected[0].service,
                selected: selected.iter().map(|method| method.requirement).collect(),
                policy,
            });
        }
    }
    // Always validate that every authored LayoutStorage<Value, Policy> pairs Value
    // with a Policy supplying Layout<Value>, even when no target demands its geometry.
    crate::compile_time_invocations::validate_layout_storage_applications_from_side_tables(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
    )?;
    preparation.next(StageMeta::new(
        "Product/settle layouts",
        "ProviderSelections",
        "LayoutPlans",
    ));
    // Settle only LayoutStorage<Value, Policy> types demanded by each target scope's
    // reachable roots and target-specific provider choices (or all of them during full
    // package review).
    if review_all {
        if layout_targets.is_empty() {
            layout_targets.push(layout_plans::LayoutTargetFacts {
                profile: "linux_x86_64".into(),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 4,
                case_tag_alignment: 4,
                little_endian: true,
            });
        }
        crate::compile_time_invocations::settle_demanded_layout_storage_plans_from_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
            &mut prepared_side_table,
            &layout_targets,
            None,
        )?;
    } else if prepared_product.root_bindings.is_empty()
        && prepared_product.providers.is_empty()
        && prepared_product.default_providers.is_empty()
        && prepared_product.native_supplies.is_empty()
        && entry_specialization.is_some()
    {
        // Standalone source compilation without a Build roster.
        if layout_targets.is_empty() {
            layout_targets.push(layout_plans::LayoutTargetFacts {
                profile: "linux_x86_64".into(),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 4,
                case_tag_alignment: 4,
                little_endian: true,
            });
        }
        let demanded = collect_demanded_layout_storage_types_for_scope(
            &typed,
            &prepared_side_table,
            LayoutRoots::Product {
                entry: entry_specialization,
                symbols: &extra_root_symbols,
            },
            &[],
            &prepared_provider_selections,
            None,
        );
        for target_facts in &layout_targets {
            crate::compile_time_invocations::settle_demanded_layout_storage_plans_for_target_from_side_tables(
                &typed.ast,
                &typed.dense_index,
                &typed.resolved,
                &typed.typed,
                &mut prepared_side_table,
                target_facts,
                &demanded,
            )?;
        }
    } else {
        let inspected = &extra_root_symbols[inspected_subject_roots];
        for scope in &prepared_product.roster.layout_scopes {
            let mut scope_roots: Vec<u32> = scope
                .entry_declarations
                .iter()
                .map(|sym| sym.raw())
                .collect();
            // On an entryless target (e.g. a library package with target-keyed
            // `select_provider` rows), each explicit selection for this target is a root.
            if scope_roots.is_empty() {
                for explicit in &prepared_product.providers {
                    let matches_target = explicit
                        .target
                        .is_none_or(|target| target.canonical_name() == scope.target);
                    if matches_target {
                        let prov_sym = explicit.provider.symbol.raw();
                        if !scope_roots.contains(&prov_sym) {
                            scope_roots.push(prov_sym);
                        }
                    }
                }
            }
            let scope_entry_spec = if !scope.entry_declarations.is_empty() && scope.checks_subject {
                entry_specialization
            } else {
                None
            };
            if scope_roots.is_empty() && scope_entry_spec.is_none() && !scope.checks_subject {
                continue;
            }
            let collect = |roots| {
                collect_demanded_layout_storage_types_for_scope(
                    &typed,
                    &prepared_side_table,
                    roots,
                    &scope.providers,
                    &prepared_provider_selections,
                    Some(scope.target.as_str()),
                )
            };
            let mut demanded = collect(LayoutRoots::Product {
                entry: scope_entry_spec,
                symbols: &scope_roots,
            });
            if scope.checks_subject && !inspected.is_empty() {
                let roots = if declaration_only {
                    LayoutRoots::Recasts(inspected)
                } else {
                    LayoutRoots::Inspection(inspected)
                };
                for demand in collect(roots) {
                    if !demanded.contains(&demand) {
                        demanded.push(demand);
                    }
                }
            }
            if demanded.is_empty() {
                continue;
            }
            if let Some(target_facts) = &scope.facts {
                crate::compile_time_invocations::settle_demanded_layout_storage_plans_for_target_from_side_tables(
                    &typed.ast,
                    &typed.dense_index,
                    &typed.resolved,
                    &typed.typed,
                    &mut prepared_side_table,
                    target_facts,
                    &demanded,
                )?;
            } else {
                let data_name = crate::compile_time_invocations::layout_storage_data_name(
                    &typed.ast,
                    &typed.dense_index,
                    &typed.resolved,
                    &typed.typed,
                    demanded[0].layout_type_id,
                )
                .unwrap_or_else(|| "LayoutStorage".to_owned());
                return Err(vec![
                    Diagnostic::error(format!(
                        "layout policy for `{data_name}` on `{}`: target has no complete layout facts",
                        scope.target
                    ))
                    .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                ]);
            }
        }
    }
    stats.record_prepared_side_table(&prepared_side_table);

    preparation.next(StageMeta::new(
        "Product/close native bindings",
        "NativeSupplies",
        "NativeSpecializations",
    ));
    let mut closed_native_specializations = Vec::new();
    for supply in &prepared_product.native_supplies {
        if supply.selection.resolved.applied_operands.is_empty() {
            continue;
        }
        let mut const_overrides = Vec::new();
        let mut all_const_u64 = true;
        for (slot, operand) in supply
            .selection
            .resolved
            .applied_operands
            .iter()
            .enumerate()
        {
            match operand {
                native_binding_declarations::AppliedRequirementOperand::Const(atom) => {
                    if let Some(value) = atom
                        .strip_prefix("index-expression(integer(")
                        .and_then(|rest| rest.strip_suffix("))"))
                        .and_then(|digits| digits.parse::<u64>().ok())
                    {
                        const_overrides.push((slot, value));
                    } else {
                        all_const_u64 = false;
                        break;
                    }
                }
                native_binding_declarations::AppliedRequirementOperand::Callback(_) => {
                    all_const_u64 = false;
                    break;
                }
            }
        }
        if all_const_u64 && !const_overrides.is_empty() {
            let entry =
                prepared_typed_trees_to_lowered_program::side_table_lowering::ClosedNativeSpecialization {
                    requirement: supply.selection.resolved.requirement,
                    const_overrides,
                };
            if !closed_native_specializations.contains(&entry) {
                closed_native_specializations.push(entry);
            }
        }
    }

    let product_target = prepared_typed_trees_to_lowered_program::SideTableTarget {
        native_services: &native_services,
        ..target
    };
    let prepared_bodies = stats.prepared.machine_count;
    drop(preparation);
    let (
        mut elaboration,
        mathematics,
        mut extra_root_machines,
        lowered_requirements,
        collected_calls,
    ) = timings.record_result_counted(
        stages::LOWER,
        || {
            prepared_typed_trees_to_lowered_program::lower_from_side_tables_with_extra_roots_conformances_and_calls(
                prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                    syntax: &typed.ast,
                    dense_index: &typed.dense_index,
                    resolved: &typed.resolved,
                    typed: &typed.typed,
                    prepared: &prepared_side_table,
                    entry_specialization,
                },
                &source.parsed.files,
                &extra_root_symbols,
                &provider_conformance_symbols,
                &calling_policy_specs,
                &prepared_provider_selections,
                &closed_native_specializations,
                product_target,
            )
            .map_err(crate::driver::side_table_pipeline::lowering_diagnostics)
        },
        |result| match result {
            Ok((elaboration, ..)) => artifacts::compile_timings::BoundaryCounts::new(
                prepared_bodies,
                "prepared_bodies",
                elaboration.lowered_instruction_count(),
                "lowered_instructions",
            ),
            Err(_) => artifacts::compile_timings::BoundaryCounts::input(
                prepared_bodies,
                "prepared_bodies",
            ),
        },
    )?;
    let mut lowering = ProductStep::begin(
        timings,
        StageMeta::new(
            "Product/attach services",
            "LoweredProgram",
            "ServiceBindings",
        ),
    );
    stats.record_lowered_elaboration(&elaboration);

    // A source symbol and a lowered machine have independent number spaces.
    // Retain the exact plan while the source-to-machine mapping is available.
    let mut exports = Vec::with_capacity(prepared_product.policy.native_export_machines.len());
    for export in &prepared_product.policy.native_export_machines {
        let Some(machine) = extra_root_machines.machine_for_symbol(export.symbol.raw()) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "native export `{}` has no lowered machine",
                    export.declaration_path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(export.source_span),
            ]);
        };
        exports.push(LoweredExport {
            declaration_path: export.declaration_path.clone(),
            target: export.target,
            machine,
        });
    }

    // A native export inventory has no program entry. The free machine
    // Stage 05 used for diagnostics need not even be externally callable.
    if entry_specialization.is_none() && !review_all && !exports.is_empty() {
        elaboration.clear_program_entry();
        elaboration
            .private_helpers
            .retain(|helper| !exports.iter().any(|export| export.machine == *helper));
    }

    let total_physical_params: usize = prepared_entry_contracts
        .iter()
        .map(|entry| entry.physical_parameters.len())
        .sum();
    let mut physical_param_pool: Vec<&str> = Vec::with_capacity(total_physical_params);
    let mut physical_param_ranges: Vec<(usize, usize)> =
        Vec::with_capacity(prepared_entry_contracts.len());
    for entry in &prepared_entry_contracts {
        let start = physical_param_pool.len();
        physical_param_pool.extend(entry.physical_parameters.iter().map(String::as_str));
        physical_param_ranges.push((start, physical_param_pool.len()));
    }
    let entry_contract_inputs: Vec<_> = prepared_entry_contracts
        .iter()
        .zip(physical_param_ranges.iter())
        .map(|(entry, &(start, end))| {
            let policy_machine = entry
                .policy_symbol_id
                .and_then(|symbol| extra_root_machines.machine_for_symbol(symbol));
            prepared_typed_trees_to_lowered_program::SideTableEntryContractInput {
                target_name: entry.target_name,
                entry_machine: match test_specs.first() {
                    Some(&spec) => extra_root_machines.machine_for_spec(spec),
                    None => extra_root_machines.machine_for_symbol(entry.entry_symbol_id),
                },
                boundary_schema: entry.boundary_schema,
                semantic_arrival_requirement: entry.semantic_arrival_requirement,
                physical_arrival_requirement: entry.physical_arrival_requirement.as_deref(),
                physical_parameters: &physical_param_pool[start..end],
                physical_result: entry.physical_result.as_deref(),
                physical_source_digest: entry.physical_source_digest,
                policy_machine,
                custody: entry.custody,
            }
        })
        .collect();
    elaboration =
        prepared_typed_trees_to_lowered_program::side_table_lowering::attach_native_services(
            elaboration,
            &lowered_requirements,
            product_target.native_services,
            &extra_root_machines,
            &source.parsed.files,
        )
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
    let mut ff_updated_schemas = Vec::new();
    {
        let mut ff_updates: Vec<(
            semantic_vocabulary::BoundaryMachineId,
            String,
            usize,
            Option<String>,
            Option<String>,
        )> = Vec::new();
        for supply in &prepared_product.native_supplies {
            if let semantic_vocabulary::NativeBindingLocator::FunctionField(ref selector) =
                supply.selection.locator
                && let Ok(canonical_app) =
                    std::str::from_utf8(&selector.table.requirement_application)
                && !canonical_app.is_empty()
            {
                let owner_id = std::str::from_utf8(&selector.field.owner_identity)
                    .ok()
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned);
                let member_id = std::str::from_utf8(&selector.field.member_identity)
                    .ok()
                    .filter(|s| !s.is_empty())
                    .map(str::to_owned);
                for row in lowered_requirements
                    .iter()
                    .filter(|row| row.requirement == supply.selection.resolved.requirement)
                {
                    if !ff_updates.iter().any(|(id, ..)| *id == row.boundary) {
                        ff_updates.push((
                            row.boundary,
                            canonical_app.to_owned(),
                            selector.table.declaration_position as usize,
                            owner_id.clone(),
                            member_id.clone(),
                        ));
                    }
                }
            }
        }
        if !ff_updates.is_empty() {
            let mut identities = std::mem::take(&mut elaboration.module.identities).into_builder();
            let mut schema_renames: Vec<(String, String)> = Vec::new();
            for (boundary_id, canonical_app, table_pos, owner_id, member_id) in ff_updates {
                if let Some(boundary) = elaboration
                    .module
                    .interfaces
                    .boundary_machines
                    .iter_mut()
                    .find(|row| row.id == boundary_id)
                {
                    let table_structural_type = boundary
                        .parameter_order
                        .split_at_checked(table_pos)
                        .filter(|(_, rest)| {
                            rest.first() == Some(&terminal_psi::BoundaryParameterKind::Structural)
                        })
                        .and_then(|(prior, _)| {
                            let lane = prior
                                .iter()
                                .filter(|&&kind| {
                                    kind == terminal_psi::BoundaryParameterKind::Structural
                                })
                                .count();
                            boundary
                                .structural_parameters
                                .get(lane)
                                .map(|param| param.structural_type)
                        });
                    if let (Some(table_type_id), Some(owner_text), Some(member_text)) = (
                        table_structural_type,
                        owner_id.as_deref(),
                        member_id.as_deref(),
                    ) {
                        let target_type_id = elaboration
                            .module
                            .types
                            .structural_types
                            .iter()
                            .find(|ty| ty.id == table_type_id)
                            .and_then(|ty| match &ty.shape {
                                terminal_psi::StructuralTypeShape::Record {
                                    storage: terminal_psi::StructuralRecordStorage::AccessView(_),
                                    ..
                                } => elaboration
                                    .module
                                    .access
                                    .access_view_plans
                                    .iter()
                                    .find(|plan| plan.carrier == table_type_id)
                                    .map(|plan| plan.schema),
                                _ => Some(table_type_id),
                            });
                        if let Some(target_type_id) = target_type_id
                            && let Some(record) = elaboration
                                .module
                                .types
                                .structural_types
                                .iter_mut()
                                .find(|ty| ty.id == target_type_id)
                        {
                            let owner_bare = owner_text.rsplit("::").next().unwrap_or(owner_text);
                            let record_matches_owner =
                                identities.text(record.identity).is_some_and(|name| {
                                    if name
                                        .rsplit("::")
                                        .next()
                                        .and_then(|tail| tail.split('@').next())
                                        == Some(owner_bare)
                                    {
                                        return true;
                                    }
                                    name.starts_with("generic(name(LayoutStorage@")
                                        && name.split_once(",named(name(").and_then(|(_, rest)| {
                                            rest.split(&['@', ')'][..]).next()
                                        }) == Some(owner_bare)
                                });
                            if record_matches_owner {
                                record.declaration_identity = identities.intern(owner_text);
                                if let terminal_psi::StructuralTypeShape::Record {
                                    fields, ..
                                } = &mut record.shape
                                {
                                    let member_bare =
                                        member_text.rsplit("::").next().unwrap_or(member_text);
                                    let member_interned = identities.intern(member_text);
                                    for field in fields.iter_mut() {
                                        let field_bare = identities
                                            .text(field.identity)
                                            .and_then(|name| name.rsplit("::").next())
                                            .and_then(|name| name.split('#').next());
                                        if field_bare == Some(member_bare) {
                                            field.declaration_identity = member_interned;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let old_text = identities.text(boundary.identity).map(str::to_owned);
                    let new_id = identities.intern(&canonical_app);
                    boundary.identity = new_id;
                    if let Some(decl) = boundary.declaration.as_mut() {
                        // Provider checks may have already published this
                        // declaration in the proof scope. Rename only its
                        // exact association, never another matching signature.
                        let scope = &mut elaboration.module.scalars.scalar_applications.proof_scope;
                        if let Some(id) = scope.callable_declaration(
                            terminal_psi::TargetMachineCallable::Boundary(boundary_id),
                        ) && let Some(handle) = scope
                            .declaration(id)
                            .and_then(|row| scope.declarations.handle_of(row))
                            && let terminal_psi::ProofScopeDeclaration::Callable(retained) =
                                scope.declarations.get_mut(handle)
                            && *retained == decl.source
                        {
                            retained.callable = new_id;
                            scope.callable_headers.for_each_mut(|_, header| {
                                if header.declaration == id
                                    && header.callable == Ok(decl.source.callable)
                                {
                                    header.callable = Ok(new_id);
                                }
                            });
                        }
                        decl.source.callable = new_id;
                    }
                    if let Some(sig_row) = elaboration
                        .module
                        .interfaces
                        .calling_signatures
                        .iter_mut()
                        .find(|row| row.boundary == boundary_id)
                        && let Ok(old_sig_id) = sig_row.application
                        && let Some(abi) = elaboration
                            .module
                            .interfaces
                            .calling_abi_signatures
                            .iter_mut()
                            .find(|row| row.id == old_sig_id)
                    {
                        abi.requirement_identity = new_id;
                        if let Some(declaring_app) = identities
                            .text(abi.declaring_application)
                            .map(str::to_owned)
                        {
                            let operands: Vec<_> = abi
                                .operands
                                .iter()
                                .filter_map(|op| {
                                    Some((
                                        op.ordinal,
                                        op.kind,
                                        identities.text(op.identity)?.to_owned(),
                                    ))
                                })
                                .collect();
                            let new_sig_id =
                                semantic_vocabulary::CallingSignatureId::for_application(
                                    &canonical_app,
                                    &declaring_app,
                                    operands
                                        .iter()
                                        .map(|(ord, kind, val)| (*ord, *kind, val.as_str())),
                                );
                            abi.id = new_sig_id;
                            sig_row.application = Ok(new_sig_id);
                            for req in &mut elaboration.module.interfaces.calling_policy_requests {
                                if let Ok(instances) = req.instances.as_mut() {
                                    for instance in instances {
                                        if let Ok(sigs) = instance.signatures.as_mut() {
                                            for sig in sigs.iter_mut() {
                                                if *sig == old_sig_id {
                                                    *sig = new_sig_id;
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if let Some(old_text) = old_text
                        && old_text != canonical_app
                        && !schema_renames.iter().any(|(o, _)| o == &old_text)
                    {
                        schema_renames.push((old_text, canonical_app));
                    }
                }
            }
            if !schema_renames.is_empty() {
                let mut updated_schemas = Vec::new();
                for schema in &mut elaboration.module.interfaces.service_schemas {
                    let needs_update = schema.surface.methods.iter().any(|m| {
                        let req = schema.surface.identity_text(m.requirement_identity);
                        schema_renames.iter().any(|(old_text, _)| old_text == req)
                    });
                    if needs_update {
                        let old_commitment = schema.surface.declaration_commitment();
                        let mut surface = (*schema.surface).clone();
                        for (old_text, canonical_app) in &schema_renames {
                            if surface.methods.iter().any(|m| {
                                surface.identities.text(m.requirement_identity) == old_text
                            }) {
                                let new_req_id = surface.identities.intern(canonical_app);
                                for method in &mut surface.methods {
                                    if surface.identities.text(method.requirement_identity)
                                        == old_text
                                    {
                                        method.requirement_identity = new_req_id;
                                    }
                                }
                            }
                        }
                        surface.receiver_applications.clear();
                        if let Ok(completed) = prepared_typed_trees_to_lowered_program::side_table_lowering::complete_receiver(surface) {
                            let new_commitment = completed.declaration_commitment();
                            let new_surface = Arc::new(completed);
                            schema.surface = Arc::clone(&new_surface);
                            updated_schemas.push((old_commitment, new_commitment, new_surface));
                        }
                    }
                }
                for (old_c, new_c, new_surface) in updated_schemas {
                    for b in &mut elaboration.module.interfaces.boundary_machines {
                        if let Some(decl) = b.declaration.as_mut()
                            && decl.service_declaration == old_c
                        {
                            decl.service_declaration = new_c;
                        }
                    }
                    ff_updated_schemas.push((old_c, new_c, new_surface));
                }
            }
            elaboration
                .module
                .interfaces
                .calling_abi_signatures
                .sort_unstable_by_key(|row| row.id);
            elaboration.module.identities = identities.build();
        }
    }
    // Standalone inspection, entry policies and exports share the same
    // callable headers. Resolve each declaration in its own source before
    // falling back to the product's own custody for root user declarations.
    let fallback = source.product.subject.map_or(
        semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
        semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package,
    );
    prepared_typed_trees_to_lowered_program::side_table_lowering::populate_side_table_proof_scope(
        &mut elaboration,
        fallback,
        Some((&extra_root_machines, &source.parsed.files)),
    );
    prepared_typed_trees_to_lowered_program::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &entry_contract_inputs,
        target.address_type,
    )
    .map_err(|reason| vec![Diagnostic::error(reason)])?;

    let mut selection_declarations: Vec<
        semantic_vocabulary::source_selections::SelectionDeclaration,
    > = entry_contract_inputs
        .iter()
        .map(
            |entry| semantic_vocabulary::source_selections::SelectionDeclaration {
                identity: entry.schema_identity(),
                callable_identity: None,
                name: entry.boundary_schema.to_owned(),
                custody: entry.custody,
                purpose: semantic_vocabulary::source_selections::SelectionPurpose::Product,
            },
        )
        .collect();

    for service in native_services
        .iter()
        .filter(|service| service.policy.is_some())
    {
        let owner = service.service.name();
        if !selection_declarations
            .iter()
            .any(|row| row.identity == owner)
        {
            selection_declarations.push(
                semantic_vocabulary::source_selections::SelectionDeclaration {
                    identity: owner.to_owned(),
                    callable_identity: None,
                    name: owner.to_owned(),
                    custody: service.custody,
                    purpose: semantic_vocabulary::source_selections::SelectionPurpose::Product,
                },
            );
        }
    }
    for (old_c, new_c, new_surface) in ff_updated_schemas {
        for supply in &mut prepared_product.native_supplies {
            if supply.selection.resolved.service.commitment() == old_c {
                supply.selection.resolved.service = Arc::new(
                    supply
                        .selection
                        .resolved
                        .service
                        .with_surface(Arc::clone(&new_surface)),
                );
            }
            if let native_binding_declarations::NativeBindingOrigin::Captured {
                service_declaration,
                ..
            } = &mut supply.selection.origin
                && *service_declaration == old_c
            {
                *service_declaration = new_c;
            }
        }
    }
    for sel in &prepared_provider_selections {
        if sel.selected
            && extra_root_machines
                .policy_machine_for_trait(sel.trait_symbol_id)
                .is_some()
            && !selection_declarations
                .iter()
                .any(|row| row.identity == sel.schema_name)
        {
            selection_declarations.push(
                semantic_vocabulary::source_selections::SelectionDeclaration {
                    identity: sel.schema_name.clone(),
                    callable_identity: None,
                    name: sel.schema_name.clone(),
                    custody: sel.custody,
                    purpose: semantic_vocabulary::source_selections::SelectionPurpose::Product,
                },
            );
        }
    }
    let authored_grants: Vec<_> = prepared_product
        .policy
        .grants
        .iter()
        .map(|grant| authored_root_grant_from_side_table(grant, &source.parsed.files))
        .collect();
    let runtime_declarations = crate::RuntimePermissionDeclarations::from_side_tables(
        &typed.ast,
        &source.parsed.files,
        &authored_grants,
    );
    let behavior_exclusions: Vec<_> = prepared_product
        .policy
        .exclusions
        .iter()
        .map(publish_side_table_behavior_exclusion)
        .collect();
    lowering.next(StageMeta::new(
        "Product/lower declarations",
        "PreparedTypedTrees",
        "DeclarationForms",
    ));
    let declaration_user_sources: Vec<source_text::SourceId> = source
        .parsed
        .files
        .selected_files()
        .filter(|file| is_subject_root_file(file, source.product.subject, false))
        .map(|file| file.source_id)
        .collect();
    let declaration_forms =
        prepared_typed_trees_to_lowered_program::lower_side_table_declaration_forms_for_sources(
            prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                syntax: &typed.ast,
                dense_index: &typed.dense_index,
                resolved: &typed.resolved,
                typed: &typed.typed,
                prepared: &prepared_side_table,
                entry_specialization,
            },
            target,
            &declaration_user_sources,
        )
        .map_err(crate::driver::side_table_pipeline::lowering_diagnostics)?;
    lowering.next(StageMeta::new(
        "Product/resolve service reach",
        "ServiceBindings",
        "ExecutionReachPolicy",
    ));
    // Join the retained declaration to this publication's service ID. A valid
    // description with no calls contributes no authority to this deployment.
    // A toolchain core marker trait (such as `ProgramLaunch`) may be imported
    // into the Build file as a distinct `SourceId` copy from the lowered
    // Product's copy; match identical toolchain marker declarations by exact
    // path, source bytes, and span.
    let toolchain_core_marker = |owner: symbol_resolved_trees::side_table::SymbolId| {
        let handle = typed
            .ast
            .root_item_handles()
            .iter()
            .copied()
            .find(|&handle| {
                typed.resolved.item_symbol(&typed.dense_index, handle) == Some(owner)
            })?;
        let syntax_trees::item::Item::Trait(definition) = typed.ast.items.item(handle) else {
            return None;
        };
        let span = definition.name.source_span();
        let file = source.parsed.files.get(span.source_id)?;
        (file.origin == source_admission::SourceOrigin::Toolchain
            && definition.is_boundary
            && definition.is_public
            && definition.machines.is_empty()
            && definition.type_parameters.is_empty())
        .then_some((file.path.as_path(), file.source.as_ref(), span.span))
    };
    let applications_for = |owner| -> Result<Vec<String>, Vec<Diagnostic>> {
        let service_id = extra_root_machines.service_for_symbol(owner).or_else(|| {
            let (path, text, span) = toolchain_core_marker(owner)?;
            extra_root_machines
                .service_owners()
                .iter()
                .enumerate()
                .find_map(|(index, candidate)| {
                    let candidate_owner = (*candidate)?;
                    let (other_path, other_text, other_span) =
                        toolchain_core_marker(candidate_owner)?;
                    (path == other_path && span == other_span && text == other_text)
                        .then(|| semantic_vocabulary::ServiceId::new(index as u64 + 1))
                        .flatten()
                })
        });
        let Some(declaration) = service_id.and_then(|service| elaboration.module.service(service))
        else {
            return Ok(Vec::new());
        };
        ceiling_applications(&elaboration.module, declaration)
    };
    let mut descriptions = Vec::new();
    for (path, owner) in &prepared_product.policy.declarations.service_descriptions {
        descriptions.push((path.clone(), applications_for(*owner)?));
    }
    let mut dependency_applications = Vec::new();
    if !source.product.reach_policy.service_descriptions.is_empty() {
        let files = &source.parsed.files;
        for &handle in typed.ast.root_item_handles() {
            let syntax_trees::item::Item::Trait(definition) = typed.ast.root_item(handle) else {
                continue;
            };
            if !definition.is_boundary {
                continue;
            }
            let Some(owner) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
                continue;
            };
            let applications = applications_for(owner)?;
            if applications.is_empty() {
                continue;
            }
            let span = definition.name.source_span();
            let file = files
                .file_at(span)
                .ok_or_else(|| vec![Diagnostic::error("service declaration lost its source")])?;
            if file.package_identity.is_none() && !file.origin.is_toolchain() {
                // An anonymous Product file cannot supply a package's retained declaration.
                continue;
            }
            let key = declarations::boundary_key(file, span)
                .map_err(|reason| vec![Diagnostic::error(reason)])?;
            dependency_applications.push((key, applications));
        }
    }
    let reach_policy = resolve_deferred_services(
        Arc::clone(&source.product.reach_policy),
        &descriptions,
        &dependency_applications,
    )?;
    let test_entries = test_specs
        .into_iter()
        .map(|spec| {
            extra_root_machines
                .machine_for_spec(spec)
                .ok_or_else(|| vec![Diagnostic::error("lowering lost a registered test entry")])
        })
        .collect::<Result<Vec<_>, _>>()?;
    let selected_machines = resolved_tests
        .iter()
        .map(|test| extra_root_machines.machine_for_symbol(test.test.raw()))
        .collect::<Vec<_>>();
    let exported_data = if prepared_product.policy.native_export_constants.is_empty() {
        Vec::new()
    } else {
        materialize_exported_data_objects_from_side_tables(
            &typed,
            &prepared_side_table,
            &prepared_product.policy.native_export_constants,
            &prepared_product.callback_bindings,
            &prepared_product.providers,
            |symbol| extra_root_machines.machine_for_symbol(symbol.raw()),
        )?
    };

    // Ordinary compilation releases all frontend tables after lowering.
    lowering.next(StageMeta::new(
        "Product/prepare judgment",
        "DeclarationForms",
        "SideTableLoweredCompilation",
    ));
    drop(prepared_side_table);
    let bound_entry_arrivals: Vec<(
        String,
        semantic_vocabulary::MachineId,
        source_admission::RetainedDeclaration,
    )> = prepared_product
        .root_bindings
        .iter()
        .filter_map(|binding| {
            let machine_id = extra_root_machines
                .machine_for_symbol(binding.implementation_symbol.raw())
                .or(match elaboration.module.entry {
                    Some(semantic_vocabulary::TargetMachineCallable::Machine(id))
                        if prepared_product.root_bindings.len() == 1 =>
                    {
                        Some(id)
                    }
                    _ => None,
                })?;
            let span = binding.source_span?;
            let file = source.parsed.files.get(span.source_id)?.clone();
            let retained = source_admission::RetainedDeclaration::from_source_occurrence(
                file,
                span.span,
                symbols::SymbolKind::Machine,
            );
            Some((binding.slot.clone(), machine_id, retained))
        })
        .collect();
    let entry_arrivals =
        prepared_typed_trees_to_lowered_program::build_side_table_entry_arrival_witnesses(
            &elaboration,
            &bound_entry_arrivals,
        );
    let registrar_callback_spans = extra_root_machines.registrar_callback_body_spans();
    let calling_locations =
        build_side_table_calling_locations(&elaboration.module, &typed.ast, &source.parsed.files);
    if let Some(declarations) = review_declarations {
        extra_root_machines.prepare_inventory(&mut elaboration);
        let (bodies, indexed_helpers, erased_private_machines, service_owners) =
            extra_root_machines.into_review_bindings();
        *declarations = Some(PackageDeclarations {
            syntax: typed,
            indexed_helpers,
            erased_private_machines,
            bodies,
            service_owners,
        });
    } else {
        // Stage 05 may use a free machine to anchor diagnostics. A package
        // without a selected entry still owns an inventory, even if it
        // contains concrete helper bodies. Keep those bodies under review.
        if (declaration_only && test_bindings.is_empty() && explicit_entry_machine.is_none())
            || (elaboration.module.entry.is_none() && elaboration.module.machines.is_empty())
        {
            extra_root_machines.prepare_inventory(&mut elaboration);
        }
        drop(typed);
    }

    let lowered_instructions = elaboration.lowered_instruction_count();
    let compilation =
        crate::driver::side_table_pipeline::SideTableLoweredCompilation::with_mathematics_forms_arrivals_and_purpose(
            elaboration,
            mathematics,
            declaration_forms,
            entry_arrivals,
            root_purpose,
        );
    drop(lowering);
    let judgment = timings.record_scope(stages::JUDGE_SOURCE, |timings| {
        timings.record_result_counted(
            stages::CHECK,
            || {
                lowered_program_to_checked_program::judge_publication(
                    compilation,
                    optimization,
                    proof_policy,
                )
            },
            |result| match result {
                Ok(_) => artifacts::compile_timings::BoundaryCounts::new(
                    lowered_instructions,
                    "lowered_instructions",
                    lowered_instructions,
                    "checked_instructions",
                ),
                Err(_) => artifacts::compile_timings::BoundaryCounts::input(
                    lowered_instructions,
                    "lowered_instructions",
                ),
            },
        )
    });
    let validation = ProductStep::begin(
        timings,
        StageMeta::new(
            "Product/validate bindings",
            "CheckedPublication",
            "CheckedBindings",
        ),
    );
    let (checked, accepted_advisories) = judgment.map_err(|mut diagnostics| {
        // The shared judgment includes providers selected only by inactive rows.
        // Report their selection context without assigning a shared error to one target.
        for selection in &prepared_product.providers {
            if let Some(target) = selection.target
                && !source
                    .product
                    .realization_targets
                    .contains(&target.canonical_name())
                && source
                    .product
                    .calling_targets
                    .contains(&target.canonical_name())
            {
                diagnostics.push(Diagnostic::note(format!(
                    "the `{}` Build row: checking `{}` as provider of `{}`",
                    target.canonical_name(),
                    selection.provider.path,
                    selection.subject.path
                )));
            }
        }
        diagnostics
    })?;
    for ((binding, &entry), selected) in test_bindings
        .iter()
        .zip(&test_entries)
        .zip(selected_machines)
    {
        crate::registered_tests::verify_adapter(
            binding,
            &checked.program().elaboration().module,
            entry,
            selected,
        )?;
    }
    validate_foreign_crash_routes(
        &checked.program().elaboration().module,
        &exports,
        &exported_data,
    )?;
    drop(validation);
    let advisories = timings.record_result(stages::ADVISORIES, || {
        Ok::<_, Vec<Diagnostic>>(accepted_advisories.get().to_vec())
    })?;
    drop(accepted_advisories);

    let psi = timings.record_scope(stages::EMIT_PSI, |timings| {
        let mut prepared_pub =
            checked_program_to_psi::PreparedTerminalPublication::from_checked_program(
                checked.program(),
                terminal_codec::TerminalPublication::Portable,
            )?;
        if !selection_declarations.is_empty() {
            let mut questions =
                semantic_vocabulary::source_selections::SelectionQuestions::default();
            if let Ok(declarations) =
                arena::IdTable::from_rows(selection_declarations.into_iter().enumerate().map(
                    |(idx, decl)| {
                        (
                            semantic_vocabulary::SelectionDeclarationId::new((idx as u64) + 1)
                                .expect("nonzero selection declaration id"),
                            decl,
                        )
                    },
                ))
            {
                questions.declarations = declarations;
                prepared_pub = prepared_pub.with_selection_questions(questions);
            }
        }
        if !calling_locations.is_empty() {
            prepared_pub = prepared_pub.with_calling_locations(calling_locations);
        }
        let mut produced = prepared_pub.publish(timings)?;
        for export in &exports {
            produced = produced.with_exported_machine(
                export.target.canonical_name(),
                &export.declaration_path,
                export.machine,
            );
        }
        if !exported_data.is_empty() {
            produced = produced.with_exported_data(exported_data);
        }
        let sealed = produced.into_portable_publication().map_err(|error| {
            vec![Diagnostic::error(format!(
                "cannot seal portable Psi: {error}"
            ))]
        })?;
        Ok::<_, Vec<Diagnostic>>(Arc::new(sealed))
    })?;

    let publication = ProductStep::begin(
        timings,
        StageMeta::new("Product/summarize calls", "PublishedPsi", "TerminalSummary"),
    );
    let dependency_calls = build_side_table_dependency_calls(
        checked.program().elaboration(),
        &collected_calls,
        &source.parsed.imports,
    );
    let summary = checked_program_to_psi::AcceptedTerminalSummary::from_checked_program(
        Arc::clone(checked.program()),
        terminal_codec::TerminalPublication::Portable,
    )
    .with_source_map(Arc::clone(&source.parsed.files))
    .with_dependency_calls(dependency_calls);

    drop(publication);
    let native_supplies = timings.record_result(stages::CHECK_SELECTIONS, || {
        complete_native_supplies(
            &prepared_product.native_supplies,
            &default_body_native_bindings,
            &lowered_requirements,
            &registrar_callback_spans,
            &summary,
            source.product.native_bindings.formations,
        )
    })?;

    let unsafe_services = timings.record_result(
        StageMeta::new(
            "Product/collect unsafe services",
            "TerminalSummary",
            "UnsafeServices",
        ),
        || summary.unsafe_services(),
    )?;
    stats.record_baseline(started.elapsed());
    Ok(SideTableCompiledProduct {
        test_entries,
        reach_policy,
        prepared: prepared_product,
        exports,
        lowered_requirements,
        native_supplies,
        runtime_declarations,
        behavior_exclusions,
        unsafe_services,
        summary,
        psi,
        advisories,
        stats,
    })
}
