use super::super::declaration_scope_checks::validate_side_table_typed_member_scope;
use super::super::dependency_calls::build_side_table_dependency_calls;
use super::super::dependency_reach::{ceiling_applications, resolve_deferred_services};
use super::super::layout_demand::{
    LayoutDemandShared, LayoutRoots, collect_demanded_layout_storage_types_with_shared,
};
use super::super::native_supplies::{complete_native_supplies, validate_foreign_crash_routes};
use super::super::package_selections::{SelectionRootIndex, source_span_key};
use super::super::provider_binding::resolve_provider_application_type_args;
use super::super::publication::{
    DependencyAdmissionInputs, authored_root_grant_from_side_table,
    publish_side_table_behavior_exclusion,
};
use super::super::resolution::{
    finish_deferred_stdlib_resolution, resolve_product_with_deferred_stdlib,
};
use super::super::root_selection::{
    TEST_ONLY, is_subject_root_file, unselected_test_only_helper_symbols,
};
use super::super::{
    Arc, DependencyAdmission, Diagnostic, DriverRefusalKind, LoweredExport, PackageDeclarations,
    SideTableCompiledProduct, collect_user_providers, declarations, judge_product_roster,
    materialize_exported_data_objects_from_side_tables, member_identities,
    native_binding_declarations, prepare_product_from_side_tables,
    select_program_entry_contract_from_side_tables, stages,
};

use artifacts::compile_timings::StageMeta;
use chi_internal::handoff::SideTableLoweredOutput;
use chi_to_lowered_program::{
    SideTableFinishExtractedOptions, SideTableFinishRequest, finish_extracted_side_table_bodies,
    lower_extracted_declaration_forms,
};
use prepared_typed_trees_to_chi::side_table_lowering::extract_side_table_bodies;
use prepared_typed_trees_to_chi::{
    DeclaredBoundaryMethodExt, SideTableEntryScope, SideTableExtractRequest,
    SideTableLoweringInput, build_source_origin_map,
    extract_side_table_declaration_forms_for_sources,
};
use std::time::Instant;
use terminal_check_tables::{PreparedCompilation, TerminalCompilation};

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

pub(in super::super) fn compile_product_for_extent_target(
    source: &crate::StageSource<'_>,
    mut owned_syntax: Option<&mut crate::SourceSyntax>,
    entry: super::super::ProductEntry<'_>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
    review_declarations: Option<&mut Option<PackageDeclarations>>,
    test_bindings: &[crate::registered_tests::TestBinding],
    extent_target_override: Option<&str>,
    admission: DependencyAdmission,
    compact_remainder: bool,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    use super::super::ProductEntry;
    let (explicit_entry_machine, proof_session) = match entry {
        ProductEntry::Inspection(machine) => (Some(machine), None),
        ProductEntry::BuildBindings | ProductEntry::BuildBindingsWithOrigins => (None, None),
        ProductEntry::EmitPsi(session) => (None, Some(session)),
        ProductEntry::Deployment(session) => (None, session),
    };
    let started = Instant::now();
    // Single-target builds can never trigger multi-target provider cohort
    // re-runs, so move `SourceSyntax` directly into Stage 02 without retaining
    // a duplicate `Arc<SyntaxTrees>` across Stages 02–07.
    let can_consume_syntax =
        extent_target_override.is_none() && source.product.realization_targets.len() == 1;
    let request = timings.record_scope(
        StageMeta::new(
            "Product/assemble",
            "ParsedStageSources",
            "ResolutionRequest",
        ),
        |timings| match owned_syntax.as_deref_mut() {
            Some(syntax_slot) if can_consume_syntax => {
                crate::driver::side_table_pipeline::side_table_request_from_owned_syntax(
                    std::mem::take(syntax_slot),
                    &source.parsed.files,
                    &source.parsed.imports,
                    &source.product,
                    explicit_entry_machine,
                    timings,
                    None,
                )
            }
            Some(syntax_slot) => {
                crate::driver::side_table_pipeline::side_table_request_from_owned_syntax(
                    syntax_slot.clone(),
                    &source.parsed.files,
                    &source.parsed.imports,
                    &source.product,
                    explicit_entry_machine,
                    timings,
                    None,
                )
            }
            None => crate::driver::side_table_pipeline::side_table_request_from_stage_source(
                &source.parsed,
                &source.product,
                explicit_entry_machine,
                timings,
                None,
            ),
        },
    )?;
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let entry_specialization = request.entry_specialization;
    let entry_machine_name = request.entry_machine_name.clone();
    let selected_binding = request.entry_binding;
    let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();

    let allow_deferred_stdlib = proof_session.is_some_and(|session| session.has_stdlib_ledgers())
        && review_declarations.is_none()
        && !source.product.policy.include_core_runtime;
    let (mut resolved, deferred_stdlib) = resolve_product_with_deferred_stdlib(
        request.resolution,
        source,
        test_bindings,
        allow_deferred_stdlib,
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
    if let Some(deferred) = deferred_stdlib {
        finish_deferred_stdlib_resolution(
            &mut resolved,
            deferred,
            &prepared_product,
            source,
            timings,
            &mut stats,
        )?;
    }

    let resolved_symbols = stats.resolved.symbol_count;
    let mut typed = crate::driver::frontend_pipeline::FrontendPipeline::new(
        crate::driver::frontend_pipeline::FrontendMode::Product,
        timings,
    )
    .stage03_type(
        resolved,
        resolved_symbols,
        Some(&mut stats),
        crate::driver::frontend_pipeline::Stage03TypeOptions {
            sources: Some(&source.parsed.files),
            review_contract_diagnostics: review_declarations.is_some(),
        },
    )?;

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
    let mut product_spec_requests = request.specialization_requests.clone();
    for binding in &prepared_product.root_bindings {
        if typed
            .resolved
            .mathematical_definitions
            .iter()
            .any(|&(symbol, _)| symbol == binding.implementation_symbol)
            && !product_spec_requests.iter().any(|existing| {
                existing.declaration_symbol_id == binding.implementation_symbol.raw()
                    && existing.type_args.is_empty()
            })
        {
            product_spec_requests.push(
                typed_trees_to_prepared_typed_trees::SpecializationRequest {
                    declaration_symbol_id: binding.implementation_symbol.raw(),
                    type_args: Vec::new(),
                },
            );
        }
    }
    let mut prepared_side_table = crate::driver::frontend_pipeline::FrontendPipeline::new(
        crate::driver::frontend_pipeline::FrontendMode::Product,
        timings,
    )
    .stage04_prepare_product(
        &mut typed,
        typed_nodes,
        typed_trees_to_prepared_typed_trees::PreparationOptions {
            specialization_requests: &product_spec_requests,
            explicit_provider_bindings: &extent_providers,
            callable_adapters: &adapters,
        },
        false,
    )?;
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
            // Each cohort prepares its own facts. Keep only the discovery
            // input, including the syntax moved out of the mutable stage.
            drop(prepared_side_table);
            drop(typed);
            drop(prepared_product);
            let mut declaration_usage = declaration_usage;
            let mut review_declarations = review_declarations;
            let mut final_compiled = None;
            let last_index = cohort_targets.len() - 1;
            for (cohort_index, &cohort_target) in cohort_targets.iter().enumerate() {
                let compiled = compile_product_for_extent_target(
                    source,
                    owned_syntax.as_deref_mut(),
                    entry,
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
                    if cohort_index == last_index {
                        admission
                    } else {
                        DependencyAdmission::OnRequest
                    },
                    if cohort_index == last_index {
                        compact_remainder
                    } else {
                        true
                    },
                )?;
                if cohort_index == last_index {
                    final_compiled = Some(compiled);
                }
            }
            return Ok(final_compiled.expect("cohort_targets has at least two entries"));
        }
    }
    // Single-cohort compilation will never spawn another extent target pass;
    // release any cloned `SourceSyntax` held by the caller before Stage 04–07.
    if extent_target_override.is_none()
        && let Some(syntax_slot) = owned_syntax
    {
        *syntax_slot = crate::SourceSyntax::default();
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
            crate::driver::declaration_usage::UsageSideTables {
                syntax: &typed.ast,
                dense_index: &typed.dense_index,
                resolved: &typed.resolved,
                typed: &typed.typed,
                prepared: &prepared_side_table,
            },
            &source.parsed.files,
            crate::driver::declaration_usage::AdvisoryRoots::Product {
                entry: entry_machine_name.as_deref(),
                bindings: &prepared_product.root_bindings,
                subject: source.product.subject,
            },
        );
        let granted_symbol_ids: Vec<u32> = prepared_product
            .policy
            .grants
            .iter()
            .filter_map(|grant| match grant.subject {
                super::super::policy::declaration_lookup::SideTableRootGrantSubject::AcceptedMachine {
                    symbol,
                    ..
                } => Some(symbol.raw()),
                _ => None,
            })
            .collect();
        usage.observe_claims_side_tables(
            crate::driver::declaration_usage::ClaimObservationTables {
                syntax: &typed.ast,
                dense_index: &typed.dense_index,
                resolved: &typed.resolved,
                sources: &source.parsed.files,
            },
            &[source.product.subject],
            source_provenance::DependencyScope::Product,
            &granted_symbol_ids,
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
                .is_none_or(|selected| binding.slot.as_ref() == selected.slot.as_ref())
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
        entry_schema: semantic_vocabulary::ProgramEntrySchema,
        semantic_arrival_requirement: &'a str,
        physical_entry: Option<prepared_typed_trees_to_chi::side_table_lowering::PhysicalEntry>,
        physical_parameters:
            Vec<prepared_typed_trees_to_chi::side_table_lowering::PhysicalEntryType>,
        physical_result:
            Option<prepared_typed_trees_to_chi::side_table_lowering::PhysicalEntryType>,
        physical_source_digest: [u8; 32],
        policy_symbol_id: Option<u32>,
        calling_origin: Option<terminal_check_tables::program::CallingOrigin>,
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    }

    let mut prepared_entry_contracts: Vec<PreparedSideTableEntryContract<'_>> = Vec::new();
    let mut extra_root_symbols: Vec<u32> = prepared_product
        .policy
        .native_export_machines
        .iter()
        .map(|export| export.symbol.raw())
        .collect();
    // Synthesized conformance symbols use the high bit. Keep the emitted
    // roots dense and ordered, with a sparse membership index alongside.
    let mut root_membership = arena::FlatFnvMap::with_capacity(extra_root_symbols.len());
    for &symbol in &extra_root_symbols {
        root_membership.insert(symbol, ());
    }
    for test in &resolved_tests {
        extra_root_symbols.push(test.test.raw());
        root_membership.insert(test.test.raw(), ());
        if let Some(adapter) = test.adapter
            && root_membership.insert(adapter.raw(), ()).is_none()
        {
            extra_root_symbols.push(adapter.raw());
        }
    }
    for binding in &prepared_product.callback_bindings {
        if root_membership
            .insert(binding.implementation_symbol.raw(), ())
            .is_none()
        {
            extra_root_symbols.push(binding.implementation_symbol.raw());
        }
    }
    for binding in &prepared_product.root_bindings {
        if root_membership
            .insert(binding.implementation_symbol.raw(), ())
            .is_none()
        {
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
            &typed.typed,
            boundary_schema,
            slot.entry,
        )
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
        let policy_symbol_id = parents
            .policy
            .map(|policy| policy.policy_conformance_symbol);
        if let Some(policy) = policy_symbol_id
            && root_membership.insert(policy, ()).is_none()
        {
            extra_root_symbols.push(policy);
        }
        let physical_entry = parents.arrival;
        let physical_parameters = parents.parameters;
        let physical_result = parents.result;
        prepared_entry_contracts.push(PreparedSideTableEntryContract {
            target_name: profile.name,
            entry_symbol_id: binding.implementation_symbol.raw(),
            boundary_schema,
            entry_schema: slot.entry.schema,
            semantic_arrival_requirement: slot.entry.semantic_arrival_requirement,
            physical_entry,
            physical_parameters,
            physical_result,
            physical_source_digest: contract.source_digest,
            policy_symbol_id,
            calling_origin: parents
                .policy
                .and_then(|policy| policy.origin(&source.parsed.files)),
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
                prepared_typed_trees_to_chi::SideTableOpaqueRepresentationInput {
                    opaque_symbol_id: selection.opaque_symbol.raw(),
                    carrier_type_reference: selection.witness.carrier_type_reference,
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
    let target = prepared_typed_trees_to_chi::SideTableTarget {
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
    let mut user_product_sources = Vec::new();
    if review_all
        || declaration_only
        || explicit_entry_machine.is_none()
        || !typed.resolved.mathematical_definitions.is_empty()
    {
        user_product_sources.resize(source.parsed.files.len(), false);
        for file in source
            .parsed
            .files
            .selected_files()
            .filter(|file| is_subject_root_file(file, source.product.subject, review_all))
        {
            user_product_sources[file.source_id.0] = true;
        }
    }
    let is_subject_source =
        |id: source_text::SourceId| user_product_sources.get(id.0).copied().unwrap_or(false);
    if !prepared_product
        .policy
        .declarations
        .wire_compatibility
        .is_empty()
    {
        for symbol_raw in declarations::wire_compatibility::collect_wire_conformance_root_symbols(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &source.parsed.files,
        ) {
            if root_membership.insert(symbol_raw, ()).is_none() {
                extra_root_symbols.push(symbol_raw);
            }
        }
    }
    if review_all || declaration_only {
        // Ordinary declaration products own roots only in their selected
        // subject. Dependency machines enter through calls and selected providers.
        // Explicit package review retains the entire selected graph.
        if !user_product_sources.is_empty() {
            for &handle in typed.ast.root_item_handles() {
                // A declaration-only product has no entry to pull its witnesses
                // into the call graph. Check each concrete member on its own.
                if let syntax_trees::item::Item::Conformance(implementation) =
                    typed.ast.root_item(handle)
                    && implementation.type_parameters.is_empty()
                    && is_subject_source(implementation.trait_name.source_span().source_id)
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
                            && root_membership.insert(symbol.raw(), ()).is_none()
                        {
                            extra_root_symbols.push(symbol.raw());
                        }
                    }
                }
                if let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle)
                    && machine.type_parameters.is_empty()
                    && is_subject_source(machine.name.source_span().source_id)
                    && let Some(sym) = typed.resolved.item_symbol(&typed.dense_index, handle)
                    && root_membership.insert(sym.raw(), ()).is_none()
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
        if !user_product_sources.is_empty() {
            let excluded_test_helpers = unselected_test_only_helper_symbols(
                &typed,
                &prepared_side_table,
                entry_specialization,
                &root_membership,
                &user_product_sources,
            );
            for &handle in typed.ast.root_item_handles() {
                if let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle)
                    && !machine.boundary
                    && !machine.bodyless
                    && machine.satisfies.is_empty()
                    && machine.type_parameters.is_empty()
                    && is_subject_source(machine.name.source_span().source_id)
                    && let Some(sym) = typed.resolved.item_symbol(&typed.dense_index, handle)
                    && !typed.resolved.deferred_body_symbols.contains(&sym)
                    && excluded_test_helpers.get(sym.raw()) != Some(&TEST_ONLY)
                    && root_membership.insert(sym.raw(), ()).is_none()
                {
                    extra_root_symbols.push(sym.raw());
                }
            }
        }
    }
    let inspected_subject_roots = inspection_start..extra_root_symbols.len();

    use prepared_typed_trees_to_chi::side_table_lowering::{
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
    let root_index = SelectionRootIndex::new(&typed.ast, &typed.dense_index, &typed.resolved);
    let mut machine_symbol_by_span: Option<
        arena::FlatFnvMap<(u32, u64), symbol_resolved_trees::side_table::SymbolId>,
    > = None;
    let mut provider_conformance_symbols: Vec<(u32, bool)> = Vec::new();
    let mut calling_policy_specs: Vec<SideTableCallingPolicySpec> = Vec::new();
    let mut inbound_policy_owners = Vec::new();
    let mut prepared_provider_selections: Vec<PreparedProviderSelection> = Vec::new();
    for selection in prepared_product
        .providers
        .iter()
        .chain(prepared_product.default_providers.iter())
        .chain(prepared_product.provider_exports.iter())
    {
        let exported = prepared_product.provider_exports.iter().any(|candidate| {
            candidate.subject.same_slot(&selection.subject)
                && candidate.provider.same_slot(&selection.provider)
        });
        let Some(trait_def) = root_index
            .item_by_symbol(selection.subject.symbol)
            .and_then(|handle| {
                let syntax_trees::item::Item::Trait(trait_def) = typed.ast.root_item(handle) else {
                    return None;
                };
                trait_def.is_boundary.then_some(trait_def)
            })
        else {
            continue;
        };
        let selected_operator_member = typed.resolved.operator_family(
            &typed.ast,
            selection.subject.symbol,
            &selection.subject.path,
        );
        let Some(provider_item_handle) = root_index.item_by_symbol(selection.provider.symbol)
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
                    let Some(target_handle) = root_index.item_by_symbol(init_sym) else {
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
                    let machine_symbols = machine_symbol_by_span.get_or_insert_with(|| {
                        let mut map = arena::FlatFnvMap::new();
                        for &item_handle in typed.ast.root_item_handles() {
                            match typed.ast.root_item(item_handle) {
                                syntax_trees::item::Item::Machine(machine) => {
                                    if let Some(sym) =
                                        typed.resolved.item_symbol(&typed.dense_index, item_handle)
                                    {
                                        let key = source_span_key(machine.name.source_span());
                                        if !map.contains_key(key) {
                                            map.insert(key, sym);
                                        }
                                    }
                                }
                                syntax_trees::item::Item::Conformance(conf) => {
                                    if let Some(csym) =
                                        typed.resolved.item_symbol(&typed.dense_index, item_handle)
                                    {
                                        for (ordinal, member) in typed
                                            .ast
                                            .items
                                            .conformance_members(conf.members)
                                            .iter()
                                            .enumerate()
                                        {
                                            if let syntax_trees::item::ConformanceMember::Machine(
                                                machine,
                                            ) = member
                                                && let Some(msym) = typed
                                                    .resolved
                                                    .conformance_member_symbol(csym.raw(), ordinal)
                                            {
                                                let key =
                                                    source_span_key(machine.name.source_span());
                                                if !map.contains_key(key) {
                                                    map.insert(key, msym);
                                                }
                                            }
                                        }
                                    }
                                }
                                syntax_trees::item::Item::Const(_)
                                | syntax_trees::item::Item::Data(_)
                                | syntax_trees::item::Item::Domain(_)
                                | syntax_trees::item::Item::Measure(_)
                                | syntax_trees::item::Item::Package(_)
                                | syntax_trees::item::Item::Trait(_)
                                | syntax_trees::item::Item::TypeAlias(_)
                                | syntax_trees::item::Item::Use(_) => {}
                            }
                        }
                        map
                    });
                    for (field_name, decl_span) in evaluated_fields {
                        let Some(&sym) = machine_symbols.get(source_span_key(decl_span)) else {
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
        if let Some(members) = selected_operator_member {
            methods.retain(|method| {
                let signature = syntax_trees::item::StateSignatureHandle::from_parts(
                    method.requirement.signature_index,
                    method.requirement.signature_generation,
                );
                typed
                    .resolved
                    .boundary_member(signature)
                    .is_some_and(|symbol| members.contains(&symbol))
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
            // A registrar can bind private entries that have no ordinary
            // source call. Retain the policies of their receiving traits,
            // including projections of an inherited entry requirement.
            for method in &methods {
                let signature = typed.ast.tables.items.state_signature(
                    syntax_trees::item::StateSignatureHandle::from_parts(
                        method.requirement.signature_index,
                        method.requirement.signature_generation,
                    ),
                );
                for formal in typed
                    .ast
                    .tables
                    .items
                    .type_parameters(signature.type_parameters)
                {
                    let syntax_trees::item::TypeParameterKind::Const { type_reference } =
                        formal.kind
                    else {
                        continue;
                    };
                    let Some(symbol) = typed
                        .resolved
                        .type_symbol(&typed.dense_index, type_reference)
                    else {
                        continue;
                    };
                    let receiver = if let Some((owner, _)) = typed.resolved.trait_method(symbol) {
                        typed
                            .resolved
                            .inherited_receiver(type_reference)
                            .unwrap_or(owner)
                    } else if matches!(
                        typed
                            .ast
                            .tables
                            .type_references
                            .type_reference(type_reference),
                        syntax_trees::types::TypeReferenceNode::StaticSelection(_)
                    ) {
                        symbol
                    } else {
                        continue;
                    };
                    if calling_policy_specs
                        .iter()
                        .any(|row| row.owner_trait_symbol == receiver.raw())
                    {
                        continue;
                    }
                    let Some(handle) = root_index.item_by_symbol(receiver) else {
                        continue;
                    };
                    let syntax_trees::item::Item::Trait(inbound) = typed.ast.root_item(handle)
                    else {
                        continue;
                    };
                    if inbound.is_boundary
                        && let Some(spec) = calling_policy_spec_for_trait(
                            &typed.ast,
                            &typed.dense_index,
                            &typed.resolved,
                            receiver.raw(),
                            inbound,
                        )
                        .map_err(|reason| {
                            vec![
                                Diagnostic::error(reason)
                                    .with_source_span(formal.name.source_span()),
                            ]
                        })?
                    {
                        inbound_policy_owners.push((
                            spec.owner_trait_symbol,
                            Arc::<str>::from(inbound.name.as_str(&typed.ast)),
                            inbound.name.source_span(),
                            spec.calling_span,
                        ));
                        calling_policy_specs.push(spec);
                    }
                }
            }
            calling_policy_specs.push(policy_spec);
        }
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
                        && candidate.provider.same_slot(&selection.provider)
                        && candidate
                            .target
                            .is_none_or(|target| target.canonical_name() == target_name)
                });
            if prepared_provider_selections.iter().any(|row| {
                row.selected == selected_for_static_slot
                    && row.target_name.as_ref() == target_name
                    && row.trait_symbol_id == selection.subject.symbol.raw()
                    && row.schema_application.as_deref() == selection.subject.application.as_deref()
                    && row.conformance_symbol_id == conf_sym
                    && row.provider_application.as_deref()
                        == selection.provider.application.as_deref()
            }) {
                continue;
            }
            let physical_entry = prepared_entry_contracts
                .iter()
                .filter(|entry| entry.target_name == target_name)
                .filter_map(|entry| entry.physical_entry.as_ref())
                .find(|physical| physical.method.owner_symbol == selection.subject.symbol.raw())
                .cloned();
            let (subject_type_args, _, subject_type_arg_domains) = selection
                .subject
                .application_graph
                .as_deref()
                .map(|graph| resolve_provider_application_type_args(&mut typed, &root_index, graph))
                .unwrap_or_default();
            let (provider_type_args, provider_type_arg_refs, _) = selection
                .provider
                .application_graph
                .as_deref()
                .map(|graph| resolve_provider_application_type_args(&mut typed, &root_index, graph))
                .unwrap_or_default();
            prepared_provider_selections.push(PreparedProviderSelection {
                composition_mode: selection.composition_mode,
                target_name: std::sync::Arc::from(target_name),
                schema_name: std::sync::Arc::from(schema_name.as_str()),
                schema_application: selection
                    .subject
                    .application
                    .as_deref()
                    .map(std::sync::Arc::from),
                trait_symbol_id: selection.subject.symbol.raw(),
                provider_name: std::sync::Arc::from(provider_name.as_str()),
                provider_application: selection
                    .provider
                    .application
                    .as_deref()
                    .map(std::sync::Arc::from),
                conformance_symbol_id: conf_sym,
                subject_type_args,
                subject_type_arg_domains,
                provider_type_args,
                provider_type_arg_refs,
                package,
                custody,
                selected: selected_for_static_slot,
                physical_entry,
                exported,
                methods: methods.clone(),
                member_overrides: member_overrides
                    .iter()
                    .map(|(name, sym)| (std::sync::Arc::from(name.as_str()), *sym))
                    .collect(),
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
                let inherited = method_a.requirement.owner_symbol != first.trait_symbol_id
                    || method_a.requirement.owner_symbol != second.trait_symbol_id;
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
        prepared_typed_trees_to_chi::side_table_lowering::BoundaryRequirement,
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

    for spec in &calling_policy_specs {
        if root_membership
            .insert(spec.policy_member_symbol.raw(), ())
            .is_none()
        {
            extra_root_symbols.push(spec.policy_member_symbol.raw());
        }
    }
    // Full package review and declaration-only package products retain
    // declarations and concrete conformance members for every admitted target
    // (see `if review_all || declaration_only` above), including inactive-target
    // native call sites and callback registrations. Keep the same ABI and supply
    // evidence for those sites; executable products still select their requested
    // targets.
    if !review_all && !declaration_only && !fallback_targets.is_empty() {
        prepared_product
            .native_supplies
            .retain(|supply| fallback_targets.contains(&supply.selection.target.canonical_name()));
    }
    super::super::native_supplies::seal_function_field_services(
        &typed,
        &source.parsed.files,
        &mut prepared_product.native_supplies,
    )?;
    let mut native_services = Vec::new();
    if !prepared_product.native_supplies.is_empty() {
        use prepared_typed_trees_to_chi::side_table_lowering::NativeServiceInput;
        // Local Build bindings need checked declarations even without a source
        // call. Captured bindings carry their producer's checked commitment.
        for supply in &prepared_product.native_supplies {
            if matches!(
                supply.selection.origin,
                native_binding_declarations::NativeBindingOrigin::Local { .. }
            ) {
                let member = supply.selection.resolved.member.raw();
                if root_membership.insert(member, ()).is_none() {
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
            let policy = calling_policy_spec_for_trait(
                &typed.ast,
                &typed.dense_index,
                &typed.resolved,
                symbol.raw(),
                definition,
            )
            .map_err(refusal)?;
            if let Some(spec) = policy
                && root_membership
                    .insert(spec.policy_member_symbol.raw(), ())
                    .is_none()
            {
                extra_root_symbols.push(spec.policy_member_symbol.raw());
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
        let shared = LayoutDemandShared::new(&typed, &prepared_side_table);
        let demanded = collect_demanded_layout_storage_types_with_shared(
            &typed,
            &prepared_side_table,
            &shared,
            LayoutRoots::Product {
                entry: entry_specialization,
                symbols: &extra_root_symbols,
            },
            &[],
            &prepared_provider_selections,
            None,
        );
        let mut compiled_layout_plans =
            crate::compile_time_invocations::CompiledLayoutPlans::default();
        let layout_inputs = crate::compile_time_invocations::TypedSideTableInputs {
            syntax: &typed.ast,
            dense_index: &typed.dense_index,
            resolved: &typed.resolved,
            typed: &typed.typed,
        };
        for target_facts in &layout_targets {
            crate::compile_time_invocations::settle_demanded_layout_storage_plans_for_target(
                layout_inputs,
                &mut prepared_side_table,
                target_facts,
                &demanded,
                &mut compiled_layout_plans,
            )?;
        }
    } else {
        let inspected = &extra_root_symbols[inspected_subject_roots];
        // Discover demand in parallel, then settle in roster order to preserve
        // the first refusal and the order of published plans.
        let scopes = &prepared_product.roster.layout_scopes;
        let shared_demand = if typed.resolved.layout_storage_symbols.is_empty() {
            None
        } else {
            Some(LayoutDemandShared::new(&typed, &prepared_side_table))
        };
        let demand_for_scope =
            |scope: &super::super::LayoutTargetScope,
             prepared: &prepared_source::side_table::PreparedSideTable,
             shared: Option<&LayoutDemandShared<'_>>| {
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
                            .is_none_or(|target| target.canonical_name() == scope.target.as_ref());
                        if matches_target {
                            let prov_sym = explicit.provider.symbol.raw();
                            if !scope_roots.contains(&prov_sym) {
                                scope_roots.push(prov_sym);
                            }
                        }
                    }
                }
                let scope_entry_spec =
                    if !scope.entry_declarations.is_empty() && scope.checks_subject {
                        entry_specialization
                    } else {
                        None
                    };
                if scope_roots.is_empty() && scope_entry_spec.is_none() && !scope.checks_subject {
                    return Vec::new();
                }
                let Some(shared) = shared else {
                    return Vec::new();
                };
                let collect = |roots| {
                    collect_demanded_layout_storage_types_with_shared(
                        &typed,
                        prepared,
                        shared,
                        roots,
                        &scope.providers,
                        &prepared_provider_selections,
                        Some(scope.target.as_ref()),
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
                demanded
            };
        let mut compiled_layout_plans =
            crate::compile_time_invocations::CompiledLayoutPlans::default();
        let mut unique: Vec<(usize, Vec<(u32, u32)>, Vec<u32>)> = Vec::new();
        let mut roster = Vec::with_capacity(scopes.len());
        for (scope_index, scope) in scopes.iter().enumerate() {
            let implicit_roots = if scope.entry_declarations.is_empty() {
                prepared_product
                    .providers
                    .iter()
                    .filter(|choice| {
                        choice
                            .target
                            .is_none_or(|target| target.canonical_name() == scope.target.as_ref())
                    })
                    .map(|choice| choice.provider.symbol.raw())
                    .collect()
            } else {
                Vec::new()
            };
            let mut active_selections: Vec<(u32, u32)> = prepared_provider_selections
                .iter()
                .filter(|selection| {
                    selection.selected
                        && selection.conformance_symbol_id != 0
                        && (selection.target_name.is_empty()
                            || selection.target_name.as_ref() == scope.target.as_ref())
                })
                .map(|selection| (selection.trait_symbol_id, selection.conformance_symbol_id))
                .collect();
            active_selections.sort_unstable();
            let position = unique
                .iter()
                .position(|(prior, selections, roots)| {
                    let previous = &scopes[*prior];
                    previous.checks_subject == scope.checks_subject
                        && previous.entry_declarations == scope.entry_declarations
                        && previous
                            .providers
                            .iter()
                            .map(|row| (row.subject.symbol, row.provider.symbol))
                            .eq(scope
                                .providers
                                .iter()
                                .map(|row| (row.subject.symbol, row.provider.symbol)))
                        && *selections == active_selections
                        && *roots == implicit_roots
                })
                .unwrap_or_else(|| {
                    unique.push((scope_index, active_selections, implicit_roots));
                    unique.len() - 1
                });
            roster.push(position);
        }
        use worker_budget::prelude::*;
        let demands: Vec<_> = unique
            .par_iter()
            .map(|(index, _, _)| {
                demand_for_scope(
                    &scopes[*index],
                    &prepared_side_table,
                    shared_demand.as_ref(),
                )
            })
            .collect();
        for (scope, position) in scopes.iter().zip(roster) {
            let demanded = &demands[position];
            if demanded.is_empty() {
                continue;
            }
            if let Some(target_facts) = &scope.facts {
                crate::compile_time_invocations::settle_demanded_layout_storage_plans_for_target(
                    crate::compile_time_invocations::TypedSideTableInputs {
                        syntax: &typed.ast,
                        dense_index: &typed.dense_index,
                        resolved: &typed.resolved,
                        typed: &typed.typed,
                    },
                    &mut prepared_side_table,
                    target_facts,
                    demanded,
                    &mut compiled_layout_plans,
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
                native_binding_declarations::AppliedRequirementOperand::Const(integer) => {
                    if let Some(value) = integer.to_u64() {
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
                prepared_typed_trees_to_chi::side_table_lowering::ClosedNativeSpecialization {
                    requirement: supply.selection.resolved.requirement,
                    const_overrides,
                };
            if !closed_native_specializations.contains(&entry) {
                closed_native_specializations.push(entry);
            }
        }
    }

    let product_target = prepared_typed_trees_to_chi::SideTableTarget {
        native_services: &native_services,
        ..target
    };
    let prepared_bodies = stats.prepared.machine_count;
    drop(preparation);
    // All Product parsing and frontend preparation is complete; drop retained
    // in-process toolchain parse trees before Stage 05 lowering and Stage 06 checking.
    crate::driver::parse_source_batch::clear_in_process_parses();
    let declaration_user_sources: Vec<source_text::SourceId> = source
        .parsed
        .files
        .selected_files()
        .filter(|file| is_subject_root_file(file, source.product.subject, false))
        .map(|file| file.source_id)
        .collect();
    // Collect frontend-reading Product metadata (`declaration_forms` and
    // `runtime_declarations`) BEFORE Stage 05a extracts bodies so we can drop
    // expression/statement body arenas prior to allocating `TerminalModule` and
    // `CheckTables`.
    let (declaration_forms, declaration_time) = {
        let started = Instant::now();
        let forms = extract_side_table_declaration_forms_for_sources(
            SideTableLoweringInput {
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
        .and_then(lower_extracted_declaration_forms)
        .map_err(crate::driver::side_table_pipeline::lowering_diagnostics);
        (forms, started.elapsed())
    };
    let authored_grants: Vec<_> = prepared_product
        .policy
        .grants
        .iter()
        .map(|grant| {
            authored_root_grant_from_side_table(
                grant,
                prepared_product
                    .providers
                    .iter()
                    .chain(&prepared_product.default_providers),
                &source.parsed.files,
            )
        })
        .collect();
    let runtime_declarations = crate::RuntimePermissionDeclarations::from_side_tables(
        &typed.ast,
        &source.parsed.files,
        &authored_grants,
    );
    // Stage 05a: extract bodies, release frontend body arenas/tables before
    // canonical `TerminalModule` + `CheckTables` elaboration, then drop the
    // remaining declaration tables BEFORE Stage 05b storage elaboration runs.
    let selected_mathematical_exports: Box<
        [terminal_check_tables::mathematics::MathematicalExportSelection],
    > = prepared_product
        .policy
        .declarations
        .mathematical_exports
        .iter()
        .map(
            |export| terminal_check_tables::mathematics::MathematicalExportSelection {
                symbol: symbols::SymbolHandle::from_parts(export.symbol_id.raw(), 1),
                package_identity: export.package_identity,
                module_path: export.module_path.clone(),
                canonical_name: export.canonical_name.clone(),
                source_content_digest: export.source_content_digest,
            },
        )
        .collect();
    let lower_a_start = Instant::now();
    let lowering_request = SideTableExtractRequest {
        sources: Some(&source.parsed.files),
        target: product_target,
        entry_scope: if declaration_only && source.product.policy.include_core_runtime {
            SideTableEntryScope::StdlibInventory
        } else {
            SideTableEntryScope::ProductOrPrimaryFile
        },
        extra_root_symbols: &extra_root_symbols,
        provider_conformance_symbols: &provider_conformance_symbols,
        calling_policy_specs: &calling_policy_specs,
        prepared_provider_selections: &prepared_provider_selections,
        closed_native_specializations: &closed_native_specializations,
        mathematical_subject_sources: Some(&user_product_sources),
        selected_mathematical_exports: &selected_mathematical_exports,
        collect_mathematics: true,
        ..Default::default()
    };
    let extracted_bodies = extract_side_table_bodies(
        SideTableLoweringInput {
            syntax: &typed.ast,
            dense_index: &typed.dense_index,
            resolved: &typed.resolved,
            typed: &typed.typed,
            prepared: &prepared_side_table,
            entry_specialization,
        },
        &lowering_request,
    )
    .map_err(crate::driver::side_table_pipeline::lowering_diagnostics);
    let extracted = match extracted_bodies {
        Ok(extracted) => extracted,
        Err(diagnostics) => {
            if timings.is_enabled() {
                timings.add_completed_with_counts(
                    stages::LOWER,
                    lower_a_start.elapsed().as_micros(),
                    artifacts::compile_timings::BoundaryCounts::input(
                        prepared_bodies,
                        "prepared_bodies",
                    ),
                );
            }
            return Err(diagnostics);
        }
    };
    // Resolve deferred-service symbol -> `ServiceId` mappings and exported constant
    // data objects from the frontend BEFORE dropping ALL frontend tables and running
    // frontend-free `finish_extracted_side_table_bodies` (Chi -> Psi lowering).
    let extracted_service_owners = extracted.service_owners();
    let (description_services, dependency_services_result) = {
        let toolchain_core_marker = |owner: symbol_resolved_trees::side_table::SymbolId| {
            let handle = root_index.item_by_symbol(owner)?;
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
            .then_some((file.path.as_ref(), file.source.as_ref(), span.span))
        };
        let service_id_for = |owner: symbol_resolved_trees::side_table::SymbolId| {
            extracted.service_for_symbol(owner.raw()).or_else(|| {
                let (path, text, span) = toolchain_core_marker(owner)?;
                extracted_service_owners
                    .iter()
                    .enumerate()
                    .find_map(|(index, candidate)| {
                        let candidate_owner =
                            symbol_resolved_trees::side_table::SymbolId::new((*candidate)?)?;
                        let (other_path, other_text, other_span) =
                            toolchain_core_marker(candidate_owner)?;
                        (path == other_path && span == other_span && text == other_text)
                            .then(|| semantic_vocabulary::ServiceId::new(index as u64 + 1))
                            .flatten()
                    })
            })
        };
        let description_services: Vec<(String, Option<semantic_vocabulary::ServiceId>)> =
            prepared_product
                .policy
                .declarations
                .service_descriptions
                .iter()
                .map(|(path, owner)| (path.to_string(), service_id_for(*owner)))
                .collect();
        let mut dependency_services = Vec::new();
        let mut dependency_error = None;
        if !source.product.reach_policy.service_descriptions.is_empty() {
            let files = &source.parsed.files;
            for &handle in typed.ast.root_item_handles() {
                let syntax_trees::item::Item::Trait(definition) = typed.ast.root_item(handle)
                else {
                    continue;
                };
                if !definition.is_boundary {
                    continue;
                }
                let Some(owner) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
                    continue;
                };
                let Some(service_id) = service_id_for(owner) else {
                    continue;
                };
                let span = definition.name.source_span();
                let Some(file) = files.file_at(span) else {
                    dependency_error = Some(vec![Diagnostic::error(
                        "service declaration lost its source",
                    )]);
                    break;
                };
                if file.package_identity.is_none() && !file.origin.is_toolchain() {
                    // An anonymous Product file cannot supply a package's retained declaration.
                    continue;
                }
                match declarations::boundary_key(file, span) {
                    Ok(key) => dependency_services.push((key, service_id)),
                    Err(reason) => {
                        dependency_error = Some(vec![Diagnostic::error(reason)]);
                        break;
                    }
                }
            }
        }
        let dependency_services_result = if let Some(err) = dependency_error {
            Err(err)
        } else {
            Ok(dependency_services)
        };
        (description_services, dependency_services_result)
    };
    let exported_data_result = if prepared_product.policy.native_export_constants.is_empty() {
        Ok(Vec::new())
    } else {
        materialize_exported_data_objects_from_side_tables(
            &typed,
            &prepared_side_table,
            &prepared_product.policy.native_export_constants,
            &prepared_product.callback_bindings,
            &prepared_product.providers,
            |symbol| extracted.machine_for_symbol(symbol.raw()),
        )
    };
    let wire_compatibility_snapshot = if prepared_product
        .policy
        .declarations
        .wire_compatibility
        .is_empty()
    {
        None
    } else {
        let selected_conformance_symbols: Vec<u32> = prepared_provider_selections
            .iter()
            .filter(|selection| selection.selected && selection.conformance_symbol_id != 0)
            .map(|selection| selection.conformance_symbol_id)
            .collect();
        Some(
            declarations::wire_compatibility::capture_wire_compatibility_snapshot(
                &typed.ast,
                &typed.dense_index,
                &typed.resolved,
                &typed.typed,
                &source.parsed.files,
                &prepared_product.policy.declarations.wire_compatibility,
                &selected_conformance_symbols,
                &|symbol| extracted.machine_for_symbol(symbol.raw()),
            ),
        )
    };
    // Drop Stage 01–04 frontend tables completely BEFORE Chi -> Psi elaboration
    // allocates `TerminalModule` and `CheckTables`, keeping `typed` only for
    // package review mode where `PackageDeclarations` retains it.
    drop(prepared_side_table);
    drop(root_index);
    let mut retained_typed_for_review = if review_declarations.is_some() {
        Some(typed)
    } else {
        drop(typed);
        None
    };

    let source_origin_map = build_source_origin_map(&source.parsed.files);
    let lowered_bodies = finish_extracted_side_table_bodies(
        extracted,
        SideTableFinishExtractedOptions {
            sources: Some(&source_origin_map),
            prelude_ledger: None,
        },
    )
    .map_err(crate::driver::side_table_pipeline::lowering_diagnostics);
    let lower_a_elapsed = lower_a_start.elapsed();
    let lowered_bodies = match lowered_bodies {
        Ok(bodies) => bodies,
        Err(diagnostics) => {
            if timings.is_enabled() {
                timings.add_completed_with_counts(
                    stages::LOWER,
                    lower_a_elapsed.as_micros(),
                    artifacts::compile_timings::BoundaryCounts::input(
                        prepared_bodies,
                        "prepared_bodies",
                    ),
                );
            }
            return Err(diagnostics);
        }
    };

    let SideTableLoweredOutput {
        mut elaboration,
        mathematics,
        extra_roots: mut extra_root_machines,
        requirements: lowered_requirements,
        calls: collected_calls,
        ..
    } = crate::driver::frontend_pipeline::FrontendPipeline::new(
        crate::driver::frontend_pipeline::FrontendMode::Product,
        timings,
    )
    .stage05_finish_lowered(
        lowered_bodies,
        SideTableFinishRequest {
            sources: Some(&source_origin_map),
            prelude_ledger: None,
        },
        prepared_bodies,
        lower_a_elapsed,
    )?;
    if timings.is_enabled() {
        timings.add_completed(
            StageMeta::new(
                "Product/lower declarations",
                "PreparedTypedTrees",
                "DeclarationForms",
            ),
            declaration_time.as_micros(),
        );
    }
    let mut lowering = ProductStep::begin(
        timings,
        StageMeta::new(
            "Product/attach services",
            "LoweredProgram",
            "ServiceBindings",
        ),
    );
    // Stage counts are part of the result even when timings are disabled.
    // Count lowered instructions directly, avoiding a discarded operation walk.
    let (operation_count, (block_count, obligation_count)) = worker_budget::join(
        || elaboration.lowered_instruction_count(),
        || {
            worker_budget::join(
                || {
                    elaboration
                        .module
                        .machines
                        .iter()
                        .map(|machine| machine.blocks.len() as u64)
                        .sum::<u64>()
                },
                || elaboration.obligation_count(),
            )
        },
    );
    stats.lowered_psi.machine_count = elaboration.module.machines.len() as u64;
    stats.lowered_psi.block_count = block_count;
    stats.lowered_psi.operation_count = operation_count;
    stats.lowered_psi.obligation_count = obligation_count;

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

    let entry_contract_inputs: Vec<_> = prepared_entry_contracts
        .iter()
        .map(|entry| {
            let policy_machine = entry
                .policy_symbol_id
                .and_then(|symbol| extra_root_machines.machine_for_symbol(symbol));
            prepared_typed_trees_to_chi::SideTableEntryContractInput {
                target_name: entry.target_name,
                entry_machine: match test_specs.first() {
                    Some(&spec) => {
                        extra_root_machines.machine_for_spec_index(spec.zero_based_index())
                    }
                    None => extra_root_machines.machine_for_symbol(entry.entry_symbol_id),
                },
                boundary_schema: entry.boundary_schema,
                entry_schema: entry.entry_schema,
                semantic_arrival_requirement: entry.semantic_arrival_requirement,
                physical_arrival_requirement: entry
                    .physical_entry
                    .as_ref()
                    .map(|physical| physical.requirement.as_ref()),
                physical_parameters: &entry.physical_parameters,
                physical_result: entry.physical_result.as_ref(),
                physical_source_digest: entry.physical_source_digest,
                policy_machine,
                calling_origin: entry.calling_origin.clone(),
                custody: entry.custody,
            }
        })
        .collect();
    let native_service_attach: Vec<_> = product_target
        .native_services
        .iter()
        .map(|input| input.to_attach_input(&source.parsed.files))
        .collect();
    elaboration = chi_to_lowered_program::attach_native_services(
        elaboration,
        &lowered_requirements,
        &native_service_attach,
        &extra_root_machines,
        &source_origin_map,
    )
    .map_err(|reason| vec![Diagnostic::error(reason)])?;
    // Standalone inspection, entry policies and exports share the same
    // callable headers. Resolve each declaration in its own source before
    // falling back to the product's own custody for root user declarations.
    let fallback = source.product.subject.map_or(
        semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
        semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package,
    );
    chi_to_lowered_program::populate_side_table_proof_scope(
        &mut elaboration,
        fallback,
        Some((&extra_root_machines, &source_origin_map)),
    );
    chi_to_lowered_program::attach_side_table_program_entry_contracts(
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
                identity: entry.schema_identity().into(),
                callable_identity: None,
                name: Arc::from(entry.boundary_schema),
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
            .any(|row| row.identity.as_ref() == owner)
        {
            let owner: Arc<str> = Arc::from(owner);
            selection_declarations.push(
                semantic_vocabulary::source_selections::SelectionDeclaration {
                    identity: Arc::clone(&owner),
                    callable_identity: None,
                    name: owner,
                    custody: service.custody,
                    purpose: semantic_vocabulary::source_selections::SelectionPurpose::Product,
                },
            );
        }
    }
    for sel in &prepared_provider_selections {
        if sel.selected
            && extra_root_machines
                .policy_machine_for_trait(sel.trait_symbol_id)
                .is_some()
            && !selection_declarations
                .iter()
                .any(|row| row.identity.as_ref() == sel.schema_name.as_ref())
        {
            selection_declarations.push(
                semantic_vocabulary::source_selections::SelectionDeclaration {
                    identity: Arc::clone(&sel.schema_name),
                    callable_identity: None,
                    name: Arc::clone(&sel.schema_name),
                    custody: sel.custody,
                    purpose: semantic_vocabulary::source_selections::SelectionPurpose::Product,
                },
            );
        }
    }
    // Inherited interrupt requirements may have no direct provider
    // selection. Authenticate the receiving declaration at its own source,
    // and only for the exact Calling parent retained during lowering.
    for (symbol, owner, declaration, parent) in inbound_policy_owners {
        use semantic_vocabulary::compiler_evaluation::DeclarationCustody;
        let Some(policy) = extra_root_machines.policy_machine_for_trait(symbol) else {
            continue;
        };
        if !elaboration.calling_policy_requests.iter().any(|row| {
            row.origin
                .as_ref()
                .is_some_and(|origin| origin.span == parent)
                && row
                    .request
                    .declaration
                    .as_ref()
                    .ok()
                    .and_then(|id| elaboration.module.identities.text(*id))
                    == Some(owner.as_ref())
                && row.request.instances.as_ref().is_ok_and(|instances| {
                    instances.iter().any(|instance| {
                        instance.policy.as_ref().ok()
                            == Some(&terminal_psi::TargetMachineCallable::Machine(policy))
                    })
                })
        }) {
            continue;
        }
        let file = source.parsed.files.file_at(declaration).ok_or_else(|| {
            vec![
                Diagnostic::error("installed calling policy lost its receiver source")
                    .with_source_span(declaration),
            ]
        })?;
        let custody = file
            .package_identity
            .or(source.product.subject)
            .map_or(DeclarationCustody::UnownedUser, DeclarationCustody::Package);
        if let Some(existing) = selection_declarations
            .iter()
            .find(|row| row.identity == owner)
        {
            if existing.custody != custody {
                return Err(vec![
                    Diagnostic::error("conflicting calling policy receiver ownership")
                        .with_source_span(declaration),
                ]);
            }
            continue;
        }
        selection_declarations.push(
            semantic_vocabulary::source_selections::SelectionDeclaration {
                identity: Arc::clone(&owner),
                callable_identity: None,
                name: owner,
                custody,
                purpose: semantic_vocabulary::source_selections::SelectionPurpose::Product,
            },
        );
    }
    let behavior_exclusions: Vec<_> = prepared_product
        .policy
        .exclusions
        .iter()
        .map(publish_side_table_behavior_exclusion)
        .collect();
    let declaration_forms = declaration_forms?;
    lowering.next(StageMeta::new(
        "Product/resolve service reach",
        "ServiceBindings",
        "ExecutionReachPolicy",
    ));
    let mut descriptions = Vec::with_capacity(description_services.len());
    for (path, service_id) in description_services {
        let applications = match service_id.and_then(|service| elaboration.module.service(service))
        {
            Some(declaration) => ceiling_applications(&elaboration.module, declaration)?,
            None => Vec::new(),
        };
        descriptions.push((path, applications));
    }
    let dependency_services = dependency_services_result?;
    let mut dependency_applications = Vec::with_capacity(dependency_services.len());
    for (key, service_id) in dependency_services {
        let Some(declaration) = elaboration.module.service(service_id) else {
            continue;
        };
        let applications = ceiling_applications(&elaboration.module, declaration)?;
        if !applications.is_empty() {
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
                .machine_for_spec_index(spec.zero_based_index())
                .ok_or_else(|| vec![Diagnostic::error("lowering lost a registered test entry")])
        })
        .collect::<Result<Vec<_>, _>>()?;
    let selected_machines = resolved_tests
        .iter()
        .map(|test| extra_root_machines.machine_for_symbol(test.test.raw()))
        .collect::<Vec<_>>();
    let exported_data = exported_data_result?;

    // Ordinary compilation releases all frontend tables before Stage 05b.
    lowering.next(StageMeta::new(
        "Product/prepare judgment",
        "DeclarationForms",
        "TerminalCompilation",
    ));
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
            Some((binding.slot.to_string(), machine_id, retained))
        })
        .collect();
    let entry_arrivals = chi_to_lowered_program::build_side_table_entry_arrival_witnesses(
        &elaboration,
        &bound_entry_arrivals,
    );
    drop(entry_contract_inputs);
    drop(bound_entry_arrivals);
    let retired_roots = if let Some(declarations) = review_declarations {
        extra_root_machines.prepare_inventory(&mut elaboration);
        let (bodies, indexed_helpers, erased_private_machines, service_owners) =
            extra_root_machines.into_review_bindings();
        *declarations = Some(PackageDeclarations::new(
            retained_typed_for_review
                .take()
                .expect("review mode retained typed syntax"),
            bodies,
            indexed_helpers,
            erased_private_machines,
            service_owners,
        ));
        None
    } else {
        // Stage 05 may use a free machine to anchor diagnostics. A package
        // without a selected entry still owns an inventory, even if it
        // contains concrete helper bodies. Keep those bodies under review.
        if (declaration_only && test_bindings.is_empty() && explicit_entry_machine.is_none())
            || (elaboration.module.entry.is_none() && elaboration.module.machines.is_empty())
        {
            extra_root_machines.prepare_inventory(&mut elaboration);
        }
        Some(extra_root_machines)
    };

    if elaboration.module.machines.len() >= 256 && !elaboration.tables.is_packed_for_checking() {
        worker_budget::join(|| elaboration.pack_for_checking(), || drop(retired_roots));
    } else {
        drop(retired_roots);
    }
    let lowered_instructions = elaboration.lowered_instruction_count();
    artifacts::compile_timings::counters::record_lowered_machines(
        elaboration.module.machines.len(),
    );
    let compilation = TerminalCompilation::Prepared(PreparedCompilation {
        mathematics,
        forms: declaration_forms,
        arrivals: entry_arrivals,
        ..PreparedCompilation::new(root_purpose, elaboration)
    });
    drop(lowering);
    let judgment = crate::driver::frontend_pipeline::FrontendPipeline::new(
        crate::driver::frontend_pipeline::FrontendMode::Product,
        timings,
    )
    .stage06_judge_with_analyses(
        compilation,
        lowered_instructions,
        lowered_program_to_checked_program::PublicationJudgmentRequest {
            selections: optimization,
            policy: proof_policy,
            advisories: lowered_program_to_checked_program::AdvisoryRequest::Eager,
            proof_session,
            ..Default::default()
        },
    );
    let validation = ProductStep::begin(
        timings,
        StageMeta::new(
            "Product/validate bindings",
            "CheckedPublication",
            "CheckedBindings",
        ),
    );
    let (checked, accepted_advisories, reusable_analyses) =
        judgment.map_err(|mut diagnostics| {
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
            checked.program().module(),
            entry,
            selected,
        )?;
    }
    validate_foreign_crash_routes(checked.program().module(), &exports, &exported_data)?;
    validate_synchronization_progress_profile_admission(
        root_purpose,
        checked.program().module(),
        &prepared_provider_selections,
        &prepared_product.policy.grants,
    )?;
    if let Some(snapshot) = wire_compatibility_snapshot {
        let evaluation = declarations::wire_compatibility::evaluate_wire_compatibility(
            &snapshot,
            checked.program().module(),
        );
        let is_ok = evaluation.is_ok();
        super::super::record_wire_protocol_report(&evaluation.report);
        prepared_product.policy.wire_protocol_report = Some(evaluation.report);
        if !is_ok {
            return Err(evaluation.refusals.into_vec());
        }
    }
    drop(validation);
    let advisories = timings.record_result(stages::ADVISORIES, || {
        Ok::<_, Vec<Diagnostic>>(accepted_advisories.get().to_vec())
    })?;
    drop(accepted_advisories);

    let publication = ProductStep::begin(
        timings,
        StageMeta::new(
            "Product/summarize calls",
            "CheckedPublication",
            "TerminalSummary",
        ),
    );
    let dependency_calls = build_side_table_dependency_calls(
        checked.program().elaboration(),
        checked.program().module(),
        &collected_calls,
        &source.parsed.imports,
    );
    drop(publication);

    let has_optimization = checked.program().optimization().is_some();
    let named_mathematical_exports = checked.program().named_mathematical_exports().cloned();
    let (_, mut program_arc, _) = checked.into_source_and_program();
    // Validate and release Stage 06 `CheckTables` (~374 MiB on `tools/xtask`)
    // before dependency admission and Stage 07 sealing, and withhold any
    // unpublishable `ensures` clauses on unoptimized portable programs so
    // pre-emit admission sees the final published canonical identity.
    let identity_ready_for_admission = if let Some(program) = Arc::get_mut(&mut program_arc) {
        checked_program_to_psi::PreparedTerminalPublication::prepare_for_portable_admission(
            program,
        )?
    } else {
        has_optimization
    };
    let (admitted_targets, retain_reaches): (&[&str], bool) = match admission {
        DependencyAdmission::BesidePublication { retain_reaches }
            if identity_ready_for_admission =>
        {
            (source.product.calling_targets, retain_reaches)
        }
        DependencyAdmission::BesidePublication { .. } | DependencyAdmission::OnRequest => {
            (&[], false)
        }
    };
    let finish_publish = |mut prepared_pub: checked_program_to_psi::PreparedTerminalPublication,
                          timings: &mut crate::CompileTimings| {
        if !selection_declarations.is_empty() {
            let mut questions =
                semantic_vocabulary::source_selections::SelectionQuestions::default();
            if let Ok(declarations) =
                arena::IdTable::from_rows(selection_declarations.into_iter().enumerate().map(
                    |(decl_index, decl)| {
                        (
                            semantic_vocabulary::SelectionDeclarationId::new(
                                (decl_index as u64) + 1,
                            )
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
        let target_cpu_features: Vec<psi_publication_records::PublishedTargetCpuFeatures> = source
            .product
            .targets
            .iter()
            .filter_map(|target_row| {
                let policies = target_row.cpu_feature_policies?;
                match policies {
                    language_core::cpu_features::TargetCpuFeaturePolicies::Aarch64 {
                        guaranteed,
                        disabled,
                    } => {
                        let baseline = if target_row.name == "macos_arm64" {
                            language_core::cpu_features::Aarch64FeatureSet::BASELINE_MACOS_ARM64
                        } else {
                            language_core::cpu_features::Aarch64FeatureSet::BASELINE_AARCH64
                        };
                        (guaranteed != baseline || !disabled.is_empty()).then(|| {
                            psi_publication_records::PublishedTargetCpuFeatures {
                                target: target_row.name.into(),
                                arch_tag: 2,
                                guaranteed_bits: guaranteed.raw_bits(),
                                disabled_bits: disabled.raw_bits(),
                            }
                        })
                    }
                    language_core::cpu_features::TargetCpuFeaturePolicies::X86_64 {
                        guaranteed,
                        disabled,
                    } => {
                        let baseline = language_core::cpu_features::X86FeatureSet::BASELINE_X86_64;
                        (guaranteed != baseline || !disabled.is_empty()).then(|| {
                            psi_publication_records::PublishedTargetCpuFeatures {
                                target: target_row.name.into(),
                                arch_tag: 1,
                                guaranteed_bits: guaranteed.raw_bits(),
                                disabled_bits: disabled.raw_bits(),
                            }
                        })
                    }
                    language_core::cpu_features::TargetCpuFeaturePolicies::None => None,
                }
            })
            .collect();
        if !target_cpu_features.is_empty() {
            produced = produced.with_target_cpu_features(target_cpu_features);
        }
        timings.record_result(
            StageMeta::new(
                "Product/seal publication",
                "TerminalProgramProduct",
                "PublishedPsi",
            ),
            || {
                produced.into_portable_publication().map_err(|error| {
                    vec![Diagnostic::error(format!(
                        "cannot seal portable Psi: {error}"
                    ))]
                })
            },
        )
    };

    // Run unsafe-service collection, target dependency admission, and native
    // supply completion while `program_arc` still owns the in-memory checked
    // module (whose blocks are cold) so Stage 07 can stream the module directly
    // into compact Format 332 wire bytes without any downstream rehydration.
    let pre_summary = crate::publication::AcceptedTerminalSummary::new(
        checked_program_to_psi::AcceptedTerminalSummary::from_checked_program(
            program_arc,
            terminal_codec::TerminalPublication::Portable,
        )
        .with_dependency_calls(dependency_calls),
        Arc::clone(&source.parsed.files),
    );
    let unsafe_services = timings.record_result(
        StageMeta::new(
            "Product/collect unsafe services",
            "TerminalSummary",
            "UnsafeServices",
        ),
        || Ok::<_, std::convert::Infallible>(pre_summary.unsafe_services()),
    );
    let Ok(unsafe_services) = unsafe_services;
    let started_admission = Instant::now();
    let mut settled_reaches: Vec<super::super::SettledTargetReach> = Vec::new();
    let settled_admissions: Vec<(Box<str>, Result<(), Vec<Diagnostic>>)> = match &unsafe_services {
        Ok(unsafe_services) => {
            let inputs = DependencyAdmissionInputs {
                summary: &pre_summary,
                exports: &exports,
                providers: &prepared_product.providers,
                lowered_requirements: &lowered_requirements,
                reach_policy: &reach_policy,
                unsafe_services,
                targets: source.product.targets,
                reusable_analyses: std::cell::Cell::new(reusable_analyses),
            };
            let admissions: Vec<(Box<str>, Result<(), Vec<Diagnostic>>)> =
                if admitted_targets.len() > 1 {
                    let (admissions, reaches) =
                        inputs.admit_targets_parallel(admitted_targets, retain_reaches);
                    settled_reaches.extend(reaches);
                    admissions
                } else {
                    admitted_targets
                        .iter()
                        .map(|&target| {
                            // Keep `reusable_analyses` inside `inputs` across every target so
                            // later targets never rebuild shared module analyses from scratch.
                            match inputs.admit_target(target, retain_reaches, false) {
                                Ok(settled) => {
                                    if let Some(reach) = settled {
                                        settled_reaches.push(reach);
                                    }
                                    (Box::from(target), Ok(()))
                                }
                                Err(diagnostics) => (Box::from(target), Err(diagnostics)),
                            }
                        })
                        .collect()
                };
            if retain_reaches
                && let Some(analyses) = inputs.reusable_analyses.take()
                && let Some(reach) = settled_reaches.iter().find(|reach| {
                    source
                        .product
                        .realization_targets
                        .contains(&reach.target.as_ref())
                })
                && let Ok(mut slot) = reach.analyses.lock()
            {
                *slot = Some(analyses);
            }
            admissions
        }
        // The unsafe-service refusal below ends this compilation.
        Err(_) => Vec::new(),
    };
    let admission_time = started_admission.elapsed();
    if !settled_admissions.is_empty() && timings.is_enabled() {
        timings.add_completed(
            StageMeta::new(
                "Product/admit dependencies",
                "TerminalSummary",
                "DependencyVerdicts",
            ),
            admission_time.as_micros(),
        );
    }
    let native_supplies_result = timings.record_result(stages::CHECK_SELECTIONS, || {
        Ok::<_, std::convert::Infallible>(complete_native_supplies(
            &prepared_product.native_supplies,
            &default_body_native_bindings,
            &lowered_requirements,
            &pre_summary,
            source.product.native_bindings.formations,
        ))
    });
    let Ok(native_supplies_result) = native_supplies_result;
    let publication_use = match entry {
        ProductEntry::Deployment(_) => terminal_codec::PublicationUse::Deployment,
        ProductEntry::BuildBindings
        | ProductEntry::BuildBindingsWithOrigins
        | ProductEntry::EmitPsi(_)
        | ProductEntry::Inspection(_) => terminal_codec::PublicationUse::Export,
    };
    let (psi, inner_summary) = crate::driver::frontend_pipeline::FrontendPipeline::new(
        crate::driver::frontend_pipeline::FrontendMode::Product,
        timings,
    )
    .stage07_publish_summary_owned(
        pre_summary.into_published(),
        terminal_codec::TerminalPublication::Portable,
        compact_remainder,
        publication_use,
        finish_publish,
    )?;
    let summary = crate::publication::AcceptedTerminalSummary::new(
        inner_summary,
        Arc::clone(&source.parsed.files),
    );

    // Section 6 commits to the sealed publication. Keep the artifact owned
    // until the ledger has been encoded, then share it with consumers once.
    let mut psi = psi?;
    if let Some(ledger) = proof_session.and_then(crate::ProofSession::take_output) {
        psi = timings.record_scope(
            StageMeta::new("Product/encode proof ledger", "ProofLedger", "PublishedPsi"),
            |_| psi.with_proof_ledger(ledger),
        );
    }
    let psi = Arc::new(psi);
    let native_supplies = native_supplies_result?;
    let unsafe_services = unsafe_services?;
    stats.record_baseline(started.elapsed());
    let wire_protocol_report = prepared_product.policy.wire_protocol_report.clone();
    Ok(SideTableCompiledProduct {
        test_entries,
        reach_policy,
        prepared: prepared_product,
        exports: Arc::from(exports),
        lowered_requirements: Arc::from(lowered_requirements),
        native_supplies,
        runtime_declarations,
        behavior_exclusions,
        unsafe_services,
        summary,
        psi,
        named_mathematical_exports,
        wire_protocol_report,
        advisories,
        stats,
        settled_admissions,
        settled_reaches,
    })
}

/// Enforces Obligation 4 of `wiki/spec/language/concurrency.md#synchronization-proved-termination`:
/// an executable closure that relies on `TerminalRankedScc::SynchronizationRetry`
/// must explicitly admit the selected `AtomicParking` provider's
/// `SynchronizationAcquisition::FairAcquisition` progress profile via
/// `Build::accept_boundary` (distinct from weak scheduler fairness `WeakFair`).
fn validate_synchronization_progress_profile_admission(
    root_purpose: terminal_check_tables::RootPurpose,
    module: &terminal_psi::TerminalModule,
    providers: &[prepared_typed_trees_to_chi::side_table_lowering::PreparedProviderSelection],
    grants: &[super::super::policy::declaration_lookup::SideTableAuthoredRootGrant],
) -> Result<(), Vec<Diagnostic>> {
    use super::super::policy::declaration_lookup::SideTableRootGrantSubject;
    use prepared_typed_trees_to_chi::side_table_lowering::PreparedProviderSelection;
    if root_purpose != terminal_check_tables::RootPurpose::Execution {
        return Ok(());
    }
    let uses_sync_retry = module.machines.iter().any(|machine| {
        matches!(
            machine.ranked_scc,
            Some(terminal_psi::TerminalRankedScc::SynchronizationRetry(_))
        )
    });
    if !uses_sync_retry {
        return Ok(());
    }
    let selected_parking: Vec<&PreparedProviderSelection> = providers
        .iter()
        .filter(|sel| {
            sel.selected
                && (sel.schema_name.as_ref() == "AtomicParking"
                    || sel.schema_name.ends_with("::AtomicParking"))
        })
        .collect();
    if selected_parking.is_empty() {
        return Err(vec![Diagnostic::error(
            "synchronization-proved termination requires a selected `AtomicParking` provider \
             admitted with `Build::accept_boundary` for `SynchronizationAcquisition::FairAcquisition`",
        )]);
    }
    let mut errors = Vec::new();
    for sel in selected_parking {
        let admitted = grants.iter().any(|grant| match &grant.subject {
            SideTableRootGrantSubject::Provider { symbol, .. } => {
                symbol.raw() == sel.conformance_symbol_id
            }
            SideTableRootGrantSubject::BoundaryRequirement { symbol, path } => {
                symbol.raw() == sel.trait_symbol_id
                    && (path.ends_with("::acquisition_progress") || path.ends_with("::wait"))
            }
            SideTableRootGrantSubject::AcceptedMachine { .. } => false,
        });
        if !admitted {
            errors.push(Diagnostic::error(format!(
                "synchronization-proved termination requires explicit `Build::accept_boundary` \
                 admission for selected `AtomicParking` provider `{}` \
                 (`SynchronizationAcquisition::FairAcquisition` progress profile; weak scheduler \
                 fairness alone does not discharge lock/channel acquisition progress)",
                sel.provider_name
            )));
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}
