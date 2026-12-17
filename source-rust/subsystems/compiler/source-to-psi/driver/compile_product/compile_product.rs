//! Compile a Product's source worklist before native codegen.
//! Handles layout retries and provider closure internally; retries restart from
//! the unprepared `TypedTrees` so demand stays lazy and per-target.

use crate::driver::judge_lowered_source;
use crate::driver::resolve_and_type;
use artifacts::compile_timings::source as stages;
#[cfg(feature = "legacy-typed-trees")]
use checked_program_to_psi::{SourceProviderDemand, SourceProviderFacts};
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::borrow::Cow;
use std::sync::Arc;

mod bindings;
mod entries;
mod judge_product_roster;
mod policy;
mod providers;

pub use bindings::native_binding_declarations::{
    self, SideTableNativeBindingSelection, collect_captured_from_side_tables,
    collect_native_bindings_from_side_tables,
};
pub use bindings::native_bindings::{
    NativeBindingInputs, PackageNativeBindings, SideTableNativeBuildSupply,
};
pub use bindings::native_export_data::{
    SideTableAdmittedNativeExportConstant, SideTablePrivateCallbackSlotBinding,
    partition_root_and_callback_bindings_from_side_tables,
    validate_exported_data_const_from_side_tables,
};
pub use entries::entry_contracts::{
    SideTableEntryContractSchema, select_program_entry_contract_from_side_tables,
};
pub use entries::entry_roots::SideTableRootBinding;
pub use entries::entry_shapes::{
    SideTableBoundCallableShape, SideTableParameterOccurrence,
    bound_program_entry_shapes_from_side_tables,
};
pub use entries::source_targets;
pub use judge_product_roster::{
    SideTablePreparedProductRoster, prepare_roster_from_side_tables, program_roots_from_side_tables,
};
pub use policy::behavior_exclusions::{
    SideTableAuthoredBehaviorExclusion, SideTableBehaviorExclusionKind,
    admit_from_side_tables as admit_behavior_exclusions_from_side_tables,
};
#[cfg(feature = "legacy-typed-trees")]
pub use policy::declaration_lookup::ProductDeclarations;
pub use policy::declaration_lookup::{
    SideTableAuthoredRootGrant, SideTableOpaqueRepresentationSelection, SideTableRootGrantSubject,
    collect_opaque_representations_from_side_tables, collect_product_root_grants_from_side_tables,
    collect_root_bindings_from_side_tables,
};
pub use policy::declarations::{
    SideTableAdmittedProductDeclarations,
    admit_from_side_tables as admit_product_declarations_from_side_tables,
};
pub use policy::layout_scopes::{
    SideTableClaimedNativeRoot, SideTableFixedLayoutTargetScope,
    layout_target_scopes_from_side_tables,
};
pub use policy::product_policy::{
    SideTableAdmittedNativeExportMachine, SideTableAdmittedProductPolicy,
    admit_product_policy_from_side_tables,
};
pub use policy::retained_application::rejoin_retained_application_graph_from_side_tables;
pub use providers::provider_choices::{
    self, SideTablePreparedProviderChoices, prepare_provider_choices_from_side_tables,
};
pub use providers::provider_declarations::{
    self, SideTableProviderSelection, SideTableProviderSelectionIdentity,
    collect_product_provider_selections_from_side_tables,
    rejoin_provider_defaults_from_side_tables,
};
pub use providers::provider_requests::admit_product_provider_requests_from_side_tables;
pub use providers::provider_settlement::{
    SideTableChosenDefaultLayout, SideTableProviderWork, SideTableSupply,
    selected_supply_from_side_tables, settle_provider_work_from_side_tables,
};

#[cfg(feature = "legacy-typed-trees")]
pub(super) use entries::entry_roots::{CohortTestBinding, ProductRoots};
use entries::{entry_contracts, entry_roots, entry_shapes};
#[cfg(feature = "legacy-typed-trees")]
use judge_product_roster::{prepare_roster, product_provider_defaults, program_roots};
pub(crate) use policy::declaration_lookup;
pub(crate) use policy::layout_scopes;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) use policy::product_policy::capture_package_native_bindings;
use policy::product_policy::{self, AdmittedProductPolicy};
use policy::{declarations, retained_application};
pub(crate) use providers::provider_settlement;

/// Policy declarations and execution records returned by the Build.
#[derive(Clone, Default)]
pub struct ProductPolicyInputs<'a> {
    /// Package owning the executed Build source.
    pub activation_owner: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub activation: Option<&'a source_admission::RetainedDeclaration>,
    pub declared: &'a [Arc<crate::declaration_selection::ProductDeclarationRequest>],
    pub executed: &'a [crate::declaration_selection::ExecutedProductSelection],
    pub native_bindings: &'a [crate::declaration_selection::ExecutedNativeBinding],
    pub native_exports: &'a [crate::declaration_selection::ExecutedNativeExport],
    pub exclusions: &'a [crate::declaration_selection::ExecutedEnumExclusion],
}

impl ProductPolicyInputs<'_> {
    #[cfg(feature = "legacy-typed-trees")]
    pub(crate) fn admit(
        &self,
        typed: &mut typed_trees::TypedTrees,
        subject: Option<semantic_vocabulary::PackageKeyIdentity>,
        test: Option<&crate::registered_tests::TestRoot>,
    ) -> Result<(Option<symbols::SymbolHandle>, AdmittedProductPolicy), Vec<Diagnostic>> {
        let activation = self
            .activation
            .map(|declaration| {
                crate::source_state::source_subjects::rejoin_build_activation(
                    typed,
                    self.activation_owner.or(subject),
                    declaration,
                )
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid),
                    ]
                })
            })
            .transpose()?;
        let admitted = product_policy::admit_product_policy(typed, activation, self, test)?;
        Ok((activation, admitted))
    }
}

#[derive(Clone)]
pub struct ProductSourceInputs<'a> {
    pub reach_policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    /// Resource accounting from the Build that opened this Product, if any.
    pub build_accounting: Option<&'a crate::compile_time_invocations::SourceCompletionAccounting>,
    pub declaration_scope: Option<Arc<declaration_scope::PackageDeclarationScope>>,
    pub build_host: semantic_vocabulary::source_selections::ProductTarget,
    pub targets: &'a [crate::compile_product::source_targets::SourceTarget],
    /// Target deployments requested for output.
    pub realization_targets: &'a [&'a str],
    /// Targets whose calling contracts must be checked, including bound entries.
    pub calling_targets: &'a [&'a str],
    pub subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    /// Program entry bindings from the Build or default entry.
    pub root_binding_requests: &'a [crate::declaration_selection::ProductEntryBinding],
    pub policy: ProductPolicyInputs<'a>,
    /// Verified default provider selections from dependency Builds.
    pub default_provider_selections: &'a [retained_product_selections::RetainedProviderSelection],
    pub native_bindings: NativeBindingInputs<'a>,
    pub optimizations: optimization::PsiOptimizationSelections,
    pub proof_index_expansion_terms: u64,
    pub automatic_discharge: crate::AutomaticDischargeMode,
}

/// End-to-end Product front-end preparation result assembled entirely from
/// frozen `SyntaxTrees` + Stage 02 `ResolvedSideTable` + `SourceMap`, with
/// zero `TypedTrees` dependency.
#[derive(Debug, Clone)]
pub struct SideTablePreparedProduct {
    pub policy: SideTableAdmittedProductPolicy,
    pub native_supplies: Vec<SideTableNativeBuildSupply>,
    pub providers: Vec<SideTableProviderSelection>,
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
    let policy = admit_product_policy_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        inputs.subject,
        &inputs.policy,
    )?;
    let providers = admit_product_provider_requests_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        inputs.policy.declared,
        inputs.policy.executed,
    )?;
    let default_providers = rejoin_provider_defaults_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        inputs.default_provider_selections,
    )?;
    let native_supplies = inputs.native_bindings.resolve_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        policy.native_bindings.clone(),
    )?;
    let allow_private_callback_slots = !inputs.policy.native_exports.is_empty();
    let (program_entry_requests, callback_bindings) =
        partition_root_and_callback_bindings_from_side_tables(
            syntax,
            dense_index,
            resolved,
            sources,
            inputs.root_binding_requests,
            inputs.targets,
            allow_private_callback_slots,
        )?;
    let root_bindings = collect_root_bindings_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        &program_entry_requests,
    )?;
    let primary_target = inputs.realization_targets.first().copied();
    let roster = prepare_roster_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        &root_bindings,
        &providers,
        &default_providers,
        &native_supplies,
        inputs.subject,
        inputs.targets,
        inputs.calling_targets,
        primary_target,
    )?;
    Ok(SideTablePreparedProduct {
        policy,
        native_supplies,
        providers,
        default_providers,
        root_bindings,
        callback_bindings,
        roster,
    })
}

/// End-to-end zero-`TypedTrees` Product compilation result combining
/// Product preparation (`prepare_product_from_side_tables`) with Stage 05/06/07
/// checking, a source-free [`checked_program_to_psi::AcceptedTerminalSummary`],
/// settled provider work, checked runtime permission declarations, published
/// behavior exclusions, and a sealed portable [`crate::PublishedPsi`].
pub struct SideTableCompiledProduct {
    pub prepared: SideTablePreparedProduct,
    pub provider_work: Vec<(String, SideTableProviderWork)>,
    pub runtime_declarations: crate::RuntimePermissionDeclarations,
    pub behavior_exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    pub unsafe_services: semantic_vocabulary::dependency_reach::UnsafeServices,
    pub summary: checked_program_to_psi::AcceptedTerminalSummary,
    pub publication: crate::driver::judge_lowered_source::SourcePublication,
    pub psi: crate::PublishedPsi,
    pub advisories: Vec<Diagnostic>,
    pub stats: crate::driver::frontend_stats::FrontendStageStats,
}

impl SideTableCompiledProduct {
    /// External providers and cross-package unsafe calls need deployment admission.
    pub fn ready_for_portable_source(&self, source: &crate::StageSource<'_>) -> bool {
        self.psi
            .semantic_module()
            .interfaces
            .external_providers
            .is_empty()
            && (source.product.reach_policy.edges.is_empty()
                || self.unsafe_services.iter().all(|(_, atom)| atom.is_none()))
    }

    /// Returns `true` when any lowered machine in `self.psi` contains an
    /// `Unsafe` native-borrow operation that requires `SourceBuild` custody
    /// during native emission.
    pub fn has_native_borrow_unsafe_operations(&self) -> bool {
        let module = self.psi.semantic_module();
        module.machines.iter().any(|machine| {
            machine.operations().any(|operation| {
                !matches!(
                    terminal_semantics::storage::native_borrows::required_authority(
                        module, operation
                    ),
                    Ok(None)
                )
            })
        })
    }
}

fn publish_side_table_behavior_exclusion(
    exclusion: &SideTableAuthoredBehaviorExclusion,
) -> build_model::behavior_exclusions::PublishedBehaviorExclusion {
    let kind = match &exclusion.kind {
        SideTableBehaviorExclusionKind::CrashCause(cause) => {
            build_model::behavior_exclusions::PublishedBehaviorExclusionKind::CrashCause(*cause)
        }
        SideTableBehaviorExclusionKind::PhysicalAuthorityClass(class) => {
            build_model::behavior_exclusions::PublishedBehaviorExclusionKind::PhysicalAuthorityClass(
                *class,
            )
        }
        SideTableBehaviorExclusionKind::Service { display_name, .. } => {
            build_model::behavior_exclusions::PublishedBehaviorExclusionKind::Service(
                display_name.clone(),
            )
        }
    };
    build_model::behavior_exclusions::PublishedBehaviorExclusion {
        kind,
        source_span: exclusion.source_span,
    }
}

fn authored_root_grant_from_side_table(
    grant: &SideTableAuthoredRootGrant,
    sources: &crate::source_inputs::SourceMap,
) -> (
    symbols::root_grants::AuthoredRootGrant,
    Option<semantic_vocabulary::PackageKeyIdentity>,
) {
    let package = sources
        .get(grant.source_span.source_id)
        .and_then(|file| file.package_identity);
    let (selector, subject) = match &grant.subject {
        SideTableRootGrantSubject::Provider { path, .. } => (
            path.clone(),
            symbols::root_grants::RootGrantSubject::Provider {
                declaration: path.clone(),
                application: None,
            },
        ),
        SideTableRootGrantSubject::BoundaryRequirement { path, .. } => (
            path.clone(),
            symbols::root_grants::RootGrantSubject::BoundaryRequirement {
                declaration: path.clone(),
                callable: path.clone(),
            },
        ),
        SideTableRootGrantSubject::AcceptedMachine { symbol, path } => (
            path.clone(),
            symbols::root_grants::RootGrantSubject::AcceptedMachine {
                declaration: path.clone(),
                machine: symbols::SymbolHandle::from_parts(symbol.raw(), 1),
            },
        ),
    };
    (
        symbols::root_grants::AuthoredRootGrant {
            selector,
            subject,
            subject_package: package,
            selecting_machine: symbols::SymbolHandle::from_parts(grant.selecting_machine.raw(), 1),
            source_span: grant.source_span,
            selected_targets: Vec::new(),
        },
        package,
    )
}

fn settle_compiled_product_provider_work(
    prepared: &SideTablePreparedProduct,
    product: &ProductSourceInputs<'_>,
) -> Vec<(String, SideTableProviderWork)> {
    let mut required_slots: Vec<symbol_resolved_trees::side_table::SymbolId> = prepared
        .providers
        .iter()
        .chain(prepared.default_providers.iter())
        .map(|selection| selection.subject.symbol)
        .collect();
    required_slots.sort_unstable();
    required_slots.dedup();

    let mut targets: Vec<&str> = product
        .realization_targets
        .iter()
        .chain(product.calling_targets.iter())
        .copied()
        .collect();
    targets.sort_unstable();
    targets.dedup();

    targets
        .into_iter()
        .map(|target| {
            let work = settle_provider_work_from_side_tables(
                &required_slots,
                &[],
                &prepared.providers,
                &prepared.default_providers,
                &[],
                target,
            );
            (target.to_owned(), work)
        })
        .collect()
}

pub(super) fn admit_side_table_services(
    summary: &checked_program_to_psi::AcceptedTerminalSummary,
    product: &ProductSourceInputs<'_>,
) -> Result<semantic_vocabulary::dependency_reach::UnsafeServices, Vec<Diagnostic>> {
    let unsafe_services = summary.unsafe_services()?;
    let enabled = product.reach_policy.enabled_unsafe_for(product.subject);
    for (_, atom) in unsafe_services.iter() {
        if let Some(required) = atom
            && !enabled.contains(*required)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "side-table Product uses unsafe atom `{}` without Build admission",
                    required.name()
                ))
                .with_refusal_kind(DriverRefusalKind::CompilerOrchestrationFailed),
            ]);
        }
    }
    Ok(unsafe_services)
}

/// Compile a settled [`crate::StageSource`] end-to-end through
/// `prepare_product_from_side_tables` -> Stage 03/04 side-tables -> Stage 05
/// lowering -> Stage 06 checking -> Stage 07 [`checked_program_to_psi::AcceptedTerminalSummary`]
/// and sealed portable [`crate::PublishedPsi`], with zero `TypedTrees`.
pub fn compile_product_via_side_tables(
    source: &crate::StageSource<'_>,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    use std::time::Instant;

    let started = Instant::now();
    let request = crate::driver::side_table_pipeline::side_table_request_from_stage_source(
        &source.parsed,
        &source.product,
        None,
        timings,
    )?;
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let entry_specialization = request.entry_specialization;
    let entry_machine_name = request.entry_machine_name.clone();
    let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();

    let resolved = timings.record_scope(stages::RESOLVE_SOURCE, |_| {
        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution)
    });
    stats.record_syntax(&resolved.ast);
    stats.record_resolved_side_table(&resolved.side_table);
    if !resolved.is_ok() {
        return Err(resolved
            .side_table
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table resolution refused ({:?})",
                    refusal.kind
                ))
                .with_source_span(refusal.span)
            })
            .collect());
    }

    validate_side_table_declaration_scope(
        &resolved,
        &source.parsed.files,
        source.product.declaration_scope.as_deref(),
    )?;

    let activation = match (activation, source.product.policy.activation) {
        (Some(symbol), _) => Some(symbol),
        (None, None) => None,
        (None, Some(retained)) => {
            let Some(source_id) = source.parsed.files.rejoined_source_id(retained.source()) else {
                return Err(vec![Diagnostic::error(
                    "retained declaration is absent or changed in the admitted source context",
                )]);
            };
            let target_span = retained.span();
            let found = resolved
                .ast
                .root_item_handles()
                .iter()
                .copied()
                .find_map(|handle| {
                    let syntax_trees::item::Item::Machine(machine) = resolved.ast.root_item(handle)
                    else {
                        return None;
                    };
                    let span = machine.name.source_span();
                    if span.source_id == source_id
                        && span.span.start == target_span.start
                        && span.span.end == target_span.end
                    {
                        resolved
                            .side_table
                            .item_symbol(&resolved.dense_index, handle)
                    } else {
                        None
                    }
                });
            if found.is_none() {
                return Err(vec![Diagnostic::error(
                    "retained declaration is absent or changed in the admitted source context",
                )]);
            }
            found
        }
    };

    let prepared_product = timings.record_scope(stages::ADMIT_POLICY, |_| {
        prepare_product_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &source.parsed.files,
            activation,
            &source.product,
        )
    })?;

    let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
    stats.record_typed_side_table(&typed.typed);
    if !typed.is_ok() {
        return Err(typed
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!("side-table typing refused ({:?})", refusal.kind))
                    .with_source_span(refusal.span)
            })
            .collect());
    }

    // Stage 04 can close a provider-dependent constant only if every
    // realized target selects the same implementation. Keep target-varying
    // choices in the existing per-target supply work below.
    let mut extent_providers = Vec::new();
    let selections = || {
        prepared_product
            .providers
            .iter()
            .chain(&prepared_product.default_providers)
    };
    let targets = source.product.realization_targets;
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
        if consistent && !extent_providers.contains(&binding) {
            extent_providers.push(binding);
        }
    }
    let prepared_side_table =
        typed_trees_to_prepared_typed_trees::prepare_syntax_side_table_with_options(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
            typed_trees_to_prepared_typed_trees::PreparationOptions {
                specialization_requests: &request.specialization_requests,
                explicit_provider_bindings: &extent_providers,
            },
        );
    stats.record_prepared_side_table(&prepared_side_table);
    if !prepared_side_table.is_ok() {
        return Err(prepared_side_table
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table preparation refused ({:?})",
                    refusal.kind
                ))
            })
            .collect());
    }

    if let Some(usage) = declaration_usage {
        usage.observe_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &prepared_side_table,
            &source.parsed.files,
            crate::driver::declaration_usage::AdvisoryRoots::Product(entry_machine_name.as_deref()),
        );
    }

    let entry_specialization = entry_specialization.or_else(|| {
        let entry_symbol = prepared_product
            .root_bindings
            .first()
            .map(|binding| binding.implementation_symbol)?;
        let entry_slot = typed
            .ast
            .root_item_handles()
            .iter()
            .copied()
            .find_map(|handle| {
                if typed.resolved.item_symbol(&typed.dense_index, handle) == Some(entry_symbol) {
                    typed.dense_index.item_slot(handle)
                } else {
                    None
                }
            })?;
        prepared_side_table
            .specs
            .iter()
            .enumerate()
            .find(|(_, spec)| !spec.is_nested && spec.declaration_index == entry_slot)
            .map(|(slot_index, _)| prepared_source::side_table::SpecId::from_zero_based(slot_index))
    });

    struct PreparedSideTableEntryContract<'a> {
        target_name: &'a str,
        boundary_schema: &'a str,
        physical_arrival_requirement: Option<String>,
        physical_parameters: Vec<String>,
        physical_result: Option<String>,
        physical_source_digest: [u8; 32],
        policy_symbol_id: Option<u32>,
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
    }

    let type_ref_leaf_name = |type_ref: syntax_trees::types::TypeReferenceHandle| -> Option<&str> {
        match typed.ast.type_references.type_reference(type_ref) {
            syntax_trees::types::TypeReferenceNode::Named(ident) => {
                let raw = ident.as_str(&typed.ast);
                Some(raw.rsplit_once("::").map_or(raw, |(_, tail)| tail))
            }
            syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } => {
                let raw = base_name.as_str(&typed.ast);
                Some(raw.rsplit_once("::").map_or(raw, |(_, tail)| tail))
            }
            _ => None,
        }
    };

    let mut prepared_entry_contracts: Vec<PreparedSideTableEntryContract<'_>> = Vec::new();
    let mut extra_root_symbols: Vec<u32> = Vec::new();
    for binding in &prepared_product.root_bindings {
        let Some((target_name, _)) = binding.slot.split_once("::") else {
            continue;
        };
        if !source.product.calling_targets.is_empty()
            && !source.product.calling_targets.contains(&target_name)
        {
            continue;
        }
        let Some(profile) = source
            .product
            .targets
            .iter()
            .find(|profile| profile.name == target_name)
        else {
            continue;
        };
        let (Some(contract), Some(boundary_schema)) =
            (profile.entry_contract.as_ref(), profile.boundary_schema)
        else {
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
        let mut policy_symbol_id = None;
        let mut physical_arrival_requirement = None;
        let mut physical_parameters = Vec::new();
        let mut physical_result = None;

        if let Ok(selected_schema) = select_program_entry_contract_from_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &source.parsed.files,
            profile,
            Some(boundary_schema),
        ) && let syntax_trees::item::Item::Trait(boundary_trait) =
            typed.ast.root_item(selected_schema.schema_item)
        {
            let mut calling_policy_name: Option<String> = None;
            let mut physical_trait_names: Vec<String> = Vec::new();
            for &parent_ref in typed
                .ast
                .type_references
                .type_reference_handles(boundary_trait.parents)
            {
                match typed.ast.type_references.type_reference(parent_ref) {
                    syntax_trees::types::TypeReferenceNode::Generic {
                        base_name,
                        arguments,
                        ..
                    } => {
                        let raw = base_name.as_str(&typed.ast);
                        let leaf = raw.rsplit_once("::").map_or(raw, |(_, tail)| tail);
                        if leaf == "Calling"
                            && let Some(&arg_ref) = typed
                                .ast
                                .type_references
                                .type_reference_handles(*arguments)
                                .first()
                            && let Some(policy_name) = type_ref_leaf_name(arg_ref)
                        {
                            calling_policy_name = Some(policy_name.to_owned());
                        }
                    }
                    syntax_trees::types::TypeReferenceNode::Named(ident) => {
                        let raw = ident.as_str(&typed.ast);
                        let leaf = raw.rsplit_once("::").map_or(raw, |(_, tail)| tail);
                        if leaf != "ProgramStorageEntry" {
                            physical_trait_names.push(leaf.to_owned());
                        }
                    }
                    _ => {}
                }
            }

            for &handle in typed.ast.root_item_handles() {
                match typed.ast.root_item(handle) {
                    syntax_trees::item::Item::Conformance(conformance)
                        if policy_symbol_id.is_none() =>
                    {
                        let trait_raw = conformance.trait_name.as_str(&typed.ast);
                        let trait_leaf = trait_raw
                            .rsplit_once("::")
                            .map_or(trait_raw, |(_, tail)| tail);
                        let alias_matches = conformance
                            .alias
                            .as_ref()
                            .map(|alias| alias.as_str(&typed.ast))
                            .zip(calling_policy_name.as_deref())
                            .is_some_and(|(alias, expected)| alias == expected);
                        if trait_leaf == "CallingPolicy"
                            && alias_matches
                            && conformance.trait_name.source_span().source_id
                                == selected_schema.source_id
                            && let Some(sym) =
                                typed.resolved.item_symbol(&typed.dense_index, handle)
                        {
                            policy_symbol_id = Some(sym.raw());
                            if !extra_root_symbols.contains(&sym.raw()) {
                                extra_root_symbols.push(sym.raw());
                            }
                        }
                    }
                    syntax_trees::item::Item::Trait(phys_trait)
                        if physical_arrival_requirement.is_none()
                            && phys_trait.is_boundary
                            && phys_trait.name.source_span().source_id
                                == selected_schema.source_id
                            && physical_trait_names
                                .iter()
                                .any(|name| name == phys_trait.name.as_str(&typed.ast)) =>
                    {
                        let phys_trait_name = phys_trait.name.as_str(&typed.ast);
                        if let Some(&sig_handle) = typed
                            .ast
                            .items
                            .state_signatures(phys_trait.machines)
                            .first()
                        {
                            let sig = typed.ast.items.state_signature(sig_handle);
                            let method_name = sig.name.as_str(&typed.ast);
                            let qualified_phys_trait = match boundary_schema.rsplit_once("::") {
                                Some((prefix, _)) => format!("{prefix}::{phys_trait_name}"),
                                None => phys_trait_name.to_owned(),
                            };
                            physical_arrival_requirement =
                                Some(format!("{qualified_phys_trait}::{method_name}"));
                            for &param_handle in typed.ast.items.state_parameters(sig.parameters) {
                                let param = typed.ast.items.state_parameter(param_handle);
                                if let Some(ty_name) = type_ref_leaf_name(param.type_reference) {
                                    physical_parameters.push(ty_name.to_owned());
                                }
                            }
                            if let Some(ret_name) = type_ref_leaf_name(sig.return_type) {
                                physical_result = Some(ret_name.to_owned());
                            }
                        }
                    }
                    _ => {}
                }
            }
        }

        prepared_entry_contracts.push(PreparedSideTableEntryContract {
            target_name: profile.name,
            boundary_schema,
            physical_arrival_requirement,
            physical_parameters,
            physical_result,
            physical_source_digest: contract.source_digest,
            policy_symbol_id,
            custody,
        });
    }

    let address_type = judge_product_roster::lowering_targets(&source.product)?
        .address_model
        .map_or_else(
            semantic_vocabulary::IntegerType::supported_address_representation,
            |model| model.carrier.as_checking(),
        );
    if entry_specialization.is_none() {
        let user_product_sources: Vec<source_text::SourceId> = source
            .parsed
            .files
            .files()
            .filter(|file| {
                file.origin == source_admission::SourceOrigin::User
                    && file.dependency_scope == source_provenance::DependencyScope::Product
            })
            .map(|file| file.source_id)
            .collect();
        if !user_product_sources.is_empty() {
            for &handle in typed.ast.root_item_handles() {
                if let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle)
                    && machine.type_parameters.is_empty()
                    && user_product_sources.contains(&machine.name.source_span().source_id)
                    && let Some(sym) = typed.resolved.item_symbol(&typed.dense_index, handle)
                    && !extra_root_symbols.contains(&sym.raw())
                {
                    extra_root_symbols.push(sym.raw());
                }
            }
        }
    }

    struct PreparedSideTableProviderMethod {
        method_name: String,
        requirement_name: String,
        parameter_types: Vec<String>,
        result_type: Option<String>,
    }
    struct PreparedSideTableProviderSelection {
        target_name: String,
        schema_name: String,
        trait_symbol_id: u32,
        provider_name: String,
        conformance_symbol_id: u32,
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
        custody: semantic_vocabulary::compiler_evaluation::DeclarationCustody,
        methods: Vec<PreparedSideTableProviderMethod>,
    }

    let mut fallback_targets: Vec<&str> = source
        .product
        .calling_targets
        .iter()
        .chain(source.product.realization_targets.iter())
        .copied()
        .collect();
    fallback_targets.sort_unstable();
    fallback_targets.dedup();

    let mut provider_conformance_symbols: Vec<u32> = Vec::new();
    let mut prepared_provider_selections: Vec<PreparedSideTableProviderSelection> = Vec::new();
    for selection in prepared_product
        .providers
        .iter()
        .chain(prepared_product.default_providers.iter())
    {
        let Some(trait_def) = typed.ast.root_item_handles().iter().find_map(|&handle| {
            if typed.resolved.item_symbol(&typed.dense_index, handle)
                != Some(selection.subject.symbol)
            {
                return None;
            }
            match typed.ast.root_item(handle) {
                syntax_trees::item::Item::Trait(trait_def) if trait_def.is_boundary => {
                    Some(trait_def)
                }
                _ => None,
            }
        }) else {
            continue;
        };
        let Some(conformance) = typed.ast.root_item_handles().iter().find_map(|&handle| {
            if typed.resolved.item_symbol(&typed.dense_index, handle)
                != Some(selection.provider.symbol)
            {
                return None;
            }
            match typed.ast.root_item(handle) {
                syntax_trees::item::Item::Conformance(conformance) => Some(conformance),
                _ => None,
            }
        }) else {
            continue;
        };
        let conf_sym = selection.provider.symbol.raw();
        if !provider_conformance_symbols.contains(&conf_sym) {
            provider_conformance_symbols.push(conf_sym);
        }
        let schema_name = trait_def.name.as_str(&typed.ast).to_owned();
        let provider_name = conformance
            .alias
            .as_ref()
            .map(|alias| alias.as_str(&typed.ast))
            .unwrap_or_else(|| {
                selection
                    .provider
                    .path
                    .rsplit("::")
                    .next()
                    .unwrap_or(&selection.provider.path)
            })
            .to_owned();
        let package = source
            .parsed
            .files
            .get(conformance.trait_name.source_span().source_id)
            .and_then(|file| file.package_identity)
            .or(source.product.subject);
        let custody = match package {
            Some(pkg) => semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(pkg),
            None => semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
        };
        let mut methods = Vec::new();
        for &sig_handle in typed.ast.items.state_signatures(trait_def.machines) {
            let sig = typed.ast.items.state_signature(sig_handle);
            let method_name = sig.name.as_str(&typed.ast).to_owned();
            let requirement_name = format!("{schema_name}::{method_name}");
            let mut parameter_types = Vec::new();
            for &param_handle in typed.ast.items.state_parameters(sig.parameters) {
                let param = typed.ast.items.state_parameter(param_handle);
                let ty_name = type_ref_leaf_name(param.type_reference)
                    .unwrap_or("value")
                    .to_owned();
                parameter_types.push(ty_name);
            }
            let result_type = sig.return_type.is_valid().then(|| {
                type_ref_leaf_name(sig.return_type)
                    .unwrap_or("value")
                    .to_owned()
            });
            methods.push(PreparedSideTableProviderMethod {
                method_name,
                requirement_name,
                parameter_types,
                result_type,
            });
        }
        if methods.is_empty() {
            continue;
        }
        let target_names: Vec<&str> = match selection.target {
            Some(target) => vec![target.canonical_name()],
            None => fallback_targets.clone(),
        };
        for target_name in target_names {
            if prepared_provider_selections
                .iter()
                .any(|row| row.target_name == target_name && row.schema_name == schema_name)
            {
                continue;
            }
            prepared_provider_selections.push(PreparedSideTableProviderSelection {
                target_name: target_name.to_owned(),
                schema_name: schema_name.clone(),
                trait_symbol_id: selection.subject.symbol.raw(),
                provider_name: provider_name.clone(),
                conformance_symbol_id: conf_sym,
                package,
                custody,
                methods: methods
                    .iter()
                    .map(|method| PreparedSideTableProviderMethod {
                        method_name: method.method_name.clone(),
                        requirement_name: method.requirement_name.clone(),
                        parameter_types: method.parameter_types.clone(),
                        result_type: method.result_type.clone(),
                    })
                    .collect(),
            });
        }
    }

    let (mut elaboration, extra_root_machines, conformance_members) =
        timings.record_result(stages::LOWER, || {
            prepared_typed_trees_to_lowered_program::lower_from_side_tables_with_extra_roots_and_conformances(
                prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                    syntax: &typed.ast,
                    dense_index: &typed.dense_index,
                    resolved: &typed.resolved,
                    typed: &typed.typed,
                    prepared: &prepared_side_table,
                    entry_specialization,
                },
                &extra_root_symbols,
                &provider_conformance_symbols,
                address_type,
            )
            .map_err(|refusal| {
                vec![Diagnostic::error(format!(
                    "side-table lowering refused ({:?} at {:?}: {})",
                    refusal.reason, refusal.site, refusal.detail
                ))]
            })
        })?;
    stats.record_lowered_elaboration(&elaboration);

    let physical_param_slices: Vec<Vec<&str>> = prepared_entry_contracts
        .iter()
        .map(|entry| {
            entry
                .physical_parameters
                .iter()
                .map(String::as_str)
                .collect()
        })
        .collect();
    let entry_contract_inputs: Vec<_> = prepared_entry_contracts
        .iter()
        .zip(physical_param_slices.iter())
        .map(|(entry, params)| {
            let policy_machine = entry.policy_symbol_id.and_then(|sym_id| {
                extra_root_machines
                    .iter()
                    .find(|&&(id, _)| id == sym_id)
                    .map(|&(_, machine_id)| machine_id)
            });
            prepared_typed_trees_to_lowered_program::SideTableEntryContractInput {
                target_name: entry.target_name,
                boundary_schema: entry.boundary_schema,
                semantic_arrival_requirement: "ProgramStorageEntry::enter",
                physical_arrival_requirement: entry.physical_arrival_requirement.as_deref(),
                physical_parameters: params.as_slice(),
                physical_result: entry.physical_result.as_deref(),
                physical_source_digest: entry.physical_source_digest,
                policy_machine,
                custody: entry.custody,
            }
        })
        .collect();
    prepared_typed_trees_to_lowered_program::attach_side_table_program_entry_contracts(
        &mut elaboration,
        &entry_contract_inputs,
        address_type,
    );
    if !prepared_provider_selections.is_empty() {
        let param_slices: Vec<Vec<Vec<&str>>> = prepared_provider_selections
            .iter()
            .map(|sel| {
                sel.methods
                    .iter()
                    .map(|method| method.parameter_types.iter().map(String::as_str).collect())
                    .collect()
            })
            .collect();
        let method_inputs: Vec<
            Vec<prepared_typed_trees_to_lowered_program::SideTableProviderMethodInput<'_>>,
        > = prepared_provider_selections
            .iter()
            .zip(param_slices.iter())
            .map(|(sel, sel_params)| {
                sel.methods
                    .iter()
                    .zip(sel_params.iter())
                    .flat_map(|(method, params)| {
                        conformance_members
                            .iter()
                            .filter(move |member| {
                                member.conformance_symbol_id == sel.conformance_symbol_id
                                    && member.method_name == method.method_name
                            })
                            .map(move |member| {
                                prepared_typed_trees_to_lowered_program::SideTableProviderMethodInput {
                                    method_name: method.method_name.as_str(),
                                    requirement_name: method.requirement_name.as_str(),
                                    candidate_machine: member.machine_id,
                                    boundary_id: member.boundary_id,
                                    parameter_types: params.as_slice(),
                                    result_type: method.result_type.as_deref(),
                                }
                            })
                    })
                    .collect()
            })
            .collect();
        let provider_inputs: Vec<
            prepared_typed_trees_to_lowered_program::SideTableProviderSelectionInput<'_>,
        > = prepared_provider_selections
            .iter()
            .zip(method_inputs.iter())
            .filter(|(_, methods)| !methods.is_empty())
            .map(|(sel, methods)| {
                prepared_typed_trees_to_lowered_program::SideTableProviderSelectionInput {
                    target_name: sel.target_name.as_str(),
                    schema_name: sel.schema_name.as_str(),
                    trait_symbol_id: sel.trait_symbol_id,
                    provider_name: sel.provider_name.as_str(),
                    conformance_symbol_id: sel.conformance_symbol_id,
                    package: sel.package,
                    custody: sel.custody,
                    methods: methods.as_slice(),
                }
            })
            .collect();
        prepared_typed_trees_to_lowered_program::attach_side_table_provider_selections(
            &mut elaboration,
            &provider_inputs,
        );
    }
    let entry_selection_declarations: Vec<
        semantic_vocabulary::source_selections::SelectionDeclaration,
    > = prepared_entry_contracts
        .iter()
        .map(
            |entry| semantic_vocabulary::source_selections::SelectionDeclaration {
                identity: entry.boundary_schema.to_owned(),
                callable_identity: None,
                name: entry.boundary_schema.to_owned(),
                custody: entry.custody,
                purpose: semantic_vocabulary::source_selections::SelectionPurpose::Product,
            },
        )
        .collect();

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
    let provider_work = settle_compiled_product_provider_work(&prepared_product, &source.product);

    let declaration_forms =
        prepared_typed_trees_to_lowered_program::lower_side_table_declaration_forms(
            prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                syntax: &typed.ast,
                dense_index: &typed.dense_index,
                resolved: &typed.resolved,
                typed: &typed.typed,
                prepared: &prepared_side_table,
                entry_specialization,
            },
            address_type,
        )
        .map_err(|refusal| {
            vec![diagnostics::Diagnostic::error(format!(
                "side-table declaration-form lowering refused ({:?}) at {:?}: {}",
                refusal.reason, refusal.site, refusal.detail
            ))]
        })?;
    crate::driver::side_table_pipeline::qualify_machine_identities_with_logical_paths(
        &mut elaboration,
        &typed.ast,
        &source.parsed.files,
    );

    // Drop all frontend AST and side-table memory at the Stage 05 translation cliff.
    drop(prepared_side_table);
    drop(typed);

    let compilation =
        crate::driver::side_table_pipeline::SideTableLoweredCompilation::from_elaboration_with_forms(
            elaboration,
            declaration_forms,
        );
    let (checked, accepted_advisories) = timings.record_scope(stages::JUDGE_SOURCE, |_| {
        lowered_program_to_checked_program::judge_publication(
            compilation,
            optimization,
            proof_policy,
        )
    })?;
    let advisories = accepted_advisories.get().to_vec();

    let psi = timings.record_scope(stages::EMIT_PSI, |timings| {
        let mut prepared_pub =
            checked_program_to_psi::PreparedTerminalPublication::from_checked_program(
                checked.program(),
                terminal_codec::TerminalPublication::Portable,
            )?;
        if !entry_selection_declarations.is_empty() {
            let mut questions =
                semantic_vocabulary::source_selections::SelectionQuestions::default();
            if let Ok(declarations) =
                arena::IdTable::from_rows(entry_selection_declarations.into_iter().enumerate().map(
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
        let produced = prepared_pub.publish(timings)?;
        let sealed = produced.into_portable_publication().map_err(|error| {
            vec![Diagnostic::error(format!(
                "side-table portable publication seal failed: {error:?}"
            ))]
        })?;
        Ok::<_, Vec<Diagnostic>>(Arc::new(sealed))
    })?;

    let summary = checked_program_to_psi::AcceptedTerminalSummary::from_checked_program(
        Arc::clone(checked.program()),
        terminal_codec::TerminalPublication::Portable,
    )
    .with_source_map(Arc::clone(&source.parsed.files));

    let unsafe_services = admit_side_table_services(&summary, &source.product)?;
    stats.record_baseline(started.elapsed());
    let publication =
        judge_lowered_source::SourcePublication::from_side_table(accepted_advisories, stats);

    Ok(SideTableCompiledProduct {
        prepared: prepared_product,
        provider_work,
        runtime_declarations,
        behavior_exclusions,
        unsafe_services,
        summary,
        publication,
        psi,
        advisories,
        stats,
    })
}

pub(crate) struct CompletedProductSource {
    reach_policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    requires_dependency_check: bool,
    pub grants: Vec<symbols::root_grants::AuthoredRootGrant>,
    pub declarations: crate::compile_product::declarations::AdmittedProductDeclarations,
    pub exclusions: Vec<build_model::behavior_exclusions::AuthoredBehaviorExclusion>,
    pub(crate) terminal_publication: Arc<judge_lowered_source::SourcePublication>,
    review_package: bool,
    deployments: Vec<String>,
    numeric_supports: Vec<language_core::float_operations::NumericTargetCapabilities>,
    pub(crate) explicit_providers: Vec<provider_choice_inputs::ProviderSelection>,
    pub(crate) native_supplies: Vec<provider_choice_inputs::NativeBuildSupply>,
    pub(crate) declaration_usage: crate::DeclarationUsageAdvisories,
    pub(crate) cohort_entries: Vec<symbols::SymbolHandle>,
}

impl CompletedProductSource {
    pub(crate) fn from_side_table(
        advisories: lowered_program_to_checked_program::AcceptedAdvisories,
        stats: crate::driver::frontend_stats::FrontendStageStats,
    ) -> Self {
        Self {
            reach_policy: Arc::new(
                semantic_vocabulary::dependency_reach::ExecutionReachPolicy::default(),
            ),
            // Standalone publication has no dependency edges and checks Core services before sealing.
            requires_dependency_check: false,
            grants: Vec::new(),
            declarations:
                crate::compile_product::declarations::AdmittedProductDeclarations::default(),
            exclusions: Vec::new(),
            terminal_publication: Arc::new(
                judge_lowered_source::SourcePublication::from_side_table(advisories, stats),
            ),
            review_package: false,
            deployments: Vec::new(),
            numeric_supports: Vec::new(),
            explicit_providers: Vec::new(),
            native_supplies: Vec::new(),
            declaration_usage: crate::DeclarationUsageAdvisories::default(),
            cohort_entries: Vec::new(),
        }
    }

    pub fn terminal_publication(&self) -> &Arc<judge_lowered_source::SourcePublication> {
        &self.terminal_publication
    }

    /// Keeps native supplies for `target` owned by `package` or matching a
    /// boundary requirement declared in this Product.
    #[cfg(not(feature = "legacy-typed-trees"))]
    pub(crate) fn retain_package_review_bindings(
        &mut self,
        _package: semantic_vocabulary::PackageKeyIdentity,
        _target: &str,
    ) -> Result<(), Vec<Diagnostic>> {
        Err(vec![Diagnostic::error(
            "source-free side-table publication does not retain legacy TypedTrees publication state",
        )])
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub(crate) fn retain_package_review_bindings(
        &mut self,
        package: semantic_vocabulary::PackageKeyIdentity,
        target: &str,
    ) -> Result<(), Vec<Diagnostic>> {
        self.native_supplies
            .retain(|supply| supply.selection.target.canonical_name() == target);
        if self
            .native_supplies
            .iter()
            .all(|supply| supply.selection.supplier_package == package)
        {
            return Ok(());
        }
        let accepted = self.terminal_publication.accepted()?;
        let declared = accepted
            .boundary_requirements_declared()
            .map_err(|error| vec![error])?;
        let mut retained = Vec::with_capacity(self.native_supplies.len());
        for supply in std::mem::take(&mut self.native_supplies) {
            if supply.selection.supplier_package == package {
                retained.push(supply);
                continue;
            }
            let slot = supply.selection.subject;
            for requirement in declared.iter().filter(|row| row.slot == slot) {
                if supply
                    .selection
                    .requirement_identity_for(accepted.source(), requirement.requirement)
                    .map_err(|reason| {
                        vec![
                            Diagnostic::error(reason)
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                        ]
                    })?
                    .is_some()
                {
                    retained.push(supply);
                    break;
                }
            }
        }
        self.native_supplies = retained;
        Ok(())
    }

    /// Validates dependency reach policies across every selected deployment.
    #[cfg(not(feature = "legacy-typed-trees"))]
    pub(crate) fn admit_dependency_uses(&self) -> Result<(), Vec<Diagnostic>> {
        Ok(())
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub(crate) fn admit_dependency_uses(&self) -> Result<(), Vec<Diagnostic>> {
        if !self.requires_dependency_check {
            return Ok(());
        }
        if self.deployments.is_empty() {
            self.terminal_publication.prepare_provider_demand(
                None,
                &self.explicit_providers,
                &self.native_supplies,
                self.review_package,
                &self.reach_policy,
                None,
            )?;
        } else {
            for target in &self.deployments {
                self.prepare_provider_demand(target)?;
            }
        }
        Ok(())
    }

    /// Builds deployment provider facts for `target` from the checked Product.
    #[cfg(feature = "legacy-typed-trees")]
    pub fn prepare_provider_demand(
        &self,
        target: &str,
    ) -> Result<SourceProviderFacts<SourceProviderDemand>, Vec<Diagnostic>> {
        if !self
            .deployments
            .iter()
            .any(|deployment| deployment == target)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "source compilation did not select deployment `{target}`",
                ))
                .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
            ]);
        }
        let numeric_support = self
            .numeric_supports
            .iter()
            .find(|support| support.target == target);
        self.terminal_publication.prepare_provider_demand(
            Some(target),
            &self.explicit_providers,
            &self.native_supplies,
            self.review_package,
            &self.reach_policy,
            numeric_support,
        )
    }
}

/// Selects the entry point for checking a Product.
#[derive(Clone, Copy)]
pub(crate) enum ProductEntry<'a> {
    BuildBindings,
    PackageReview,
    Inspection(&'a str),
    RegisteredTest {
        root: &'a crate::registered_tests::TestRoot,
        target: &'a str,
    },
    RegisteredTestCohort {
        primary: &'a crate::registered_tests::TestRoot,
        cohort: &'a [&'a crate::registered_tests::TestRoot],
        target: &'a str,
    },
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn admit_test_discovery(
    continuation: crate::SourceTypingCheckpoint,
    inputs: ProductSourceInputs<'_>,
    timings: &mut crate::CompileTimings,
) -> Result<
    (
        typed_trees::TypedTrees,
        Vec<source_declarations::source_selections::TestGroupRegistration>,
    ),
    Vec<Diagnostic>,
> {
    let mut accounting = crate::compile_time_invocations::SourceCompletionAccounting::default();
    let admitted = admit_product_source(
        continuation,
        &inputs,
        ProductEntry::BuildBindings,
        None,
        &mut accounting,
        timings,
    )?;
    Ok((admitted.typed, admitted.admitted.declarations.test_groups))
}

#[cfg(feature = "legacy-typed-trees")]
struct AdmittedProductSource {
    typed: typed_trees::TypedTrees,
    activation: Option<symbols::SymbolHandle>,
    admitted: AdmittedProductPolicy,
    native_supplies: Vec<provider_choice_inputs::NativeBuildSupply>,
}

#[cfg(feature = "legacy-typed-trees")]
fn admit_product_source(
    continuation: crate::SourceTypingCheckpoint,
    inputs: &ProductSourceInputs<'_>,
    entry: ProductEntry<'_>,
    test: Option<&crate::registered_tests::TestRoot>,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &mut crate::CompileTimings,
) -> Result<AdmittedProductSource, Vec<Diagnostic>> {
    let (
        resolve_and_type::CompletedSource {
            mut typed,
            accounting: initial_source_charges,
        },
        (activation, mut admitted),
    ) =
        continuation.admit_and_complete(timings, |typed, timings| {
            let (activation, mut admitted) = timings.record_scope(stages::ADMIT_POLICY, |_| {
                inputs.policy.admit(typed, inputs.subject, test)
            })?;
            // Interpreter providers are already checked; drop them before native prep.
            admitted.providers.retain(|choice| {
                choice.target
                    != Some(semantic_vocabulary::source_selections::ProductTarget::Interpreter)
            });
            let mut selected_providers = Vec::with_capacity(
                admitted.providers.len()
                    + admitted.exports.len()
                    + admitted.native_export_machines.len()
                    + admitted.native_export_constants.len(),
            );
            selected_providers.extend(
                admitted
                    .providers
                    .iter()
                    .chain(admitted.exports.iter())
                    .map(|choice| choice.provider_type.symbol)
                    .chain(
                        admitted
                            .native_export_machines
                            .iter()
                            .map(|export| export.symbol),
                    )
                    .chain(
                        admitted
                            .native_export_constants
                            .iter()
                            .map(|export| export.symbol),
                    ),
            );
            if !matches!(
                entry,
                ProductEntry::RegisteredTest { .. } | ProductEntry::RegisteredTestCohort { .. }
            ) {
                let allow_private_callback_slots = !admitted.native_export_machines.is_empty()
                    || !admitted.native_export_constants.is_empty();
                if let Ok((program_entry_requests, callback_bindings)) =
                    bindings::native_export_data::partition_root_and_callback_bindings(
                        typed,
                        inputs.root_binding_requests,
                        inputs.targets,
                        allow_private_callback_slots,
                    )
                {
                    selected_providers.extend(
                        callback_bindings
                            .iter()
                            .map(|binding| binding.implementation_symbol),
                    );
                    if let Ok(roots) =
                        crate::compile_product::declaration_lookup::collect_root_bindings(
                            typed,
                            &program_entry_requests,
                        )
                    {
                        selected_providers
                            .extend(roots.iter().map(|binding| binding.implementation_symbol));
                    }
                }
            }
            Ok(((activation, admitted), selected_providers))
        })?;
    let native_supplies = timings.record_scope(stages::RESOLVE_NATIVE, |_| {
        inputs
            .native_bindings
            .resolve(&mut typed, std::mem::take(&mut admitted.native_bindings))
    })?;
    *accounting = initial_source_charges;
    accounting.append(admitted.accounting.clone());
    accounting.validate_charges().map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::AccountingValidationFailed),
        ]
    })?;
    Ok(AdmittedProductSource {
        typed,
        activation,
        admitted,
        native_supplies,
    })
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) enum CheckProductOutcome {
    Checked {
        advisories: Vec<Diagnostic>,
        declaration_usage: crate::DeclarationUsageAdvisories,
    },
    Full(CompletedProductSource),
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn prepare_lower_and_check(
    continuation: crate::SourceTypingCheckpoint,
    inputs: ProductSourceInputs<'_>,
    entry: ProductEntry<'_>,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &mut crate::CompileTimings,
) -> Result<CompletedProductSource, Vec<Diagnostic>> {
    match prepare_lower_and_check_with_mode(
        continuation,
        inputs,
        entry,
        false,
        accounting,
        timings,
    )? {
        CheckProductOutcome::Full(completed) => Ok(completed),
        CheckProductOutcome::Checked { .. } => {
            unreachable!("full judgment mode never returns check-only outcome")
        }
    }
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn check_product_source(
    continuation: crate::SourceTypingCheckpoint,
    inputs: ProductSourceInputs<'_>,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &mut crate::CompileTimings,
) -> Result<CheckProductOutcome, Vec<Diagnostic>> {
    prepare_lower_and_check_with_mode(
        continuation,
        inputs,
        ProductEntry::BuildBindings,
        true,
        accounting,
        timings,
    )
}

#[cfg(feature = "legacy-typed-trees")]
fn prepare_lower_and_check_with_mode(
    continuation: crate::SourceTypingCheckpoint,
    inputs: ProductSourceInputs<'_>,
    entry: ProductEntry<'_>,
    check_only: bool,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &mut crate::CompileTimings,
) -> Result<CheckProductOutcome, Vec<Diagnostic>> {
    let test = match entry {
        ProductEntry::RegisteredTest { root, .. } => Some(root),
        ProductEntry::RegisteredTestCohort { primary, .. } => Some(primary),
        _ => None,
    };
    // A final Product already owns its typing checkpoint. Drop the process
    // caches before admission and lowering allocate their temporary tables.
    if matches!(entry, ProductEntry::BuildBindings) {
        crate::release_in_process_frontend_caches();
    }
    let AdmittedProductSource {
        mut typed,
        activation,
        admitted,
        native_supplies,
    } = admit_product_source(continuation, &inputs, entry, test, accounting, timings)?;
    let default_provider_selections =
        crate::compile_product::provider_declarations::rejoin_provider_defaults(
            &mut typed,
            inputs.default_provider_selections,
        )?;
    let has_defaults = !default_provider_selections.is_empty()
        || typed.machines().iter().any(|machine| {
            machine.purpose == crate::source_state::machine::MachinePurpose::ProviderDefaults
        });
    let (roots, callback_bindings) = match entry {
        ProductEntry::RegisteredTest { root, target } => (
            root.bind(&mut typed, &admitted.declarations.test_groups, target)?,
            Vec::new(),
        ),
        ProductEntry::RegisteredTestCohort { cohort, target, .. } => (
            crate::registered_tests::TestRoot::bind_cohort(
                cohort,
                &mut typed,
                &admitted.declarations.test_groups,
                target,
            )?,
            Vec::new(),
        ),
        _ => {
            let allow_private_callback_slots = !admitted.native_export_machines.is_empty()
                || !admitted.native_export_constants.is_empty();
            let (program_entry_requests, callback_bindings) =
                bindings::native_export_data::partition_root_and_callback_bindings(
                    &typed,
                    inputs.root_binding_requests,
                    inputs.targets,
                    allow_private_callback_slots,
                )?;
            let roots = ProductRoots::Direct(
                crate::compile_product::declaration_lookup::collect_root_bindings(
                    &typed,
                    &program_entry_requests,
                )?,
            );
            (roots, callback_bindings)
        }
    };
    let data_export_anchor = bindings::native_export_data::ensure_data_only_shared_library_anchor(
        &mut typed,
        admitted.native_export_machines.is_empty(),
        &admitted.native_export_constants,
        &callback_bindings,
    );
    let source_defaults = if has_defaults {
        product_provider_defaults(&typed, &default_provider_selections)?
    } else {
        Vec::new()
    };
    let mut unprepared = timings.record_scope(
        artifacts::compile_timings::StageMeta::new(
            "Product/retain provider fallback",
            "TypedTrees",
            "TypedTrees",
        ),
        |_| has_defaults.then(|| typed.clone()),
    );
    let mut pass = ProductSourcePass {
        inputs,
        activation,
        explicit_providers: admitted.providers,
        exported_providers: admitted.exports,
        representations: admitted.representations,
        declarations: admitted.declarations,
        exclusions: admitted.exclusions,
        native_supplies,
        native_export_machines: admitted.native_export_machines,
        native_export_constants: admitted.native_export_constants,
        callback_bindings,
        data_export_anchor,
        roots,
        default_provider_selections,
        source_defaults,
        entry,
        initial_accounting: accounting.clone(),
        accounting,
        timings,
    };
    // Pre-seed predicted default layouts to avoid repeated prepare/lower rounds
    // as provider bodies pull in transitive defaults.
    let mut layouts = match &unprepared {
        Some(_) => predicted_default_layouts(&mut pass, &typed)?,
        None => Vec::new(),
    };
    let mut predicted = !layouts.is_empty();
    let mut current = match prepare_roster(&mut pass, typed, &layouts) {
        Ok(current) => current,
        Err(_) if predicted => {
            predicted = false;
            prepare_unpredicted(&mut pass, &unprepared, &mut layouts)?
        }
        Err(diagnostics) => return Err(diagnostics),
    };
    let judged = loop {
        use provider_settlement::{
            LoweredSupplySource, LoweredWork, ProductSupplySource, ProviderWork,
            next_provider_work, next_provider_work_from_lowered,
        };
        // Resolve default layouts and providers on the lowered closure before
        // running Stage 06, avoiding wasted checks on replaced rosters.
        let lowered = loop {
            let closure = match lower_product_closure_demanded(
                &current.source,
                current.roster,
                current.demanded.clone(),
                pass.timings,
            ) {
                Ok(closure) => closure,
                Err(_) if predicted => {
                    predicted = false;
                    current = prepare_unpredicted(&mut pass, &unprepared, &mut layouts)?;
                    continue;
                }
                Err(diagnostics) => return Err(diagnostics),
            };
            let work = pass.timings.record_result(
                artifacts::compile_timings::source::PROVIDER_SETTLEMENT,
                || {
                    next_provider_work_from_lowered(LoweredSupplySource {
                        targets: pass.inputs.targets,
                        lowered: &closure,
                        build: &pass.explicit_providers,
                        native_bindings: &pass.native_supplies,
                        defaults: &current.provider_defaults,
                        layout_prepared: &layouts,
                        predicted,
                    })
                },
            );
            let work = match work {
                Err(_) if predicted => LoweredWork::Mispredicted,
                work => work?,
            };
            predicted = false;
            match work {
                LoweredWork::Settle(ProviderWork::Complete) => {
                    // Provider resolution finished; free the unprepared clone before Stages 05-07.
                    unprepared = None;
                    break judge_lowered_source::SourcePublication::complete_lowering(
                        closure,
                        pass.timings,
                    );
                }
                LoweredWork::Settle(ProviderWork::JudgeProviders(supplies)) => {
                    let mut roster = closure.into_roster();
                    roster.supplies.extend(supplies);
                    current.demanded = Some(Arc::new(demanded_for_roster(
                        current.source.trees(),
                        &roster,
                        &current.dependencies,
                        &pass.explicit_providers,
                        &current.provider_defaults,
                    )?));
                    current.roster = roster;
                }
                LoweredWork::Settle(ProviderWork::PrepareLayouts(chosen)) => {
                    drop(closure);
                    layouts = chosen;
                    let typed = unprepared.clone().ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "internal compiler error: target selected a provider default missing from prepared sources",
                            )
                            .with_refusal_kind(DriverRefusalKind::ProviderDefaultInvalid),
                        ]
                    })?;
                    current = prepare_roster(&mut pass, typed, &layouts)?;
                }
                LoweredWork::Mispredicted => {
                    drop(closure);
                    current = prepare_unpredicted(&mut pass, &unprepared, &mut layouts)?;
                }
            }
        };
        // Release `PreparedProduct`'s extra handles and lowering-only dependency
        // tables before Stage 06 allocates its checking structures.
        drop(current.source);
        drop(current.dependencies);
        drop(current.demanded);
        let PreparedProduct {
            provider_defaults,
            cohort_entries,
            cohort_applied_checks,
            ..
        } = current;
        let can_drop_frontend_before_check = check_only
            && pass.inputs.optimizations.is_empty()
            && !lowered.source().correspondence.used_mutable_stubs
            && pass.native_export_machines.is_empty()
            && pass.callback_bindings.is_empty()
            && lowered
                .source()
                .roster
                .as_ref()
                .is_some_and(|roster| roster.exported_data.is_empty())
            && (pass.inputs.reach_policy.edges.is_empty()
                || (lowered.source().roster.as_ref().is_some_and(|roster| {
                    roster.entries.is_empty() && roster.exported_machines.is_empty()
                }) && pass.explicit_providers.is_empty()
                    && pass.native_supplies.is_empty()
                    && pass.declarations.deferred_services.is_empty()
                    && !pass
                        .inputs
                        .reach_policy
                        .edges
                        .iter()
                        .any(|edge| edge.max_reach.deferred_service_paths().next().is_some())
                    && matches!(
                        lowered.program(),
                        terminal_check_tables::TerminalCompilation::Prepared(prepared)
                            if prepared.closure.as_ref().is_ok_and(|elaboration| {
                                elaboration.module.interfaces.program_entry_contracts.is_empty()
                            })
                    )))
            && !has_unsafe_atom_service_reach(lowered.source().owner.trees());
        if can_drop_frontend_before_check {
            pass.accounting.validate_charges().map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::AccountingValidationFailed),
                ]
            })?;
            if let Some(build_accounting) = pass.inputs.build_accounting {
                build_accounting.validate_charges().map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::AccountingValidationFailed),
                    ]
                })?;
            }
            let declaration_usage = observe_product_declaration_usage(
                lowered.source().owner.trees(),
                pass.inputs.subject,
                pass.activation,
                &pass.declarations.test_groups,
                &pass.explicit_providers,
                &pass.native_supplies,
                &pass.exclusions,
                &admitted.grants,
                &pass.native_export_constants,
                &pass.callback_bindings,
                lowered.source().roster.as_ref(),
                pass.timings,
            )?;
            let authority = pass
                .inputs
                .declaration_scope
                .as_deref()
                .map(|scope| scope as &dyn declaration_scope::DeclarationSelectionAuthority);
            let selections_result =
                checked_program_to_psi::check_lowered_selections(&lowered, authority, pass.timings);
            // Drop `PreparedTypedTrees` (`Arc<FrozenTypedTrees>`), `SourceCorrespondence`,
            // `SourceCompilationRoster`, and in-process frontend caches BEFORE Stage 06
            // allocates its checking structures.
            let (program, source) =
                terminal_check_tables::compilation::CompilationForPublication::into_program_and_source(
                    lowered,
                );
            drop(source);
            drop(provider_defaults);
            drop(cohort_entries);
            drop(cohort_applied_checks);
            if !matches!(pass.entry, ProductEntry::BuildBindings) {
                crate::release_in_process_frontend_caches();
            }
            let policy =
                lowered_program_to_checked_program::ProofWorkPolicy::with_index_expansion_terms(
                    pass.inputs.proof_index_expansion_terms,
                )
                .with_automatic_discharge(pass.inputs.automatic_discharge);
            let accepted_advisories =
                judge_lowered_source::SourcePublication::judge_lowered_check_only(
                    program,
                    policy,
                    pass.timings,
                )?;
            if let Some(result) = selections_result {
                result?;
            }
            let advisories = pass.timings.record_result(stages::ADVISORIES, || {
                Ok::<_, Vec<Diagnostic>>(accepted_advisories.get().to_vec())
            })?;
            return Ok(CheckProductOutcome::Checked {
                advisories,
                declaration_usage,
            });
        }
        let publication = Arc::new(
            judge_lowered_source::SourcePublication::judge_lowered_with_policy(
                lowered,
                pass.inputs.optimizations.clone(),
                lowered_program_to_checked_program::ProofWorkPolicy::with_index_expansion_terms(
                    pass.inputs.proof_index_expansion_terms,
                )
                .with_automatic_discharge(pass.inputs.automatic_discharge),
                pass.timings,
            )?,
        );
        let judged = JudgedSource {
            publication,
            provider_defaults,
            cohort_entries,
            cohort_applied_checks,
        };
        // Re-verify provider completeness against the checked publication.
        let confirm = pass.timings.record_result(
            artifacts::compile_timings::source::PROVIDER_SETTLEMENT,
            || {
                next_provider_work(ProductSupplySource {
                    targets: pass.inputs.targets,
                    publication: &judged.publication,
                    build: &pass.explicit_providers,
                    native_bindings: &pass.native_supplies,
                    defaults: &judged.provider_defaults,
                    layout_prepared: &layouts,
                })
            },
        )?;
        match confirm {
            ProviderWork::Complete => break judged,
            ProviderWork::JudgeProviders(supplies) => {
                let mut roster = judged.publication.roster()?.clone();
                roster.supplies.extend(supplies);
                let source = judged.publication.accepted()?.prepared().clone();
                let dependencies = Arc::new(
                    crate::source_state::references::ComputationDependencyRows::of(source.trees()),
                );
                let demanded = Arc::new(demanded_for_roster(
                    source.trees(),
                    &roster,
                    &dependencies,
                    &pass.explicit_providers,
                    &judged.provider_defaults,
                )?);
                current = PreparedProduct {
                    source,
                    roster,
                    provider_defaults: judged.provider_defaults,
                    dependencies,
                    demanded: Some(demanded),
                    cohort_entries: judged.cohort_entries,
                    cohort_applied_checks: judged.cohort_applied_checks,
                };
            }
            // The lowered-closure loop already finalized layouts and dropped
            // `unprepared`, so requesting new layouts here is a compiler bug.
            ProviderWork::PrepareLayouts(_) => {
                return Err(vec![
                    Diagnostic::error(
                        "internal compiler error: target selected a provider default missing from prepared sources",
                    )
                    .with_refusal_kind(DriverRefusalKind::ProviderDefaultInvalid),
                ]);
            }
        }
    };
    let accepted = judged.publication.accepted()?;
    let program = accepted.source();
    if !pass.native_export_machines.is_empty()
        || !pass.callback_bindings.is_empty()
        || !judged.publication.roster()?.exported_data.is_empty()
    {
        bindings::native_export_data::validate_foreign_callable_contracts(
            program,
            accepted,
            &pass.native_export_machines,
            &pass.callback_bindings,
            &judged.publication.roster()?.exported_data,
        )?;
    }
    if matches!(pass.entry, ProductEntry::RegisteredTestCohort { .. }) {
        for (test, application, entry_symbol) in &judged.cohort_applied_checks {
            entry_roots::check_test_invocation_symbol(
                &judged.publication,
                test,
                *application,
                *entry_symbol,
            )?;
        }
    } else if let (
        ProductRoots::Applied { test, application },
        ProductEntry::RegisteredTest { target, .. },
    ) = (&pass.roots, pass.entry)
    {
        entry_roots::check_test_invocation(&judged.publication, test, *application, target)?;
    }
    // Revalidate final Product and Build resource charges after any retries.
    pass.accounting.validate_charges().map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::AccountingValidationFailed),
        ]
    })?;
    if let Some(build_accounting) = pass.inputs.build_accounting {
        build_accounting.validate_charges().map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::AccountingValidationFailed),
            ]
        })?;
    }
    let declaration_usage = if matches!(
        pass.entry,
        ProductEntry::BuildBindings | ProductEntry::PackageReview
    ) {
        let roster = judged.publication.roster()?;
        observe_product_declaration_usage(
            program,
            pass.inputs.subject,
            pass.activation,
            &pass.declarations.test_groups,
            &pass.explicit_providers,
            &pass.native_supplies,
            &pass.exclusions,
            &admitted.grants,
            &pass.native_export_constants,
            &pass.callback_bindings,
            Some(roster),
            pass.timings,
        )?
    } else {
        crate::DeclarationUsageAdvisories::default()
    };
    // `prepare_roster` can resolve domain access policies after binding.
    // Compute each service commitment once against the final trees, then
    // share it across the service's methods and targets in this Product.
    {
        let mut commitments = native_binding_declarations::service_commitments(program);
        for supply in &mut pass.native_supplies {
            if let Some((owner, _)) = program.trait_machine_signature(supply.selection.requirement)
            {
                supply.selection.service_declaration =
                    commitments(owner).map_err(|error| vec![error])?;
            }
        }
    }
    let reach_policy = resolve_deferred_services(
        pass.inputs.reach_policy,
        &pass.declarations.deferred_services,
    )?;
    Ok(CheckProductOutcome::Full(CompletedProductSource {
        requires_dependency_check: !reach_policy.edges.is_empty()
            || has_unsafe_atom_service_reach(program),
        reach_policy,
        review_package: matches!(pass.entry, ProductEntry::PackageReview),
        terminal_publication: judged.publication,
        deployments: pass
            .inputs
            .calling_targets
            .iter()
            .map(|target| (*target).to_owned())
            .collect(),
        numeric_supports: pass
            .inputs
            .targets
            .iter()
            .map(|profile| profile.numeric_support.clone())
            .collect(),
        explicit_providers: pass.explicit_providers,
        grants: admitted.grants,
        declarations: pass.declarations,
        exclusions: pass.exclusions,
        native_supplies: pass.native_supplies,
        declaration_usage,
        cohort_entries: judged.cohort_entries,
    }))
}

#[cfg(feature = "legacy-typed-trees")]
#[allow(clippy::too_many_arguments)]
fn observe_product_declaration_usage(
    program: &crate::source_state::FrozenTypedTrees,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    activation: Option<symbols::SymbolHandle>,
    test_groups: &[source_declarations::source_selections::TestGroupRegistration],
    explicit_providers: &[provider_choice_inputs::ProviderSelection],
    native_supplies: &[provider_choice_inputs::NativeBuildSupply],
    exclusions: &[build_model::behavior_exclusions::AuthoredBehaviorExclusion],
    grants: &[symbols::root_grants::AuthoredRootGrant],
    native_export_constants: &[bindings::native_export_data::AdmittedNativeExportConstant],
    callback_bindings: &[bindings::native_export_data::PrivateCallbackSlotBinding],
    roster: Option<&lowered_source_publication::source_roster::SourceCompilationRoster>,
    timings: &mut crate::CompileTimings,
) -> Result<crate::DeclarationUsageAdvisories, Vec<Diagnostic>> {
    let mut declaration_usage = crate::DeclarationUsageAdvisories::default();
    let roster_root_estimate = roster.map_or(0, |roster| {
        roster.entries.len() + roster.selected.len() + roster.bindings.len() * 3
    });
    let estimated_roots = roster_root_estimate
        + usize::from(activation.is_some())
        + test_groups.len() * 2
        + explicit_providers.len()
        + native_supplies.len() * 2
        + native_export_constants.len()
        + callback_bindings.len() * 2
        + exclusions.len();
    let mut usage_roots = Vec::with_capacity(estimated_roots);
    if let Some(roster) = roster {
        usage_roots.extend(roster.entries.iter().chain(&roster.selected).copied());
        for binding in &roster.bindings {
            usage_roots.extend([
                binding.implementation,
                binding.semantic_schema_symbol,
                binding.requirement_symbol,
            ]);
        }
        for object in &roster.exported_data {
            for relocation in &object.relocations {
                usage_roots.push(relocation.target_symbol);
            }
        }
    }
    if let Some(activation) = activation {
        usage_roots.push(activation);
    }
    for group in test_groups {
        usage_roots.push(group.requirement);
        if let Some(adapter) = group.adapter {
            usage_roots.push(adapter);
        }
        for test_machine in crate::registered_tests::satisfiers(program, group) {
            usage_roots.push(test_machine.symbol);
        }
    }
    for provider in explicit_providers {
        usage_roots.push(provider.provider_type.symbol);
        usage_roots.extend_from_slice(&provider.record_constants);
    }
    for supply in native_supplies {
        usage_roots.extend([supply.selection.subject, supply.selection.requirement]);
    }
    for export in native_export_constants {
        usage_roots.push(export.symbol);
    }
    for binding in callback_bindings {
        usage_roots.extend([binding.slot_symbol, binding.implementation_symbol]);
    }
    for exclusion in exclusions {
        if let build_model::behavior_exclusions::AuthoredBehaviorExclusionKind::Service {
            service_symbol,
            ..
        } = exclusion.kind
        {
            usage_roots.push(service_symbol);
        }
    }
    let supplies = roster.map_or(&[][..], |roster| roster.supplies.as_slice());
    timings.record_scope(stages::OBSERVE_USAGE, |_| {
        declaration_usage
            .observe(
                program,
                &[subject],
                source_provenance::DependencyScope::Product,
                &usage_roots,
                supplies,
            )
            .and_then(|()| {
                declaration_usage.observe_claims(
                    program,
                    &[subject],
                    source_provenance::DependencyScope::Product,
                    grants,
                )
            })
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::DeclarationUsageObservationFailed),
                ]
            })
    })?;
    Ok(declaration_usage)
}

#[cfg(feature = "legacy-typed-trees")]
/// Predicts default layouts for the Product's roots from the unprepared source.
fn predicted_default_layouts(
    pass: &mut ProductSourcePass<'_, '_>,
    typed: &crate::source_state::TypedTrees,
) -> Result<Vec<provider_settlement::ChosenDefaultLayout>, Vec<Diagnostic>> {
    let mut roots = program_roots(pass.roots.direct());
    roots.reserve(pass.native_export_machines.len() + pass.callback_bindings.len());
    for export in &pass.native_export_machines {
        if !roots.contains(&export.symbol) {
            roots.push(export.symbol);
        }
    }
    for binding in &pass.callback_bindings {
        if !roots.contains(&binding.implementation_symbol) {
            roots.push(binding.implementation_symbol);
        }
    }
    let targets = pass
        .inputs
        .targets
        .iter()
        .map(|profile| profile.numeric_support.target)
        .collect::<Vec<_>>();
    pass.timings.record_result(
        artifacts::compile_timings::source::PROVIDER_SETTLEMENT,
        || {
            Ok(provider_settlement::predict_default_layouts(
                typed,
                &roots,
                &targets,
                &pass.explicit_providers,
                &pass.native_supplies,
                &pass.source_defaults,
            ))
        },
    )
}

#[cfg(feature = "legacy-typed-trees")]
/// Rolls back a mispredicted preparation and its accounting charges, then
/// re-prepares from `unprepared` with no predicted layouts.
fn prepare_unpredicted(
    pass: &mut ProductSourcePass<'_, '_>,
    unprepared: &Option<crate::source_state::TypedTrees>,
    layouts: &mut Vec<provider_settlement::ChosenDefaultLayout>,
) -> Result<PreparedProduct, Vec<Diagnostic>> {
    layouts.clear();
    *pass.accounting = pass.initial_accounting.clone();
    let typed = unprepared.clone().ok_or_else(|| {
        vec![
            Diagnostic::error(
                "a provider prediction was made without an unprepared source to settle again",
            )
            .with_refusal_kind(DriverRefusalKind::ProviderDefaultInvalid),
        ]
    })?;
    prepare_roster(pass, typed, layouts)
}

#[cfg(feature = "legacy-typed-trees")]
struct ProductSourcePass<'a, 'f> {
    inputs: ProductSourceInputs<'a>,
    activation: Option<symbols::SymbolHandle>,
    explicit_providers: Vec<provider_choice_inputs::ProviderSelection>,
    exported_providers: Vec<provider_choice_inputs::ProviderSelection>,
    representations:
        Vec<crate::source_state::opaque_representations::OpaqueRepresentationSelection>,
    declarations: crate::compile_product::declarations::AdmittedProductDeclarations,
    exclusions: Vec<build_model::behavior_exclusions::AuthoredBehaviorExclusion>,
    native_supplies: Vec<provider_choice_inputs::NativeBuildSupply>,
    native_export_machines: Vec<policy::product_policy::AdmittedNativeExportMachine>,
    native_export_constants: Vec<bindings::native_export_data::AdmittedNativeExportConstant>,
    callback_bindings: Vec<bindings::native_export_data::PrivateCallbackSlotBinding>,
    data_export_anchor: Option<symbols::SymbolHandle>,
    roots: ProductRoots,
    default_provider_selections: Vec<provider_choice_inputs::ProviderSelection>,
    source_defaults: Vec<provider_choice_inputs::TargetProviderDefaults>,
    entry: ProductEntry<'f>,
    initial_accounting: crate::compile_time_invocations::SourceCompletionAccounting,
    accounting: &'f mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &'f mut crate::CompileTimings,
}

/// Prepared Product source and lowering roster for one set of default layouts.
#[cfg(feature = "legacy-typed-trees")]
struct PreparedProduct {
    source: prepared_source::PreparedTypedTrees,
    roster: lowered_source_publication::source_roster::SourceCompilationRoster,
    provider_defaults: Vec<provider_choice_inputs::TargetProviderDefaults>,
    dependencies: Arc<crate::source_state::references::ComputationDependencyRows>,
    demanded: Option<Arc<crate::source_state::references::DeclarationSelection>>,
    cohort_entries: Vec<symbols::SymbolHandle>,
    cohort_applied_checks: Vec<(
        crate::RootBinding,
        prepared_source::EntryApplication,
        symbols::SymbolHandle,
    )>,
}

#[cfg(feature = "legacy-typed-trees")]
fn demanded_for_roster(
    program: &crate::source_state::TypedTrees,
    roster: &lowered_source_publication::source_roster::SourceCompilationRoster,
    dependencies: &crate::source_state::references::ComputationDependencyRows,
    explicit_providers: &[provider_choice_inputs::ProviderSelection],
    provider_defaults: &[provider_choice_inputs::TargetProviderDefaults],
) -> Result<crate::source_state::references::DeclarationSelection, Vec<Diagnostic>> {
    let needs_extra_selected = !roster.exported_machines.is_empty()
        || roster
            .inspection_root
            .is_some_and(|inspection| !roster.selected.contains(&inspection));
    let selected: Cow<'_, [symbols::SymbolHandle]> = if needs_extra_selected {
        let mut owned = Vec::with_capacity(
            roster.selected.len()
                + roster.exported_machines.len()
                + usize::from(roster.inspection_root.is_some()),
        );
        owned.extend_from_slice(&roster.selected);
        for &symbol in &roster.exported_machines {
            if !owned.contains(&symbol) {
                owned.push(symbol);
            }
        }
        if let Some(inspection) = roster.inspection_root
            && !owned.contains(&inspection)
        {
            owned.push(inspection);
        }
        Cow::Owned(owned)
    } else {
        Cow::Borrowed(&roster.selected)
    };
    let has_provider_supplies = !explicit_providers.is_empty()
        || provider_defaults
            .iter()
            .any(|row| !row.selections.is_empty());
    let supplies: Cow<'_, [_]> = if has_provider_supplies {
        let mut owned = roster.supplies.clone();
        for selection in explicit_providers.iter().chain(
            provider_defaults
                .iter()
                .flat_map(|row| row.selections.iter()),
        ) {
            owned.extend(provider_settlement::selected_supplies(selection));
        }
        Cow::Owned(owned)
    } else {
        Cow::Borrowed(&roster.supplies)
    };
    let calling = roster.normalization.calling.borrow(program);
    let compilation = lowered_source_publication::Compilation {
        declaration_metadata: &roster.declaration_metadata,
        entries: roster.publication_entries(),
        subjects: std::slice::from_ref(&roster.subject),
        purpose: source_provenance::DependencyScope::Product,
        selected: &selected,
        bindings: &roster.bindings,
        supplies: &supplies,
        calling: calling.selection(),
        providers: roster.normalization.providers(program),
    };
    crate::compile_time_invocations::demanded_declarations(
        program,
        compilation,
        &[],
        dependencies,
        roster.deferred_subject_machines.as_deref(),
    )
    .map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
        ]
    })
}

#[cfg(feature = "legacy-typed-trees")]
fn lower_product_closure_demanded<'source>(
    source: &'source prepared_source::PreparedTypedTrees,
    roster: lowered_source_publication::source_roster::SourceCompilationRoster,
    demanded: Option<Arc<crate::source_state::references::DeclarationSelection>>,
    timings: &mut crate::CompileTimings,
) -> Result<prepared_typed_trees_to_lowered_program::LoweredRosterClosure<'source>, Vec<Diagnostic>>
{
    let Some(demanded) = demanded else {
        return judge_lowered_source::SourcePublication::lower_closure(source, roster, timings);
    };
    #[cfg(feature = "publication-profile")]
    let _window = super::profile::start(timings.is_enabled(), "lower_demanded");
    let prepared_bodies = timings
        .is_enabled()
        .then(|| source.trees().machines().len() as u64);
    timings
        .record_result_counted(
            stages::LOWER,
            || {
                prepared_typed_trees_to_lowered_program::lower(
                    prepared_typed_trees_to_lowered_program::DemandedRosterClosureLowering {
                        owner: source,
                        roster,
                        demanded,
                    },
                )
            },
            |result| {
                let input = prepared_bodies.unwrap_or(0);
                match result {
                    Ok(closure) => artifacts::compile_timings::BoundaryCounts::new(
                        input,
                        "prepared_bodies",
                        closure
                            .closure()
                            .map_or(0, |program| program.module.operation_count()),
                        "lowered_instructions",
                    ),
                    Err(_) => {
                        artifacts::compile_timings::BoundaryCounts::input(input, "prepared_bodies")
                    }
                }
            },
        )
        .map_err(|rows| diagnostics::DiagnosticStage::Lowering.attribute(rows))
}

#[cfg(feature = "legacy-typed-trees")]
struct JudgedSource {
    publication: Arc<judge_lowered_source::SourcePublication>,
    provider_defaults: Vec<provider_choice_inputs::TargetProviderDefaults>,
    cohort_entries: Vec<symbols::SymbolHandle>,
    cohort_applied_checks: Vec<(
        crate::RootBinding,
        prepared_source::EntryApplication,
        symbols::SymbolHandle,
    )>,
}

#[cfg(feature = "legacy-typed-trees")]
fn has_unsafe_atom_service_reach(trees: &crate::source_state::FrozenTypedTrees) -> bool {
    trees.service_reaches.all_definitions().any(|(_, row)| {
        matches!(
            trees.core_vocabulary(row.symbol),
            Some(language_core::core_vocabulary::CoreVocabulary::UnsafeAtom(
                _
            ))
        )
    })
}

/// Replace deferred dependency-service references on the root's edges with the
/// identities resolved by the Product, and refuse any non-root edge whose
/// requester handoff left a deferred service unresolved.
fn resolve_deferred_services(
    mut policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    resolved: &[(String, Vec<String>)],
) -> Result<Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>, Vec<Diagnostic>> {
    let Some(first_edge) = policy
        .edges
        .iter()
        .position(|edge| edge.max_reach.deferred_service_paths().next().is_some())
    else {
        return Ok(policy);
    };

    // Keep an owned policy in its original allocation and leave a shared
    // policy untouched when no edge needs a replacement.
    let root = policy.root;
    for edge in &mut Arc::make_mut(&mut policy).edges[first_edge..] {
        let Some(first_path) = edge.max_reach.deferred_service_paths().next() else {
            continue;
        };
        let unresolved = |path: &str| {
            format!(
                "dependency `{}` ceiling names Build service `{path}`, which the Product did not resolve",
                edge.alias
            )
        };
        if edge.requester != root {
            return Err(vec![
                Diagnostic::error(unresolved(first_path))
                    .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid),
            ]);
        }
        edge.max_reach = edge
            .max_reach
            .resolve_deferred(|path| {
                resolved
                    .iter()
                    .find(|(authored, _)| authored == path)
                    .map(|(_, identities)| identities.clone())
                    .ok_or_else(|| unresolved(path))
            })
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid),
                ]
            })?;
    }
    Ok(policy)
}

#[doc(hidden)]
pub fn interpreted_provider_selection_parts(
    selections: &crate::InterpretedProviderSelections,
) -> (
    &[retained_product_selections::RetainedProviderSelection],
    &[retained_product_selections::RetainedProviderSelection],
) {
    (&selections.overrides, &selections.defaults)
}

#[doc(hidden)]
pub fn interpreted_provider_selections_from_parts(
    overrides: Vec<retained_product_selections::RetainedProviderSelection>,
    defaults: Vec<retained_product_selections::RetainedProviderSelection>,
) -> crate::InterpretedProviderSelections {
    crate::InterpretedProviderSelections {
        overrides,
        defaults,
    }
}

fn validate_side_table_declaration_scope(
    resolved: &symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    declaration_scope: Option<&declaration_scope::ProductDeclarationScope>,
) -> Result<(), Vec<Diagnostic>> {
    use syntax_trees::item::Item;
    use syntax_trees::types::TypeReferenceNode;

    let mut declarations: Vec<(u32, source_text::SourceId, bool, &str)> = Vec::new();
    for &handle in resolved.ast.root_item_handles() {
        let Some(symbol) = resolved
            .side_table
            .item_symbol(&resolved.dense_index, handle)
        else {
            continue;
        };
        let (decl_source, is_public, name) = match resolved.ast.root_item(handle) {
            Item::Machine(machine) => (
                machine.name.source_span().source_id,
                machine.is_public,
                machine.name.as_str(&resolved.ast),
            ),
            Item::Trait(trait_def) => (
                trait_def.name.source_span().source_id,
                trait_def.is_public,
                trait_def.name.as_str(&resolved.ast),
            ),
            Item::Data(data_def) => (
                data_def.name.source_span().source_id,
                data_def.is_public,
                data_def.name.as_str(&resolved.ast),
            ),
            Item::Const(const_def) => (
                const_def.name.source_span().source_id,
                const_def.is_public,
                const_def.name.as_str(&resolved.ast),
            ),
            Item::Domain(domain_def) => (
                domain_def.name.source_span().source_id,
                domain_def.is_public,
                domain_def.name.as_str(&resolved.ast),
            ),
            Item::Conformance(conformance) => (
                conformance.trait_name.source_span().source_id,
                conformance.is_public,
                conformance.trait_name.as_str(&resolved.ast),
            ),
            _ => continue,
        };
        declarations.push((symbol.raw(), decl_source, is_public, name));
    }
    declarations.sort_unstable_by_key(|entry| entry.0);

    let check_reference = |requester_source: source_text::SourceId,
                           target_raw: u32,
                           span: source_text::SourceSpan|
     -> Result<(), Vec<Diagnostic>> {
        let Ok(index) = declarations.binary_search_by_key(&target_raw, |entry| entry.0) else {
            return Ok(());
        };
        let (_, owner_source, is_public, name) = declarations[index];
        if requester_source == owner_source {
            return Ok(());
        }
        let requester_pkg = files
            .get(requester_source)
            .and_then(|file| file.package_identity);
        let owner_pkg = files
            .get(owner_source)
            .and_then(|file| file.package_identity);
        let (Some(requester_pkg), Some(owner_pkg)) = (requester_pkg, owner_pkg) else {
            return Ok(());
        };
        if requester_pkg == owner_pkg {
            return Ok(());
        }
        if let Some(scope) = declaration_scope
            && !scope.allows_declaration_selection(requester_pkg, owner_pkg)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "selecting `{name}` from another package requires a direct dependency"
                ))
                .with_source_span(span),
            ]);
        }
        if !is_public {
            return Err(vec![
                Diagnostic::error(format!("`{name}` is private to another package"))
                    .with_source_span(span),
            ]);
        }
        Ok(())
    };

    for (slot, handle) in resolved.dense_index.expressions.handles() {
        let Some(target_raw) = resolved.side_table.expr_syms.get_raw_slot(slot) else {
            continue;
        };
        let span = resolved.ast.expressions.source_span(handle);
        check_reference(span.source_id, target_raw, span)?;
    }

    for (slot, handle) in resolved.dense_index.type_references.handles() {
        let Some(target_raw) = resolved.side_table.type_syms.get_raw_slot(slot) else {
            continue;
        };
        let span = match resolved.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Named(ident) => ident.source_span(),
            TypeReferenceNode::Generic { base_name, .. } => base_name.source_span(),
            _ => continue,
        };
        check_reference(span.source_id, target_raw, span)?;
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::PackageKeyIdentity;
    use semantic_vocabulary::dependency_reach::{
        DependencyReach, DependencyServiceEdge, ExecutionReachPolicy,
    };

    #[test]
    fn resolve_deferred_services_fast_paths_resolves_root_and_refuses_unresolved() {
        let root_key = PackageKeyIdentity::from_digest([1u8; 32]).unwrap();
        let child_key = PackageKeyIdentity::from_digest([2u8; 32]).unwrap();

        let unchanged_policy = Arc::new(ExecutionReachPolicy {
            root: Some(root_key),
            edges: vec![DependencyServiceEdge {
                requester: Some(root_key),
                package: child_key,
                alias: "child".to_owned(),
                max_reach: DependencyReach::from_checked_services(["svc::clock".to_owned()]),
            }],
            ..Default::default()
        });
        let unchanged = resolve_deferred_services(Arc::clone(&unchanged_policy), &[])
            .expect("policy without deferred services should succeed");
        assert!(Arc::ptr_eq(&unchanged_policy, &unchanged));

        let root_deferred = Arc::new(ExecutionReachPolicy {
            root: Some(root_key),
            edges: vec![DependencyServiceEdge {
                requester: Some(root_key),
                package: child_key,
                alias: "child".to_owned(),
                max_reach: DependencyReach::from_checked_services([
                    DependencyReach::deferred_service("dep::Log"),
                ]),
            }],
            ..Default::default()
        });
        let resolved = resolve_deferred_services(
            Arc::clone(&root_deferred),
            &[("dep::Log".to_owned(), vec!["app::log".to_owned()])],
        )
        .expect("root deferred service should resolve");
        assert!(resolved.edges[0].max_reach.admits("app::log"));
        assert!(
            resolved.edges[0]
                .max_reach
                .deferred_service_paths()
                .next()
                .is_none()
        );

        let missing_err = resolve_deferred_services(root_deferred, &[])
            .expect_err("missing root deferred service must fail");
        assert_eq!(
            missing_err[0].refusal_kind,
            Some(DriverRefusalKind::BuildRequestOperandInvalid.into())
        );

        let non_root_deferred = Arc::new(ExecutionReachPolicy {
            root: Some(root_key),
            edges: vec![DependencyServiceEdge {
                requester: Some(child_key),
                package: child_key,
                alias: "nested".to_owned(),
                max_reach: DependencyReach::from_checked_services([
                    DependencyReach::deferred_service("dep::Log"),
                ]),
            }],
            ..Default::default()
        });
        let non_root_err = resolve_deferred_services(
            non_root_deferred,
            &[("dep::Log".to_owned(), vec!["app::log".to_owned()])],
        )
        .expect_err("non-root unresolved deferred service must fail");
        assert_eq!(
            non_root_err[0].refusal_kind,
            Some(DriverRefusalKind::BuildRequestOperandInvalid.into())
        );
    }

    #[test]
    fn deferred_services_keep_each_edges_normalized_ceiling_past_sixteen_edges() {
        let child = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let mut edges = (0..17)
            .map(|index| DependencyServiceEdge {
                requester: None,
                package: child,
                alias: format!("child{index}"),
                max_reach: DependencyReach::from_checked_services([
                    DependencyReach::deferred_service("dep::Log"),
                ]),
            })
            .collect::<Vec<_>>();
        edges[16].max_reach = DependencyReach::from_checked_services([
            "app::clock".to_owned(),
            DependencyReach::deferred_service("dep::Log"),
            DependencyReach::deferred_service("dep::Read"),
        ]);
        let policy = Arc::new(ExecutionReachPolicy {
            edges,
            ..Default::default()
        });
        let services = [
            (
                "dep::Read".to_owned(),
                vec!["app::io".to_owned(), "app::read".to_owned()],
            ),
            (
                "dep::Log".to_owned(),
                vec!["app::io".to_owned(), "app::log".to_owned()],
            ),
        ];
        let missing = resolve_deferred_services(Arc::clone(&policy), &services[1..])
            .expect_err("a missing service on the last edge must refuse the whole policy");
        assert!(missing[0].message.contains("child16"));
        assert!(missing[0].message.contains("dep::Read"));
        assert_eq!(
            policy.edges[0].max_reach.deferred_service_paths().next(),
            Some("dep::Log")
        );

        let allocation = Arc::as_ptr(&policy);
        let resolved = resolve_deferred_services(policy, &services).unwrap();
        assert_eq!(Arc::as_ptr(&resolved), allocation);
        for edge in &resolved.edges[..16] {
            assert!(edge.max_reach.services().eq(["app::io", "app::log"]));
        }
        assert!(resolved.edges[16].max_reach.services().eq([
            "app::clock",
            "app::io",
            "app::log",
            "app::read"
        ]));
    }

    #[test]
    fn prepare_product_from_side_tables_runs_end_to_end_without_typed_trees() {
        use super::{
            ProductPolicyInputs, ProductSourceInputs, SideTableProviderWork,
            prepare_product_from_side_tables, settle_provider_work_from_side_tables,
        };
        use crate::compile_product::entries::source_targets::SourceTarget;
        use crate::declaration_selection::{
            BuildOperation, ExecutedProductSelection, ProductDeclarationOperand,
            ProductDeclarationRequest, ProductEntryBinding, RootBindingSelection,
        };
        use semantic_vocabulary::source_selections::ProductTarget;
        use semantic_vocabulary::{ProgramEntrySchema, ProgramEntrySourceContract};
        use std::path::PathBuf;
        use std::sync::Arc;
        use symbol_resolved_trees::side_table::SymbolId;

        let build_source = "machine build() { }\n";
        let core_source =
            "public boundary trait ProgramEntry {\n    machine run() reaches none;\n}\n";
        let product_source = "\
public boundary trait Logger {
    machine log() reaches none;
}
data StdLogger { level: u32; }
machine main() { }
";
        let mut build_sources = crate::source_inputs::SourceMap::from_files(Vec::new());
        let mut build_file = build_sources
            .add_with_metadata(
                PathBuf::from("build.omg"),
                build_source.to_owned(),
                PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .clone();
        build_file.dependency_scope = source_provenance::DependencyScope::Build;
        let build_source_id = build_file.source_id;

        let mut sources = crate::source_inputs::SourceMap::from_files(vec![build_file]);
        let core_source_id = sources
            .add_with_metadata(
                PathBuf::from("core/entry.omg"),
                core_source.to_owned(),
                PathBuf::from("core"),
                None,
                source_admission::SourceOrigin::Toolchain,
            )
            .source_id;
        let product_source_id = sources
            .add_with_metadata(
                PathBuf::from("src/main.omg"),
                product_source.to_owned(),
                PathBuf::from("src"),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;

        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        for (source_id, text) in [
            (build_source_id, build_source),
            (core_source_id, core_source),
            (product_source_id, product_source),
        ] {
            let lexed =
                source_lexer::lex_unit_reusing(text, &mut scratch).expect("lex product source");
            source_parser::parse_with_origin(
                &mut syntax,
                source_id,
                Arc::from(text),
                Some(true),
                &lexed,
            )
            .expect("parse product source");
        }
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok(), "unexpected Stage 02 refusals");

        let build_span =
            source_text::SourceSpan::new(build_source_id, source_text::Span::new(8, 13));
        let provider_req = Arc::new(ProductDeclarationRequest {
            source_span: source_text::SourceSpan::new(
                build_source_id,
                source_text::Span::new(0, 5),
            ),
            operation: BuildOperation::ProviderSelection,
            operands: vec![
                ProductDeclarationOperand {
                    path: "Logger".to_owned(),
                    source_span: build_span,
                    application: None,
                },
                ProductDeclarationOperand {
                    path: "StdLogger".to_owned(),
                    source_span: build_span,
                    application: None,
                },
            ]
            .into_boxed_slice(),
        });
        let declared = vec![Arc::clone(&provider_req)];
        let executed = vec![ExecutedProductSelection {
            test_group: None,
            static_environment: None,
            target: Some(ProductTarget::LinuxX86_64),
            request: provider_req,
            selecting_machine: Some(build_span),
            composition: None,
        }];
        let targets = vec![SourceTarget {
            name: "linux_x86_64",
            entry: ProgramEntrySourceContract {
                owner: "linux_x86_64",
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
                target: "linux_x86_64",
                operations: Vec::new(),
            },
        }];
        let root_binding_requests = vec![ProductEntryBinding {
            slot: "linux_x86_64::ProgramEntry".to_owned(),
            implementation: RootBindingSelection::AuthoredPath("main".to_owned()),
            source_span: build_span,
        }];
        let inputs = ProductSourceInputs {
            reach_policy: Arc::new(ExecutionReachPolicy::default()),
            build_accounting: None,
            declaration_scope: None,
            build_host: ProductTarget::LinuxX86_64,
            targets: &targets,
            realization_targets: &["linux_x86_64"],
            calling_targets: &["linux_x86_64"],
            subject: None,
            root_binding_requests: &root_binding_requests,
            policy: ProductPolicyInputs {
                declared: &declared,
                executed: &executed,
                ..ProductPolicyInputs::default()
            },
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms: 0,
            automatic_discharge: crate::AutomaticDischargeMode::Default,
        };

        let activation = SymbolId::new(1).expect("non-zero symbol id");
        let prepared = prepare_product_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            Some(activation),
            &inputs,
        )
        .expect("end-to-end side-table product preparation should succeed");

        assert_eq!(prepared.providers.len(), 1);
        assert_eq!(prepared.root_bindings.len(), 1);
        assert_eq!(prepared.roster.external_roots.len(), 1);
        assert_eq!(prepared.roster.entry_shapes.len(), 1);
        assert_eq!(prepared.roster.entry_shapes[0].requirement_name, "run");
        assert_eq!(prepared.roster.layout_scopes.len(), 1);
        assert_eq!(prepared.roster.provider_choices.selections.len(), 1);

        let slot_sym = prepared.providers[0].subject.symbol;
        let provider_sym = prepared.providers[0].provider.symbol;
        let work = settle_provider_work_from_side_tables(
            &[slot_sym],
            &[],
            &prepared.providers,
            &[],
            &[],
            "linux_x86_64",
        );
        assert!(matches!(work, SideTableProviderWork::JudgeProviders(ref s) if s.len() == 1));
        let settled = settle_provider_work_from_side_tables(
            &[slot_sym],
            &[provider_sym],
            &prepared.providers,
            &[],
            &[],
            "linux_x86_64",
        );
        assert_eq!(settled, SideTableProviderWork::Complete);
    }
}
