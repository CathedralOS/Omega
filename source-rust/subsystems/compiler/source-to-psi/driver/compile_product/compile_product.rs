// Orchestrates end-to-end Product compilation over frozen `SyntaxTrees` and
// Stage 02–04 additive side-tables (`compile_product_via_side_tables`,
// `compile_product_via_side_tables_with_imported_interfaces`,
// `compile_test_cohort`, and `compile_product_for_review`).
// `prepare_product_from_side_tables` admits Build policy, provider selections,
// dependency defaults, native supplies, root/callback bindings, and layout
// target scopes (`policy/`, `providers/`, `bindings/`, `entries/`,
// `judge_product_roster.rs`). `compile_product_for_extent_target` then drives
// Stage 02 resolution, cross-package declaration-scope checks, Stage 03 typing,
// Stage 04 preparation with constant and `LayoutStorage` settlement (retrying
// per distinct target provider-profile cohort when target-varying providers
// block a constant or fixed-array extent), Stage 05 lowering, Stage 06 checking
// (`judge_publication`), and Stage 07 portable Psi publication — dropping all
// frontend tables at the Stage 05 cliff unless package review retains
// `PackageDeclarations`.

// This module stops at sealed portable `PublishedPsi`, per-deployment provider
// demand (`CompletedProductSource::publish_target_providers`), and materialized
// native bindings. Target-specific native ABI lowering and executable emission
// live in `psi-to-code`.

use crate::driver::judge_lowered_source;
use artifacts::compile_timings::source as stages;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;

/// File aliases are meaningful only in the admitted author's import scope.
#[derive(Clone, Copy)]
pub struct ProductNames<'source> {
    pub sources: &'source crate::source_inputs::SourceMap,
    pub resolved: &'source symbol_resolved_trees::side_table::ResolvedSideTable,
}

impl ProductNames<'_> {
    pub fn resolve(
        self,
        author: source_text::SourceId,
        path: &str,
    ) -> Result<(Option<source_text::SourceId>, &str), &'static str> {
        let operand = semantic_vocabulary::SourceLocator::parse(path)
            .ok_or("invalid file-qualified operand")?;
        let Some(alias) = operand.alias else {
            return Ok((None, operand.declaration));
        };
        let member = operand.declaration;
        let author = self
            .sources
            .get(author)
            .and_then(|file| self.sources.rejoined_source_id(file))
            .ok_or("missing Build operand author")?;
        let mut targets =
            self.resolved
                .product_aliases
                .iter()
                .filter_map(|(importer, name, source)| {
                    (*importer == author
                        && name == alias
                        && self.sources.source_is_selected(*source))
                    .then_some(*source)
                });
        match (targets.next(), targets.next()) {
            (Some(source), None) => Ok((Some(source), member)),
            _ => Err("Product operand requires one admitted file alias"),
        }
    }
}

mod bindings;
mod entries;
mod judge_product_roster;
pub(crate) mod member_identities;
mod package_selections;
pub(crate) mod policy;
mod product_members;
mod providers;

use bindings::native_binding_declarations::{self, SideTableNativeBindingSelection};
pub use bindings::native_bindings::{
    NativeBindingInputs, PackageNativeBindings, SideTableNativeBuildSupply,
};
pub use bindings::native_export_data::{
    SideTableAdmittedNativeExportConstant, SideTablePrivateCallbackSlotBinding,
    materialize_exported_data_objects_from_side_tables,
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
use policy::product_policy::admit_product_policy_from_side_tables;
pub use policy::product_policy::{
    SideTableAdmittedNativeExportMachine, SideTableAdmittedProductPolicy,
};
pub use policy::retained_application::rejoin_retained_application_graph_from_side_tables;
use prepared_typed_trees_to_lowered_program::side_table_lowering::LoweredRequirement;
pub use product_members::CheckedProductMember;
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

pub(crate) use policy::declaration_lookup;
pub(crate) use policy::layout_scopes;
use policy::{declarations, retained_application};

/// Policy declarations and execution records returned by the Build.
#[derive(Clone, Default)]
pub struct ProductPolicyInputs<'a> {
    /// Package owning the executed Build source.
    pub activation_owner: Option<semantic_vocabulary::PackageKeyIdentity>,
    /// Direct grants for Build files retained alongside the Product.
    pub activation_scope: Option<&'a declaration_scope::PackageDeclarationScope>,
    pub activation: Option<&'a source_admission::RetainedDeclaration>,
    pub declared: &'a [Arc<crate::declaration_selection::ProductDeclarationRequest>],
    pub executed: &'a [crate::declaration_selection::ExecutedProductSelection],
    pub native_bindings: &'a [crate::declaration_selection::ExecutedNativeBinding],
    pub native_exports: &'a [crate::declaration_selection::ExecutedNativeExport],
    pub exclusions: &'a [crate::declaration_selection::ExecutedEnumExclusion],
}

impl ProductPolicyInputs<'_> {}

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

struct LoweredExport {
    declaration_path: String,
    target: semantic_vocabulary::source_selections::ProductTarget,
    machine: semantic_vocabulary::MachineId,
}
// Both a named function export and a callback address in exported data
// enter Omega without a caller that can receive an unwinding crash.
fn validate_foreign_crash_routes(
    module: &terminal_psi::Psi,
    exports: &[LoweredExport],
    data: &[checked_program_to_psi::ExportedDataObject],
) -> Result<(), Vec<Diagnostic>> {
    let functions = exports
        .iter()
        .map(|export| (export.machine, &export.declaration_path));
    let callbacks = data.iter().flat_map(|object| {
        object
            .relocations
            .iter()
            .map(|relocation| (relocation.target_machine, &object.declaration_path))
    });
    for (machine_id, path) in functions.chain(callbacks) {
        let machine = module.machine(machine_id).ok_or_else(|| {
            vec![
                Diagnostic::error(format!("foreign export `{path}` has no checked machine"))
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]
        })?;
        if machine
            .crash_routes
            .iter()
            .chain(machine.declared_crash_routes.iter().flatten())
            .any(|route| route.cause == semantic_vocabulary::CrashCause::Trap)
        {
            return Err(vec![Diagnostic::error(format!(
                "foreign export `{path}` may unwind `Trap` across foreign frames. Declare `crashes none` or use abort-only boundary handling."
            )).with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)]);
        }
    }
    Ok(())
}

/// End-to-end zero-`TypedTrees` Product compilation result combining
/// Product preparation (`prepare_product_from_side_tables`) with Stage 05/06/07
/// checking, a source-free [`checked_program_to_psi::AcceptedTerminalSummary`],
/// settled provider work, checked runtime permission declarations, published
/// behavior exclusions, and a sealed portable [`crate::PublishedPsi`].
pub struct SideTableCompiledProduct {
    /// Checked test entries in registration order, empty for ordinary products.
    pub test_entries: Vec<semantic_vocabulary::MachineId>,
    reach_policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    pub prepared: SideTablePreparedProduct,
    exports: Vec<LoweredExport>,
    lowered_requirements: Vec<LoweredRequirement>,
    native_supplies: Vec<CompletedNativeSupply>,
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
        portable_source(&self.psi, &self.unsafe_services, source)
            && self.admit_dependency_uses(source, &[]).is_ok()
    }

    /// Validates dependency reach ceilings across `targets` (or the portable entry
    /// when `targets` is empty) so side-table fast paths cannot bypass `max_reach`.
    pub fn admit_dependency_uses(
        &self,
        source: &crate::StageSource<'_>,
        targets: &[&str],
    ) -> Result<(), Vec<Diagnostic>> {
        let has_unsafe_services = self.unsafe_services.iter().any(|(_, atom)| atom.is_some());
        if self.reach_policy.edges.is_empty() && !has_unsafe_services {
            return Ok(());
        }
        let module = self.summary.module();
        let identity = terminal_codec::terminal_psi_identity(module).map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "provider closure lost its canonical identity: {error:?}"
                ))
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]
        })?;
        if targets.is_empty() {
            let provider_reach =
                psi_provider_selections::logical_reach::ProviderReach::with_identity(
                    module, identity,
                );
            let imported_calls = self.summary.dependency_calls();
            let source_reach = psi_provider_selections::dependency_reach::SourceReach {
                policy: &self.reach_policy,
                unsafe_services: &self.unsafe_services,
                imported_calls: &imported_calls,
            };
            if let Some(entry) = self.summary.entry() {
                let _ = psi_provider_selections::dependency_reach::check_provider_reach(
                    &provider_reach,
                    semantic_vocabulary::TargetMachineCallable::Machine(entry),
                    &[],
                    None,
                    source_reach,
                    psi_provider_selections::dependency_reach::Findings::Admission,
                )?;
            }
            return Ok(());
        }
        let numeric_supports: Vec<language_core::float_operations::NumericTargetCapabilities> =
            source
                .product
                .targets
                .iter()
                .map(|target| target.numeric_support.clone())
                .collect();
        for &target in targets {
            let _ = close_and_check_target_dependency_reach(
                module,
                identity,
                target,
                &self.exports,
                &self.prepared.providers,
                &self.lowered_requirements,
                &numeric_supports,
                &self.reach_policy,
                &self.unsafe_services,
                Some(&self.summary),
                false,
            )?;
        }
        Ok(())
    }

    /// Returns `true` when any lowered machine in `self.psi` contains an
    /// `Unsafe` native-borrow operation that requires `SourceBuild` custody
    /// during native emission.
    pub fn has_native_borrow_unsafe_operations(&self) -> bool {
        contains_native_borrows(&self.psi)
    }

    /// Materializes this side-table Product's checked Build native bindings for
    /// `target`, anchored to the published module's canonical boundary identities.
    pub fn target_native_bindings(
        &self,
        target: &str,
    ) -> Result<Vec<build_model::receipts::NativeBindingMaterialization>, Vec<Diagnostic>> {
        materialize_target_native_bindings(
            self.psi.semantic_module(),
            &self.native_supplies,
            target,
        )
    }

    /// Emits this compiled Product's canonical Stage 07 Section 6 interface bundle
    /// (`PSISUM\0\0` + 64-byte-aligned `PSIALN\0\0` + `abi_hash` + `content_sha256`)
    /// directly from the sealed portable Psi module without re-reading source text.
    pub fn emit_section6_interface_bundle(
        &self,
    ) -> Result<
        checked_program_to_psi::Section6InterfaceBundle,
        terminal_codec::InterfaceSummaryError,
    > {
        checked_program_to_psi::Section6InterfaceBundle::from_terminal_module(
            self.psi.semantic_module(),
        )
    }

    /// Emits and persists this compiled Product's verified Section 6 interface summary
    /// into the in-process and disk-backed [`crate::driver::interface_summary_store`].
    pub fn store_section6_interface_summary(
        &self,
        package_name: &str,
        upstream_sources: &[crate::UpstreamSourceUnit<'_>],
    ) -> Result<Arc<crate::RetainedUpstreamInterface>, crate::InterfaceStoreMissReason> {
        let bundle = self
            .emit_section6_interface_bundle()
            .map_err(crate::InterfaceStoreMissReason::SummaryVerificationFailed)?;
        crate::store_retained_upstream_interface(package_name, upstream_sources, &bundle)
    }
}

fn portable_source(
    psi: &crate::PublishedPsi,
    unsafe_services: &semantic_vocabulary::dependency_reach::UnsafeServices,
    source: &crate::StageSource<'_>,
) -> bool {
    psi.semantic_module()
        .interfaces
        .external_providers
        .is_empty()
        && (source.product.reach_policy.edges.is_empty()
            || unsafe_services.iter().all(|(_, atom)| atom.is_none()))
}
fn contains_native_borrows(psi: &crate::PublishedPsi) -> bool {
    let module = psi.semantic_module();
    module.machines.iter().any(|machine| {
        machine.operations().any(|operation| {
            !matches!(
                terminal_semantics::storage::native_borrows::required_authority(module, operation),
                Ok(None)
            )
        })
    })
}

/// Review keeps the prepared declaration inventory and the same accepted
/// Product used to seal target-specific demand. No second source pass runs.
pub struct ReviewedProduct {
    pub prepared: SideTablePreparedProduct,
    pub psi: crate::PublishedPsi,
    pub summary: Arc<checked_program_to_psi::AcceptedTerminalSummary>,
    completed: CompletedProductSource,
    subject: semantic_vocabulary::PackageKeyIdentity,
}

impl ReviewedProduct {
    pub fn ready_for_portable_source(&self, source: &crate::StageSource<'_>) -> bool {
        portable_source(&self.psi, self.unsafe_services(), source)
    }

    pub fn has_native_borrow_unsafe_operations(&self) -> bool {
        contains_native_borrows(&self.psi)
    }

    pub fn unsafe_services(&self) -> &semantic_vocabulary::dependency_reach::UnsafeServices {
        &self.completed.unsafe_services
    }

    pub fn runtime_declarations(&self) -> &crate::RuntimePermissionDeclarations {
        &self.completed.runtime_declarations
    }

    /// Materializes this reviewed Product's checked Build native bindings for
    /// `target`, anchored to the published module's canonical boundary identities.
    pub fn target_native_bindings(
        &self,
        target: &str,
    ) -> Result<Vec<build_model::receipts::NativeBindingMaterialization>, Vec<Diagnostic>> {
        materialize_target_native_bindings(
            self.psi.semantic_module(),
            &self.completed.native_supplies,
            target,
        )
    }

    pub fn deployment(
        &self,
        target: &str,
    ) -> Result<Option<crate::PublishedTargetProgram>, Vec<Diagnostic>> {
        if self.completed.deployments.is_empty() {
            // Standalone sources have no Build-selected deployment.
            return Ok(None);
        }
        crate::driver::published_target(
            Arc::clone(&self.psi),
            &self.completed,
            target,
            Some(self.subject),
        )
        .map(Some)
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
    prepared_defaults: &[SideTableChosenDefaultLayout],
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
                prepared_defaults,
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
    compile_product_via_side_tables_with_entry(source, activation, None, declaration_usage, timings)
}

/// Compile a settled [`crate::StageSource`] with pre-verified upstream Section 6 `.psi`
/// [`symbol_resolved_trees::side_table::ImportedInterfaceSummary`] records indexed directly
/// into Stage 02 in O(interface size) without lexing, parsing, or checking upstream bodies.
pub fn compile_product_via_side_tables_with_imported_interfaces(
    source: &crate::StageSource<'_>,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    imported_interfaces: &[symbol_resolved_trees::side_table::ImportedInterfaceSummary],
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    compile_product_for_extent_target(
        source,
        activation,
        None,
        declaration_usage,
        timings,
        None,
        &[],
        None,
        imported_interfaces,
    )
}

pub(crate) fn compile_product_via_side_tables_with_entry(
    source: &crate::StageSource<'_>,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    explicit_entry_machine: Option<&str>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    compile_product(
        source,
        activation,
        explicit_entry_machine,
        declaration_usage,
        timings,
        None,
        &[],
    )
}

/// Resolve each test against its own ProgramEntry slot, then lower their union.
/// The first registration also supplies the product's primary entry contract.
pub fn compile_test_cohort(
    source: &crate::StageSource<'_>,
    bindings: &[crate::registered_tests::TestBinding],
    timings: &mut crate::CompileTimings,
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    let activation = source
        .product
        .policy
        .activation
        .is_some()
        .then_some(symbol_resolved_trees::side_table::SymbolId::ROOT);
    compile_product(source, activation, None, None, timings, None, bindings)
}

/// Package review needs the exact declaration bindings used during lowering,
/// including declarations with no executable body. Keep them only for review.
pub struct PackageDeclarations {
    pub syntax: symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    pub bodies: Vec<(u32, semantic_vocabulary::MachineId)>,
    pub indexed_helpers:
        Vec<prepared_typed_trees_to_lowered_program::side_table_lowering::IndexedHelper>,
    pub erased_private_machines: Vec<u32>,
    pub service_owners: Vec<Option<u32>>,
}

impl PackageDeclarations {
    /// Use the same resolved declaration identities as contract lowering in Stage 05.
    fn intrinsic(
        &self,
        expression: syntax_trees::expression::ExpressionHandle,
    ) -> Option<symbol_resolved_trees::side_table::IntrinsicDeclaration> {
        let syntax = &self.syntax;
        let symbol = syntax
            .resolved
            .expression_symbol(&syntax.dense_index, expression)?;
        syntax.resolved.intrinsic(symbol.raw())
    }

    pub fn is_integer_embed(&self, expression: syntax_trees::expression::ExpressionHandle) -> bool {
        self.intrinsic(expression)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Embed)
    }

    pub fn is_address_bound(&self, expression: syntax_trees::expression::ExpressionHandle) -> bool {
        self.intrinsic(expression)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::AddressBound)
    }

    pub fn is_old(&self, expression: syntax_trees::expression::ExpressionHandle) -> bool {
        self.intrinsic(expression)
            == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Old)
    }

    /// Match a resolved built-in `size_of::<T>()` or `align_of::<T>()` call route.
    pub fn data_layout_query(
        &self,
        expression: syntax_trees::expression::ExpressionHandle,
    ) -> Option<language_core::data_layout_queries::DataLayoutQueryKind> {
        let syntax = &self.syntax;
        match syntax
            .resolved
            .call_route_for_expression(&syntax.dense_index, expression)
            .map(|route| route.kind)
        {
            Some(symbol_resolved_trees::side_table::CallRouteKind::DataLayout(query)) => {
                Some(query)
            }
            _ => None,
        }
    }

    pub fn is_representation_trait(
        &self,
        files: &crate::source_inputs::SourceMap,
        schema: &syntax_trees::item::TraitDefinition,
    ) -> bool {
        declaration_lookup::opaque_representations::is_representation_trait(
            &self.syntax.ast,
            files,
            schema,
        )
    }
    pub fn signature_type(
        &self,
        files: &crate::source_inputs::SourceMap,
        reference: syntax_trees::types::TypeReferenceHandle,
    ) -> Result<String, String> {
        member_identities::review_type(&self.syntax, files, reference)
    }

    pub fn builtin_generic_constructor(
        &self,
        reference: syntax_trees::types::TypeReferenceHandle,
    ) -> Option<&'static str> {
        let symbol = self
            .syntax
            .resolved
            .type_symbol(&self.syntax.dense_index, reference)?;
        match self.syntax.resolved.intrinsic(symbol.raw()) {
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Atomic) => Some("Atomic"),
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::TypeWitness) => {
                Some("Type")
            }
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Unsigned) => Some("u"),
            Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Signed) => Some("i"),
            _ => None,
        }
    }
}

pub fn compile_product_for_review(
    source: &crate::StageSource<'_>,
    timings: &mut crate::CompileTimings,
) -> Result<(ReviewedProduct, PackageDeclarations), Vec<Diagnostic>> {
    let mut declarations = None;
    let product = compile_product(
        source,
        None,
        None,
        None,
        timings,
        Some(&mut declarations),
        &[],
    )?;
    let declarations = declarations.ok_or_else(|| {
        vec![Diagnostic::error(
            "checked Product lacks its package review declarations",
        )]
    })?;
    let prepared = product.prepared.clone();
    let psi = Arc::clone(&product.psi);
    let mut completed = CompletedProductSource::from_side_table_compiled(
        product,
        &source.parsed.files,
        &source.product,
        true,
    )?;
    let subject = source.product.subject.ok_or_else(|| {
        vec![Diagnostic::error(
            "package review requires a named source subject",
        )]
    })?;
    if let [target] = completed.deployments.as_slice() {
        completed.retain_package_review_bindings(subject, &target.clone())?;
    }
    let summary = completed.summary.clone().ok_or_else(|| {
        vec![Diagnostic::error(
            "package review lost its accepted program",
        )]
    })?;
    Ok((
        ReviewedProduct {
            subject,
            prepared,
            psi,
            summary,
            completed,
        },
        declarations,
    ))
}

fn in_contract(ast: &syntax_trees::SyntaxTrees, span: source_text::SourceSpan) -> bool {
    use syntax_trees::item::{Item, ProofFact};
    ast.root_items().any(|item| {
        let Item::Machine(machine) = item else {
            return false;
        };
        ast.items
            .capability_contracts(machine.contracts)
            .iter()
            .chain(
                ast.items
                    .state_handles(machine.states)
                    .iter()
                    .flat_map(|&handle| {
                        ast.items
                            .capability_contracts(ast.items.state(handle).contracts)
                    }),
            )
            .flat_map(|clause| ast.items.proof_facts(clause.facts))
            .any(|fact| {
                let ProofFact::Expression(expression) = fact else {
                    return false;
                };
                let clause = ast.expressions.source_span(*expression);
                clause.source_id == span.source_id
                    && clause.span.start <= span.span.start
                    && span.span.end <= clause.span.end
            })
    })
}

fn compile_product(
    source: &crate::StageSource<'_>,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    explicit_entry_machine: Option<&str>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
    review_declarations: Option<&mut Option<PackageDeclarations>>,
    test_bindings: &[crate::registered_tests::TestBinding],
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    compile_product_for_extent_target(
        source,
        activation,
        explicit_entry_machine,
        declaration_usage,
        timings,
        review_declarations,
        test_bindings,
        None,
        &[],
    )
}

// Subject-owned Product files: for explicit package review, retain all User
// Product files in the selected graph; otherwise restrict root and unselected
// conformance seeding to files owned by the current subject so uncalled
// dependency helpers and cross-target dependency providers stay out of the
// lowering worklist unless actually reached.
fn is_subject_root_file(
    file: &source_admission::SourceFile,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    review_all: bool,
) -> bool {
    file.origin == source_admission::SourceOrigin::User
        && file.dependency_scope == source_provenance::DependencyScope::Product
        && (review_all
            || match subject {
                Some(package) => file.package_identity == Some(package),
                None => file.package_identity.is_none(),
            })
}

// Published service parents already contain the transitive closure. Require
// an unambiguous application for every member of the deferred ceiling.
fn ceiling_applications(
    module: &terminal_psi::TerminalModule,
    declaration: &terminal_psi::ServiceDeclaration,
) -> Result<Vec<String>, Vec<Diagnostic>> {
    std::iter::once(declaration.id)
        .chain(declaration.parents.iter().copied())
        .map(|id| {
            let row = module
                .service(id)
                .ok_or_else(|| vec![Diagnostic::error("missing boundary service")])?;
            let name = module.identities.text(row.identity).ok_or_else(|| {
                vec![Diagnostic::error(
                    "service declaration lost its application",
                )]
            })?;
            if module
                .interfaces
                .services
                .iter()
                .any(|other| other.id != id && other.identity == row.identity)
            {
                return Err(vec![Diagnostic::error(
                    "ambiguous dependency service application",
                )]);
            }
            Ok(name.to_owned())
        })
        .collect()
}

fn split_registered_test_requirement(path: &str) -> Option<(Option<&str>, &str, &str)> {
    let (qualifier, rest) = if let Some(stripped) = path.strip_prefix('|')
        && let Some((alias, tail)) = stripped.split_once("|::")
    {
        (Some(alias), tail)
    } else {
        (None, path)
    };
    let (trait_part, method_name) = rest.rsplit_once("::")?;
    let trait_head = trait_part
        .split_once('<')
        .map_or(trait_part, |(head, _)| head);
    let trait_name = trait_head.rsplit("::").next().unwrap_or(trait_head);
    (!trait_name.is_empty() && !method_name.is_empty()).then_some((
        qualifier,
        trait_name,
        method_name,
    ))
}

fn machine_matches_registered_test_group(
    syntax: &syntax_trees::SyntaxTrees,
    files: &crate::source_inputs::SourceMap,
    imports: &[crate::source_symbols::SourceScopedTopLevelBinding],
    machine: &syntax_trees::item::Machine,
    event: &crate::declaration_selection::ExecutedProductSelection,
) -> bool {
    let Some(operand) = event.request.operands.first() else {
        return false;
    };
    let Some((qualifier, trait_name, method_name)) =
        split_registered_test_requirement(&operand.path)
    else {
        return false;
    };
    let target_source = qualifier.and_then(|alias| {
        let owner_source = files
            .get(operand.source_span.source_id)
            .and_then(|file| files.rejoined_source_id(file))
            .unwrap_or(operand.source_span.source_id);
        imports
            .iter()
            .find_map(|binding| {
                if binding.reference_source() != owner_source {
                    return None;
                }
                let (bound_alias, target) = binding.file_alias_target()?;
                (bound_alias == alias).then_some(target)
            })
            .or_else(|| {
                let mut targets = imports.iter().filter_map(|binding| {
                    let (bound_alias, target) = binding.file_alias_target()?;
                    (bound_alias == alias).then_some(target)
                });
                let target = targets.next()?;
                targets.all(|other| other == target).then_some(target)
            })
    });
    let machine_source = machine.name.source_span().source_id;
    syntax
        .items
        .satisfies_clauses(machine.satisfies)
        .iter()
        .any(|clause| {
            let clause_trait = clause.trait_name.as_str(syntax);
            let clause_trait_leaf = clause_trait.rsplit("::").next().unwrap_or(clause_trait);
            let clause_req = clause.requirement.as_ref().map(|req| req.as_str(syntax));
            if clause_trait_leaf != trait_name || clause_req != Some(method_name) {
                return false;
            }
            let Some(required_source) = target_source else {
                return true;
            };
            if machine_source == required_source {
                return true;
            }
            if let Some(stripped) = clause_trait.strip_prefix('|')
                && let Some((clause_alias, _)) = stripped.split_once("|::")
            {
                return imports.iter().any(|binding| {
                    binding.reference_source() == machine_source
                        && binding.file_alias_target() == Some((clause_alias, required_source))
                });
            }
            true
        })
}

fn disabled_test_group_machine_items(
    syntax: &syntax_trees::SyntaxTrees,
    files: &crate::source_inputs::SourceMap,
    imports: &[crate::source_symbols::SourceScopedTopLevelBinding],
    product: &ProductSourceInputs<'_>,
    test_bindings: &[crate::registered_tests::TestBinding],
) -> Vec<syntax_trees::item::ItemHandle> {
    let disabled_groups: Vec<_> = product
        .policy
        .executed
        .iter()
        .filter(|event| {
            event.request.operation
                == language_core::build_operations::BuildOperation::TestGroupRegistration
                && event.test_group.as_ref().is_some_and(|cfg| cfg.disabled)
        })
        .collect();
    if disabled_groups.is_empty() {
        return Vec::new();
    }
    let selected_spans: Vec<source_text::SourceSpan> = product
        .root_binding_requests
        .iter()
        .chain(test_bindings.iter().map(|binding| &binding.test))
        .map(|binding| binding.source_span)
        .collect();
    let mut deferred = Vec::new();
    for &handle in syntax.root_item_handles() {
        let syntax_trees::item::Item::Machine(machine) = syntax.root_item(handle) else {
            continue;
        };
        if machine.bodyless || machine.attached_data.is_some() || machine.satisfies.is_empty() {
            continue;
        }
        let span = machine.name.source_span();
        if selected_spans.iter().any(|selected| {
            selected.source_id == span.source_id
                && selected.span.start == span.span.start
                && selected.span.end == span.span.end
        }) {
            continue;
        }
        if disabled_groups.iter().any(|event| {
            machine_matches_registered_test_group(syntax, files, imports, machine, event)
        }) {
            deferred.push(handle);
        }
    }
    deferred
}

fn unselected_test_only_helper_symbols(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &prepared_source::side_table::PreparedSideTable,
    files: &crate::source_inputs::SourceMap,
    imports: &[crate::source_symbols::SourceScopedTopLevelBinding],
    product: &ProductSourceInputs<'_>,
    entry_specialization: Option<prepared_source::side_table::SpecId>,
    extra_root_symbols: &[u32],
    user_product_sources: &[source_text::SourceId],
) -> Vec<u32> {
    use prepared_source::side_table::{PreparedCallTarget, SpecId};

    let test_groups: Vec<_> = product
        .policy
        .executed
        .iter()
        .filter(|event| {
            event.request.operation
                == language_core::build_operations::BuildOperation::TestGroupRegistration
        })
        .collect();
    if test_groups.is_empty() {
        return Vec::new();
    }
    let mut selected_root_symbols: Vec<u32> = extra_root_symbols.to_vec();
    if let Some(entry_spec) = entry_specialization
        && let Some(entry_row) = prepared.specs.get(entry_spec.zero_based_index())
        && !selected_root_symbols.contains(&entry_row.declaration_symbol_id)
    {
        selected_root_symbols.push(entry_row.declaration_symbol_id);
    }
    let mut unselected_test_roots: Vec<u32> = Vec::new();
    for &handle in typed.ast.root_item_handles() {
        let syntax_trees::item::Item::Machine(machine) = typed.ast.root_item(handle) else {
            continue;
        };
        if machine.bodyless
            || machine.boundary
            || machine.satisfies.is_empty()
            || !user_product_sources.contains(&machine.name.source_span().source_id)
        {
            continue;
        }
        let Some(sym) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
            continue;
        };
        if selected_root_symbols.contains(&sym.raw()) {
            continue;
        }
        if test_groups.iter().any(|event| {
            machine_matches_registered_test_group(&typed.ast, files, imports, machine, event)
        }) {
            unselected_test_roots.push(sym.raw());
        }
    }
    if unselected_test_roots.is_empty() {
        return Vec::new();
    }

    let spec_count = prepared.specs.len();
    let collect_reachable_symbols = |seed_symbols: &[u32]| -> Vec<u32> {
        let mut visited_specs = vec![false; spec_count];
        let mut worklist: Vec<SpecId> = Vec::new();
        for (slot_index, spec) in prepared.specs.iter().enumerate() {
            if seed_symbols.contains(&spec.declaration_symbol_id) {
                visited_specs[slot_index] = true;
                worklist.push(SpecId::from_zero_based(slot_index));
            }
        }
        while let Some(spec_id) = worklist.pop() {
            for entry in &prepared.closed_calls {
                if entry.caller_spec != spec_id {
                    continue;
                }
                match entry.target {
                    PreparedCallTarget::Machine { spec_id: callee } => {
                        let callee_idx = callee.zero_based_index();
                        if callee_idx < spec_count && !visited_specs[callee_idx] {
                            visited_specs[callee_idx] = true;
                            worklist.push(callee);
                        }
                    }
                    PreparedCallTarget::Missing
                    | PreparedCallTarget::Boundary { .. }
                    | PreparedCallTarget::Selection { .. }
                    | PreparedCallTarget::Provider { .. } => {}
                }
            }
        }
        let mut symbols = Vec::new();
        for (slot_index, &visited) in visited_specs.iter().enumerate() {
            if visited {
                let sym = prepared.specs[slot_index].declaration_symbol_id;
                if !symbols.contains(&sym) {
                    symbols.push(sym);
                }
            }
        }
        symbols
    };

    let selected_reachable = collect_reachable_symbols(&selected_root_symbols);
    let test_reachable = collect_reachable_symbols(&unselected_test_roots);
    test_reachable
        .into_iter()
        .filter(|sym| !selected_reachable.contains(sym))
        .collect()
}

fn compile_product_for_extent_target(
    source: &crate::StageSource<'_>,
    activation: Option<symbol_resolved_trees::side_table::SymbolId>,
    explicit_entry_machine: Option<&str>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    timings: &mut crate::CompileTimings,
    review_declarations: Option<&mut Option<PackageDeclarations>>,
    test_bindings: &[crate::registered_tests::TestBinding],
    extent_target_override: Option<&str>,
    imported_interfaces: &[symbol_resolved_trees::side_table::ImportedInterfaceSummary],
) -> Result<SideTableCompiledProduct, Vec<Diagnostic>> {
    use std::time::Instant;

    let started = Instant::now();
    let request = crate::driver::side_table_pipeline::side_table_request_from_stage_source(
        &source.parsed,
        &source.product,
        explicit_entry_machine,
        timings,
    )?;
    let optimization = request.optimization.clone();
    let proof_policy = request.proof_policy;
    let entry_specialization = request.entry_specialization;
    let entry_machine_name = request.entry_machine_name.clone();
    let selected_binding = request.entry_binding;
    let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();

    let syntax_nodes = crate::driver::frontend_stats::SyntaxStageCounts::from_syntax_trees(
        &request.resolution.syntax,
    )
    .total_node_count;
    let deferred_body_items = disabled_test_group_machine_items(
        &request.resolution.syntax,
        &source.parsed.files,
        &source.parsed.imports,
        &source.product,
        test_bindings,
    );
    let mut resolved = timings.record_scope(stages::RESOLVE_SOURCE, |timings| {
        timings.record_scope_counted(
            stages::RESOLVE,
            |_| {
                syntax_trees_to_symbol_resolved_trees::resolve_to_side_table_with_imported_interfaces_and_deferred_bodies(
                    request.resolution,
                    imported_interfaces,
                    &deferred_body_items,
                )
            },
            |resolved| {
                artifacts::compile_timings::BoundaryCounts::new(
                    syntax_nodes,
                    "syntax_nodes",
                    crate::driver::frontend_stats::ResolvedStageCounts::from_side_table(
                        &resolved.side_table,
                    )
                    .symbol_count,
                    "symbols",
                )
            },
        )
    });
    if !resolved.is_ok() {
        let files = &source.parsed.files;
        let all_in_build_scope = !resolved.side_table.refusals().is_empty()
            && resolved.side_table.refusals().iter().all(|refusal| {
                files.get(refusal.span.source_id).is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Build
                })
            });
        if all_in_build_scope {
            let activation_span = source.product.policy.activation.map(|a| a.span());
            let mut syntax = resolved.ast;
            let refused_spans: Vec<source_text::SourceSpan> = resolved
                .side_table
                .refusals()
                .iter()
                .map(|r| r.span)
                .collect();
            let handles = syntax.root_item_handles();
            let mut order: Vec<(usize, source_text::SourceId, usize)> = handles
                .iter()
                .copied()
                .enumerate()
                .map(|(index, handle)| {
                    use syntax_trees::item::Item;
                    let anchor = match syntax.root_item(handle) {
                        Item::Machine(item) => item.name.source_span(),
                        Item::Trait(item) => item.name.source_span(),
                        Item::Conformance(item) => item.alias.as_ref().map_or_else(
                            || item.trait_name.source_span(),
                            |alias| alias.source_span(),
                        ),
                        Item::Data(item) => item.name.source_span(),
                        Item::Const(item) => item.declaration.name.source_span(),
                        Item::TypeAlias(item) => item.name.source_span(),
                        Item::Domain(item) => item.name.source_span(),
                        Item::Capability(item) => item.name.source_span(),
                        Item::Proposition(item) => item.name.source_span(),
                        Item::Measure(item) => syntax
                            .items
                            .identifier_path_members(item.name)
                            .first()
                            .map_or_else(source_text::SourceSpan::default, |id| id.source_span()),
                        Item::Package(item) => syntax
                            .items
                            .identifier_path_members(item.path)
                            .first()
                            .map_or_else(source_text::SourceSpan::default, |id| id.source_span()),
                        Item::Use(item) => item.span,
                    };
                    (index, anchor.source_id, anchor.span.start)
                })
                .collect();
            order.sort_unstable_by_key(|&(_, src, start)| (src.0, start));
            let mut ranges = vec![(source_text::SourceId(0), 0usize, 0usize); handles.len()];
            for pos in 0..order.len() {
                let (index, src, start) = order[pos];
                let end = order
                    .get(pos + 1)
                    .filter(|&&(_, next_src, _)| next_src == src)
                    .map_or(usize::MAX, |&(_, _, next_start)| next_start);
                ranges[index] = (src, start, end);
            }
            let kept: Vec<_> = handles
                .iter()
                .copied()
                .enumerate()
                .filter(|&(index, handle)| {
                    use syntax_trees::item::Item;
                    if matches!(syntax.root_item(handle), Item::Use(_)) {
                        return true;
                    }
                    if let Item::Machine(machine) = syntax.root_item(handle)
                        && activation_span == Some(machine.name.source_span().span)
                    {
                        return true;
                    }
                    let (src, start, end) = ranges[index];
                    !refused_spans.iter().any(|span| {
                        span.source_id == src && span.span.start >= start && span.span.end <= end
                    })
                })
                .map(|(_, handle)| handle)
                .collect();
            syntax.roots.items = kept;
            let retry_deferred = disabled_test_group_machine_items(
                &syntax,
                &source.parsed.files,
                &source.parsed.imports,
                &source.product,
                test_bindings,
            );
            resolved = timings.record_scope(stages::RESOLVE_SOURCE, |_| {
                syntax_trees_to_symbol_resolved_trees::resolve_to_side_table_with_imported_interfaces_and_deferred_bodies(
                    syntax_trees_to_symbol_resolved_trees::ResolutionRequest {
                        syntax,
                        sources: Some(Arc::clone(&source.parsed.files)),
                        top_level_bindings: source.parsed.imports.clone(),
                    },
                    imported_interfaces,
                    &retry_deferred,
                )
            });
        }
    }
    stats.record_syntax(&resolved.ast);
    stats.record_resolved_side_table(&resolved.side_table);
    if !resolved.is_ok() {
        return Err(crate::driver::side_table_pipeline::resolution_diagnostics(
            &resolved,
            Some(&source.parsed.files),
        ));
    }

    validate_side_table_declaration_scope(
        &resolved,
        &source.parsed.files,
        source.product.declaration_scope.as_deref(),
        source.product.policy.activation_scope,
    )?;

    let activation = match (activation, source.product.policy.activation) {
        (Some(symbol), _) => Some(symbol),
        (None, None) => None,
        (None, Some(retained)) => {
            let files = &source.parsed.files;
            // Acquisition can assign a package owner and reindex an anonymous
            // Build. Require the same capture and a unique selected owner.
            let expected_owner = source
                .product
                .policy
                .activation_owner
                .or(source.product.subject);
            let rejoined = files.rejoined_source_id(retained.source()).or_else(|| {
                let mut captures = files.selected_files().filter(|file| {
                    (file.package_identity == expected_owner
                        && file.continues_capture_of(retained.source()))
                        || (expected_owner.is_none()
                            && file.origin == source_admission::SourceOrigin::User
                            && (file.continues_capture_of(retained.source())
                                || retained.source().continues_capture_of(file)))
                });
                let candidate = captures.next()?;
                captures.next().is_none().then_some(candidate.source_id)
            });
            let Some(source_id) = rejoined else {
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

    let mut prepared_product = timings.record_scope(stages::ADMIT_POLICY, |_| {
        prepare_product_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &source.parsed.files,
            activation,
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
    stats.record_typed_side_table(&typed.typed);
    if !typed.is_ok() {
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
        return Err(diagnostics);
    }

    validate_side_table_typed_member_scope(
        &typed,
        &source.parsed.files,
        source.product.declaration_scope.as_deref(),
        source.product.policy.activation_scope,
    )?;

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
            let mut declaration_usage = declaration_usage;
            let mut review_declarations = review_declarations;
            let mut final_compiled = None;
            let last_index = cohort_targets.len() - 1;
            for (cohort_index, &cohort_target) in cohort_targets.iter().enumerate() {
                let compiled = compile_product_for_extent_target(
                    source,
                    activation,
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
            | syntax_trees::item::Item::Proposition(_)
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

    // The full Build roster has been admitted. Keep the same target set for
    // ABI publication and for checking supplies against the published declarations.
    if !fallback_targets.is_empty() {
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
            entry_specialization,
            &extra_root_symbols,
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
            if scope_roots.is_empty() && scope_entry_spec.is_none() {
                continue;
            }
            let demanded = collect_demanded_layout_storage_types_for_scope(
                &typed,
                &prepared_side_table,
                scope_entry_spec,
                &scope_roots,
                &scope.side_table_providers,
                &prepared_provider_selections,
                Some(scope.target.as_str()),
            );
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
    // A default can discharge layout preparation only when Stage 04 used
    // that exact binding and lowering attached it for the requested target.
    // Target-varying choices still need their own preparation pass.
    let mut prepared_defaults = Vec::new();
    for selection in &prepared_product.default_providers {
        if !extent_providers.iter().any(|binding| {
            binding.requirement_symbol_id == selection.subject.symbol.raw()
                && binding.provider_symbol_id == selection.provider.symbol.raw()
        }) {
            continue;
        }
        for attached in &prepared_provider_selections {
            if attached.trait_symbol_id == selection.subject.symbol.raw()
                && attached.conformance_symbol_id == selection.provider.symbol.raw()
                && selection
                    .target
                    .is_none_or(|target| target.canonical_name() == attached.target_name)
            {
                prepared_defaults.push(SideTableChosenDefaultLayout {
                    target: attached.target_name.clone(),
                    selection: selection.clone(),
                });
            }
        }
    }
    let provider_work = settle_compiled_product_provider_work(
        &prepared_product,
        &source.product,
        &prepared_defaults,
    );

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
        .map_err(|refusal| {
            vec![diagnostics::Diagnostic::error(format!(
                "side-table declaration-form lowering refused ({:?}) at {:?}: {}",
                refusal.reason, refusal.site, refusal.detail
            ))]
        })?;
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
    let (checked, accepted_advisories) = timings.record_scope(stages::JUDGE_SOURCE, |timings| {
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
    let advisories = timings.record_result(stages::ADVISORIES, || {
        Ok::<_, Vec<Diagnostic>>(accepted_advisories.get().to_vec())
    })?;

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
                "side-table portable publication seal failed: {error:?}"
            ))]
        })?;
        Ok::<_, Vec<Diagnostic>>(Arc::new(sealed))
    })?;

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

    let unsafe_services = summary.unsafe_services()?;
    stats.record_baseline(started.elapsed());
    let publication =
        judge_lowered_source::SourcePublication::from_side_table(accepted_advisories, stats);

    Ok(SideTableCompiledProduct {
        test_entries,
        reach_policy,
        prepared: prepared_product,
        exports,
        lowered_requirements,
        native_supplies,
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

fn complete_native_supplies(
    supplies: &[SideTableNativeBuildSupply],
    default_body_native_bindings: &[(
        prepared_typed_trees_to_lowered_program::side_table_lowering::BoundaryRequirement,
        String,
        source_text::SourceSpan,
    )],
    lowered_requirements: &[LoweredRequirement],
    registrar_callback_spans: &[(
        semantic_vocabulary::BoundaryMachineId,
        u32,
        source_text::SourceSpan,
    )],
    summary: &checked_program_to_psi::AcceptedTerminalSummary,
    formations: &[crate::declaration_selection::NativeBindingFormation],
) -> Result<Vec<CompletedNativeSupply>, Vec<Diagnostic>> {
    use native_binding_declarations::AppliedRequirementOperand;
    for (requirement, identity, source_span) in default_body_native_bindings {
        if lowered_requirements
            .iter()
            .any(|row| row.requirement == *requirement)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "native binding for `{identity}` cannot target a machine default or native-callback requirement",
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(*source_span),
            ]);
        }
    }
    supplies
        .iter()
        .map(|supply| {
            let mut boundaries = Vec::new();
            let mut checked_commitment = None;
            for row in lowered_requirements
                .iter()
                .filter(|row| row.requirement == supply.selection.resolved.requirement)
            {
                if !supply.selection.resolved.applied_operands.is_empty() {
                    let module = summary.module();
                    let matches_operands = supply
                        .selection
                        .resolved
                        .applied_operands
                        .iter()
                        .enumerate()
                        .all(|(index, operand)| match operand {
                            AppliedRequirementOperand::Const(expected_atom) => module
                                .boundary_machine(row.boundary)
                                .and_then(|header| header.declaration.as_ref())
                                .and_then(|declaration| declaration.method_arguments.get(index))
                                .is_some_and(|argument| match argument {
                                    terminal_psi::ClosedReachArgument::Const(id) => {
                                        let bare = expected_atom
                                            .strip_prefix("index-expression(")
                                            .and_then(|rest| rest.strip_suffix(')'))
                                            .unwrap_or(expected_atom.as_str());
                                        module.identities.text(*id).is_some_and(|text| {
                                            text == expected_atom.as_str() || text == bare
                                        })
                                    }
                                    terminal_psi::ClosedReachArgument::Type(_)
                                    | terminal_psi::ClosedReachArgument::Proposition(_)
                                    | terminal_psi::ClosedReachArgument::Machine { .. }
                                    | terminal_psi::ClosedReachArgument::Conformance { .. } => {
                                        false
                                    }
                                }),
                            AppliedRequirementOperand::Callback(expected_span) => {
                                u32::try_from(index).ok().is_some_and(|ordinal| {
                                    registrar_callback_spans.iter().any(
                                        |&(boundary, cb_ordinal, span)| {
                                            boundary == row.boundary
                                                && cb_ordinal == ordinal
                                                && span == *expected_span
                                        },
                                    )
                                })
                            }
                        });
                    if !matches_operands {
                        continue;
                    }
                }
                let commitment = summary
                    .module()
                    .boundary_machine(row.boundary)
                    .and_then(|header| header.declaration.as_ref())
                    .map(|declaration| declaration.service_declaration)
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error("missing checked native declaration")
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                        ]
                    })?;
                if let Some(existing) = checked_commitment
                    && existing != commitment
                {
                    return Err(vec![
                        Diagnostic::error(
                            "Build native binding has competing exact boundary occurrences",
                        )
                        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                    ]);
                }
                if !boundaries.contains(&row.boundary) {
                    boundaries.push(row.boundary);
                }
                checked_commitment = Some(commitment);
            }
            if checked_commitment.is_none()
                && supply.selection.resolved.is_generic
                && let Some(requirement_identity) = supply
                    .selection
                    .resolved
                    .service
                    .identity(supply.selection.resolved.requirement)
            {
                for schema in &summary.module().interfaces.service_schemas {
                    let surface = &schema.surface;
                    if surface.methods.iter().any(|method| {
                        surface.identity_text(method.requirement_identity) == requirement_identity
                    }) {
                        let commitment = surface.declaration_commitment();
                        if let Some(existing) = checked_commitment
                            && existing != commitment
                        {
                            return Err(vec![
                                Diagnostic::error(
                                    "Build native binding has competing exact service declarations",
                                )
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                                .with_source_span(supply.selection.source_span),
                            ]);
                        }
                        checked_commitment = Some(commitment);
                    }
                }
            }
            let selection =
                native_supply_selection(&supply.selection, formations, checked_commitment)
                    .map_err(|reason| {
                        vec![
                            Diagnostic::error(reason)
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                                .with_source_span(supply.selection.source_span),
                        ]
                    })?;
            Ok(CompletedNativeSupply {
                boundaries,
                supply: provider_choice_inputs::NativeBuildSupply {
                    selection,
                    evaluation: Arc::clone(&supply.evaluation),
                },
            })
        })
        .collect()
}

fn materialize_target_native_bindings(
    module: &terminal_psi::TerminalModule,
    native_supplies: &[CompletedNativeSupply],
    target: &str,
) -> Result<Vec<build_model::receipts::NativeBindingMaterialization>, Vec<Diagnostic>> {
    let mut bindings = Vec::new();
    let mut emitted_boundaries: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        build_model::receipts::NativeBindingMaterialization,
    )> = Vec::new();
    for row in native_supplies
        .iter()
        .filter(|row| row.supply.selection.target.canonical_name() == target)
    {
        for &boundary in &row.boundaries {
            let label = module
                .boundary_machine(boundary)
                .and_then(|header| module.identities.text(header.identity))
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error("missing checked native requirement identity")
                            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                    ]
                })?;
            let mut binding = row.supply.materialization();
            binding.requirement_identity = label.to_owned();
            if let Some((_, previous)) = emitted_boundaries
                .iter()
                .find(|(existing, _)| *existing == boundary)
                && previous.target == binding.target
                && previous.locator == binding.locator
            {
                continue;
            }
            bindings.push(binding.clone());
            emitted_boundaries.push((boundary, binding));
        }
    }
    Ok(bindings)
}

pub(crate) struct CompletedNativeSupply {
    pub(crate) supply: provider_choice_inputs::NativeBuildSupply,
    boundaries: Vec<semantic_vocabulary::BoundaryMachineId>,
}

pub(crate) struct CompletedProductSource {
    lowered_requirements: Vec<LoweredRequirement>,
    pub grants: Vec<symbols::root_grants::AuthoredRootGrant>,
    pub declarations: crate::compile_product::declarations::AdmittedProductDeclarations,
    #[cfg(test)]
    pub(crate) terminal_publication: Arc<judge_lowered_source::SourcePublication>,
    pub(crate) explicit_providers: Vec<provider_choice_inputs::ProviderSelection>,
    pub(crate) native_supplies: Vec<CompletedNativeSupply>,
    pub(crate) supplied_providers: Vec<(Option<String>, crate::SuppliedProviderDeclaration)>,
    pub(crate) runtime_declarations: crate::RuntimePermissionDeclarations,
    pub(crate) exclusions: Vec<build_model::behavior_exclusions::PublishedBehaviorExclusion>,
    pub(crate) deployments: Vec<String>,
    pub(crate) numeric_supports: Vec<language_core::float_operations::NumericTargetCapabilities>,
    pub(crate) reach_policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    pub(crate) unsafe_services: semantic_vocabulary::dependency_reach::UnsafeServices,
    pub(crate) review_package: bool,
    pub(crate) requires_dependency_check: bool,
    pub(crate) side_table_explicit_providers: Vec<SideTableProviderSelection>,
    exports: Vec<LoweredExport>,
    pub(crate) summary: Option<Arc<checked_program_to_psi::AcceptedTerminalSummary>>,
}

fn native_supply_selection(
    selection: &SideTableNativeBindingSelection,
    formations: &[crate::declaration_selection::NativeBindingFormation],
    checked_commitment: Option<[u8; 32]>,
) -> Result<provider_choice_inputs::NativeBindingSelection, String> {
    use native_binding_declarations::NativeBindingOrigin;
    let supplier_package = selection
        .supplier_package
        .ok_or("native binding lost its supplying package")?;
    let service_declaration = selection.resolved.service.commitment();
    if checked_commitment.is_some_and(|commitment| commitment != service_declaration) {
        return Err(format!(
            "checked native service commitment changed for {} on {}",
            selection.resolved.identity(),
            selection.target.canonical_name()
        ));
    }
    let (source, requirement_identity) = match &selection.origin {
        NativeBindingOrigin::Captured {
            source,
            requirement_identity,
            service_declaration: commitment,
        } => {
            if *commitment != service_declaration {
                return Err("captured native service commitment changed".into());
            }
            (source.clone(), requirement_identity.clone())
        }
        NativeBindingOrigin::Local { request, author } => {
            let mut matching = formations
                .iter()
                .filter(|formation| formation.author == *author && formation.request == *request);
            let (Some(formation), None) = (matching.next(), matching.next()) else {
                return Err("native binding needs one exact Build formation".into());
            };
            if checked_commitment.is_none() {
                return Err("native binding needs one checked service declaration".into());
            }
            (
                formation.seal(supplier_package)?,
                selection.resolved.identity().to_owned(),
            )
        }
    };
    if source.producer.package != supplier_package
        || source.source_occurrence_digest == [0; 32]
        || service_declaration == [0; 32]
        || requirement_identity.is_empty()
        || source.producer.callable_identity.is_empty()
        || source.producer.declaration_path.is_empty()
    {
        return Err(
            "native binding lost its checked declaration or Build source occurrence".into(),
        );
    }
    let subject = symbols::SymbolHandle::from_parts(selection.resolved.requirement.owner.raw(), 1);
    let requirement = symbols::SymbolHandle::from_parts(selection.resolved.member.raw(), 1);
    Ok(provider_choice_inputs::NativeBindingSelection {
        application: None,
        subject,
        requirement,
        requirement_identity,
        service_declaration,
        target: selection.target,
        locator: selection.locator.clone(),
        producer: source.producer,
        source_occurrence_digest: source.source_occurrence_digest,
        supplier_package,
        source_span: selection.source_span,
    })
}

pub(super) fn collect_user_providers(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    review_all: bool,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    provider_conformance_symbols: &mut Vec<(u32, bool)>,
    prepared_provider_selections: &mut Vec<
        prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection,
    >,
) -> Result<(), Vec<Diagnostic>> {
    use prepared_typed_trees_to_lowered_program::side_table_lowering::{
        DeclaredBoundaryMethod, PreparedProviderSelection,
    };
    // Unselected monomorphic boundary-trait conformances in user product sources
    // must still be statically checked against their requirement contracts in Stage 06.
    for &handle in typed.ast.root_item_handles() {
        let syntax_trees::item::Item::Conformance(conformance) = typed.ast.root_item(handle) else {
            continue;
        };
        if !conformance.type_parameters.is_empty() {
            continue;
        }
        let source_id = conformance.trait_name.source_span().source_id;
        let is_user_product = files
            .get(source_id)
            .is_some_and(|file| is_subject_root_file(file, subject, review_all));
        if !is_user_product {
            continue;
        }
        let Some(conf_sym) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
            continue;
        };
        if provider_conformance_symbols
            .iter()
            .any(|&(symbol, _)| symbol == conf_sym.raw())
        {
            continue;
        }
        let Some(trait_sym) = typed.resolved.conformance_trait(conf_sym) else {
            continue;
        };
        let Some(trait_def) = typed
            .ast
            .root_item_handles()
            .iter()
            .find_map(|&item_handle| {
                if typed.resolved.item_symbol(&typed.dense_index, item_handle) != Some(trait_sym) {
                    return None;
                }
                let syntax_trees::item::Item::Trait(trait_def) = typed.ast.root_item(item_handle)
                else {
                    return None;
                };
                trait_def.is_boundary.then_some(trait_def)
            })
        else {
            continue;
        };
        let methods = DeclaredBoundaryMethod::for_trait_with_parents(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            trait_sym,
            trait_def,
        )
        .map_err(|reason| vec![Diagnostic::error(reason)])?;
        if methods.is_empty() {
            continue;
        }
        let schema_name = trait_def.name.as_str(&typed.ast).to_owned();
        let provider_name = conformance
            .alias
            .as_ref()
            .map(|alias| alias.as_str(&typed.ast))
            .unwrap_or(conformance.trait_name.as_str(&typed.ast))
            .to_owned();
        let package = files
            .get(source_id)
            .and_then(|file| file.package_identity)
            .or(subject);
        let custody = match package {
            Some(pkg) => semantic_vocabulary::compiler_evaluation::DeclarationCustody::Package(pkg),
            None => semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
        };
        provider_conformance_symbols.push((conf_sym.raw(), true));
        prepared_provider_selections.push(PreparedProviderSelection {
            composition_mode: semantic_vocabulary::source_selections::CompositionMode::Fused,
            target_name: String::new(),
            schema_name,
            schema_application: None,
            trait_symbol_id: trait_sym.raw(),
            provider_name,
            provider_application: None,
            conformance_symbol_id: conf_sym.raw(),
            subject_type_args: Vec::new(),
            subject_type_arg_domains: Vec::new(),
            provider_type_args: Vec::new(),
            provider_type_arg_refs: Vec::new(),
            package,
            custody,
            selected: false,
            trait_is_toolchain: false,
            exported: false,
            methods,
            member_overrides: Vec::new(),
        });
    }
    Ok(())
}

fn side_table_provider_to_selection(
    selection: &SideTableProviderSelection,
    activation: Option<&source_admission::RetainedDeclaration>,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Option<provider_choice_inputs::ProviderSelection> {
    let activation = activation?;
    let origin =
        source_declarations::declaration_selection::BuildSelectionOrigin::from_retained_parts(
            activation.clone(),
            activation.clone(),
            activation.span(),
            None,
        )
        .ok()?;
    Some(provider_choice_inputs::ProviderSelection {
        target: selection.target,
        subject: provider_choice_inputs::ProviderSelectionSubject::BoundaryTrait(
            provider_choice_inputs::ProviderSelectionIdentity {
                symbol: symbols::SymbolHandle::from_parts(selection.subject.symbol.raw(), 1),
                application: provider_choice_inputs::ProviderApplicationId::default(),
                applied: false,
                application_identity: None,
                package,
                canonical_path: selection.subject.path.clone(),
                authored_path: selection.subject.path.clone(),
            },
        ),
        provider_type: provider_choice_inputs::ProviderSelectionIdentity {
            symbol: symbols::SymbolHandle::from_parts(selection.provider.symbol.raw(), 1),
            application: provider_choice_inputs::ProviderApplicationId::default(),
            applied: false,
            application_identity: None,
            package,
            canonical_path: selection.provider.path.clone(),
            authored_path: selection.provider.path.clone(),
        },
        record_constants: Vec::new(),
        composition_mode: selection.composition_mode,
        origin,
    })
}

fn collect_supplied_provider_declarations(
    explicit: &[SideTableProviderSelection],
    defaults: &[SideTableProviderSelection],
) -> Vec<(Option<String>, crate::SuppliedProviderDeclaration)> {
    let mut rows = Vec::with_capacity(explicit.len() + defaults.len());
    for selection in explicit.iter().chain(defaults.iter()) {
        let target = selection
            .target
            .map(|target| target.canonical_name().to_owned());
        let declaration = crate::SuppliedProviderDeclaration {
            slot: symbols::SymbolHandle::from_parts(selection.subject.symbol.raw(), 1),
            slot_application: None,
            provider: symbols::SymbolHandle::from_parts(selection.provider.symbol.raw(), 1),
            provider_application: None,
        };
        if !rows.iter().any(|(existing_target, existing_decl)| {
            existing_target == &target && existing_decl == &declaration
        }) {
            rows.push((target, declaration));
        }
    }
    rows
}

fn collect_demanded_layout_storage_types_for_scope(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    prepared: &prepared_source::side_table::PreparedSideTable,
    entry_specialization: Option<prepared_source::side_table::SpecId>,
    root_symbols: &[u32],
    scope_providers: &[SideTableProviderSelection],
    prepared_provider_selections: &[prepared_typed_trees_to_lowered_program::side_table_lowering::PreparedProviderSelection],
    scope_target: Option<&str>,
) -> Vec<crate::compile_time_invocations::DemandedLayoutStorage> {
    use crate::compile_time_invocations::DemandedLayoutStorage;
    use prepared_source::side_table::{PreparedCallTarget, SpecId};
    use syntax_trees::expression::{ExpressionHandle, ExpressionNode};
    use syntax_trees::item::{ConformanceMember, DataMember, Item, Machine};
    use syntax_trees::statement::{StatementHandle, StatementNode};
    use typed_trees::side_table::{TypeId, TypeKind};

    if typed.resolved.layout_storage_symbols.is_empty() {
        return Vec::new();
    }

    let spec_count = prepared.specs.len();
    let mut visited_specs = vec![false; spec_count];
    let mut spec_worklist: Vec<SpecId> = Vec::new();
    let mut visited_types = vec![false; typed.typed.type_pool.rows.len()];
    let mut type_worklist: Vec<TypeId> = Vec::new();
    let mut visited_data_symbols: Vec<u32> = Vec::new();
    let mut visited_symbols: Vec<u32> = Vec::new();
    let mut symbol_worklist: Vec<u32> = Vec::new();
    let mut demanded: Vec<DemandedLayoutStorage> = Vec::new();

    let enqueue_spec = |spec_id: SpecId, visited: &mut [bool], queue: &mut Vec<SpecId>| {
        let index = spec_id.raw().saturating_sub(1) as usize;
        if index < visited.len() && !visited[index] {
            visited[index] = true;
            queue.push(spec_id);
        }
    };
    let enqueue_type = |type_id: TypeId, visited: &mut [bool], queue: &mut Vec<TypeId>| {
        let index = type_id.raw().saturating_sub(1) as usize;
        if index < visited.len() && !visited[index] {
            visited[index] = true;
            queue.push(type_id);
        }
    };
    let enqueue_symbol = |symbol_raw: u32,
                          visited_syms: &mut Vec<u32>,
                          sym_queue: &mut Vec<u32>,
                          visited_specs: &mut [bool],
                          spec_worklist: &mut Vec<SpecId>| {
        if symbol_raw == 0 || visited_syms.contains(&symbol_raw) {
            return;
        }
        visited_syms.push(symbol_raw);
        sym_queue.push(symbol_raw);
        for (slot_index, spec) in prepared.specs.iter().enumerate() {
            if spec.declaration_symbol_id == symbol_raw {
                enqueue_spec(
                    SpecId::from_zero_based(slot_index),
                    visited_specs,
                    spec_worklist,
                );
            }
        }
    };

    // Resolve `(owner_trait_raw, method_name)` for both `boundary trait` members
    // (`resolved.boundary_members`) and ordinary trait methods (`resolved.trait_members`).
    let resolve_trait_member = |member_sym_raw: u32| -> Option<(u32, &str)> {
        for &item_handle in typed.ast.root_item_handles() {
            let Item::Trait(trait_def) = typed.ast.root_item(item_handle) else {
                continue;
            };
            let Some(owner_sym) = typed.resolved.item_symbol(&typed.dense_index, item_handle)
            else {
                continue;
            };
            for &sig_handle in typed.ast.items.state_signatures(trait_def.machines) {
                if typed
                    .resolved
                    .boundary_member(sig_handle)
                    .map(|sym| sym.raw())
                    == Some(member_sym_raw)
                {
                    return Some((
                        owner_sym.raw(),
                        typed
                            .ast
                            .items
                            .state_signature(sig_handle)
                            .name
                            .as_str(&typed.ast),
                    ));
                }
            }
        }
        let sym = symbol_resolved_trees::side_table::SymbolId::new(member_sym_raw)?;
        let (owner_sym, sig_index) = typed.resolved.trait_method(sym)?;
        for &item_handle in typed.ast.root_item_handles() {
            let Item::Trait(trait_def) = typed.ast.root_item(item_handle) else {
                continue;
            };
            if typed.resolved.item_symbol(&typed.dense_index, item_handle) != Some(owner_sym) {
                continue;
            }
            let sig_handle = *typed
                .ast
                .items
                .state_signatures(trait_def.machines)
                .get(sig_index as usize)?;
            return Some((
                owner_sym.raw(),
                typed
                    .ast
                    .items
                    .state_signature(sig_handle)
                    .name
                    .as_str(&typed.ast),
            ));
        }
        None
    };

    // Resolve active provider conformance symbols for a trait or trait-member symbol in this scope.
    let provider_conformances_for_symbol = |symbol_raw: u32| -> Vec<u32> {
        let owner_trait_raw = resolve_trait_member(symbol_raw).map(|(owner, _)| owner);
        let mut conformances = Vec::new();
        for choice in scope_providers {
            let subject_raw = choice.subject.symbol.raw();
            if subject_raw == symbol_raw || Some(subject_raw) == owner_trait_raw {
                let conf_raw = choice.provider.symbol.raw();
                if conf_raw != 0 && !conformances.contains(&conf_raw) {
                    conformances.push(conf_raw);
                }
            }
        }
        if conformances.is_empty() {
            for selection in prepared_provider_selections {
                if !selection.selected {
                    continue;
                }
                if let Some(target_name) = scope_target
                    && !selection.target_name.is_empty()
                    && selection.target_name != target_name
                {
                    continue;
                }
                if selection.trait_symbol_id == symbol_raw
                    || Some(selection.trait_symbol_id) == owner_trait_raw
                {
                    let conf_raw = selection.conformance_symbol_id;
                    if conf_raw != 0 && !conformances.contains(&conf_raw) {
                        conformances.push(conf_raw);
                    }
                }
            }
        }
        conformances
    };

    let extract_call_const_u64_args =
        |call: &syntax_trees::expression::TableCallExpression| -> Vec<(usize, u64)> {
            let static_args: &[syntax_trees::expression::StaticMachineArgument] =
                if !call.machine_arguments.is_empty() {
                    &call.machine_arguments
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } = typed.ast.expressions.expression(call.callee)
                {
                    &app.arguments
                } else {
                    &[]
                };
            let mut const_args = Vec::new();
            for (idx, arg) in static_args.iter().enumerate() {
                if let Some(lit) = &arg.const_literal {
                    if let Some(val) = lit.value_u64() {
                        const_args.push((idx, val));
                    }
                } else if arg.type_reference.is_valid()
                    && let syntax_trees::types::TypeReferenceNode::ConstExpression(expr_handle) =
                        *typed.ast.type_references.type_reference(arg.type_reference)
                {
                    if let ExpressionNode::Integer(lit) =
                        typed.ast.expressions.expression(expr_handle)
                    {
                        if let Some(val) = lit.value_u64() {
                            const_args.push((idx, val));
                        }
                    } else if let Some(slot) = typed.dense_index.expression_slot(expr_handle)
                        && let Some(prepared_source::side_table::PreparedConstValue::Uint(val)) =
                            prepared.expression_const_value(slot)
                    {
                        const_args.push((idx, val));
                    }
                }
            }
            const_args
        };

    let collect_machine_const_override_layouts =
        |machine: &Machine,
         const_args: &[(usize, u64)],
         demanded: &mut Vec<DemandedLayoutStorage>| {
            let member_tparams = typed.ast.items.type_parameters(machine.type_parameters);
            let mut param_sym_to_val: Vec<(u32, u64)> = Vec::new();
            for &(arg_idx, val) in const_args {
                if let Some(tp) = member_tparams.get(arg_idx)
                    && let Some(tp_sym) = typed.resolved.parameter_symbol(tp.name.source_span())
                {
                    param_sym_to_val.push((tp_sym.raw(), val));
                }
            }
            let mut inspect_ty = |ty: TypeId| {
                let Some(row) = typed.typed.type_pool.row(ty) else {
                    return;
                };
                if row.kind != TypeKind::GenericInstance
                    || !typed
                        .resolved
                        .layout_storage_symbols
                        .iter()
                        .any(|sym| sym.raw() == row.data_first)
                {
                    return;
                }
                let &[_, policy_raw] = typed
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                else {
                    return;
                };
                let Some(policy_ty) = TypeId::new(policy_raw) else {
                    return;
                };
                let Some(policy_row) = typed.typed.type_pool.row(policy_ty) else {
                    return;
                };
                if policy_row.kind != TypeKind::GenericInstance {
                    return;
                }
                let policy_args = typed
                    .typed
                    .type_pool
                    .arguments_slice(policy_row.data_second, policy_row.data_third);
                let mut overrides = Vec::new();
                for (p_idx, &p_raw) in policy_args.iter().enumerate() {
                    if let Some(p_ty) = TypeId::new(p_raw)
                        && let Some(p_row) = typed.typed.type_pool.row(p_ty)
                        && matches!(p_row.kind, TypeKind::GenericParam | TypeKind::Data)
                    {
                        if let Some(&(_, val)) = param_sym_to_val
                            .iter()
                            .find(|&&(sym_raw, _)| sym_raw == p_row.data_first)
                        {
                            overrides.push((p_idx, val));
                        } else if p_row.kind == TypeKind::GenericParam
                            && let Some(&(_, val)) = const_args
                                .iter()
                                .find(|&&(arg_idx, _)| arg_idx == p_row.data_second as usize)
                        {
                            overrides.push((p_idx, val));
                        }
                    }
                }
                if !overrides.is_empty() {
                    let item = DemandedLayoutStorage {
                        layout_type_id: ty,
                        policy_const_overrides: overrides,
                    };
                    if !demanded.contains(&item) {
                        demanded.push(item);
                    }
                }
            };
            for &state_handle in typed.ast.items.state_handles(machine.states) {
                let state = typed.ast.items.state(state_handle);
                for &param_handle in typed.ast.items.state_parameters(state.parameters) {
                    let param = typed.ast.items.state_parameter(param_handle);
                    if let Some(slot) = typed.dense_index.type_reference_slot(param.type_reference)
                        && let Some(ty) = typed.typed.type_reference_type(slot)
                    {
                        inspect_ty(ty);
                    }
                }
                if state.return_type.is_valid()
                    && let Some(slot) = typed.dense_index.type_reference_slot(state.return_type)
                    && let Some(ty) = typed.typed.type_reference_type(slot)
                {
                    inspect_ty(ty);
                }
                for &stmt_handle in typed.ast.items.statements(state.statements) {
                    if let StatementNode::LocalData(local) =
                        typed.ast.statements.statement(stmt_handle)
                        && local.type_reference.is_valid()
                        && let Some(slot) =
                            typed.dense_index.type_reference_slot(local.type_reference)
                        && let Some(ty) = typed.typed.type_reference_type(slot)
                    {
                        inspect_ty(ty);
                    }
                }
            }
        };

    let collect_generic_provider_call_layouts =
        |expr_handle: ExpressionHandle, demanded: &mut Vec<DemandedLayoutStorage>| {
            let ExpressionNode::Call(call) = typed.ast.expressions.expression(expr_handle) else {
                return;
            };

            let const_args = extract_call_const_u64_args(call);
            if const_args.is_empty() {
                return;
            }
            let Some(callee_sym) = typed
                .resolved
                .expression_symbol(&typed.dense_index, expr_handle)
                .or_else(|| {
                    call.callee
                        .is_valid()
                        .then(|| {
                            typed
                                .resolved
                                .expression_symbol(&typed.dense_index, call.callee)
                        })
                        .flatten()
                })
            else {
                return;
            };
            let callee_sym_raw = callee_sym.raw();
            if let Some((_, method_name)) = resolve_trait_member(callee_sym_raw) {
                for conf_raw in provider_conformances_for_symbol(callee_sym_raw) {
                    for &item_handle in typed.ast.root_item_handles() {
                        let Item::Conformance(conformance) = typed.ast.root_item(item_handle)
                        else {
                            continue;
                        };
                        if typed
                            .resolved
                            .item_symbol(&typed.dense_index, item_handle)
                            .map(|sym| sym.raw())
                            != Some(conf_raw)
                        {
                            continue;
                        }
                        for member in typed.ast.items.conformance_members(conformance.members) {
                            let (ConformanceMember::Machine(machine)
                            | ConformanceMember::TraitDefault { machine, .. }
                            | ConformanceMember::Synthesized(machine)) = member
                            else {
                                continue;
                            };
                            if machine.name.as_str(&typed.ast) == method_name {
                                collect_machine_const_override_layouts(
                                    machine,
                                    &const_args,
                                    demanded,
                                );
                            }
                        }
                    }
                }
            } else {
                // Direct call to a generic machine or conformance member.
                for &item_handle in typed.ast.root_item_handles() {
                    match typed.ast.root_item(item_handle) {
                        Item::Machine(machine)
                            if typed
                                .resolved
                                .item_symbol(&typed.dense_index, item_handle)
                                .map(|sym| sym.raw())
                                == Some(callee_sym_raw) =>
                        {
                            collect_machine_const_override_layouts(machine, &const_args, demanded);
                            break;
                        }
                        Item::Conformance(conformance) => {
                            let Some(conf_sym) = typed
                                .resolved
                                .item_symbol(&typed.dense_index, item_handle)
                                .map(|sym| sym.raw())
                            else {
                                continue;
                            };
                            for (ordinal, member) in typed
                                .ast
                                .items
                                .conformance_members(conformance.members)
                                .iter()
                                .enumerate()
                            {
                                if typed
                                    .resolved
                                    .conformance_member_symbol(conf_sym, ordinal)
                                    .map(|sym| sym.raw())
                                    == Some(callee_sym_raw)
                                    && let ConformanceMember::Machine(machine)
                                    | ConformanceMember::TraitDefault { machine, .. }
                                    | ConformanceMember::Synthesized(machine) = member
                                {
                                    collect_machine_const_override_layouts(
                                        machine,
                                        &const_args,
                                        demanded,
                                    );
                                    break;
                                }
                            }
                        }
                        Item::Use(_)
                        | Item::Measure(_)
                        | Item::Package(_)
                        | Item::Proposition(_)
                        | Item::Data(_)
                        | Item::TypeAlias(_)
                        | Item::Const(_)
                        | Item::Trait(_)
                        | Item::Domain(_)
                        | Item::Capability(_)
                        | Item::Machine(_) => {}
                    }
                }
            }
        };

    // Walk all AST statements & expressions of a reachable machine so monomorphic
    // machines (whose PreparedSideTable specs have `body_expression_count == 0`)
    // and alternate-target provider defaults still contribute their full layout demand.
    let visit_machine_ast =
        |machine: &Machine,
         visited_syms: &mut Vec<u32>,
         sym_queue: &mut Vec<u32>,
         visited_specs: &mut [bool],
         spec_worklist: &mut Vec<SpecId>,
         visited_types: &mut [bool],
         type_worklist: &mut Vec<TypeId>,
         demanded: &mut Vec<DemandedLayoutStorage>| {
            let mut machine_stack: Vec<&Machine> = vec![machine];
            let mut stmt_stack: Vec<StatementHandle> = Vec::new();
            let mut expr_stack: Vec<ExpressionHandle> = Vec::new();

            while let Some(cur_machine) = machine_stack.pop() {
                for &state_handle in typed.ast.items.state_handles(cur_machine.states) {
                    let state = typed.ast.items.state(state_handle);
                    for &param_handle in typed.ast.items.state_parameters(state.parameters) {
                        let param = typed.ast.items.state_parameter(param_handle);
                        if let Some(slot) =
                            typed.dense_index.type_reference_slot(param.type_reference)
                            && let Some(ty) = typed.typed.type_reference_type(slot)
                        {
                            enqueue_type(ty, visited_types, type_worklist);
                        }
                    }
                    if state.return_type.is_valid()
                        && let Some(slot) = typed.dense_index.type_reference_slot(state.return_type)
                        && let Some(ty) = typed.typed.type_reference_type(slot)
                    {
                        enqueue_type(ty, visited_types, type_worklist);
                    }
                    for &stmt_handle in typed.ast.items.statements(state.statements) {
                        stmt_stack.push(stmt_handle);
                    }
                }
                for nested_handle in cur_machine.nested_machines.handles() {
                    if let Item::Machine(nested) = typed.ast.items.item(nested_handle) {
                        machine_stack.push(nested);
                    }
                }
            }

            while !stmt_stack.is_empty() || !expr_stack.is_empty() {
                while let Some(stmt_handle) = stmt_stack.pop() {
                    match typed.ast.statements.statement(stmt_handle) {
                        StatementNode::LocalData(local) => {
                            if local.type_reference.is_valid()
                                && let Some(slot) =
                                    typed.dense_index.type_reference_slot(local.type_reference)
                                && let Some(ty) = typed.typed.type_reference_type(slot)
                            {
                                enqueue_type(ty, visited_types, type_worklist);
                            }
                            if local.initial_value.is_valid() {
                                expr_stack.push(local.initial_value);
                            }
                        }
                        StatementNode::Assignment(assign) => {
                            if assign.target.is_valid() {
                                expr_stack.push(assign.target);
                            }
                            if assign.value.is_valid() {
                                expr_stack.push(assign.value);
                            }
                        }
                        StatementNode::Call(call_stmt) => {
                            if call_stmt.expression.is_valid() {
                                expr_stack.push(call_stmt.expression);
                            }
                        }
                        StatementNode::Expression(expr) => {
                            if expr.is_valid() {
                                expr_stack.push(*expr);
                            }
                        }
                        StatementNode::ProofOutputBindingStatement(binding) => {
                            if binding.call.is_valid() {
                                expr_stack.push(binding.call);
                            }
                        }
                        StatementNode::Dispatch(dispatch_handle) => {
                            let dispatch = typed.ast.statements.dispatch(*dispatch_handle);
                            dispatch.visit_operands(&typed.ast, |expr| {
                                if expr.is_valid() {
                                    expr_stack.push(expr);
                                }
                            });
                        }
                        StatementNode::Transition(transition) => {
                            for pat in typed
                                .ast
                                .statements
                                .transition_patterns(transition.patterns)
                            {
                                if pat.subject.is_valid() {
                                    expr_stack.push(pat.subject);
                                }
                            }
                            if let syntax_trees::statement::TransitionGuardNode::When(guard) =
                                transition.guard
                                && guard.is_valid()
                            {
                                expr_stack.push(guard);
                            }
                            if let Some(expr) = typed
                                .ast
                                .statements
                                .transition_target(transition.target)
                                .expression()
                                && expr.is_valid()
                            {
                                expr_stack.push(expr);
                            }
                        }
                        StatementNode::Assembly(_)
                        | StatementNode::RootBinding(_)
                        | StatementNode::AssemblyFact(_)
                        | StatementNode::AuthoredAssembly(_) => {}
                    }
                }
                while let Some(expr_handle) = expr_stack.pop() {
                    if !expr_handle.is_valid() {
                        continue;
                    }
                    if let Some(expr_slot) = typed.dense_index.expression_slot(expr_handle) {
                        if let Some(ty) = typed.typed.expression_type(expr_slot) {
                            enqueue_type(ty, visited_types, type_worklist);
                        }
                        if let Some(sym_raw) =
                            typed.resolved.expr_syms.get_raw_slot(expr_slot as usize)
                        {
                            enqueue_symbol(
                                sym_raw,
                                visited_syms,
                                sym_queue,
                                visited_specs,
                                spec_worklist,
                            );
                            for conf_raw in provider_conformances_for_symbol(sym_raw) {
                                enqueue_symbol(
                                    conf_raw,
                                    visited_syms,
                                    sym_queue,
                                    visited_specs,
                                    spec_worklist,
                                );
                            }
                        }
                    }
                    match typed.ast.expressions.expression(expr_handle) {
                        ExpressionNode::Call(call) => {
                            collect_generic_provider_call_layouts(expr_handle, demanded);
                            if call.callee.is_valid() {
                                expr_stack.push(call.callee);
                            }
                            if call.receiver.is_valid() {
                                expr_stack.push(call.receiver);
                            }
                            for &arg in typed.ast.expressions.expression_handles(call.arguments) {
                                expr_stack.push(arg);
                            }
                        }
                        ExpressionNode::Block(block) => {
                            for &stmt in typed.ast.statements.block_statements(block.statements) {
                                stmt_stack.push(stmt);
                            }
                            if block.tail.is_valid() {
                                expr_stack.push(block.tail);
                            }
                        }
                        ExpressionNode::Match(match_expr) => {
                            for &cap_handle in typed
                                .ast
                                .expressions
                                .match_capture_handles(match_expr.subjects)
                            {
                                let cap = typed.ast.expressions.match_subject(cap_handle);
                                if cap.subject.is_valid() {
                                    expr_stack.push(cap.subject);
                                }
                            }
                            for arm in typed.ast.expressions.match_arms(match_expr.arms) {
                                if arm.guard.is_valid() {
                                    expr_stack.push(arm.guard);
                                }
                                if arm.value.is_valid() {
                                    expr_stack.push(arm.value);
                                }
                            }
                        }
                        ExpressionNode::Binary(bin) => {
                            expr_stack.push(bin.left);
                            expr_stack.push(bin.right);
                        }
                        ExpressionNode::Unary(un) => expr_stack.push(un.operand),
                        ExpressionNode::Cast(cast) => {
                            expr_stack.push(cast.value);
                            if cast.target_type.is_valid()
                                && let Some(slot) =
                                    typed.dense_index.type_reference_slot(cast.target_type)
                                && let Some(ty) = typed.typed.type_reference_type(slot)
                            {
                                enqueue_type(ty, visited_types, type_worklist);
                            }
                        }
                        ExpressionNode::Indexed(idx) => {
                            expr_stack.push(idx.collection);
                            expr_stack.push(idx.index);
                        }
                        ExpressionNode::Member(mem) => expr_stack.push(mem.receiver),
                        ExpressionNode::Borrow(borrow) => expr_stack.push(borrow.target),
                        ExpressionNode::ArrayLiteral(span) => {
                            for &elem in typed.ast.expressions.expression_handles(*span) {
                                expr_stack.push(elem);
                            }
                        }
                        ExpressionNode::StructLiteral(lit) => {
                            for field in typed.ast.expressions.struct_fields(lit.fields) {
                                expr_stack.push(field.value);
                            }
                        }
                        ExpressionNode::Range(range) => {
                            expr_stack.push(range.start);
                            expr_stack.push(range.end);
                        }
                        ExpressionNode::Membership(mem) => expr_stack.push(mem.value),
                        ExpressionNode::Atomic(atomic) => {
                            expr_stack.push(atomic.value);
                            expr_stack.push(atomic.result);
                        }
                        ExpressionNode::RequirementBinding(rb) => expr_stack.push(rb.machine),
                        ExpressionNode::TypeExpression(tref) | ExpressionNode::ZeroValue(tref) => {
                            if tref.is_valid()
                                && let Some(slot) = typed.dense_index.type_reference_slot(*tref)
                                && let Some(ty) = typed.typed.type_reference_type(slot)
                            {
                                enqueue_type(ty, visited_types, type_worklist);
                            }
                        }
                        ExpressionNode::Name { .. }
                        | ExpressionNode::SavedSubject(_)
                        | ExpressionNode::Boolean(_)
                        | ExpressionNode::Float(_)
                        | ExpressionNode::UndeterminedNaN(_)
                        | ExpressionNode::Integer(_)
                        | ExpressionNode::String(_) => {}
                    }
                }
            }
        };

    if let Some(entry_spec) = entry_specialization {
        enqueue_spec(entry_spec, &mut visited_specs, &mut spec_worklist);
        if let Some(entry_row) = prepared.specialization(entry_spec) {
            enqueue_symbol(
                entry_row.declaration_symbol_id,
                &mut visited_symbols,
                &mut symbol_worklist,
                &mut visited_specs,
                &mut spec_worklist,
            );
        }
    }
    for &symbol_raw in root_symbols {
        enqueue_symbol(
            symbol_raw,
            &mut visited_symbols,
            &mut symbol_worklist,
            &mut visited_specs,
            &mut spec_worklist,
        );
    }

    // Build flat lookup from spec index -> closed_calls indices for O(1) traversal.
    let mut spec_call_counts = vec![0usize; spec_count];
    for entry in &prepared.closed_calls {
        let index = entry.caller_spec.raw().saturating_sub(1) as usize;
        if index < spec_count {
            spec_call_counts[index] += 1;
        }
    }
    let mut spec_call_offsets = vec![0usize; spec_count + 1];
    for index in 0..spec_count {
        spec_call_offsets[index + 1] = spec_call_offsets[index] + spec_call_counts[index];
    }
    let mut spec_call_targets = vec![PreparedCallTarget::Missing; prepared.closed_calls.len()];
    let mut spec_call_cursors = spec_call_offsets[..spec_count].to_vec();
    for entry in &prepared.closed_calls {
        let index = entry.caller_spec.raw().saturating_sub(1) as usize;
        if index < spec_count {
            let cursor = spec_call_cursors[index];
            spec_call_targets[cursor] = entry.target;
            spec_call_cursors[index] = cursor + 1;
        }
    }

    while !spec_worklist.is_empty() || !symbol_worklist.is_empty() {
        while let Some(symbol_raw) = symbol_worklist.pop() {
            for &item_handle in typed.ast.root_item_handles() {
                match typed.ast.root_item(item_handle) {
                    Item::Machine(machine)
                        if typed
                            .resolved
                            .item_symbol(&typed.dense_index, item_handle)
                            .map(|sym| sym.raw())
                            == Some(symbol_raw) =>
                    {
                        visit_machine_ast(
                            machine,
                            &mut visited_symbols,
                            &mut symbol_worklist,
                            &mut visited_specs,
                            &mut spec_worklist,
                            &mut visited_types,
                            &mut type_worklist,
                            &mut demanded,
                        );
                        break;
                    }
                    Item::Conformance(conformance) => {
                        let Some(conf_sym) = typed
                            .resolved
                            .item_symbol(&typed.dense_index, item_handle)
                            .map(|sym| sym.raw())
                        else {
                            continue;
                        };
                        if conf_sym == symbol_raw {
                            for (ordinal, member) in typed
                                .ast
                                .items
                                .conformance_members(conformance.members)
                                .iter()
                                .enumerate()
                            {
                                if let ConformanceMember::Machine(machine)
                                | ConformanceMember::TraitDefault { machine, .. }
                                | ConformanceMember::Synthesized(machine) = member
                                {
                                    visit_machine_ast(
                                        machine,
                                        &mut visited_symbols,
                                        &mut symbol_worklist,
                                        &mut visited_specs,
                                        &mut spec_worklist,
                                        &mut visited_types,
                                        &mut type_worklist,
                                        &mut demanded,
                                    );
                                }
                                if let Some(member_sym) =
                                    typed.resolved.conformance_member_symbol(conf_sym, ordinal)
                                {
                                    enqueue_symbol(
                                        member_sym.raw(),
                                        &mut visited_symbols,
                                        &mut symbol_worklist,
                                        &mut visited_specs,
                                        &mut spec_worklist,
                                    );
                                }
                            }
                            break;
                        }
                        for (ordinal, member) in typed
                            .ast
                            .items
                            .conformance_members(conformance.members)
                            .iter()
                            .enumerate()
                        {
                            if typed
                                .resolved
                                .conformance_member_symbol(conf_sym, ordinal)
                                .map(|sym| sym.raw())
                                == Some(symbol_raw)
                                && let ConformanceMember::Machine(machine)
                                | ConformanceMember::TraitDefault { machine, .. }
                                | ConformanceMember::Synthesized(machine) = member
                            {
                                visit_machine_ast(
                                    machine,
                                    &mut visited_symbols,
                                    &mut symbol_worklist,
                                    &mut visited_specs,
                                    &mut spec_worklist,
                                    &mut visited_types,
                                    &mut type_worklist,
                                    &mut demanded,
                                );
                                break;
                            }
                        }
                    }
                    Item::Const(const_def)
                        if typed
                            .resolved
                            .item_symbol(&typed.dense_index, item_handle)
                            .map(|sym| sym.raw())
                            == Some(symbol_raw) =>
                    {
                        if const_def.type_reference.is_valid()
                            && let Some(slot) = typed
                                .dense_index
                                .type_reference_slot(const_def.type_reference)
                            && let Some(ty) = typed.typed.type_reference_type(slot)
                        {
                            enqueue_type(ty, &mut visited_types, &mut type_worklist);
                        }
                        let init = const_def.value();
                        if init.is_valid()
                            && let Some(init_sym) =
                                typed.resolved.expression_symbol(&typed.dense_index, init)
                        {
                            enqueue_symbol(
                                init_sym.raw(),
                                &mut visited_symbols,
                                &mut symbol_worklist,
                                &mut visited_specs,
                                &mut spec_worklist,
                            );
                        }
                        break;
                    }
                    Item::Use(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Proposition(_)
                    | Item::Data(_)
                    | Item::TypeAlias(_)
                    | Item::Trait(_)
                    | Item::Domain(_)
                    | Item::Capability(_)
                    | Item::Machine(_)
                    | Item::Const(_) => {}
                }
            }
        }

        while let Some(spec_id) = spec_worklist.pop() {
            let spec_index = spec_id.raw().saturating_sub(1) as usize;
            let entry = prepared.specs[spec_index];
            enqueue_symbol(
                entry.declaration_symbol_id,
                &mut visited_symbols,
                &mut symbol_worklist,
                &mut visited_specs,
                &mut spec_worklist,
            );

            let arg_start = entry.type_args.offset as usize;
            let arg_end = arg_start + entry.type_args.length as usize;
            for &raw_type in &prepared.spec_type_args[arg_start..arg_end] {
                if let Some(type_id) = TypeId::new(raw_type) {
                    enqueue_type(type_id, &mut visited_types, &mut type_worklist);
                }
            }

            let type_start = entry.specialized_types.offset as usize;
            let type_end = type_start + entry.specialized_types.length as usize;
            for &raw_type in &prepared.spec_expr_types[type_start..type_end] {
                if let Some(type_id) = TypeId::new(raw_type) {
                    enqueue_type(type_id, &mut visited_types, &mut type_worklist);
                }
            }

            let sym_start = entry.specialized_symbols.offset as usize;
            let sym_end = sym_start + entry.specialized_symbols.length as usize;
            for &symbol_raw in &prepared.spec_expr_symbols[sym_start..sym_end] {
                if symbol_raw != 0 {
                    enqueue_symbol(
                        symbol_raw,
                        &mut visited_symbols,
                        &mut symbol_worklist,
                        &mut visited_specs,
                        &mut spec_worklist,
                    );
                    for conf_raw in provider_conformances_for_symbol(symbol_raw) {
                        enqueue_symbol(
                            conf_raw,
                            &mut visited_symbols,
                            &mut symbol_worklist,
                            &mut visited_specs,
                            &mut spec_worklist,
                        );
                    }
                }
            }

            let expr_base = entry.body_expression_base;
            let expr_end = expr_base.saturating_add(entry.body_expression_count);
            for expr_slot in expr_base..expr_end {
                if let Some(type_id) = typed.typed.expression_type(expr_slot) {
                    enqueue_type(type_id, &mut visited_types, &mut type_worklist);
                }
                if let Some(symbol_raw) = typed.resolved.expr_syms.get_raw_slot(expr_slot as usize)
                {
                    enqueue_symbol(
                        symbol_raw,
                        &mut visited_symbols,
                        &mut symbol_worklist,
                        &mut visited_specs,
                        &mut spec_worklist,
                    );
                    for conf_raw in provider_conformances_for_symbol(symbol_raw) {
                        enqueue_symbol(
                            conf_raw,
                            &mut visited_symbols,
                            &mut symbol_worklist,
                            &mut visited_specs,
                            &mut spec_worklist,
                        );
                    }
                }
                if let Some(handle) = typed.dense_index.expressions.handle_at(expr_slot as usize) {
                    collect_generic_provider_call_layouts(handle, &mut demanded);
                }
            }

            let call_start = spec_call_offsets[spec_index];
            let call_end = spec_call_offsets[spec_index + 1];
            for &target in &spec_call_targets[call_start..call_end] {
                match target {
                    PreparedCallTarget::Machine { spec_id: callee } => {
                        enqueue_spec(callee, &mut visited_specs, &mut spec_worklist);
                    }
                    PreparedCallTarget::Provider { binding_index } => {
                        if let Some(binding) =
                            prepared.provider_bindings.get(binding_index as usize)
                        {
                            enqueue_symbol(
                                binding.provider_symbol_id,
                                &mut visited_symbols,
                                &mut symbol_worklist,
                                &mut visited_specs,
                                &mut spec_worklist,
                            );
                            for conf_raw in
                                provider_conformances_for_symbol(binding.requirement_symbol_id)
                            {
                                enqueue_symbol(
                                    conf_raw,
                                    &mut visited_symbols,
                                    &mut symbol_worklist,
                                    &mut visited_specs,
                                    &mut spec_worklist,
                                );
                            }
                        }
                    }
                    PreparedCallTarget::Boundary { .. }
                    | PreparedCallTarget::Selection { .. }
                    | PreparedCallTarget::Missing => {}
                }
            }
        }
    }

    let enqueue_data_members = |data_sym: u32,
                                visited_data: &mut Vec<u32>,
                                visited_types: &mut [bool],
                                type_worklist: &mut Vec<TypeId>| {
        if visited_data.contains(&data_sym) {
            return;
        }
        visited_data.push(data_sym);
        for &item_handle in typed.ast.root_item_handles() {
            if typed
                .resolved
                .item_symbol(&typed.dense_index, item_handle)
                .map(|sym| sym.raw())
                != Some(data_sym)
            {
                continue;
            }
            match typed.ast.root_item(item_handle) {
                Item::Data(data) => {
                    for member in typed.ast.items.data_members(data.members) {
                        match member {
                            DataMember::Field(field) => {
                                if let Some(slot) =
                                    typed.dense_index.type_reference_slot(field.type_reference)
                                    && let Some(field_ty) = typed.typed.type_reference_type(slot)
                                {
                                    enqueue_type(field_ty, visited_types, type_worklist);
                                }
                            }
                            DataMember::Variant(variant) => {
                                for field in typed.ast.items.data_payload_fields(variant.payload) {
                                    if let Some(slot) =
                                        typed.dense_index.type_reference_slot(field.type_reference)
                                        && let Some(field_ty) =
                                            typed.typed.type_reference_type(slot)
                                    {
                                        enqueue_type(field_ty, visited_types, type_worklist);
                                    }
                                }
                            }
                            DataMember::Retired(_) => {}
                        }
                    }
                }
                Item::TypeAlias(alias) => {
                    if let Some(slot) = typed.dense_index.type_reference_slot(alias.expansion)
                        && let Some(target_ty) = typed.typed.type_reference_type(slot)
                    {
                        enqueue_type(target_ty, visited_types, type_worklist);
                    }
                }
                Item::Use(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Proposition(_)
                | Item::Machine(_)
                | Item::Const(_)
                | Item::Trait(_)
                | Item::Conformance(_)
                | Item::Domain(_)
                | Item::Capability(_) => {}
            }
            break;
        }
    };

    while let Some(type_id) = type_worklist.pop() {
        let Some(row) = typed.typed.type_pool.row(type_id) else {
            continue;
        };
        match row.kind {
            TypeKind::Reference | TypeKind::Slice | TypeKind::Array => {
                if let Some(inner) = TypeId::new(row.data_first) {
                    enqueue_type(inner, &mut visited_types, &mut type_worklist);
                }
            }
            TypeKind::Tuple => {
                for &arg in typed
                    .typed
                    .type_pool
                    .arguments_slice(row.data_first, row.data_second)
                {
                    if let Some(arg_type) = TypeId::new(arg) {
                        enqueue_type(arg_type, &mut visited_types, &mut type_worklist);
                    }
                }
            }
            TypeKind::GenericInstance => {
                if typed
                    .resolved
                    .layout_storage_symbols
                    .iter()
                    .any(|sym| sym.raw() == row.data_first)
                {
                    let item = DemandedLayoutStorage {
                        layout_type_id: type_id,
                        policy_const_overrides: Vec::new(),
                    };
                    if !demanded.contains(&item) {
                        demanded.push(item);
                    }
                }
                for &arg in typed
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third)
                {
                    if let Some(arg_type) = TypeId::new(arg) {
                        enqueue_type(arg_type, &mut visited_types, &mut type_worklist);
                    }
                }
                enqueue_data_members(
                    row.data_first,
                    &mut visited_data_symbols,
                    &mut visited_types,
                    &mut type_worklist,
                );
            }
            TypeKind::Data => {
                enqueue_data_members(
                    row.data_first,
                    &mut visited_data_symbols,
                    &mut visited_types,
                    &mut type_worklist,
                );
            }
            _ => {}
        }
    }

    demanded
}

#[cfg(test)]
fn lowered_boundary(
    requirements: &[LoweredRequirement],
    requirement: prepared_typed_trees_to_lowered_program::side_table_lowering::BoundaryRequirement,
) -> Result<Option<semantic_vocabulary::BoundaryMachineId>, String> {
    let mut matches = requirements
        .iter()
        .filter(|row| row.requirement == requirement);
    let first = matches.next().map(|row| row.boundary);
    if matches.next().is_some() {
        return Err("Build native binding has competing exact boundary occurrences".into());
    }
    Ok(first)
}

impl CompletedProductSource {
    pub(crate) fn from_side_table(
        advisories: lowered_program_to_checked_program::AcceptedAdvisories,
        stats: crate::driver::frontend_stats::FrontendStageStats,
    ) -> Self {
        #[cfg(not(test))]
        let _ = (advisories, stats);
        Self {
            grants: Vec::new(),
            declarations:
                crate::compile_product::declarations::AdmittedProductDeclarations::default(),
            #[cfg(test)]
            terminal_publication: Arc::new(
                judge_lowered_source::SourcePublication::from_side_table(advisories, stats),
            ),
            explicit_providers: Vec::new(),
            lowered_requirements: Vec::new(),
            native_supplies: Vec::new(),
            supplied_providers: Vec::new(),
            runtime_declarations: crate::RuntimePermissionDeclarations::from_parts(&[], Vec::new()),
            exclusions: Vec::new(),
            deployments: Vec::new(),
            numeric_supports: Vec::new(),
            reach_policy: Arc::new(
                semantic_vocabulary::dependency_reach::ExecutionReachPolicy::default(),
            ),
            unsafe_services: Default::default(),
            review_package: false,
            requires_dependency_check: false,
            side_table_explicit_providers: Vec::new(),
            exports: Vec::new(),
            summary: None,
        }
    }

    pub(crate) fn from_side_table_compiled(
        compiled: SideTableCompiledProduct,
        sources: &crate::source_inputs::SourceMap,
        inputs: &ProductSourceInputs<'_>,
        review_package: bool,
    ) -> Result<Self, Vec<Diagnostic>> {
        let grants: Vec<symbols::root_grants::AuthoredRootGrant> = compiled
            .prepared
            .policy
            .grants
            .iter()
            .map(|grant| authored_root_grant_from_side_table(grant, sources).0)
            .collect();
        let declarations = crate::compile_product::declarations::AdmittedProductDeclarations {
            service_audits: compiled
                .prepared
                .policy
                .declarations
                .service_audits
                .iter()
                .map(|symbol| symbols::SymbolHandle::from_parts(symbol.raw(), 1))
                .collect(),
        };
        let explicit_providers: Vec<provider_choice_inputs::ProviderSelection> = compiled
            .prepared
            .providers
            .iter()
            .filter_map(|selection| {
                side_table_provider_to_selection(
                    selection,
                    inputs.policy.activation,
                    inputs.subject,
                )
            })
            .collect();
        let native_supplies = compiled.native_supplies;
        let supplied_providers = collect_supplied_provider_declarations(
            &compiled.prepared.providers,
            &compiled.prepared.default_providers,
        );
        let deployments: Vec<String> = if !inputs.calling_targets.is_empty() {
            inputs
                .calling_targets
                .iter()
                .copied()
                .map(str::to_owned)
                .collect()
        } else {
            inputs
                .targets
                .iter()
                .map(|target| target.name.to_owned())
                .collect()
        };
        let numeric_supports: Vec<language_core::float_operations::NumericTargetCapabilities> =
            inputs
                .targets
                .iter()
                .map(|target| target.numeric_support.clone())
                .collect();
        let requires_dependency_check = !inputs.reach_policy.edges.is_empty()
            || compiled
                .unsafe_services
                .iter()
                .any(|(_, atom)| atom.is_some());
        Ok(Self {
            grants,
            declarations,
            #[cfg(test)]
            terminal_publication: Arc::new(compiled.publication),
            explicit_providers,
            lowered_requirements: compiled.lowered_requirements,
            native_supplies,
            supplied_providers,
            runtime_declarations: compiled.runtime_declarations,
            exclusions: compiled.behavior_exclusions,
            deployments,
            numeric_supports,
            reach_policy: compiled.reach_policy,
            unsafe_services: compiled.unsafe_services,
            review_package,
            requires_dependency_check,
            side_table_explicit_providers: compiled.prepared.providers,
            exports: compiled.exports,
            summary: Some(Arc::new(compiled.summary)),
        })
    }

    #[cfg(test)]
    pub fn terminal_publication(&self) -> &Arc<judge_lowered_source::SourcePublication> {
        &self.terminal_publication
    }

    /// Keeps native supplies for `target` owned by `package` or matching a
    /// boundary requirement declared in this Product.
    pub(crate) fn retain_package_review_bindings(
        &mut self,
        package: semantic_vocabulary::PackageKeyIdentity,
        target: &str,
    ) -> Result<(), Vec<Diagnostic>> {
        self.native_supplies.retain(|row| {
            let selection = &row.supply.selection;
            selection.target.canonical_name() == target
                && (selection.supplier_package == package || !row.boundaries.is_empty())
        });
        Ok(())
    }

    /// Validates dependency reach policies across every selected deployment.
    pub(crate) fn admit_dependency_uses(&self) -> Result<(), Vec<Diagnostic>> {
        if !self.requires_dependency_check {
            return Ok(());
        }
        let Some(summary) = self.summary.as_ref() else {
            return Ok(());
        };
        let module = summary.module();
        let identity = terminal_codec::terminal_psi_identity(module).map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "provider closure lost its canonical identity: {error:?}"
                ))
                .with_refusal_kind(diagnostics::PsiRefusalKind::ProviderReachInvalid),
            ]
        })?;
        if self.deployments.is_empty() {
            let provider_reach =
                psi_provider_selections::logical_reach::ProviderReach::with_identity(
                    module, identity,
                );
            let imported_calls = summary.dependency_calls();
            let source_reach = psi_provider_selections::dependency_reach::SourceReach {
                policy: &self.reach_policy,
                unsafe_services: &self.unsafe_services,
                imported_calls: &imported_calls,
            };
            if let Some(entry) = summary.entry() {
                let _ = psi_provider_selections::dependency_reach::check_provider_reach(
                    &provider_reach,
                    semantic_vocabulary::TargetMachineCallable::Machine(entry),
                    &[],
                    None,
                    source_reach,
                    psi_provider_selections::dependency_reach::Findings::Admission,
                )?;
            }
            return Ok(());
        }
        for target in &self.deployments {
            let _ = self.prepare_provider_demand_for_module(module, identity, target)?;
        }
        Ok(())
    }

    /// Builds and seals deployment provider facts for `target` against this
    /// accepted side-table Product's published artifact.
    pub(crate) fn publish_target_providers(
        &self,
        artifact: &crate::PublishedPsi,
        target: &str,
    ) -> Result<checked_program_to_psi::PublishedTargetProviders, Vec<Diagnostic>> {
        let demand = self.prepare_provider_demand_for_module(
            artifact.semantic_module(),
            artifact.view().identity(),
            target,
        )?;
        let summary = self.summary.as_ref().ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "source compilation did not select deployment `{target}`",
                ))
                .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
            ]
        })?;
        summary.publish_target_providers(artifact, target, demand)
    }

    fn prepare_provider_demand_for_module(
        &self,
        module: &terminal_psi::TerminalModule,
        identity: terminal_psi::TerminalPsiIdentity,
        target: &str,
    ) -> Result<checked_program_to_psi::SourceProviderDemand, Vec<Diagnostic>> {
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
        let audit = self.review_package
            && self
                .summary
                .as_ref()
                .is_none_or(|summary| !summary.is_invocation());
        let (closed, admitted_paths) = close_and_check_target_dependency_reach(
            module,
            identity,
            target,
            &self.exports,
            &self.side_table_explicit_providers,
            &self.lowered_requirements,
            &self.numeric_supports,
            &self.reach_policy,
            &self.unsafe_services,
            self.summary.as_deref(),
            audit,
        )?;
        let mut labels: Vec<(semantic_vocabulary::BoundaryMachineId, String)> = module
            .interfaces
            .boundary_machines
            .iter()
            .map(|header| {
                let label = module
                    .identities
                    .text(header.identity)
                    .unwrap_or_default()
                    .to_owned();
                (header.id, label)
            })
            .collect();
        if labels.len() > 1 && !labels.is_sorted_by_key(|(boundary, _)| *boundary) {
            labels.sort_unstable_by_key(|(boundary, _)| *boundary);
        }
        let mut bindings = Vec::new();
        let mut applications = Vec::new();
        let mut unused_generic_imports = Vec::new();
        let mut emitted_boundaries: Vec<(
            semantic_vocabulary::BoundaryMachineId,
            build_model::receipts::NativeBindingMaterialization,
        )> = Vec::new();
        for row in self
            .native_supplies
            .iter()
            .filter(|row| row.supply.selection.target.canonical_name() == target)
        {
            if row.boundaries.is_empty() {
                if audit {
                    unused_generic_imports.push(row.supply.materialization());
                }
                continue;
            }
            for &boundary in &row.boundaries {
                let label = module
                    .boundary_machine(boundary)
                    .and_then(|header| module.identities.text(header.identity))
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error("missing checked native requirement identity")
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                        ]
                    })?;
                let mut materialized = row.supply.materialization();
                materialized.requirement_identity = label.to_owned();
                if let Some((_, previous)) = emitted_boundaries
                    .iter()
                    .find(|(existing, _)| *existing == boundary)
                    && previous.target == materialized.target
                    && previous.locator == materialized.locator
                {
                    continue;
                }
                if closed.requirements().contains(&boundary) {
                    bindings.push(materialized.clone());
                }
                if audit {
                    applications.push((boundary, materialized.clone()));
                }
                emitted_boundaries.push((boundary, materialized));
            }
        }
        Ok(checked_program_to_psi::SourceProviderDemand::for_target(
            closed,
            labels,
            bindings,
            audit.then_some(admitted_paths),
            applications,
            unused_generic_imports,
        ))
    }
}

/// Selects the entry point for checking a Product.
#[derive(Clone, Copy)]
pub(crate) enum ProductEntry<'a> {
    BuildBindings,
    PackageReview,
    Inspection(&'a str),
}

#[allow(clippy::too_many_arguments)]
fn close_and_check_target_dependency_reach(
    module: &terminal_psi::TerminalModule,
    identity: terminal_psi::TerminalPsiIdentity,
    target: &str,
    exports: &[LoweredExport],
    side_table_explicit_providers: &[SideTableProviderSelection],
    lowered_requirements: &[LoweredRequirement],
    numeric_supports: &[language_core::float_operations::NumericTargetCapabilities],
    reach_policy: &semantic_vocabulary::dependency_reach::ExecutionReachPolicy,
    unsafe_services: &semantic_vocabulary::dependency_reach::UnsafeServices,
    summary: Option<&checked_program_to_psi::AcceptedTerminalSummary>,
    audit: bool,
) -> Result<
    (
        psi_provider_selections::logical_reach::ClosedLogicalProviderReach,
        Vec<psi_provider_selections::dependency_reach::AdmittedUnsafeCall>,
    ),
    Vec<Diagnostic>,
> {
    let provider_reach =
        psi_provider_selections::logical_reach::ProviderReach::with_identity(module, identity);
    let entry = if !module.interfaces.program_entry_contracts.is_empty() {
        let contract = module.program_entry_contract(target).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::PublicationRefusalKind::MissingTargetEntry),
            ]
        })?;
        module.machine(contract.entry).ok_or_else(|| {
            vec![
                Diagnostic::error("selected target entry has no exact executable machine")
                    .with_refusal_kind(diagnostics::PublicationRefusalKind::MissingTargetEntry),
            ]
        })?;
        Some(contract.entry)
    } else if !exports.is_empty() {
        // A declaration product has no program entry. Its incidental first
        // machine may even be exported only on a different target.
        None
    } else {
        match module.entry {
            Some(terminal_psi::TargetMachineCallable::Machine(machine)) => Some(machine),
            _ => None,
        }
    };
    let mut demand_roots: Vec<semantic_vocabulary::MachineId> = entry.into_iter().collect();
    for export in exports {
        if export.target.canonical_name() == target && !demand_roots.contains(&export.machine) {
            demand_roots.push(export.machine);
        }
    }
    let mut selected: Vec<semantic_vocabulary::BoundaryMachineId> = Vec::new();
    for selection in side_table_explicit_providers.iter().filter(|choice| {
        choice
            .target
            .is_none_or(|choice_target| choice_target.canonical_name() == target)
    }) {
        let is_applied = selection.subject.application.is_some();
        selected.extend(
            lowered_requirements
                .iter()
                .filter(|row| {
                    row.requirement.owner == selection.subject.symbol
                        && (!is_applied
                            || module
                                .interfaces
                                .provider_candidates
                                .iter()
                                .any(|candidate| {
                                    candidate.boundary == row.boundary
                                        && module.interfaces.provider_selections.iter().any(
                                            |choice| {
                                                choice.target == target
                                                    && (choice.schema_application
                                                        == candidate.receiving_application
                                                        || choice.schema_application
                                                            == candidate.declaration_application)
                                            },
                                        )
                                }))
                })
                .map(|row| row.boundary),
        );
    }
    selected.sort_unstable();
    selected.dedup();

    let numeric_support = numeric_supports
        .iter()
        .find(|support| support.target == target);
    let closed = provider_reach.close_roots_with_numeric_support(
        target,
        &demand_roots,
        &selected,
        numeric_support,
    )?;
    let mut roots = demand_roots;
    if !selected.is_empty() {
        roots.extend(
            closed
                .bindings()
                .iter()
                .filter(|row| selected.binary_search(&row.boundary).is_ok())
                .map(|row| row.machine),
        );
    }
    if roots.len() > 1 {
        if !roots.is_sorted() {
            roots.sort_unstable();
        }
        roots.dedup();
    }
    let imported_calls = if reach_policy.edges.is_empty() {
        Default::default()
    } else {
        summary
            .map(|summary| summary.dependency_calls())
            .unwrap_or_default()
    };
    let source_reach = psi_provider_selections::dependency_reach::SourceReach {
        policy: reach_policy,
        unsafe_services,
        imported_calls: &imported_calls,
    };
    let mut admitted_paths = Vec::new();
    for root in roots {
        admitted_paths.extend(
            psi_provider_selections::dependency_reach::check_provider_reach(
                &provider_reach,
                semantic_vocabulary::TargetMachineCallable::Machine(root),
                closed.bindings(),
                Some(target),
                source_reach,
                if audit {
                    psi_provider_selections::dependency_reach::Findings::PackageAudit
                } else {
                    psi_provider_selections::dependency_reach::Findings::Admission
                },
            )?,
        );
    }
    Ok((closed, admitted_paths))
}

/// Resolve each ceiling against the declarations made by that edge's requester.
fn resolve_deferred_services(
    mut policy: Arc<semantic_vocabulary::dependency_reach::ExecutionReachPolicy>,
    resolved: &[(String, Vec<String>)],
    applications: &[([u8; 32], Vec<String>)],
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
    let policy_data = Arc::make_mut(&mut policy);
    for edge in &mut policy_data.edges[first_edge..] {
        if edge.max_reach.deferred_service_paths().next().is_none() {
            continue;
        }
        let unresolved = |path: &str| {
            format!(
                "dependency `{}` ceiling names Build service `{path}`, which the Product did not resolve",
                edge.alias
            )
        };
        edge.max_reach =
            edge.max_reach
                .resolve_deferred(|path| {
                    if edge.requester == root {
                        return resolved
                            .iter()
                            .find(|(authored, _)| authored == path)
                            .map(|(_, identities)| identities.clone())
                            .ok_or_else(|| unresolved(path));
                    }
                    let mut selections = policy_data.service_descriptions.iter().filter(|entry| {
                        Some(entry.requester) == edge.requester && entry.path == path
                    });
                    let selected = selections.next().ok_or_else(|| unresolved(path))?;
                    if selections.any(|other| other.declaration != selected.declaration) {
                        return Err(unresolved(path));
                    }
                    // A retained boundary can be unused. Only emitted applications
                    // of that exact declaration contribute authority in this Product.
                    Ok(applications
                        .iter()
                        .filter(|(declaration, _)| declaration == &selected.declaration)
                        .flat_map(|(_, identities)| identities.iter().cloned())
                        .collect())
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

fn validate_side_table_typed_member_scope(
    typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    product_scope: Option<&declaration_scope::ProductDeclarationScope>,
    build_scope: Option<&declaration_scope::PackageDeclarationScope>,
) -> Result<(), Vec<Diagnostic>> {
    use syntax_trees::expression::ExpressionNode;
    use syntax_trees::item::Item;
    use typed_trees::side_table::TypeKind;

    if product_scope.is_none() && build_scope.is_none() {
        return Ok(());
    }
    let mut data_owners: Vec<(u32, source_text::SourceId, &str)> = Vec::new();
    for &handle in typed.ast.root_item_handles() {
        let Item::Data(data_def) = typed.ast.root_item(handle) else {
            continue;
        };
        let Some(symbol) = typed.resolved.item_symbol(&typed.dense_index, handle) else {
            continue;
        };
        data_owners.push((
            symbol.raw(),
            data_def.name.source_span().source_id,
            data_def.name.as_str(&typed.ast),
        ));
    }
    data_owners.sort_unstable_by_key(|entry| entry.0);

    for (_slot, handle) in typed.dense_index.expressions.handles() {
        let ExpressionNode::Member(member) = typed.ast.expressions.expression(handle) else {
            continue;
        };
        let Some(receiver_ty) = typed
            .dense_index
            .expression_slot(member.receiver)
            .and_then(|slot| typed.typed.expr_types.get_raw(slot))
            .and_then(typed_trees::side_table::TypeId::new)
        else {
            continue;
        };
        let carrier = typed.typed.type_pool.peel_references(receiver_ty);
        let Some(row) = typed.typed.type_pool.row(carrier) else {
            continue;
        };
        if !matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance) {
            continue;
        }
        let Ok(index) = data_owners.binary_search_by_key(&row.data_first, |entry| entry.0) else {
            continue;
        };
        let (_, owner_source, owner_name) = data_owners[index];
        let span = member.member.source_span();
        let requester_source = span.source_id;
        if requester_source == owner_source {
            continue;
        }
        let Some(requester) = files.get(requester_source) else {
            continue;
        };
        let requester_pkg = requester.package_identity;
        let owner_pkg = files
            .get(owner_source)
            .and_then(|file| file.package_identity);
        let (Some(requester_pkg), Some(owner_pkg)) = (requester_pkg, owner_pkg) else {
            continue;
        };
        if requester_pkg == owner_pkg {
            continue;
        }
        let scope = match requester.dependency_scope {
            source_provenance::DependencyScope::Build => build_scope.or(product_scope),
            source_provenance::DependencyScope::Product => product_scope,
        };
        if let Some(scope) = scope
            && !scope.allows_declaration_selection(requester_pkg, owner_pkg)
        {
            let field_name = member.member.as_str(&typed.ast);
            return Err(vec![
                Diagnostic::error(format!(
                    "member `{owner_name}::{field_name}` belongs to another package without direct dependency authority"
                ))
                .with_source_span(span),
            ]);
        }
    }
    Ok(())
}

#[deny(clippy::wildcard_enum_match_arm)]
fn validate_side_table_declaration_scope(
    resolved: &symbol_resolved_trees::side_table::ResolvedSyntaxProgram,
    files: &crate::source_inputs::SourceMap,
    product_scope: Option<&declaration_scope::ProductDeclarationScope>,
    build_scope: Option<&declaration_scope::PackageDeclarationScope>,
) -> Result<(), Vec<Diagnostic>> {
    use syntax_trees::item::Item;
    use syntax_trees::types::{FixedArrayLength, TypeReferenceNode};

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
            Item::TypeAlias(alias) => (
                alias.name.source_span().source_id,
                alias.is_public,
                alias.name.as_str(&resolved.ast),
            ),
            Item::Proposition(proposition) => (
                proposition.name.source_span().source_id,
                proposition.is_public,
                proposition.name.as_str(&resolved.ast),
            ),
            Item::Capability(capability) => (
                capability.name.source_span().source_id,
                true,
                capability.name.as_str(&resolved.ast),
            ),
            Item::Measure(measure) => {
                let Some(leaf) = resolved
                    .ast
                    .items
                    .identifier_path_members(measure.name)
                    .last()
                else {
                    continue;
                };
                (
                    leaf.source_span().source_id,
                    true,
                    leaf.as_str(&resolved.ast),
                )
            }
            Item::Package(_) | Item::Use(_) => continue,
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
        let Some(requester) = files.get(requester_source) else {
            return Ok(());
        };
        let requester_pkg = requester.package_identity;
        let owner_pkg = files
            .get(owner_source)
            .and_then(|file| file.package_identity);
        let (Some(requester_pkg), Some(owner_pkg)) = (requester_pkg, owner_pkg) else {
            return Ok(());
        };
        if requester_pkg == owner_pkg {
            return Ok(());
        }
        // A supplied library is visible to this Build. Rejoining the Build
        // with its Product does not promote that grant into the Product.
        let scope = match requester.dependency_scope {
            source_provenance::DependencyScope::Build => build_scope.or(product_scope),
            source_provenance::DependencyScope::Product => product_scope,
        };
        if let Some(scope) = scope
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
        match resolved.ast.type_references.type_reference(handle) {
            TypeReferenceNode::Named(ident) => {
                if let Some(target_raw) = resolved.side_table.type_syms.get_raw_slot(slot) {
                    let span = ident.source_span();
                    check_reference(span.source_id, target_raw, span)?;
                }
            }
            TypeReferenceNode::Generic { base_name, .. } => {
                if let Some(target_raw) = resolved.side_table.type_syms.get_raw_slot(slot) {
                    let span = base_name.source_span();
                    check_reference(span.source_id, target_raw, span)?;
                }
            }
            TypeReferenceNode::StaticSelection(argument)
            | TypeReferenceNode::ConstructorCarrier(argument) => {
                if let Some(target_raw) = resolved.side_table.type_syms.get_raw_slot(slot)
                    && let Some(ident) = argument.path.last()
                {
                    let span = ident.source_span();
                    check_reference(span.source_id, target_raw, span)?;
                }
            }
            TypeReferenceNode::FixedArray { length, .. } => match length {
                FixedArrayLength::ConstParameter(ident) | FixedArrayLength::ConstCall(ident) => {
                    if let Some(target_raw) = resolved.side_table.type_syms.get_raw_slot(slot) {
                        let span = ident.source_span();
                        check_reference(span.source_id, target_raw, span)?;
                    }
                }
                FixedArrayLength::Literal(_) | FixedArrayLength::Expression(_) => {}
            },
            TypeReferenceNode::Constrained { constraints, .. } => {
                let constraint_list = resolved.ast.type_references.constraints(*constraints);
                for (ordinal, constraint) in constraint_list.iter().enumerate() {
                    let target_raw = resolved
                        .side_table
                        .constraint_domain(&resolved.dense_index, handle, ordinal)
                        .map(|symbol| symbol.raw())
                        .or_else(|| {
                            (constraint_list.len() == 1)
                                .then(|| resolved.side_table.type_syms.get_raw_slot(slot))
                                .flatten()
                        });
                    if let Some(target_raw) = target_raw {
                        let span = constraint.name.source_span();
                        check_reference(span.source_id, target_raw, span)?;
                    }
                }
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
    }

    Ok(())
}

fn build_side_table_calling_locations(
    module: &terminal_psi::TerminalModule,
    ast: &syntax_trees::SyntaxTrees,
    files: &crate::source_inputs::SourceMap,
) -> Vec<(terminal_psi::TerminalIdentityIndex, String, u32, u32)> {
    if module.interfaces.calling_policy_requests.is_empty() {
        return Vec::new();
    }
    let mut locations = Vec::new();
    for request in &module.interfaces.calling_policy_requests {
        let Ok(declaration) = request.declaration else {
            continue;
        };
        if locations.iter().any(|&(id, _, _, _)| id == declaration) {
            continue;
        }
        let target_name = request
            .display_name
            .rsplit("::")
            .next()
            .unwrap_or(request.display_name.as_str());
        let span = ast.root_item_handles().iter().find_map(|&handle| {
            let syntax_trees::item::Item::Trait(trait_def) = ast.root_item(handle) else {
                return None;
            };
            if trait_def.name.as_str(ast) != target_name {
                return None;
            }
            ast.type_references
                .type_reference_handles(trait_def.parents)
                .iter()
                .find_map(|&parent_ref| {
                    let syntax_trees::types::TypeReferenceNode::Generic { base_name, .. } =
                        ast.type_references.type_reference(parent_ref)
                    else {
                        return None;
                    };
                    let base = base_name.as_str(ast);
                    (base == "Calling" || base.ends_with("::Calling"))
                        .then_some(base_name.source_span())
                })
                .or_else(|| Some(trait_def.name.source_span()))
        });
        let Some(span) = span else {
            continue;
        };
        let Some(file) = files.file_at(span) else {
            continue;
        };
        let prefix = file.source.get(..span.span.start).unwrap_or("");
        let line = u32::try_from(prefix.bytes().filter(|&b| b == b'\n').count() + 1).unwrap_or(1);
        let col_bytes = prefix.rsplit('\n').next().map_or(0, str::len);
        let column = u32::try_from(col_bytes + 1).unwrap_or(1);
        let display_path = file
            .logical_filename()
            .unwrap_or_else(|_| file.path.display().to_string());
        locations.push((declaration, display_path, line, column));
    }
    locations.sort_unstable_by_key(|&(id, _, _, _)| id);
    locations.dedup_by_key(|(id, _, _, _)| *id);
    locations
}

pub(crate) fn build_side_table_dependency_calls(
    elaboration: &terminal_check_tables::program::Elaboration,
    collected_calls: &[prepared_typed_trees_to_lowered_program::SideTableCallSite],
    imports: &[crate::source_symbols::SourceScopedTopLevelBinding],
) -> Vec<lowered_source_publication::SourceDependencyCallSummary> {
    use semantic_vocabulary::{
        InvocationSite, SourceLocator, dependency_reach::DependencyCallOrigin,
    };

    if collected_calls.is_empty() || imports.is_empty() {
        return Vec::new();
    }
    // Resolve each lowered call against the importing file's own alias.
    // The same package can be reached through distinct dependency edges.
    let mut alias_edges: Vec<_> = imports
        .iter()
        .filter_map(|binding| {
            let (alias, _) = binding.file_import_alias()?;
            Some((
                (binding.reference_source().0, alias),
                binding.dependency_edge(),
            ))
        })
        .collect();
    alias_edges.sort_unstable_by_key(|&(key, _)| key);
    let span_key =
        |span: source_text::SourceSpan| (span.source_id.0, span.span.start, span.span.end);
    let mut calls_by_span: Vec<((usize, usize, usize), &str)> = collected_calls
        .iter()
        .map(|call| (span_key(call.span), call.path.as_str()))
        .collect();
    calls_by_span.sort_unstable();
    calls_by_span.dedup();

    let mut summaries = Vec::new();
    for machine in &elaboration.module.machines {
        let Some(machine_sources) = elaboration.sources.get(machine.id) else {
            continue;
        };
        let sites = machine
            .module_invocations()
            .map(|invocation| invocation.site)
            .chain(
                machine
                    .boundary_invocations()
                    .map(|invocation| invocation.site),
            );
        for site in sites {
            let span = match site {
                InvocationSite::Operation(operation) => machine_sources
                    .operations
                    .get(operation)
                    .and_then(|origin| origin.span()),
                InvocationSite::ExternalCompletion(edge) | InvocationSite::InvokeNoNormal(edge) => {
                    machine_sources
                        .edges
                        .get(edge)
                        .and_then(|origin| origin.span())
                }
                InvocationSite::Cleanup { .. } => None,
            };
            let Some(span) = span else {
                continue;
            };
            let key = span_key(span);
            let start = calls_by_span.partition_point(|&(candidate, _)| candidate < key);
            let mut matching_paths = calls_by_span[start..]
                .iter()
                .take_while(|&&(candidate, _)| candidate == key);
            let Some(&(_, path)) = matching_paths.next() else {
                continue;
            };
            if matching_paths.next().is_some() {
                continue;
            }
            let Some(alias) = SourceLocator::parse(path)
                .and_then(|locator| locator.alias)
                .or_else(|| SourceLocator::alias_component(path))
            else {
                continue;
            };
            let key = (span.source_id.0, alias);
            let start = alias_edges.partition_point(|&(candidate, _)| candidate < key);
            let end = alias_edges.partition_point(|&(candidate, _)| candidate <= key);
            let [(_, edge)] = &alias_edges[start..end] else {
                continue;
            };
            let origin = edge.map(|(alias, package)| DependencyCallOrigin {
                alias: alias.to_owned(),
                package,
            });
            summaries.push(lowered_source_publication::SourceDependencyCallSummary {
                machine: machine.id,
                site,
                path: path.to_owned(),
                span,
                origin,
            });
        }
    }
    summaries
}

fn resolve_provider_application_type_args(
    typed: &mut symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    graph: &crate::declaration_selection::product_operands::ProductStaticOperandGraph,
) -> (
    Vec<u32>,
    Vec<syntax_trees::types::TypeReferenceHandle>,
    Vec<Vec<u32>>,
) {
    let Some(root_op) = graph.operands.try_get(graph.root) else {
        return (Vec::new(), Vec::new(), Vec::new());
    };
    let Some(app) = graph.applications.try_get(root_op.application) else {
        return (Vec::new(), Vec::new(), Vec::new());
    };
    let Some(arg_handles) = graph.static_arguments.span(app.arguments) else {
        return (Vec::new(), Vec::new(), Vec::new());
    };
    let mut type_args = Vec::with_capacity(arg_handles.len());
    let mut type_arg_refs = Vec::with_capacity(arg_handles.len());
    let mut type_arg_domains = Vec::with_capacity(arg_handles.len());
    for &arg_handle in arg_handles {
        let Some(arg_op) = graph.operands.try_get(arg_handle) else {
            type_args.push(0);
            type_arg_refs.push(syntax_trees::types::TypeReferenceHandle::invalid());
            type_arg_domains.push(Vec::new());
            continue;
        };
        if arg_op.structural_type.is_valid() {
            let (ty_raw, ref_handle, domains) =
                resolve_provider_operand_type(typed, graph, arg_op.structural_type, 0);
            type_args.push(ty_raw);
            type_arg_refs.push(ref_handle);
            type_arg_domains.push(domains);
        } else if let Some(integer) = &arg_op.integer
            && let Some(value) = integer.value_u64()
        {
            type_args.push(typed.typed.type_pool.intern_const_u64(value).raw());
            type_arg_refs.push(syntax_trees::types::TypeReferenceHandle::invalid());
            type_arg_domains.push(Vec::new());
        } else {
            type_args.push(0);
            type_arg_refs.push(syntax_trees::types::TypeReferenceHandle::invalid());
            type_arg_domains.push(Vec::new());
        }
    }
    (type_args, type_arg_refs, type_arg_domains)
}

fn resolve_provider_operand_type(
    typed: &mut symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    graph: &crate::declaration_selection::product_operands::ProductStaticOperandGraph,
    handle: arena::Handle<crate::declaration_selection::product_operands::ProductOperandType>,
    depth: usize,
) -> (u32, syntax_trees::types::TypeReferenceHandle, Vec<u32>) {
    use crate::declaration_selection::product_operands::ProductOperandType;
    use syntax_trees::item::Item;
    use typed_trees::side_table::TypeId;
    let invalid = syntax_trees::types::TypeReferenceHandle::invalid();
    if depth > 32 {
        return (0, invalid, Vec::new());
    }
    let Some(node) = graph.types.try_get(handle) else {
        return (0, invalid, Vec::new());
    };
    let unwrap_alias_ref = |typed: &symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
                            mut reference: syntax_trees::types::TypeReferenceHandle|
     -> syntax_trees::types::TypeReferenceHandle {
        for _ in 0..8 {
            if !reference.is_valid() {
                break;
            }
            if let syntax_trees::types::TypeReferenceNode::Named(_) =
                typed.ast.type_references.type_reference(reference)
                && let Some(symbol) = typed.resolved.type_symbol(&typed.dense_index, reference)
                && let Some(target) = typed.ast.root_item_handles().iter().find_map(|&item| {
                    if typed.resolved.item_symbol(&typed.dense_index, item) != Some(symbol) {
                        return None;
                    }
                    let Item::TypeAlias(alias) = typed.ast.root_item(item) else {
                        return None;
                    };
                    (alias.type_parameters.is_empty() && alias.expansion.is_valid())
                        .then_some(alias.expansion)
                })
            {
                reference = target;
                continue;
            }
            break;
        }
        reference
    };
    match node {
        ProductOperandType::Unit => (TypeId::UNIT.raw(), invalid, Vec::new()),
        ProductOperandType::Named(name_handle) => {
            let Some(name_entry) = graph.names.try_get(*name_handle) else {
                return (0, invalid, Vec::new());
            };
            let builtin = match name_entry.text.as_str() {
                "bool" => Some(TypeId::BOOL),
                "byte" | "u8" => Some(TypeId::U8),
                "u16" => Some(TypeId::U16),
                "u32" => Some(TypeId::U32),
                "u64" => Some(TypeId::U64),
                "i8" => Some(TypeId::I8),
                "i16" => Some(TypeId::I16),
                "i32" => Some(TypeId::I32),
                "i64" => Some(TypeId::I64),
                "f32" => Some(TypeId::F32),
                "f64" => Some(TypeId::F64),
                "address" => Some(TypeId::ADDRESS),
                _ => None,
            };
            if let Some(ty) = builtin {
                return (ty.raw(), invalid, Vec::new());
            }
            let Some(decl_span) = name_entry.declaration else {
                return (0, invalid, Vec::new());
            };
            let found = typed.ast.root_item_handles().iter().find_map(|&item| {
                let sym = typed.resolved.item_symbol(&typed.dense_index, item)?;
                match typed.ast.root_item(item) {
                    Item::Data(data) if data.name.source_span() == decl_span => {
                        Some((sym, invalid))
                    }
                    Item::TypeAlias(alias) if alias.name.source_span() == decl_span => {
                        let target =
                            if alias.type_parameters.is_empty() && alias.expansion.is_valid() {
                                unwrap_alias_ref(typed, alias.expansion)
                            } else {
                                invalid
                            };
                        Some((sym, target))
                    }
                    _ => None,
                }
            });
            let Some((sym, alias_ref)) = found else {
                return (0, invalid, Vec::new());
            };
            let ty_raw = typed
                .typed
                .symbol_type(sym.zero_based_index() as u32)
                .map_or(0, |ty| ty.raw());
            let mut domains = Vec::new();
            if alias_ref.is_valid()
                && let syntax_trees::types::TypeReferenceNode::Constrained { constraints, .. } =
                    typed.ast.type_references.type_reference(alias_ref)
            {
                let count = typed.ast.type_references.constraints(*constraints).len();
                for idx in 0..count {
                    if let Some(domain_sym) =
                        typed
                            .resolved
                            .constraint_domain(&typed.dense_index, alias_ref, idx)
                    {
                        domains.push(domain_sym.raw());
                    }
                }
                domains.sort_unstable();
                domains.dedup();
            }
            (ty_raw, alias_ref, domains)
        }
        ProductOperandType::Generic {
            name, arguments, ..
        } => {
            let Some(name_entry) = graph.names.try_get(*name) else {
                return (0, invalid, Vec::new());
            };
            let Some(decl_span) = name_entry.declaration else {
                return (0, invalid, Vec::new());
            };
            let Some(arg_handles) = graph.type_arguments.span(*arguments) else {
                return (0, invalid, Vec::new());
            };
            let mut resolved_args = Vec::with_capacity(arg_handles.len());
            for &child in arg_handles {
                let (child_raw, _, _) =
                    resolve_provider_operand_type(typed, graph, child, depth + 1);
                if child_raw == 0 {
                    return (0, invalid, Vec::new());
                }
                resolved_args.push(child_raw);
            }
            let target = typed.ast.root_item_handles().iter().find_map(|&item| {
                let sym = typed.resolved.item_symbol(&typed.dense_index, item)?;
                match typed.ast.root_item(item) {
                    Item::Data(data) if data.name.source_span() == decl_span => Some((sym, None)),
                    Item::TypeAlias(alias) if alias.name.source_span() == decl_span => {
                        Some((sym, Some(alias)))
                    }
                    _ => None,
                }
            });
            let Some((base_sym, alias_opt)) = target else {
                return (0, invalid, Vec::new());
            };
            if let Some(alias) = alias_opt {
                let params: Vec<String> = typed
                    .ast
                    .items
                    .type_parameters(alias.type_parameters)
                    .iter()
                    .map(|param| param.name.as_str(&typed.ast).to_owned())
                    .collect();
                let expanded = resolve_alias_expansion_type(
                    typed,
                    &params,
                    &resolved_args,
                    alias.expansion,
                    depth + 1,
                );
                return (expanded, invalid, Vec::new());
            }
            let ty = typed
                .typed
                .type_pool
                .intern_generic_instance(base_sym.raw(), &resolved_args);
            (ty.raw(), invalid, Vec::new())
        }
        ProductOperandType::CanonicalConst(value) => {
            if let Some(application_identity::const_value::DecodedCanonicalConstValue::Integer {
                value: integer,
                integer_type,
            }) = value.decode_encoding()
                && integer_type.name() == value.type_name
                && let Some(parsed) = integer.to_u64()
            {
                (
                    typed.typed.type_pool.intern_const_u64(parsed).raw(),
                    invalid,
                    Vec::new(),
                )
            } else {
                (0, invalid, Vec::new())
            }
        }
        ProductOperandType::Constrained { base, constraints } => {
            let (base_raw, base_ref, mut domains) =
                resolve_provider_operand_type(typed, graph, *base, depth + 1);
            if let Some(constraint_nodes) = graph.constraints.span(*constraints) {
                for constraint in constraint_nodes {
                    let name_handle = match constraint {
                        crate::declaration_selection::product_operands::ProductOperandConstraint::Named(h)
                        | crate::declaration_selection::product_operands::ProductOperandConstraint::Domain { name: h, .. } => Some(*h),
                        crate::declaration_selection::product_operands::ProductOperandConstraint::Arithmetic(_)
                        | crate::declaration_selection::product_operands::ProductOperandConstraint::Invalid => None,
                    };
                    if let Some(h) = name_handle
                        && let Some(decl_span) = graph.names.try_get(h).and_then(|e| e.declaration)
                        && let Some(sym) = typed.ast.root_item_handles().iter().find_map(|&item| {
                            let Item::Domain(domain) = typed.ast.root_item(item) else {
                                return None;
                            };
                            (domain.name.source_span() == decl_span)
                                .then(|| typed.resolved.item_symbol(&typed.dense_index, item))
                                .flatten()
                        })
                    {
                        domains.push(sym.raw());
                    }
                }
            }
            domains.sort_unstable();
            domains.dedup();
            (base_raw, base_ref, domains)
        }
        ProductOperandType::Invalid
        | ProductOperandType::Reference { .. }
        | ProductOperandType::Array { .. }
        | ProductOperandType::Slice(_)
        | ProductOperandType::Dynamic { .. }
        | ProductOperandType::ConstExpression(_) => (0, invalid, Vec::new()),
    }
}

fn resolve_alias_expansion_type(
    typed: &mut symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram,
    param_names: &[String],
    param_args: &[u32],
    reference: syntax_trees::types::TypeReferenceHandle,
    depth: usize,
) -> u32 {
    use syntax_trees::item::Item;
    use syntax_trees::types::TypeReferenceNode;
    use typed_trees::side_table::TypeId;
    if depth > 32 || !reference.is_valid() {
        return 0;
    }
    let node = typed.ast.type_references.type_reference(reference).clone();
    match node {
        TypeReferenceNode::Unit => TypeId::UNIT.raw(),
        TypeReferenceNode::Named(ident) => {
            let text = ident.as_str(&typed.ast);
            if let Some(index) = param_names.iter().position(|name| name == text)
                && let Some(&arg_raw) = param_args.get(index)
            {
                return arg_raw;
            }
            if let Some(sym) = typed.resolved.type_symbol(&typed.dense_index, reference)
                && let Some(expansion) = typed.ast.root_item_handles().iter().find_map(|&item| {
                    if typed.resolved.item_symbol(&typed.dense_index, item) != Some(sym) {
                        return None;
                    }
                    let Item::TypeAlias(alias) = typed.ast.root_item(item) else {
                        return None;
                    };
                    (alias.type_parameters.is_empty() && alias.expansion.is_valid())
                        .then_some(alias.expansion)
                })
            {
                return resolve_alias_expansion_type(typed, &[], &[], expansion, depth + 1);
            }
            typed
                .dense_index
                .type_reference_slot(reference)
                .and_then(|slot| typed.typed.type_reference_type(slot))
                .map_or(0, |ty| ty.raw())
        }
        TypeReferenceNode::Generic { arguments, .. } => {
            let arg_handles: Vec<_> = typed
                .ast
                .type_references
                .type_reference_handles(arguments)
                .to_vec();
            let mut resolved_args = Vec::with_capacity(arg_handles.len());
            for child in arg_handles {
                let child_raw =
                    resolve_alias_expansion_type(typed, param_names, param_args, child, depth + 1);
                if child_raw == 0 {
                    return 0;
                }
                resolved_args.push(child_raw);
            }
            let Some(base_sym) = typed.resolved.type_symbol(&typed.dense_index, reference) else {
                return 0;
            };
            let nested_alias = typed.ast.root_item_handles().iter().find_map(|&item| {
                if typed.resolved.item_symbol(&typed.dense_index, item) != Some(base_sym) {
                    return None;
                }
                let Item::TypeAlias(alias) = typed.ast.root_item(item) else {
                    return None;
                };
                let params: Vec<String> = typed
                    .ast
                    .items
                    .type_parameters(alias.type_parameters)
                    .iter()
                    .map(|param| param.name.as_str(&typed.ast).to_owned())
                    .collect();
                Some((params, alias.expansion))
            });
            if let Some((nested_params, nested_expansion)) = nested_alias {
                return resolve_alias_expansion_type(
                    typed,
                    &nested_params,
                    &resolved_args,
                    nested_expansion,
                    depth + 1,
                );
            }
            typed
                .typed
                .type_pool
                .intern_generic_instance(base_sym.raw(), &resolved_args)
                .raw()
        }
        TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstExpression(_) => typed
            .dense_index
            .type_reference_slot(reference)
            .and_then(|slot| typed.typed.type_reference_type(slot))
            .map_or(0, |ty| ty.raw()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::PackageKeyIdentity;
    use semantic_vocabulary::dependency_reach::{
        DependencyReach, DependencyServiceEdge, ExecutionReachPolicy,
    };

    #[test]
    fn subject_root_file_excludes_dependency_packages_unless_reviewing_all() {
        let mut files = crate::source_inputs::SourceMap::default();
        let subject_pkg = PackageKeyIdentity::from_digest([1u8; 32]).expect("subject digest");
        let dependency_pkg = PackageKeyIdentity::from_digest([2u8; 32]).expect("dependency digest");
        let subject_id = files
            .add_with_metadata(
                std::path::PathBuf::from("subject.omg"),
                String::new(),
                std::path::PathBuf::from("."),
                Some(subject_pkg),
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let dep_id = files
            .add_with_metadata(
                std::path::PathBuf::from("dep.omg"),
                String::new(),
                std::path::PathBuf::from("."),
                Some(dependency_pkg),
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let anon_id = files
            .add_with_metadata(
                std::path::PathBuf::from("anon.omg"),
                String::new(),
                std::path::PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let subject_file = files.get(subject_id).unwrap();
        let dep_file = files.get(dep_id).unwrap();
        let anon_file = files.get(anon_id).unwrap();

        assert!(is_subject_root_file(subject_file, Some(subject_pkg), false));
        assert!(!is_subject_root_file(dep_file, Some(subject_pkg), false));
        assert!(is_subject_root_file(dep_file, Some(subject_pkg), true));
        assert!(is_subject_root_file(anon_file, None, false));
        assert!(!is_subject_root_file(dep_file, None, false));
    }

    #[test]
    fn service_ceiling_requires_a_unique_parent_identity() {
        use semantic_vocabulary::ServiceId;
        use terminal_psi::{ServiceDeclaration, TerminalIdentityTableBuilder, TerminalModule};
        let mut module = TerminalModule::declarations();
        let mut names = TerminalIdentityTableBuilder::default();
        let parent = ServiceId::new(1).unwrap();
        let child = ServiceId::new(2).unwrap();
        let parent_identity = names.intern("Parent");
        module.interfaces.services = vec![
            ServiceDeclaration {
                id: parent,
                identity: parent_identity,
                parents: Vec::new(),
            },
            ServiceDeclaration {
                id: child,
                identity: names.intern("Child"),
                parents: vec![parent],
            },
        ];
        module.identities = names.build();
        let applications =
            |module: &TerminalModule| ceiling_applications(module, module.service(child).unwrap());
        assert_eq!(applications(&module).unwrap(), ["Child", "Parent"]);
        module.interfaces.services.push(ServiceDeclaration {
            id: ServiceId::new(3).unwrap(),
            identity: parent_identity,
            parents: Vec::new(),
        });
        assert!(applications(&module).is_err());
    }

    #[test]
    fn native_supply_requires_exact_formation_and_service_commitments() {
        use crate::declaration_selection::{
            BuildOperation, NativeBindingFormation, ProductDeclarationOperand,
            ProductDeclarationRequest,
        };
        use native_binding_declarations::NativeBindingOrigin;
        use semantic_vocabulary::source_selections::ProductTarget;

        let package = PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let request = Arc::new(ProductDeclarationRequest {
            source_span: Default::default(),
            operation: BuildOperation::NativeBinding,
            operands: vec![ProductDeclarationOperand {
                application: None,
                path: "Clock::now".into(),
                source_span: Default::default(),
            }]
            .into_boxed_slice(),
        });
        let mut formation = NativeBindingFormation {
            request: request.clone(),
            author: Default::default(),
            author_package: Some(package),
            root_scope: true,
            declaration_path: "build".into(),
            callable_identity: "build(@mutable Build)".into(),
            source_occurrence_digest: [9; 32],
            resolution_stratum: source_admission::SourceResolutionStratum::Base,
        };
        let mut files = crate::source_inputs::SourceMap::default();
        let source = files
            .add_checked_instance(
                "pkg/clock.omg".into(),
                "public boundary trait Clock { machine now() -> u64 reaches none; }",
                "pkg".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![source], vec![])
                .unwrap();
        let mut resolution = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(
            Arc::unwrap_or_clone(parsed.syntax.trees),
        );
        resolution.sources = Some(Arc::new(files.clone()));
        let indexed = syntax_trees_to_symbol_resolved_trees::index_product_declarations(resolution);
        let mut services = native_binding_declarations::BoundaryServices::new(
            &indexed.ast,
            &indexed.dense_index,
            &indexed.side_table,
            &files,
        );
        let resolved = services.named(None, "Clock::now").unwrap();
        let commitment = resolved.service.commitment();
        let mut selection = SideTableNativeBindingSelection {
            supplier_package: Some(package),
            target: ProductTarget::LinuxX86_64,
            resolved,
            locator: semantic_vocabulary::NativeBindingLocator::Syscall { number: 1 },
            source_span: Default::default(),
            origin: NativeBindingOrigin::Local {
                request,
                author: formation.author,
            },
        };
        let schemas = Some(commitment);
        let forms = std::slice::from_ref(&formation);
        let local = native_supply_selection(&selection, forms, schemas).unwrap();
        assert_eq!(local.service_declaration, commitment);
        assert_eq!(
            local.source_occurrence_digest,
            formation.source_occurrence_digest
        );
        assert_eq!(
            local.producer.callable_identity,
            formation.callable_identity
        );
        assert_eq!(
            local.requirement_identity,
            application_identity::type_identity::package_declaration_identity(
                package,
                "clock.omg::Clock::now",
            )
        );
        assert!(native_supply_selection(&selection, &[], schemas).is_err());
        assert!(native_supply_selection(&selection, forms, None).is_err());
        assert!(
            native_supply_selection(&selection, &[formation.clone(), formation.clone()], schemas)
                .is_err()
        );
        assert!(native_supply_selection(&selection, forms, Some([1; 32])).is_err());
        formation.source_occurrence_digest = [0; 32];
        assert!(native_supply_selection(&selection, &[formation.clone()], schemas).is_err());
        formation.source_occurrence_digest = [12; 32];
        selection.origin = NativeBindingOrigin::Captured {
            source: formation.seal(package).unwrap(),
            requirement_identity: local.requirement_identity.clone(),
            service_declaration: commitment,
        };
        let captured = native_supply_selection(&selection, &[], None).unwrap();
        assert_eq!(captured.service_declaration, commitment);
        assert_eq!(captured.requirement_identity, local.requirement_identity);
        assert_eq!(captured.source_occurrence_digest, [12; 32]);
        if let NativeBindingOrigin::Captured {
            service_declaration,
            ..
        } = &mut selection.origin
        {
            *service_declaration = [0; 32];
        }
        assert!(native_supply_selection(&selection, &[], None).is_err());
    }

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
        let unchanged = resolve_deferred_services(Arc::clone(&unchanged_policy), &[], &[])
            .expect("policy without deferred services should succeed");
        assert!(Arc::ptr_eq(&unchanged_policy, &unchanged));

        let root_deferred = Arc::new(ExecutionReachPolicy {
            root: Some(root_key),
            edges: vec![DependencyServiceEdge {
                requester: Some(root_key),
                package: child_key,
                alias: "child".to_owned(),
                max_reach: DependencyReach::default().with_deferred(["dep::Log".to_owned()]),
            }],
            ..Default::default()
        });
        let resolved = resolve_deferred_services(
            Arc::clone(&root_deferred),
            &[("dep::Log".to_owned(), vec!["app::log".to_owned()])],
            &[],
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

        let missing_err = resolve_deferred_services(root_deferred, &[], &[])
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
                max_reach: DependencyReach::default().with_deferred(["dep::Log".to_owned()]),
            }],
            ..Default::default()
        });
        let non_root_err = resolve_deferred_services(
            non_root_deferred,
            &[("dep::Log".to_owned(), vec!["app::log".to_owned()])],
            &[],
        )
        .expect_err("non-root unresolved deferred service must fail");
        assert_eq!(
            non_root_err[0].refusal_kind,
            Some(DriverRefusalKind::BuildRequestOperandInvalid.into())
        );
    }

    #[test]
    fn deferred_services_rejoin_only_the_requesters_own_declaration() {
        use semantic_vocabulary::dependency_reach::{
            DependencyReach, DependencyServiceDescription, DependencyServiceEdge,
            ExecutionReachPolicy,
        };
        let requester = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let supplier = PackageKeyIdentity::from_digest([3; 32]).unwrap();
        let path = "dep::Log".to_owned();
        let mut policy = ExecutionReachPolicy {
            service_descriptions: vec![
                DependencyServiceDescription {
                    requester: supplier,
                    path: path.clone(),
                    declaration: [3; 32],
                },
                DependencyServiceDescription {
                    requester,
                    path: path.clone(),
                    declaration: [2; 32],
                },
            ],
            edges: vec![DependencyServiceEdge {
                requester: Some(requester),
                package: supplier,
                alias: "leaf".into(),
                max_reach: DependencyReach::default().with_deferred([path.clone()]),
            }],
            ..Default::default()
        };
        let emitted = [
            ([2; 32], vec!["service#2".to_owned()]),
            ([3; 32], vec!["service#3".to_owned()]),
        ];
        let admitted = resolve_deferred_services(Arc::new(policy.clone()), &[], &emitted).unwrap();
        assert!(admitted.edges[0].max_reach.services().eq(["service#2"]));
        let unused =
            resolve_deferred_services(Arc::new(policy.clone()), &[], &emitted[1..]).unwrap();
        assert_eq!(unused.edges[0].max_reach, DependencyReach::default());
        policy.service_descriptions[0].requester = requester;
        assert!(resolve_deferred_services(Arc::new(policy), &[], &emitted).is_err());
    }

    #[test]
    fn deferred_services_keep_each_edges_normalized_ceiling_past_sixteen_edges() {
        let child = PackageKeyIdentity::from_digest([2; 32]).unwrap();
        let mut edges = (0..17)
            .map(|index| DependencyServiceEdge {
                requester: None,
                package: child,
                alias: format!("child{index}"),
                max_reach: DependencyReach::default().with_deferred(["dep::Log".to_owned()]),
            })
            .collect::<Vec<_>>();
        edges[16].max_reach = DependencyReach::from_checked_services(["app::clock".to_owned()])
            .with_deferred(["dep::Log".to_owned(), "dep::Read".to_owned()]);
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
        let missing = resolve_deferred_services(Arc::clone(&policy), &services[1..], &[])
            .expect_err("a missing service on the last edge must refuse the whole policy");
        assert!(missing[0].message.contains("child16"));
        assert!(missing[0].message.contains("dep::Read"));
        assert_eq!(
            policy.edges[0].max_reach.deferred_service_paths().next(),
            Some("dep::Log")
        );

        let allocation = Arc::as_ptr(&policy);
        let resolved = resolve_deferred_services(policy, &services, &[]).unwrap();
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
            source_span: build_span,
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
        let export_req = Arc::new(ProductDeclarationRequest {
            source_span: build_span,
            operation: BuildOperation::ProviderExport,
            operands: provider_req.operands.clone(),
        });
        let declared = vec![Arc::clone(&provider_req), Arc::clone(&export_req)];
        let executed = vec![
            ExecutedProductSelection {
                test_group: None,
                static_environment: None,
                target: Some(ProductTarget::LinuxX86_64),
                request: provider_req,
                selecting_machine: Some(build_span),
                composition: None,
            },
            ExecutedProductSelection {
                test_group: None,
                static_environment: None,
                target: None,
                request: export_req,
                selecting_machine: Some(build_span),
                composition: None,
            },
        ];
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
        assert_eq!(prepared.provider_exports.len(), 1);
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
