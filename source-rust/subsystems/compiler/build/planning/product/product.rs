// Assembles compiler inputs (`ProductStage`) from an opened `PlannedProduct`'s source
// capture, Build evaluation, and package graph, then publishes target-partitioned source
// judgments (`PublishedProduct` / `PublishedDeployment`).
//
// Targets with identical address models and CPU feature policies share one
// source judgment. Deployment publication also settles pending provider layouts,
// cross-package unsafe services and per-target entry contracts.
// `ComponentSuppliers` compiles independent dependency suppliers on demand under the root's
// optimization selections and proof-work budget.

// This module owns compiler input assembly, source/Psi publication, and supplier handoff
// for one Product. Target-level checking lives in `checked.rs`, and read-only outgoing
// boundary-operation queries live in `outgoing_operations.rs`.

mod checked;
mod outgoing_operations;
pub use checked::CheckedProduct;
pub use outgoing_operations::{
    CheckedEntry, CheckedEntryOutgoingOperations, CoverageGap, OutgoingBoundaryOperation,
    OutgoingCoverage, OutgoingOperationAssumption, OutgoingOperationBinding,
};

use super::super::PlannedProduct;
use compiler::{NativeApplicationSettings, Program, SourceNativeTarget, StageSource};
use declaration_scope::PackageDeclarationScope;
use diagnostics::Diagnostic;
use installation_conditions::InstallationEnvironmentAssumption;
use package_compilation::build_declarations::BuildDeclaration;
use package_compilation::optimization_requests::OptimizationSelections;
use retained_product_selections::RetainedProviderSelection;
use semantic_vocabulary::source_selections::ProductTarget;
use source_compiler::compile_product::source_targets::SourceTarget;
use source_compiler::compile_product::{
    NativeBindingInputs, PackageNativeBindings, ProductPolicyInputs, ProductSourceInputs,
};
use source_compiler::{CheckedDeployment, CheckedDeployments};
use source_declarations::declaration_selection::{
    DescribedProductEntry, ProductEntryBinding, RootBindingSelection,
};
use std::borrow::Cow;
use std::sync::Arc;
use target::TargetProfile;

/// The receiving declarations and deployment choices for one completed project Build.
pub struct ProductStage<'a> {
    pub(super) product: &'a PlannedProduct,
    optimizations: OptimizationSelections,
    targets: Vec<SourceTarget>, // Union of requested deployments plus targets referenced by entries, selections, or native bindings/exports.
    entries: Cow<'a, [ProductEntryBinding]>,
    deployments: Vec<&'static str>, // Canonical target names requested for this stage.
    build_host: ProductTarget,
    scope: Option<Arc<PackageDeclarationScope>>,
    build_scope: Option<PackageDeclarationScope>,
    defaults: Vec<RetainedProviderSelection>,
    native: Vec<PackageNativeBindings<'a>>,
    proof_index_expansion_terms: u64, // Upper bound inherited (never raised) by independent dependency suppliers.
    automatic_discharge: source_compiler::AutomaticDischargeMode,
    owned_syntax: std::cell::RefCell<Option<source_compiler::SourceSyntax>>, // Moved out of `PlannedProduct` for single-use builds so deferred parse pages drop after Psi.
    stdlib_ledgers: std::cell::RefCell<package_compilation::stdlib_bundle::StdlibLedgerSession>, // Session-owned stdlib proof-ledger cache and reuse policy for this Product stage.
}

/// Shared source publication and the Build that supplied its target rows.
pub struct PublishedProduct<'a> {
    stage: ProductStage<'a>,
    publications: Vec<CheckedDeployments>, // One entry per `(address_model, cpu_feature_policies)` partition.
}

fn published_target(
    publications: &[CheckedDeployments],
    profile: TargetProfile,
) -> Result<CheckedDeployment, Vec<Diagnostic>> {
    let name = profile.target_name();
    let publication = publications
        .iter()
        .find(|row| row.contains(name))
        .ok_or_else(|| {
            vec![
                Diagnostic::error(format!("no source publication for deployment `{name}`"))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;
    publication.for_target(name)
}

/// The source-issued provider demand for one target, kept with its originating Build.
pub struct PublishedDeployment<'a> {
    stage: std::rc::Rc<ProductStage<'a>>, // Shared across deployments issued from one `PublishedProduct::into_deployments`.
    profile: TargetProfile,
    publication: Result<CheckedDeployment, Vec<Diagnostic>>,
}

impl<'a> PublishedDeployment<'a> {
    pub fn stage(&self) -> &ProductStage<'a> {
        &self.stage
    }

    pub fn with_program<R>(
        self,
        assumptions: Vec<InstallationEnvironmentAssumption>,
        consume: impl FnOnce(Program<'_>) -> R,
    ) -> Result<R, Vec<Diagnostic>> {
        let publication = self.publication?;
        let program =
            self.stage
                .program_for_deployment(self.profile, publication, assumptions, None)?;
        Ok(consume(program))
    }
}

impl<'a> PublishedProduct<'a> {
    /// Issue each requested deployment before releasing the shared source judgment.
    pub fn into_deployments(self, profiles: &[TargetProfile]) -> Vec<PublishedDeployment<'a>> {
        let stage = std::rc::Rc::new(self.stage);
        profiles
            .iter()
            .map(|&profile| PublishedDeployment {
                stage: std::rc::Rc::clone(&stage),
                profile,
                publication: published_target(&self.publications, profile),
            })
            .collect()
    }

    pub fn stage(&self) -> &ProductStage<'a> {
        &self.stage
    }

    /// Post-Stage 06 directional wire compatibility report for this Product,
    /// when at least one `Build::require_wire_compatibility` demand executed.
    pub fn wire_protocol_report(
        &self,
    ) -> Option<&source_compiler::compile_product::WireProtocolReport> {
        self.publications
            .iter()
            .find_map(|publication| publication.compiled().wire_protocol_report.as_ref())
    }

    pub fn program(
        &self,
        profile: TargetProfile,
        assumptions: Vec<InstallationEnvironmentAssumption>,
    ) -> Result<Program<'_>, Vec<Diagnostic>> {
        let publication = published_target(&self.publications, profile)?;
        self.stage
            .program_for_deployment(profile, publication, assumptions, None)
    }
}

fn target_slot(profile: TargetProfile) -> Box<str> {
    let contract = profile.program_entry_slot().source_contract();
    format!("{}::{}", contract.owner, contract.slot_name).into_boxed_str()
}

pub(super) fn target_entry(
    profile: TargetProfile,
    declaration: &source_admission::RetainedDeclaration,
    machine_name: &str,
) -> ProductEntryBinding {
    let slot = target_slot(profile);
    ProductEntryBinding {
        source_span: declaration.source().source_span(declaration.span()),
        implementation: RootBindingSelection::Described(DescribedProductEntry {
            declaration: declaration.clone(),
            machine_name: Box::from(machine_name),
            slot: slot.clone(),
        }),
        slot,
    }
}

pub(super) fn authored_target_entry(
    profile: TargetProfile,
    source_span: source_text::SourceSpan,
    path: &str,
) -> ProductEntryBinding {
    ProductEntryBinding {
        source_span,
        slot: target_slot(profile),
        implementation: RootBindingSelection::AuthoredPath(Box::from(path)),
    }
}

impl PlannedProduct {
    /// Give the final consumer sole ownership of deferred parse pages. Once
    /// all targets have been assembled, no catalogue lookup remains. Keep
    /// admitted files and the package graph for binding and diagnostic sites.
    pub fn with_final_source<T>(
        mut self,
        profile: TargetProfile,
        consume: impl FnOnce(StageSource<'_>) -> Result<T, Vec<Diagnostic>>,
    ) -> Result<T, Vec<Diagnostic>> {
        self.release_catalogue();
        let syntax = std::mem::take(&mut self.source.parsed.syntax);
        self.product_stage(&[profile])
            .and_then(|stage| {
                let mut source = stage.source();
                Arc::make_mut(&mut source.parsed).syntax = syntax;
                consume(source)
            })
            .map_err(|mut rows| {
                self.attribute_diagnostics(&mut rows);
                rows
            })
    }

    /// Minimal `ProductStage` for dependency Build handoff declaration capture:
    /// skips cloning/validating transitive dependency provider defaults, native
    /// bindings, and target profiles that `PackageHandoffDeclarations::capture`
    /// never inspects.
    pub(crate) fn product_stage_for_handoff(
        &self,
        profile: TargetProfile,
    ) -> Result<ProductStage<'_>, Vec<Diagnostic>> {
        let profile_name = self.build_profile().target_name();
        let build_host = ProductTarget::from_canonical_name(profile_name).ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "the Build host profile `{profile_name}` has no source target identity"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;
        let configuration = &self.evaluated().configuration;
        Ok(ProductStage {
            product: self,
            entries: Cow::Borrowed(configuration.root_binding_requests.as_slice()),
            optimizations: configuration.settings.optimizations.clone(),
            targets: Vec::new(),
            deployments: vec![profile.target_name()],
            build_host,
            build_scope: None,
            scope: None,
            defaults: Vec::new(),
            native: Vec::new(),
            proof_index_expansion_terms: configuration.settings.proof_index_expansion_terms,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
            owned_syntax: std::cell::RefCell::new(None),
            stdlib_ledgers: std::cell::RefCell::new(
                package_compilation::stdlib_bundle::StdlibLedgerSession::new(
                    package_compilation::stdlib_bundle::StdlibReusePolicy::Enabled,
                ),
            ),
        })
    }

    pub fn product_stage(
        &self,
        deployments: &[TargetProfile],
    ) -> Result<ProductStage<'_>, Vec<Diagnostic>> {
        let packages = self.package_inputs();
        let (defaults, native) = match packages {
            Some(inputs) => inputs.admitted_product_providers_and_native_bindings()?,
            None => (Vec::new(), Vec::new()),
        };
        let profile = self.build_profile().target_name();
        let build_host = ProductTarget::from_canonical_name(profile).ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "the Build host profile `{profile}` has no source target identity"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;
        let configuration = &self.evaluated().configuration;
        let entries = match &self.source().default_product_entry {
            Some(main) => {
                configuration
                    .entry_schema
                    .check_default_entry()
                    .map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::BuildRefusalKind::ProductPlanningInvalid,
                        )]
                    })?;
                Cow::Owned(
                    deployments
                        .iter()
                        .map(|&profile| target_entry(profile, main, "main"))
                        .collect::<Vec<_>>(),
                )
            }
            None => Cow::Borrowed(configuration.root_binding_requests.as_slice()),
        };
        let mut bound_profiles = Vec::with_capacity(deployments.len());
        let mut include_profile = |profile: TargetProfile| {
            if !bound_profiles.contains(&profile) {
                bound_profiles.push(profile);
            }
        };
        for &profile in deployments {
            include_profile(profile);
        }
        for binding in entries.iter() {
            if let Ok(declaration) = target::ProgramEntrySlots::resolve(&binding.slot) {
                include_profile(declaration.owner);
            }
        }
        for selection in &configuration.product_selection_requests {
            if selection.test_group.is_none()
                && let Some(target) = selection.target
                && let Ok(profile) =
                    TargetProfile::from_canonical_target_name(target.canonical_name())
            {
                include_profile(profile);
            }
        }
        for binding in &configuration.native_binding_requests {
            if let Ok(profile) =
                TargetProfile::from_canonical_target_name(binding.target.canonical_name())
            {
                include_profile(profile);
            }
        }
        for export in &configuration.native_export_requests {
            if let Ok(profile) =
                TargetProfile::from_canonical_target_name(export.target.canonical_name())
            {
                include_profile(profile);
            }
        }
        let mut targets =
            package_compilation::source_imports::source_targets(packages, &bound_profiles)?;
        for (target, profile) in targets.iter_mut().zip(bound_profiles) {
            target.cpu_feature_policies =
                configuration
                    .settings
                    .cpu_feature_policies_for(profile)
                    .map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::BuildRefusalKind::ProductPlanningInvalid,
                        )]
                    })?;
        }
        Ok(ProductStage {
            product: self,
            entries,
            optimizations: configuration.settings.optimizations.clone(),
            targets,
            deployments: deployments
                .iter()
                .map(|target| target.target_name())
                .collect(),
            build_host,
            build_scope: packages.map(|inputs| {
                inputs.declaration_scope(
                    package_compilation::build_declarations::DependencyPurpose::Build,
                )
            }),
            scope: packages.map(|inputs| {
                let closure = inputs.dependency_closure();
                Arc::new(closure.declaration_permissions().with_package_names(
                    closure.packages().iter().filter_map(|&package| {
                        inputs
                            .package_name(package)
                            .map(|name| (package, name.to_owned()))
                    }),
                ))
            }),
            defaults,
            native,
            proof_index_expansion_terms: self
                .evaluated()
                .configuration
                .settings
                .proof_index_expansion_terms,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
            owned_syntax: std::cell::RefCell::new(None),
            stdlib_ledgers: std::cell::RefCell::new(
                package_compilation::stdlib_bundle::StdlibLedgerSession::new(
                    package_compilation::stdlib_bundle::StdlibReusePolicy::Enabled,
                ),
            ),
        })
    }
}

impl<'a> ProductStage<'a> {
    /// An application and each group own separate provider choices. Freeze the
    /// policy for this target once, before partitioning tests into execution cohorts.
    pub(super) fn test_group_selections(
        &self,
        group: &source_declarations::declaration_selection::TestGroupConfiguration,
        profile: TargetProfile,
    ) -> Arc<[source_declarations::declaration_selection::ExecutedProductSelection]> {
        use source_declarations::declaration_selection::BuildOperation;
        let configuration = &self.product.evaluated().configuration;
        let mut common = Vec::new();
        for selection in &configuration.product_selection_requests {
            match selection.request.operation {
                BuildOperation::ProviderSelection => continue,
                BuildOperation::ProviderReadiness
                | BuildOperation::RepresentationSelection
                | BuildOperation::ServiceExclusion
                | BuildOperation::ServiceAudit
                | BuildOperation::OptimizationSelection
                | BuildOperation::OptimizationReportRequest
                | BuildOperation::BoundaryAcceptance
                | BuildOperation::WireCompatibilityRequest
                | BuildOperation::LogWriteLine
                | BuildOperation::NativeBinding
                | BuildOperation::NativeExport
                | BuildOperation::TestGroupRegistration
                | BuildOperation::ParameterDescription
                | BuildOperation::FieldDescription
                | BuildOperation::CaseDescription
                | BuildOperation::ServiceDescription
                | BuildOperation::EnableUnsafe
                | BuildOperation::ProviderExport
                | BuildOperation::MathematicsExport => common.push(selection.clone()),
            }
        }
        let target_name = profile.target_name();
        common.extend(
            group
                .providers
                .iter()
                .filter(|provider| {
                    provider
                        .target
                        .is_none_or(|target| target.canonical_name() == target_name)
                })
                .cloned(),
        );
        common.into()
    }

    pub fn with_owned_syntax(self, syntax: source_compiler::SourceSyntax) -> Self {
        *self.owned_syntax.borrow_mut() = Some(syntax);
        self
    }

    pub fn release_frontend_caches(&self) {
        self.product.release_frontend_caches();
    }

    pub fn publish(
        self,
        advisories: &mut Vec<Diagnostic>,
        declaration_usage: &mut source_compiler::DeclarationUsageAdvisories,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<PublishedProduct<'a>, Vec<Diagnostic>> {
        self.product.release_frontend_caches();
        let partitions = self.source_partitions(self.deployments.iter().copied())?;
        let partition_count = partitions.len();
        let mut publications = Vec::with_capacity(partition_count);
        for (partition_index, targets) in partitions.into_iter().enumerate() {
            let consume_syntax = partition_index + 1 == partition_count;
            let publication = self.compile_partition_inner(
                &targets,
                &targets,
                Some(declaration_usage),
                timings,
                false,
                consume_syntax,
                true,
            )?;
            advisories.extend(publication.compiled().advisories.iter().cloned());
            publications.push(publication);
        }
        self.owned_syntax.borrow_mut().take();
        Ok(PublishedProduct {
            stage: self,
            publications,
        })
    }

    // Address representation and folded CPU queries are fixed before checking.
    // Share the judgment only among deployments with identical lowering inputs.
    fn source_partitions(
        &self,
        names: impl Iterator<Item = &'static str>,
    ) -> Result<Vec<Vec<&'static str>>, Vec<Diagnostic>> {
        let mut partitions = Vec::new();
        let mut keys = Vec::new();
        for name in names {
            let target = self
                .targets
                .iter()
                .find(|target| target.name == name)
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(format!("missing source target `{name}`"))
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::ProductPlanningInvalid,
                            ),
                    ]
                })?;
            let key = (
                target
                    .address_model
                    .as_ref()
                    .map(|model| model.carrier.bits()),
                target.cpu_feature_policies,
            );
            if let Some(index) = keys.iter().position(|existing| *existing == key) {
                let partition: &mut Vec<_> = &mut partitions[index];
                partition.push(name);
            } else {
                keys.push(key);
                partitions.push(vec![name]);
            }
        }
        if partitions.is_empty() {
            partitions.push(Vec::new());
        }
        Ok(partitions)
    }

    // Source errors belong to the partition. Entry selection and provider
    // reach errors belong only to the deployment that requested them.
    fn compile_partition_inner(
        &self,
        calling: &[&'static str],
        realization: &[&str],
        usage: Option<&mut source_compiler::DeclarationUsageAdvisories>,
        timings: &mut source_compiler::CompileTimings,
        skip_optimizations: bool,
        consume_syntax: bool,
        allow_stdlib_proofs: bool,
    ) -> Result<CheckedDeployments, Vec<Diagnostic>> {
        let mut source = self.source_with_mode(consume_syntax);
        source.product.calling_targets = calling;
        source.product.realization_targets = realization;
        if skip_optimizations {
            source.product.optimizations = Default::default();
        }
        let stdlib_session = if allow_stdlib_proofs {
            let mut candidate_targets: Vec<&str> = Vec::with_capacity(calling.len() + 1);
            for &target in &self.deployments {
                if calling.contains(&target) || calling.is_empty() {
                    candidate_targets.push(target);
                }
            }
            for &target in calling {
                if !candidate_targets.contains(&target) {
                    candidate_targets.push(target);
                }
            }
            let mut ledgers = Vec::new();
            for target in candidate_targets {
                ledgers.extend(self.stdlib_proof_ledgers(target));
            }
            (!ledgers.is_empty()).then(|| {
                source_compiler::ProofSession::for_stdlib_reuse(
                    compiler_identity::compiler_identity(),
                    ledgers,
                )
            })
        } else {
            None
        };
        source.compile_deployments(stdlib_session.as_ref(), usage, timings)
    }

    /// Loads verified zero-copy `mmap` Format 332 proof ledgers for any bundled
    /// `omega::` packages present in this Product's live source graph.
    /// Returns empty when `--verify`, `--floor-only`, or absent/mismatched.
    pub fn stdlib_proof_ledgers(
        &self,
        target_name: &str,
    ) -> Vec<Arc<terminal_codec::proof_ledger::MappedProofLedger>> {
        let mut ledger_session = self.stdlib_ledgers.borrow_mut();
        if self.automatic_discharge == source_compiler::AutomaticDischargeMode::FloorOnly
            || ledger_session.shipped_stdlib_dir().is_none()
        {
            return Vec::new();
        }
        let Ok(library_root) = package_compilation::toolchain_library::root() else {
            return Vec::new();
        };
        let Ok(core_root) = package_compilation::toolchain_library::core_root() else {
            return Vec::new();
        };
        let Ok(catalog) =
            package_compilation::stdlib_bundle::bundled_package_entries(&library_root)
        else {
            return Vec::new();
        };
        let core_capture = match self
            .product
            .package_inputs()
            .and_then(|inputs| inputs.captured_source_tree(&core_root))
            .map(Arc::clone)
        {
            Some(tree) => tree,
            None => {
                match package_compilation::toolchain_library::capture_member(
                    &library_root,
                    "core",
                    Default::default(),
                ) {
                    Ok(captured) => Arc::clone(captured.tree()),
                    Err(_) => return Vec::new(),
                }
            }
        };

        let mut selected_bundled: Vec<(
            String,
            Arc<build_consent::source_acquisition::capture::CapturedSourceTree>,
        )> = Vec::new();
        if let Some(inputs) = self.product.package_inputs() {
            for (_, package_root) in inputs.packages() {
                let Ok(relative) = package_root.strip_prefix(&library_root) else {
                    continue;
                };
                let Some(dir_name) = relative.to_str() else {
                    continue;
                };
                let Some((pkg_name, _)) = catalog.iter().find(|(_, dir)| dir == dir_name) else {
                    continue;
                };
                if selected_bundled
                    .iter()
                    .any(|(existing, _)| existing == pkg_name)
                {
                    continue;
                }
                if let Some(tree) = inputs.captured_source_tree(package_root) {
                    selected_bundled.push((pkg_name.clone(), Arc::clone(tree)));
                }
            }
        }
        // Core has its own distribution product. Verify it against the same
        // captured core used for every selected package. Reject the set if
        // any of its required products fails admission.
        selected_bundled.push(("core".into(), Arc::clone(&core_capture)));
        let mut ledgers = Vec::new();
        for (package_name, tree) in selected_bundled {
            for product in package_compilation::stdlib_bundle::bundled_products(&package_name) {
                let Some(ledger) = ledger_session.load_verified_product_ledger(
                    product.name(),
                    target_name,
                    &tree,
                    &core_capture,
                ) else {
                    return Vec::new();
                };
                ledgers.push(ledger);
            }
        }
        ledgers
    }

    pub(super) fn program_for_deployment(
        &self,
        profile: TargetProfile,
        deployment: CheckedDeployment,
        assumptions: Vec<InstallationEnvironmentAssumption>,
        grant: Option<provider_admission::IsolatedExecutionGrant>,
    ) -> Result<Program<'_>, Vec<Diagnostic>> {
        self.program_for_deployment_consent(profile, deployment, assumptions, grant, true)
    }

    pub(super) fn program_for_deployment_consent(
        &self,
        profile: TargetProfile,
        deployment: CheckedDeployment,
        assumptions: Vec<InstallationEnvironmentAssumption>,
        grant: Option<provider_admission::IsolatedExecutionGrant>,
        require_runtime_consent: bool,
    ) -> Result<Program<'_>, Vec<Diagnostic>> {
        let mut target = self.native_target(profile, assumptions)?;
        target.isolated_execution_grant = grant;
        let runtime_consent = if require_runtime_consent {
            self.runtime_consent(profile)?
        } else {
            self.optional_runtime_consent(profile)?
        };
        Ok(Program::SideTableCheckedSource {
            compiled: deployment.compiled,
            subject: deployment.subject,
            suppliers: self,
            runtime_consent,
            target,
        })
    }

    pub fn optimizations(&self) -> &OptimizationSelections {
        &self.optimizations
    }

    pub fn set_automatic_discharge(&mut self, mode: source_compiler::AutomaticDischargeMode) {
        self.automatic_discharge = mode;
    }

    pub fn set_stdlib_reuse(
        &mut self,
        policy: package_compilation::stdlib_bundle::StdlibReusePolicy,
    ) {
        self.stdlib_ledgers.get_mut().set_policy(policy);
    }

    pub fn artifact_only(&self) -> bool {
        self.product
            .evaluated()
            .configuration
            .entry_schema
            .artifact_only()
    }

    pub fn produce_build_provider(
        self,
        profile: TargetProfile,
        declaration_path: &str,
    ) -> Result<source_compiler::publication::ProducedBuildProvider, Vec<Diagnostic>> {
        let target_name = profile.target_name();
        let source = self.source();
        if !source.product.calling_targets.contains(&target_name) {
            return Err(vec![
                Diagnostic::error(format!(
                    "build provider deployment target `{target_name}` is not in the Product's calling targets"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]);
        }
        let package = source.product.subject.ok_or_else(|| {
            vec![
                Diagnostic::error("build provider Product has no package identity")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;
        let mut timings = source_compiler::CompileTimings::default();
        let compiled = source_compiler::compile_product::compile_product_via_side_tables(
            &source,
            None,
            &mut timings,
        )?;
        let module = compiled.psi.semantic_module();
        let requested = module.identities.index_of(declaration_path);
        let mut exports = module.interfaces.provider_exports.iter().filter(|entry| {
            Some(entry.provider_identity) == requested
                || Some(entry.provider_declaration) == requested
        });
        if let Some(export) = exports.next().filter(|_| exports.next().is_none()) {
            let path = module
                .identities
                .text(export.provider_identity)
                .filter(|text| !text.is_empty())
                .unwrap_or(declaration_path)
                .to_owned();
            let declaration = module
                .identities
                .text(export.provider_declaration)
                .filter(|text| !text.is_empty())
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "exported build provider is missing its declaration identity",
                        )
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                    ]
                })?
                .to_owned();
            let requirement = module
                .identities
                .text(export.schema_declaration)
                .filter(|text| !text.is_empty())
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "exported build provider is missing its requirement identity",
                        )
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                    ]
                })?
                .to_owned();
            let application = module
                .identities
                .text(export.schema_application)
                .unwrap_or("")
                .to_owned();
            let code = (!export.members.is_empty()).then(|| Arc::clone(&compiled.psi));
            return Ok(source_compiler::publication::ProducedBuildProvider::new(
                code,
                path,
                package,
                declaration,
                requirement,
                application,
            ));
        }
        let suffix = format!("::{declaration_path}");
        let matching_candidates: Vec<_> = module
            .interfaces
            .provider_candidates
            .iter()
            .filter(|candidate| {
                module
                    .identities
                    .text(candidate.provider_declaration.identity())
                    .is_some_and(|text| text == declaration_path || text.ends_with(&suffix))
            })
            .collect();
        if matching_candidates.is_empty() {
            return Err(vec![
                Diagnostic::error(format!(
                    "build provider declaration `{declaration_path}` was not exported by its Product"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]);
        }
        let first_declaration = &matching_candidates[0].provider_declaration;
        if matching_candidates
            .iter()
            .any(|candidate| &candidate.provider_declaration != first_declaration)
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "build provider declaration `{declaration_path}` is ambiguous in its Product"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]);
        }
        let declaration = module
            .identities
            .text(first_declaration.identity())
            .filter(|text| !text.is_empty())
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "build provider candidate is missing its declaration identity",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
            })?
            .to_owned();
        let requirement_text = module
            .identities
            .text(matching_candidates[0].requirement_identity)
            .filter(|text| !text.is_empty())
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "build provider candidate is missing its requirement identity",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
            })?;
        let trait_name = requirement_text
            .rsplit_once("::")
            .map(|(owner, _)| owner.rsplit("::").next().unwrap_or(owner))
            .unwrap_or(requirement_text);
        let (requirement, application) = module
            .interfaces
            .service_schemas
            .iter()
            .find(|schema| schema.surface.identities.text(schema.surface.trait_name) == trait_name)
            .and_then(|schema| {
                Some((
                    module.identities.text(schema.declaration)?.to_owned(),
                    module
                        .identities
                        .text(schema.application)
                        .unwrap_or("")
                        .to_owned(),
                ))
            })
            .unwrap_or_else(|| {
                use application_identity::type_identity::encoding::{
                    CoordinateTag, atom, byte_atom, compound,
                };
                use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
                let canonical = source
                    .parsed
                    .files
                    .selected_files()
                    .find_map(|file| {
                        let core = source.parsed.files.bundled_core_file(file.source_id)?;
                        let digest = core.core_revision_digest()?;
                        file.source
                            .contains(&format!("trait {trait_name}"))
                            .then(|| {
                                compound(
                                    NameForm::Nominal,
                                    [
                                        byte_atom(OwnerForm::ToolchainSource, digest),
                                        atom(CoordinateTag::Path, trait_name),
                                    ],
                                )
                            })
                    })
                    .unwrap_or_else(|| trait_name.to_owned());
                (canonical, trait_name.to_owned())
            });
        Ok(source_compiler::publication::ProducedBuildProvider::new(
            Some(Arc::clone(&compiled.psi)),
            declaration_path.to_owned(),
            package,
            declaration,
            requirement,
            application,
        ))
    }

    pub fn deployment_targets(&self) -> &[&'static str] {
        &self.deployments
    }

    /// Whether the Build binds a program entry for `profile`.
    fn binds_entry(&self, profile: TargetProfile) -> bool {
        self.entries.iter().any(|entry| {
            target::ProgramEntrySlots::resolve(&entry.slot).is_ok_and(|slot| slot.owner == profile)
        })
    }

    pub fn source(&self) -> StageSource<'_> {
        self.source_with_mode(false)
    }

    /// Build a `StageSource` that moves any owned `SourceSyntax` out of this
    /// stage so deferred parse pages are consumed in place and dropped after Psi.
    pub fn source_consuming(&self) -> StageSource<'_> {
        self.source_with_mode(true)
    }

    fn source_with_mode(&self, consume_syntax: bool) -> StageSource<'_> {
        let source = self.product.source();
        let build = &self.product.evaluated().configuration;
        let parsed = {
            let mut owned = self.owned_syntax.borrow_mut();
            if let Some(syntax) = if consume_syntax {
                owned.take()
            } else {
                owned.clone()
            } {
                source_compiler::ParsedStageSources {
                    syntax,
                    files: Arc::clone(&source.parsed.files),
                    roots: source.parsed.roots.clone(),
                    imports: source.parsed.imports.clone(),
                }
            } else {
                source.parsed.clone()
            }
        };
        StageSource {
            parsed: Arc::new(parsed),
            product: ProductSourceInputs {
                reach_policy: {
                    let mut policy = self
                        .product
                        .package_inputs()
                        .map(|inputs| {
                            inputs.execution_reach_policy(
                                package_compilation::build_declarations::DependencyPurpose::Product,
                            )
                        })
                        .unwrap_or_default();
                    policy.insert_enabled_unsafe(policy.root, build.enabled_unsafe_atoms);
                    std::sync::Arc::new(policy)
                },
                declaration_scope: self.scope.clone(),
                build_host: self.build_host,
                build_accounting: Some(&self.product.evaluated().source_completion_accounting),
                targets: &self.targets,
                realization_targets: &self.deployments,
                calling_targets: &self.deployments,
                subject: self
                    .product
                    .package_inputs()
                    .map(|inputs| inputs.root())
                    .or_else(|| source.build_owner())
                    .or_else(|| {
                        source.parsed.files.selected_files().find_map(|file| {
                            (file.origin == source_admission::SourceOrigin::User
                                && file.dependency_scope
                                    == source_provenance::DependencyScope::Product)
                                .then_some(file.package_identity)
                                .flatten()
                        })
                    }),
                root_binding_requests: &self.entries,
                policy: ProductPolicyInputs {
                    include_core_runtime: false,
                    activation_owner: source.build_owner(),
                    activation_scope: self.build_scope.as_ref(),
                    activation: build.selected_build_declaration(),
                    declared: &build.declared_product_selections,
                    executed: &build.product_selection_requests,
                    native_bindings: &build.native_binding_requests,
                    native_exports: &build.native_export_requests,
                    exclusions: &build.behavior_exclusion_requests,
                },
                default_provider_selections: &self.defaults,
                native_bindings: NativeBindingInputs {
                    formations: &build.native_formations,
                    evaluation: build.native_binding_evaluation.as_ref(),
                    packages: &self.native,
                },
                optimizations: self.optimizations.project_psi().selections().clone(),
                proof_index_expansion_terms: self.proof_index_expansion_terms,
                automatic_discharge: self.automatic_discharge,
            },
        }
    }

    /// The chosen source deployment receives its own settings and reviewed installation conditions.
    pub fn program(
        &self,
        profile: TargetProfile,
        installation_assumptions: Vec<InstallationEnvironmentAssumption>,
    ) -> Result<Program<'_>, Vec<Diagnostic>> {
        Ok(Program::Source {
            source: self.source(),
            suppliers: self,
            runtime_consent: self.runtime_consent(profile)?,
            target: self.native_target(profile, installation_assumptions)?,
        })
    }

    pub(super) fn optional_runtime_consent(
        &self,
        profile: TargetProfile,
    ) -> Result<
        Option<&review_evidence::permission_acceptance::TerminalPermissionAcceptance>,
        Vec<Diagnostic>,
    > {
        self.product
            .runtime_consents
            .as_ref()
            .and_then(|consents| {
                consents.iter().find_map(|row| match row {
                    Ok(consent) if consent.target == profile => Some(Ok(consent)),
                    Err((target, errors)) if *target == profile => Some(Err(errors.clone())),
                    _ => None,
                })
            })
            .transpose()
    }

    pub(super) fn runtime_consent(
        &self,
        profile: TargetProfile,
    ) -> Result<
        Option<&review_evidence::permission_acceptance::TerminalPermissionAcceptance>,
        Vec<Diagnostic>,
    > {
        self.product
            .runtime_consents
            .as_ref()
            .map(|consents| {
                consents
                    .iter()
                    .find_map(|row| match row {
                        Ok(consent) if consent.target == profile => Some(Ok(consent)),
                        Err((target, errors)) if *target == profile => Some(Err(errors.clone())),
                        _ => None,
                    })
                    .ok_or_else(|| {
                        vec![
                            Diagnostic::error(format!(
                                "the locked Product has no accepted runtime policy for {}",
                                profile.target_name()
                            ))
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::ProductPlanningInvalid,
                            ),
                        ]
                    })?
            })
            .transpose()
    }

    pub(super) fn native_target(
        &self,
        profile: TargetProfile,
        installation_assumptions: Vec<InstallationEnvironmentAssumption>,
    ) -> Result<SourceNativeTarget<'_>, Vec<Diagnostic>> {
        let build = &self.product.evaluated().configuration;
        let settings = &build.settings;
        let name = match build.project_declaration.as_ref() {
            Some(BuildDeclaration::Application(application)) => {
                Some(application.name.as_str().to_owned())
            }
            Some(BuildDeclaration::SharedLibrary(library)) => {
                Some(library.name.as_str().to_owned())
            }
            _ => None,
        };
        let foreign_shared_library = match build.project_declaration.as_ref() {
            Some(BuildDeclaration::SharedLibrary(library)) => {
                let target_name = profile.target_name();
                let (file_name, library_name) = match profile.native_target().object_format {
                    target::ObjectFormat::Coff => {
                        let file = format!("{}.dll", library.name.as_str());
                        let bytes = file.as_bytes().to_vec();
                        (file, bytes)
                    }
                    target::ObjectFormat::Elf => {
                        let file = format!("lib{}.so", library.name.as_str());
                        let bytes = file.as_bytes().to_vec();
                        (file, bytes)
                    }
                    target::ObjectFormat::MachO => {
                        let file = format!("lib{}.dylib", library.name.as_str());
                        let install_name = format!("@rpath/{file}").into_bytes();
                        (file, install_name)
                    }
                    target::ObjectFormat::AlphaTape => {
                        return Err(vec![
                            Diagnostic::error(
                                "Alpha tapes do not support shared libraries".to_owned(),
                            )
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::ProductPlanningInvalid,
                            ),
                        ]);
                    }
                    target::ObjectFormat::WasmModule | target::ObjectFormat::WasmComponent => {
                        let file = format!("{}.wasm", library.name.as_str());
                        let bytes = file.as_bytes().to_vec();
                        (file, bytes)
                    }
                };
                let exports = build
                    .native_export_requests
                    .iter()
                    .filter(|export| export.target.canonical_name() == target_name)
                    .map(|export| {
                        let declaration_path = export
                            .request
                            .operands
                            .first()
                            .map(|operand| operand.path.as_ref().to_owned())
                            .unwrap_or_default();
                        let (export_name, ordinal, section) = match &export.locator {
                            semantic_vocabulary::ForeignExportCandidate::PeByName {
                                export,
                                section,
                            } => (export.clone(), None, section.clone()),
                            semantic_vocabulary::ForeignExportCandidate::PeByOrdinal {
                                ordinal,
                                export,
                                section,
                            } => (export.clone(), Some(*ordinal), section.clone()),
                            semantic_vocabulary::ForeignExportCandidate::ElfVersioned {
                                symbol,
                                section,
                                ..
                            } => (symbol.clone(), None, section.clone()),
                            semantic_vocabulary::ForeignExportCandidate::MachOSymbol {
                                symbol,
                                section,
                            } => (symbol.clone(), None, section.clone()),
                            semantic_vocabulary::ForeignExportCandidate::WasmExport { name } => {
                                (name.clone(), None, Vec::new())
                            }
                        };
                        target::ForeignSharedLibraryExportRequest {
                            declaration_path,
                            target: target::ForeignSharedLibraryExportTarget::Unresolved,
                            export_name,
                            ordinal,
                            section,
                        }
                    })
                    .collect();
                Some(target::ForeignSharedLibraryRequest {
                    library_name,
                    file_name,
                    exports,
                })
            }
            _ => None,
        };
        let policies = settings
            .cpu_feature_policies_for(profile)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
            })?;
        let (x86_features, x86_disabled_features, aarch64_features, aarch64_disabled_features) =
            match policies {
                Some(target::TargetCpuFeaturePolicies::X86_64 {
                    guaranteed,
                    disabled,
                }) => (
                    guaranteed,
                    disabled,
                    target::Aarch64FeatureSet::EMPTY,
                    target::Aarch64FeatureSet::EMPTY,
                ),
                Some(target::TargetCpuFeaturePolicies::Aarch64 {
                    guaranteed,
                    disabled,
                }) => (
                    target::X86FeatureSet::EMPTY,
                    target::X86FeatureSet::EMPTY,
                    guaranteed,
                    disabled,
                ),
                _ => (
                    settings.x86_deployment_claim.x86_features(profile),
                    target::X86FeatureSet::EMPTY,
                    target::Aarch64FeatureSet::EMPTY,
                    target::Aarch64FeatureSet::EMPTY,
                ),
            };
        Ok(SourceNativeTarget {
            profile,
            settings: NativeApplicationSettings {
                application: target::NativeApplicationMetadata {
                    name,
                    intent: settings.application_intent,
                    identifier: settings.application_identifier.clone(),
                    subsystem: settings.subsystem,
                    elf_interpreter: settings.elf_interpreters.effective(profile),
                    foreign_shared_library,
                    wasm_provider_exports: Vec::new(),
                },
                optimizations: &self.optimizations,
                x86_features,
                x86_disabled_features,
                aarch64_features,
                aarch64_disabled_features,
                x86_scalar_fma_provider: settings
                    .x86_deployment_claim
                    .admit_for(Some(profile))
                    .map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::BuildRefusalKind::ProductPlanningInvalid,
                        )]
                    })?,
            },
            isolated_execution_grant: None,
            package_permissions: self.scope.as_deref().cloned(),
            semantic_bindings: self
                .product
                .package_inputs()
                .into_iter()
                .flat_map(|inputs| inputs.accepted_semantic_bindings().cloned())
                .collect(),
            installation_assumptions,
        })
    }
}

// Route direct supplier requests through the same receiving stage as native publication.
impl compiler::ComponentSuppliers for PlannedProduct {
    fn publish(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
        profile: TargetProfile,
    ) -> Result<compiler::ComponentSourcePublication, Vec<Diagnostic>> {
        let stage = self.product_stage(&[profile])?;
        compiler::ComponentSuppliers::publish(&stage, package, profile)
    }
}

impl compiler::ComponentSuppliers for ProductStage<'_> {
    fn publish(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
        profile: TargetProfile,
    ) -> Result<compiler::ComponentSourcePublication, Vec<Diagnostic>> {
        let supplier = lookup_supplier_index(&self.product.suppliers, package)
            .map(|index| &self.product.suppliers[index].1)
            .ok_or_else(|| {
                vec![Diagnostic::error(
                    "independent provider is outside the receiving Product's captured package graph",
                ).with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid)]
            })?;
        let mut stage = supplier.product_stage(&[profile])?;
        // The root Build selects rewrites for both supplier Psi and native code.
        stage.optimizations.clone_from(&self.optimizations);
        // Dependencies cannot increase the root Build's proof-work grant
        // (wiki/spec/build/configuration.md#proof-work-policy).
        stage.proof_index_expansion_terms = stage
            .proof_index_expansion_terms
            .min(self.proof_index_expansion_terms);
        let proof_session =
            source_compiler::ProofSession::new(compiler_identity::compiler_identity(), None);
        let published = source_compiler::compile_for_target_with_proof_session(
            stage.source(),
            profile.target_name(),
            Some(&proof_session),
            None,
            None,
            &mut Default::default(),
        )?;
        if published.subject() != Some(package) {
            return Err(vec![
                Diagnostic::error("independent supplier has a different package owner")
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]);
        }
        let (artifact, providers, exclusions) = published.into_parts();
        let producer =
            psi_authorization::HostProducerTrust::accept("current dependency Product compilation");
        let authorization = psi_authorization::authorize_terminal_artifact(
            artifact,
            Some(&producer),
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason.to_string())
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;
        let choices = stage.native_target(profile, Vec::new())?;
        Ok(compiler::ComponentSourcePublication {
            package,
            authorization,
            providers,
            exclusions,
            optimizations: choices.settings.optimizations.clone(),
            x86_features: choices.settings.x86_features,
            x86_disabled_features: choices.settings.x86_disabled_features,
            aarch64_features: choices.settings.aarch64_features,
            aarch64_disabled_features: choices.settings.aarch64_disabled_features,
            x86_scalar_fma_provider: choices.settings.x86_scalar_fma_provider,
            package_permissions: choices.package_permissions,
            semantic_bindings: choices.semantic_bindings,
        })
    }
}

// Requires `suppliers` to be sorted ascending by `PackageKeyIdentity`.
fn lookup_supplier_index<T>(
    suppliers: &[(semantic_vocabulary::PackageKeyIdentity, T)],
    package: semantic_vocabulary::PackageKeyIdentity,
) -> Option<usize> {
    let first = suppliers.first()?;
    match first.0.cmp(&package) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = suppliers.len() - 1;
    if last_index == 0 {
        return None;
    }
    match suppliers[last_index].0.cmp(&package) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return None;
    }
    suppliers[1..last_index]
        .binary_search_by_key(&package, |(key, _)| *key)
        .ok()
        .map(|offset| offset + 1)
}

#[cfg(test)]
mod mathematics_export_end_to_end_tests {
    use super::*;
    use package_manager::project::{ProjectInput, open_products};
    use source_declarations::declaration_selection::BuildOperation;

    fn write_temp_project(
        prefix: &str,
        files: &[(&str, &str)],
    ) -> platform_custody::temporary_directory::TemporaryDirectory {
        let temp = platform_custody::temporary_directory::TemporaryDirectory::create(prefix, false)
            .unwrap();
        for &(relative_path, contents) in files {
            let destination = temp.path().join(relative_path);
            if let Some(parent) = destination.parent() {
                std::fs::create_dir_all(parent).unwrap();
            }
            std::fs::write(destination, contents).unwrap();
        }
        temp
    }

    #[test]
    fn executed_helper_export_mathematics_resolves_polymorphic_let_and_ignores_unexecuted_paths() {
        let cantor = "\
use {omega}/language/core/proof/foundation.omg as foundation;
public let identity_poly<u: |foundation|::Level, A: |foundation|::Type<u>>(x: A): A = x;
public let unexecuted_def(): bool8 = true;
public let uncalled_def(): bool8 = true;
let private_def(): bool8 = true;
public boundary let axiom_def(): bool8;
public machine ordinary_machine() -> u32 { 0u32 }
";
        let build = "\
use cantor.omg as cantor;

machine register_exports(builder: @mutable BuildPlan) {
    Build::export_mathematics::<|cantor|::identity_poly>(builder);
}

machine unused_helper(builder: @mutable BuildPlan) {
    Build::export_mathematics::<|cantor|::uncalled_def>(builder);
}

machine should_export(flag: bool8) -> bool8 {
    flag
}

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: \"cantor\" };
    register_exports(builder);
    match should_export(false) {
        true -> {
            Build::export_mathematics::<|cantor|::unexecuted_def>(builder);
        },
        false -> {}
    };
}
";
        let temp = write_temp_project(
            "omega-export-math-e2e",
            &[("build.omg", build), ("cantor.omg", cantor)],
        );
        let entry = temp.path().join("build.omg");
        let profile = TargetProfile::WindowsX64;
        let products = open_products(
            ProjectInput::File(&entry),
            &[profile],
            true,
            true,
            &temp.path().join("out"),
            Default::default(),
        )
        .expect(
            "Build must record Build::export_mathematics without instantiating polymorphic let",
        );
        let product = products.select(profile).expect("selected product");
        let math_selections: Vec<_> = product
            .evaluated()
            .configuration
            .product_selection_requests
            .iter()
            .filter(|selection| selection.request.operation == BuildOperation::MathematicsExport)
            .collect();
        assert_eq!(math_selections.len(), 1);
        assert_eq!(
            math_selections[0].request.operands[0].path.as_ref(),
            "|cantor|::identity_poly"
        );
        assert!(math_selections[0].selecting_machine.is_some());

        let stage = product
            .product_stage(&[profile])
            .expect("product stage builds cleanly");
        let mut advisories = Vec::new();
        let mut usage = source_compiler::DeclarationUsageAdvisories::default();
        let mut timings = source_compiler::CompileTimings::default();
        stage
            .publish(&mut advisories, &mut usage, &mut timings)
            .expect("Product resolution admits public transparent polymorphic let");
    }

    #[test]
    fn negative_twins_reject_invalid_export_mathematics_end_to_end() {
        let cantor = "\
use {omega}/language/core/proof/foundation.omg as foundation;
public let identity_poly<u: |foundation|::Level, A: |foundation|::Type<u>>(x: A): A = x;
let private_def(): bool8 = true;
public boundary let axiom_def(): bool8;
public machine ordinary_machine() -> u32 { 0u32 }
public data OrdinaryData { value: u32; }
public const ORDINARY_CONST: u32 = 1u32;
";
        let profile = TargetProfile::WindowsX64;

        // 1. Unexecuted branch alone records zero Build::export_mathematics selections.
        let unexecuted_build = "\
use cantor.omg as cantor;
machine should_export(flag: bool8) -> bool8 { flag }
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: \"cantor\" };
    match should_export(false) {
        true -> {
            Build::export_mathematics::<|cantor|::identity_poly>(builder);
        },
        false -> {}
    };
}
";
        let temp = write_temp_project(
            "omega-export-math-unexec",
            &[("build.omg", unexecuted_build), ("cantor.omg", cantor)],
        );
        let products = open_products(
            ProjectInput::File(&temp.path().join("build.omg")),
            &[profile],
            true,
            true,
            &temp.path().join("out"),
            Default::default(),
        )
        .expect("unexecuted Build::export_mathematics opens cleanly");
        let product = products.select(profile).expect("selected product");
        assert!(
            product
                .evaluated()
                .configuration
                .product_selection_requests
                .iter()
                .all(|selection| selection.request.operation != BuildOperation::MathematicsExport)
        );

        // 2. Applied generic operand (`def::<u0>`) fails closed during Build compilation.
        let applied_build = "\
use cantor.omg as cantor;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: \"cantor\" };
    Build::export_mathematics::<|cantor|::identity_poly::<u0>>(builder);
}
";
        let applied_temp = write_temp_project(
            "omega-export-math-applied",
            &[("build.omg", applied_build), ("cantor.omg", cantor)],
        );
        assert!(
            open_products(
                ProjectInput::File(&applied_temp.path().join("build.omg")),
                &[profile],
                true,
                true,
                &applied_temp.path().join("out"),
                Default::default(),
            )
            .is_err(),
            "applied generic Build::export_mathematics::<def::<u0>> must be rejected"
        );

        // 3. Product resolution rejects private let, boundary let assumption, ordinary machine/data/const, and missing symbol.
        for (label, operand) in [
            ("private", "|cantor|::private_def"),
            ("assumption", "|cantor|::axiom_def"),
            ("machine", "|cantor|::ordinary_machine"),
            ("data", "|cantor|::OrdinaryData"),
            ("const", "|cantor|::ORDINARY_CONST"),
            ("missing", "|cantor|::renamed_symbol"),
        ] {
            let build_source = format!(
                "use cantor.omg as cantor;\n\
                 machine build(builder: @mutable BuildPlan) {{\n\
                     builder.product = BuildProduct::Package {{ name: \"cantor\" }};\n\
                     Build::export_mathematics::<{operand}>(builder);\n\
                 }}\n"
            );
            let case_temp = write_temp_project(
                &format!("omega-export-math-{label}"),
                &[("build.omg", &build_source), ("cantor.omg", cantor)],
            );
            let opened = open_products(
                ProjectInput::File(&case_temp.path().join("build.omg")),
                &[profile],
                true,
                true,
                &case_temp.path().join("out"),
                Default::default(),
            )
            .unwrap_or_else(|err| panic!("Build failed unexpectedly for {label}: {err:?}"));
            let case_product = opened.select(profile).expect("selected product");
            let stage = case_product
                .product_stage(&[profile])
                .expect("product stage");
            let mut advisories = Vec::new();
            let mut usage = source_compiler::DeclarationUsageAdvisories::default();
            let mut timings = source_compiler::CompileTimings::default();
            assert!(
                stage
                    .publish(&mut advisories, &mut usage, &mut timings)
                    .is_err(),
                "Product resolution must reject {label} operand `{operand}`"
            );
        }

        // 4. Ambiguous unqualified mathematical export across two visible Product files is rejected.
        let duplicate_file = "public let dup_def(): bool8 = true;\n";
        let ambiguous_build = "\
use a.omg as mod_a;
use b.omg as mod_b;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: \"cantor\" };
    Build::export_mathematics::<dup_def>(builder);
}
";
        let ambiguous_temp = write_temp_project(
            "omega-export-math-ambig",
            &[
                ("build.omg", ambiguous_build),
                ("a.omg", duplicate_file),
                ("b.omg", duplicate_file),
            ],
        );
        let ambig_opened = open_products(
            ProjectInput::File(&ambiguous_temp.path().join("build.omg")),
            &[profile],
            true,
            true,
            &ambiguous_temp.path().join("out"),
            Default::default(),
        )
        .expect("ambiguous Build::export_mathematics records selection for Product resolution");
        let ambig_product = ambig_opened.select(profile).expect("selected product");
        let ambig_stage = ambig_product
            .product_stage(&[profile])
            .expect("product stage");
        let mut ambig_advisories = Vec::new();
        let mut ambig_usage = source_compiler::DeclarationUsageAdvisories::default();
        let mut ambig_timings = source_compiler::CompileTimings::default();
        assert!(
            ambig_stage
                .publish(&mut ambig_advisories, &mut ambig_usage, &mut ambig_timings)
                .is_err(),
            "Product resolution must reject ambiguous unqualified mathematical export"
        );

        // 5. Spoofed user `export_mathematics` never registers a mathematical export.
        let spoof_build = "\
use spoof.omg as FakeBuild;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: \"cantor\" };
    |FakeBuild|::export_mathematics::<u64>(builder);
}
";
        let spoof_helper = "\
public machine export_mathematics<T>(builder: @mutable BuildPlan) {
}
";
        let spoof_temp = write_temp_project(
            "omega-export-math-spoof",
            &[
                ("build.omg", spoof_build),
                ("spoof.omg", spoof_helper),
                ("cantor.omg", cantor),
            ],
        );
        let spoofed = open_products(
            ProjectInput::File(&spoof_temp.path().join("build.omg")),
            &[profile],
            true,
            true,
            &spoof_temp.path().join("out"),
            Default::default(),
        )
        .expect("user helper named export_mathematics compiles as ordinary Build helper");
        let spoof_product = spoofed.select(profile).expect("selected product");
        assert!(
            spoof_product
                .evaluated()
                .configuration
                .product_selection_requests
                .iter()
                .all(|selection| selection.request.operation != BuildOperation::MathematicsExport),
            "spoofed user export_mathematics must never register a MathematicsExport selection"
        );
    }
}
