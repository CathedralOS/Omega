// Assembles compiler inputs (`ProductStage`) from an opened `PlannedProduct`'s source
// capture, Build evaluation, and package graph, then publishes target-partitioned source
// judgments (`PublishedProduct` / `PublishedDeployment`).
//
// `publish_with_typing` partitions deployments by `(address_model bits, cpu_feature_policies)`
// so targets with identical lowering inputs share one source judgment. Each partition tries
// the zero-`TypedTrees` side-table pipeline first when no retained legacy typing is supplied,
// falling back to `publish_product_source_with_retained_typing` if `side_table_product_ready`
// reports pending layout preparation, cross-package unsafe services, or missing entry contracts.
// `ComponentSuppliers` compiles independent dependency suppliers on demand under the root's
// optimization selections (including rollback) and capped by the root's proof-work budget.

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
use package_compilation::optimization_requests::{
    OptimizationRollback, OptimizationRollbackReceipt, OptimizationSelections,
};
use retained_product_selections::RetainedProviderSelection;
use semantic_vocabulary::source_selections::ProductTarget;
use source_compiler::compile_product::source_targets::SourceTarget;
use source_compiler::compile_product::{
    NativeBindingInputs, PackageNativeBindings, ProductPolicyInputs, ProductSourceInputs,
};
use source_declarations::declaration_selection::{
    DescribedProductEntry, ProductEntryBinding, RootBindingSelection,
};
use std::borrow::Cow;
use std::sync::Arc;
use target::TargetProfile;

/// The receiving declarations and deployment choices for one completed project Build.
pub struct ProductStage<'a> {
    pub(super) product: &'a PlannedProduct,
    optimizations: OptimizationSelections, // Effective selections; may be narrowed by `apply_rollback`.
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
}

/// Shared source publication and the Build that supplied its target rows.
pub struct PublishedProduct<'a> {
    stage: ProductStage<'a>,
    publications: Vec<PolicyPublication>, // One entry per `(address_model, cpu_feature_policies)` partition.
}

struct PolicyPublication {
    targets: Vec<&'static str>, // Deployment names served by `source`.
    source: PolicyPublicationSource,
}

#[derive(Clone)]
struct SideTablePublication {
    compiled: Arc<compiler::SideTableCompiledProduct>,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
}

enum PolicyPublicationSource {
    Legacy(source_compiler::PublishedProductSource),
    SideTable(SideTablePublication),
}

enum DeploymentPublication {
    Legacy(source_compiler::PublishedTargetProgram),
    SideTable(SideTablePublication),
}

fn published_target(
    publications: &[PolicyPublication],
    profile: TargetProfile,
) -> Result<DeploymentPublication, Vec<Diagnostic>> {
    let name = profile.target_name();
    let publication = publications
        .iter()
        .find(|row| row.targets.contains(&name))
        .ok_or_else(|| {
            vec![
                Diagnostic::error(format!("no source publication for deployment `{name}`"))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;
    match &publication.source {
        PolicyPublicationSource::Legacy(source) => {
            source.for_target(name).map(DeploymentPublication::Legacy)
        }
        PolicyPublicationSource::SideTable(side_table) => {
            Ok(DeploymentPublication::SideTable(side_table.clone()))
        }
    }
}

/// The source-issued provider demand for one target, kept with its originating Build.
pub struct PublishedDeployment<'a> {
    stage: Arc<ProductStage<'a>>, // Shared across deployments issued from one `PublishedProduct::into_deployments`.
    profile: TargetProfile,
    publication: Result<DeploymentPublication, Vec<Diagnostic>>,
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
        let program = match &publication {
            DeploymentPublication::Legacy(publication) => {
                self.stage
                    .published_program(self.profile, publication.clone(), assumptions)?
            }
            DeploymentPublication::SideTable(side_table) => {
                self.stage.published_side_table_program(
                    self.profile,
                    Arc::clone(&side_table.compiled),
                    side_table.subject,
                    assumptions,
                )?
            }
        };
        Ok(consume(program))
    }
}

impl<'a> PublishedProduct<'a> {
    /// Issue each requested deployment before releasing the shared source judgment.
    pub fn into_deployments(self, profiles: &[TargetProfile]) -> Vec<PublishedDeployment<'a>> {
        let stage = Arc::new(self.stage);
        profiles
            .iter()
            .map(|&profile| PublishedDeployment {
                stage: Arc::clone(&stage),
                profile,
                publication: published_target(&self.publications, profile),
            })
            .collect()
    }

    pub fn stage(&self) -> &ProductStage<'a> {
        &self.stage
    }

    pub fn program(
        &self,
        profile: TargetProfile,
        assumptions: Vec<InstallationEnvironmentAssumption>,
    ) -> Result<Program<'_>, Vec<Diagnostic>> {
        let name = profile.target_name();
        let publication = self
            .publications
            .iter()
            .find(|row| row.targets.contains(&name))
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(format!("no source publication for deployment `{name}`"))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]
            })?;
        match &publication.source {
            PolicyPublicationSource::Legacy(source) => {
                self.stage
                    .published_program(profile, source.for_target(name)?, assumptions)
            }
            PolicyPublicationSource::SideTable(side_table) => {
                self.stage.published_side_table_program(
                    profile,
                    Arc::clone(&side_table.compiled),
                    side_table.subject,
                    assumptions,
                )
            }
        }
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
                source.parsed.syntax = syntax;
                consume(source)
            })
            .map_err(|mut rows| {
                self.attribute_diagnostics(&mut rows);
                rows
            })
    }

    pub fn product_stage(
        &self,
        deployments: &[TargetProfile],
    ) -> Result<ProductStage<'_>, Vec<Diagnostic>> {
        let packages = self.package_inputs();
        let (defaults, native) = match packages {
            Some(inputs) => (
                inputs.admitted_package_provider_selections(
                    package_compilation::build_declarations::DependencyPurpose::Product,
                )?,
                inputs.product_native_bindings()?,
            ),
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
        let is_shared_library = matches!(
            self.evaluated().configuration.project_declaration,
            Some(BuildDeclaration::SharedLibrary(_))
        );
        let entries = match self
            .source()
            .default_product_entry
            .as_ref()
            .filter(|_| !is_shared_library)
        {
            Some(main) => Cow::Owned(
                deployments
                    .iter()
                    .map(|profile| {
                        let contract = profile.program_entry_slot().source_contract();
                        let slot = format!("{}::{}", contract.owner, contract.slot_name);
                        ProductEntryBinding {
                            source_span: main.source().source_span(main.span()),
                            implementation: RootBindingSelection::Described(
                                DescribedProductEntry {
                                    declaration: main.clone(),
                                    machine_name: "main".to_owned(),
                                    slot: slot.clone(),
                                },
                            ),
                            slot,
                        }
                    })
                    .collect(),
            ),
            None => Cow::Borrowed(
                self.evaluated()
                    .configuration
                    .root_binding_requests
                    .as_slice(),
            ),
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
        let configuration = &self.evaluated().configuration;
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
                    .config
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
            optimizations: configuration.config.settings.optimizations.clone(),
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
            scope: packages
                .map(|inputs| Arc::new(inputs.dependency_closure().declaration_permissions())),
            defaults,
            native,
            proof_index_expansion_terms: self
                .evaluated()
                .configuration
                .config
                .settings
                .proof_index_expansion_terms,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
        })
    }
}

impl<'a> ProductStage<'a> {
    pub fn publish(
        self,
        advisories: &mut Vec<Diagnostic>,
        declaration_usage: &mut source_compiler::DeclarationUsageAdvisories,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<PublishedProduct<'a>, Vec<Diagnostic>> {
        self.publish_with_typing(None, advisories, declaration_usage, timings)
    }

    pub fn publish_with_typing(
        self,
        mut retained_typing: Option<source_compiler::RetainedProductTyping>,
        advisories: &mut Vec<Diagnostic>,
        declaration_usage: &mut source_compiler::DeclarationUsageAdvisories,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<PublishedProduct<'a>, Vec<Diagnostic>> {
        self.product.release_frontend_caches();
        let partitions = self.source_partitions(self.deployments.iter().copied())?;
        let partition_count = partitions.len();
        let mut publications = Vec::with_capacity(partition_count);
        for (partition_index, targets) in partitions.into_iter().enumerate() {
            let mut source = self.source();
            source.product.calling_targets = &targets;
            source.product.realization_targets = &targets;
            let partition_typing = if partition_index + 1 == partition_count {
                retained_typing.take()
            } else {
                retained_typing.clone()
            };
            if partition_typing.is_none() && self.is_side_table_eligible(&source) {
                let mut side_table_timings = if timings.is_enabled() {
                    source_compiler::CompileTimings::enabled()
                } else {
                    source_compiler::CompileTimings::default()
                };
                let mut observed_usage = source_compiler::DeclarationUsageAdvisories::default();
                if let Ok(compiled) = compiler::compile_product_via_side_tables(
                    &source,
                    None,
                    Some(&mut observed_usage),
                    &mut side_table_timings,
                ) && Self::side_table_product_ready(
                    &compiled,
                    &source,
                    &targets,
                    !targets.is_empty(),
                ) {
                    let subject = source.product.subject;
                    advisories.extend(compiled.advisories.iter().cloned());
                    declaration_usage.extend(&observed_usage);
                    timings.extend(&side_table_timings);
                    publications.push(PolicyPublication {
                        targets,
                        source: PolicyPublicationSource::SideTable(SideTablePublication {
                            compiled: Arc::new(compiled),
                            subject,
                        }),
                    });
                    continue;
                }
            }
            let publication = source_compiler::publish_product_source_with_retained_typing(
                source,
                partition_typing,
                Some(advisories),
                Some(declaration_usage),
                timings,
            )?;
            publications.push(PolicyPublication {
                targets,
                source: PolicyPublicationSource::Legacy(publication),
            });
        }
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

    pub(super) fn is_side_table_eligible(&self, source: &StageSource<'_>) -> bool {
        let _ = source;
        true
    }

    pub(super) fn side_table_product_ready(
        compiled: &compiler::SideTableCompiledProduct,
        source: &StageSource<'_>,
        targets: &[&str],
        requires_entry: bool,
    ) -> bool {
        let module = compiled.psi.view().module();
        let provider_work_ready = !compiled.provider_work.iter().any(|(target, work)| {
            (targets.is_empty() || targets.contains(&target.as_str()))
                && matches!(
                    work,
                    source_compiler::compile_product::SideTableProviderWork::PrepareLayouts(_)
                )
        });
        let cross_package_unsafe_clear = source.product.reach_policy.edges.is_empty()
            || compiled
                .unsafe_services
                .iter()
                .all(|(_, atom)| atom.is_none());
        let entry_contracts_ready = !requires_entry
            || (module.entry.is_some()
                && !module.interfaces.calling_policy_requests.is_empty()
                && targets
                    .iter()
                    .all(|target| module.program_entry_contract(target).is_ok()));
        let dependency_reach_admitted =
            cross_package_unsafe_clear && compiled.admit_dependency_uses(source, targets).is_ok();
        entry_contracts_ready && provider_work_ready && dependency_reach_admitted
    }

    pub(crate) fn published_side_table_program(
        &self,
        profile: TargetProfile,
        compiled: Arc<compiler::SideTableCompiledProduct>,
        subject: Option<semantic_vocabulary::PackageKeyIdentity>,
        assumptions: Vec<InstallationEnvironmentAssumption>,
    ) -> Result<Program<'_>, Vec<Diagnostic>> {
        Ok(Program::SideTableCheckedSource {
            compiled,
            subject,
            suppliers: self,
            runtime_consent: self.runtime_consent(profile)?,
            target: self.native_target(profile, assumptions)?,
        })
    }

    fn published_program(
        &self,
        profile: TargetProfile,
        publication: source_compiler::PublishedTargetProgram,
        assumptions: Vec<InstallationEnvironmentAssumption>,
    ) -> Result<Program<'_>, Vec<Diagnostic>> {
        Ok(Program::CheckedSource {
            publication,
            suppliers: self,
            runtime_consent: self.runtime_consent(profile)?,
            target: self.native_target(profile, assumptions)?,
        })
    }

    pub fn optimizations(&self) -> &OptimizationSelections {
        &self.optimizations
    }

    pub fn apply_rollback(
        &mut self,
        request: &OptimizationRollback,
    ) -> Option<OptimizationRollbackReceipt> {
        let settlement = request.settle(
            &self
                .product
                .evaluated()
                .configuration
                .config
                .settings
                .optimizations,
        );
        self.optimizations = settlement.effective().clone();
        settlement.into_receipt()
    }

    pub fn set_automatic_discharge(&mut self, mode: source_compiler::AutomaticDischargeMode) {
        self.automatic_discharge = mode;
    }

    pub fn artifact_only(&self) -> bool {
        matches!(&self.product.evaluated().configuration.project_declaration,
            Some(BuildDeclaration::Application(application)) if application.artifact_only)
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
        let compiled = source_compiler::SideTablePipelineRequest::compile_stage_product(
            &source,
            None,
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
        let source = self.product.source();
        let build = &self.product.evaluated().configuration;
        StageSource {
            parsed: Box::new(source.parsed.clone()),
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
                    evaluation: build.config.native_binding_evaluation.as_ref(),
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
        let settings = &build.config.settings;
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
                            .map(|operand| operand.path.clone())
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
        let x86_features = match policies {
            Some(target::TargetCpuFeaturePolicies::X86_64 { guaranteed, .. }) => guaranteed,
            _ => settings.x86_deployment_claim.x86_features(profile),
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
                },
                optimizations: &self.optimizations,
                x86_features,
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

// Embedders can request a supplier directly, without a rollback overlay.
// Route them through the same receiving stage as normal native publication.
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
        // The consuming root owns optional rewrites, including rollback, for
        // both the supplier's Psi publication and its native realization.
        stage.optimizations.clone_from(&self.optimizations);
        // Dependencies cannot increase the root Build's proof-work grant
        // (wiki/spec/build/configuration.md#proof-work-policy).
        stage.proof_index_expansion_terms = stage
            .proof_index_expansion_terms
            .min(self.proof_index_expansion_terms);
        let published =
            source_compiler::compile_for_target(stage.source(), profile.target_name(), None)?;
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
