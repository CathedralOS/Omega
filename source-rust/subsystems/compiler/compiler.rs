//! Compile one program from settled inputs. Project builds call this once per stage.

#![forbid(unsafe_code)]

/*
Mechanism (Notes Last Updated: 2026-12-11)

This file is the public facade spanning Omega's two compiler pipelines:
  - `source-to-psi` (`source_compiler`): target-neutral source ingestion,
    resolution, typing, lowering, lowered-form checking, and Psi publication.
  - `psi-to-code` (`native_compiler`): target-specific provider realization,
    admission, ABI planning, instruction selection, and ELF/Mach-O/PE/Wasm emission.

Every compilation enters through `compile` / `compile_with_timings` with one of
three `CompileRequest` stopping points:
  1. `CompileRequest::Psi(StageSource)` — stops at portable `PublishedPsi`.
  2. `CompileRequest::Runtime { program, entry_memory }` — admits providers and
     builds runtime provisions for the Psi interpreter without emitting native code.
  3. `CompileRequest::Native { program, entry_memory }` — runs full native
     emission and any requested independent stage validators before releasing
     a `CompletedProduct`.

Separate package review enters through `review_package_source` (source-checked
declarations + target publication) followed by `review_package_providers` /
`review_checked_package` (verifying transitive `IndependentComponentDescription`
schemas before handing only direct suppliers to `native_compiler::review_source_providers`).
*/

/*
Scope Boundary

This crate owns cross-pipeline orchestration, host producer authorization of
in-process `PublishedPsi` (`authorize_current_compilation`), and package-review
handoff between the two pipelines. It owns no parsing, proof checking, wire
encoding, or machine-code generation; callers needing Build-script execution
start at `project-build` (`build/project_build.rs`), and CLI dispatch lives in
`application/src/main.rs`.
*/

/*
Why `Program` separates `Psi` from `ContainedPsi` and `review_package` splits
source review from provider review:

`Program::Psi` carries a host-authorized `AuthorizedTerminalArtifact` that may
cross into native optimization and emission, whereas `Program::ContainedPsi`
carries an artifact admitted only for contained interpretation and is rejected
outside `CompileRequest::Runtime`. Splitting `review_package_source` from
`review_package_providers` lets callers check a package's source declarations
once and re-run native provider review under different accepted binding sets
without re-running stages 00–07.
*/

/*
Lifecycle (compile one settled Build stage to native output):

  // 1. Construct `StageSource` + `SourceNativeTarget` from Build planning.
  // 2. Call `compile(CompileRequest::Native { program: Program::Source { .. }, entry_memory }, opts)`.
  // 3. Inspect `CompileOutput { artifact: Artifact::Native(product), validations }`.
  //    Passing `Program::ContainedPsi` to `CompileRequest::Native` is refused;
  //    contained artifacts only run under `CompileRequest::Runtime`.
*/

mod request_outcome;
mod runtime_consent;
pub use provider_correspondence::trust::selected_provider_grants;
pub use request_outcome::CompilerRequestOutcome;
pub use runtime_consent::{
    RealizedServicePermissions, reviewed_nominal_identity, reviewed_service_declaration,
};

use diagnostics::Diagnostic;
use psi_authorization::{
    AuthorizedTerminalArtifact, HostProducerTrust, authorize_terminal_artifact,
};

pub use native_compiler::SelectedProviderResult;
pub use native_compiler::{
    ComponentSourcePublication, NativeApplicationSettings, NativeEmission, NativeProgram,
    SavedProgramTarget as NativeTarget, SourceNativeTarget, TargetProviderInstallation,
    stage_validators,
};
use source_compiler as source_to_psi;
pub use source_compiler::compile_product::{
    SideTableCompiledProduct, compile_product_via_side_tables,
};
pub use source_compiler::registered_tests::TestSelection;
pub use source_compiler::{
    DeclarationUsageAdvisories, ProgramArena, PublishedPsi, RetainedProductTyping, RewriteSourceId,
    RewriteSpan, ScratchArena, SideTableCheckedProgram, SideTableCoreSnapshot,
    SideTableLoweredCompilation, SideTableModularPsiPublication, SideTablePipelineRequest,
    SourceRewriteAnalysis, SourceRewriteFinding, SourceRewriteFindingKind, SourceRewriteQuery,
    SourceRewriteSnapshot, StageSource, StagedSourceOverride, analyze_source_rewrites,
    check_syntax_via_side_tables, inspect, lower_syntax_to_psi_via_side_tables,
    publish_modular_psi_via_side_tables, publish_syntax_via_side_tables,
    publish_syntax_via_side_tables_with_timings, recheck_staged_source_rewrites,
    stream_program_via_side_tables,
};
pub use source_compiler::{
    InspectionLocation, SourceInspection, inspect_with_origins, inspect_with_origins_and_timings,
};

/// Check a settled `StageSource` and return advisories, routing eligible
/// standalone compilations through the zero-`TypedTrees` additive side-table
/// pipeline with fail-closed fallback for policy/target builds.
pub fn check_with_declaration_usage(
    source: StageSource<'_>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut source_compiler::CompileTimings,
) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
    check_with_retained_typing_and_declaration_usage(source, None, declaration_usage, timings)
}

/// Verify locked runtime permission consent for a prepared [`NativeProgram`]
/// against checked [`source_compiler::RuntimePermissionDeclarations`].
pub fn verify_runtime_consent(
    accepted: &review_evidence::permission_acceptance::TerminalPermissionAcceptance,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    program: &native_compiler::NativeProgram,
    semantic_bindings: &[build_providers::acceptance::AcceptedSemanticBinding],
    runtime_declarations: &source_compiler::RuntimePermissionDeclarations,
) -> Result<(), Vec<Diagnostic>> {
    let assumptions = runtime_consent::component_assumptions(program.component_descriptions())?;
    runtime_consent::compare(
        accepted,
        subject,
        program,
        &assumptions,
        semantic_bindings,
        runtime_declarations,
    )
}

fn side_table_source_supports_local_providers(source: &StageSource<'_>) -> bool {
    SideTablePipelineRequest::is_product_stage_source_eligible(source)
}

fn side_table_psi_has_no_external_providers(artifact: &PublishedPsi) -> bool {
    artifact
        .semantic_module()
        .interfaces
        .external_providers
        .is_empty()
}

fn side_table_provider_work_ready(compiled: &SideTableCompiledProduct, target_name: &str) -> bool {
    !compiled.provider_work.iter().any(|(target, work)| {
        target == target_name
            && matches!(
                work,
                source_compiler::compile_product::SideTableProviderWork::PrepareLayouts(_)
            )
    })
}

fn side_table_product_ready_for_source(
    compiled: &SideTableCompiledProduct,
    source: &StageSource<'_>,
    target_name: Option<&str>,
) -> bool {
    let cross_package_unsafe_clear = source.product.reach_policy.edges.is_empty()
        || compiled
            .unsafe_services
            .iter()
            .all(|(_, atom)| atom.is_none());
    side_table_psi_has_no_external_providers(&compiled.psi)
        && target_name.is_none_or(|name| side_table_provider_work_ready(compiled, name))
        && cross_package_unsafe_clear
        && compiled.has_complete_boundary_provider_supply()
}

fn scratch_timings(timings: &source_compiler::CompileTimings) -> source_compiler::CompileTimings {
    if timings.is_enabled() {
        source_compiler::CompileTimings::enabled()
    } else {
        source_compiler::CompileTimings::default()
    }
}

/// Check a settled `StageSource` with optional retained typing, routing
/// eligible local-provider compilations (`retained.is_none()`) through the
/// zero-`TypedTrees` additive side-table pipeline with fail-closed fallback.
pub fn check_with_retained_typing_and_declaration_usage(
    source: StageSource<'_>,
    retained: Option<RetainedProductTyping>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut source_compiler::CompileTimings,
) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
    if retained.is_none() && side_table_source_supports_local_providers(&source) {
        let mut observed_usage = declaration_usage
            .as_ref()
            .map(|_| DeclarationUsageAdvisories::default());
        let mut side_table_timings = scratch_timings(timings);
        if let Ok(compiled) = SideTablePipelineRequest::compile_stage_product(
            &source,
            None,
            observed_usage.as_mut(),
            &mut side_table_timings,
        ) && side_table_product_ready_for_source(&compiled, &source, None)
        {
            timings.extend(&side_table_timings);
            if let (Some(target_usage), Some(observed)) = (declaration_usage, observed_usage) {
                target_usage.extend(&observed);
            }
            return Ok(compiled.advisories);
        }
    }
    source_to_psi::check_with_retained_typing_and_declaration_usage(
        source,
        retained,
        declaration_usage,
        timings,
    )
}

/// Compile an eligible standalone `StageSource` through Stages `02 -> 06` into a
/// source-free [`SideTableCheckedProgram`] without constructing legacy
/// `SymbolResolvedTrees` or `TypedTrees`. Fails closed if `source` requires
/// multi-package or target build policy.
pub fn compile_source_to_checked_program(
    source: StageSource<'_>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut source_compiler::CompileTimings,
) -> Result<SideTableCheckedProgram, Vec<Diagnostic>> {
    if !SideTablePipelineRequest::is_stage_source_eligible(&source) {
        return Err(vec![
            Diagnostic::error(
                "compile_source_to_checked_program requires a standalone policy-free StageSource",
            )
            .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]);
    }
    SideTablePipelineRequest::check_stage_source(&source, None, declaration_usage, timings)
}

/// Compile and publish an eligible standalone `StageSource` through Stages
/// `02 -> 07` into a modular `PSIMOD\0\0` container plus a 64-byte-aligned
/// `PSIALN\0\0` Section 6 summary buffer without constructing legacy
/// `SymbolResolvedTrees` or `TypedTrees`. Fails closed if `source` requires
/// multi-package or target build policy.
pub fn publish_modular_psi(
    source: StageSource<'_>,
    declaration_usage: Option<&mut DeclarationUsageAdvisories>,
    timings: &mut source_compiler::CompileTimings,
) -> Result<SideTableModularPsiPublication, Vec<Diagnostic>> {
    if !SideTablePipelineRequest::is_stage_source_eligible(&source) {
        return Err(vec![
            Diagnostic::error("publish_modular_psi requires a standalone policy-free StageSource")
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]);
    }
    SideTablePipelineRequest::publish_stage_modular_psi(&source, None, declaration_usage, timings)
}

/// Source-checked package declarations and target publication, before semantic
/// bindings and independent component descriptions enter native provider review.
pub struct CheckedPackageSource {
    declarations: source_compiler::CheckedPackageDeclarations,
    publication: source_compiler::PublishedTargetProgram,
}

impl CheckedPackageSource {
    pub fn declarations(&self) -> &source_compiler::CheckedPackageDeclarations {
        &self.declarations
    }
}

/// Source-free package review output produced directly by the zero-`TypedTrees`
/// additive side-table pipeline (`compile_stage_product`), carrying the
/// [`source_compiler::publication::AcceptedTerminalSummary`] consumed by
/// `project_build::package_review::review_package_from_accepted_summary`.
pub struct SideTableCheckedPackageSource {
    subject: semantic_vocabulary::PackageKeyIdentity,
    compiled: SideTableCompiledProduct,
}

impl SideTableCheckedPackageSource {
    pub fn subject(&self) -> semantic_vocabulary::PackageKeyIdentity {
        self.subject
    }

    pub fn compiled(&self) -> &SideTableCompiledProduct {
        &self.compiled
    }

    pub fn accepted_summary(&self) -> &source_compiler::publication::AcceptedTerminalSummary {
        &self.compiled.summary
    }

    pub fn psi(&self) -> &PublishedPsi {
        &self.compiled.psi
    }

    pub fn runtime_declarations(&self) -> &source_compiler::RuntimePermissionDeclarations {
        &self.compiled.runtime_declarations
    }

    pub fn unsafe_services(&self) -> &semantic_vocabulary::dependency_reach::UnsafeServices {
        &self.compiled.unsafe_services
    }

    pub fn has_external_providers(&self) -> bool {
        !side_table_psi_has_no_external_providers(&self.compiled.psi)
    }
}

/// Review an eligible package's source end-to-end through the zero-`TypedTrees`
/// additive side-table pipeline (`SideTablePipelineRequest::compile_stage_product`),
/// returning a [`SideTableCheckedPackageSource`] whose [`AcceptedTerminalSummary`]
/// plugs directly into `review_package_from_accepted_summary`.
pub fn review_package_source_via_side_tables(
    source: &StageSource<'_>,
    inputs: &package_compilation::PackageCompilationInputs,
    timings: &mut source_compiler::CompileTimings,
) -> Result<SideTableCheckedPackageSource, Vec<Diagnostic>> {
    if source.product.subject != Some(inputs.root()) {
        return Err(vec![
            Diagnostic::error("package review and its deployment have different source subjects")
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]);
    }
    if !SideTablePipelineRequest::is_product_stage_source_eligible(source) {
        return Err(vec![
            Diagnostic::error("package source is not eligible for side-table package review")
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]);
    }
    let compiled = SideTablePipelineRequest::compile_stage_product(source, None, None, timings)?;
    Ok(SideTableCheckedPackageSource {
        subject: inputs.root(),
        compiled,
    })
}

/// Review provider selection and portable component assumptions directly from a
/// [`SideTableCheckedPackageSource`] without constructing legacy `TypedTrees` or
/// `PublishedTargetProviders`.
pub fn review_package_providers_via_side_tables(
    checked: &SideTableCheckedPackageSource,
    target: SourceNativeTarget<'_>,
    inputs: &package_compilation::PackageCompilationInputs,
) -> Result<ReviewedPackageProviders, Vec<Diagnostic>> {
    if checked.subject() != inputs.root() {
        return Err(vec![
            Diagnostic::error("package review and its deployment have different source subjects")
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]);
    }
    let module = checked.psi().semantic_module();
    let target_name = target.profile.target_name();
    let mut direct: Vec<semantic_vocabulary::PackageKeyIdentity> = module
        .interfaces
        .provider_selections
        .iter()
        .filter(|selection| {
            selection.target == target_name
                && selection.composition_mode
                    == semantic_vocabulary::source_selections::CompositionMode::Independent
        })
        .map(|selection| {
            selection.provider_package.ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "separately compiled supplier needs a package-owned provider",
                    )
                    .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
                ]
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    direct.sort_unstable();
    direct.dedup();

    let mut pending = direct.clone();
    pending.reverse();
    let mut imported: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        std::sync::Arc<component_description::VerifiedComponent>,
    )> = Vec::with_capacity(direct.len());
    while let Some(package) = pending.pop() {
        let Err(insert_at) = search_imported_package(&imported, package) else {
            continue;
        };
        let description = inputs.independent_component_description(package).ok_or_else(|| {
            vec![
                Diagnostic::error(format!(
                    "completed Product for `{}` has no exported provider description for this target",
                    inputs.package_label(package)
                ))
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
            ]
        })?;
        let verified = component_description::verify_component(
            description.description(),
            &component_description::ComponentVerificationRequest {
                expected_subject: description.expected_subject(),
                accepted_schemas: [component_description::COMPONENT_DESCRIPTION_SCHEMA]
                    .into_iter()
                    .collect(),
                accepted_assumptions:
                    component_description::AcceptedComponentAssumptions::PendingConsumerAcceptance,
            },
        )
        .map_err(|why| {
            vec![
                Diagnostic::error(why.to_string())
                    .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
            ]
        })?;
        let mut added = false;
        for &supplier in description.independent_suppliers() {
            if search_imported_package(&imported, supplier).is_err() {
                pending.push(supplier);
                added = true;
            }
        }
        if added {
            pending.sort_unstable_by(|left, right| right.cmp(left));
            pending.dedup();
        }
        imported.insert(insert_at, (package, std::sync::Arc::new(verified)));
    }
    let component_assumptions = runtime_consent::component_assumptions(
        imported.iter().map(|(key, value)| (*key, value.as_ref())),
    )?;
    let mut direct_index = 0usize;
    imported.retain(|(package, _)| {
        while direct_index < direct.len() && direct[direct_index] < *package {
            direct_index += 1;
        }
        direct_index < direct.len() && direct[direct_index] == *package
    });
    let subject = checked.psi().view().identity();
    let authorized = authorize_current_compilation(std::sync::Arc::clone(checked.psi()))?;
    let (providers, description) =
        native_compiler::review_side_table_providers(authorized, target, imported, inputs.root())?;
    Ok(ReviewedPackageProviders {
        component_assumptions,
        providers,
        component: description.map(|bytes| {
            package_compilation::IndependentComponentDescription::new(
                inputs.root(),
                subject,
                direct,
                bytes,
            )
        }),
    })
}

/// End-to-end zero-`TypedTrees` package review output combining
/// [`SideTableCheckedPackageSource`] with native provider selection and
/// portable component assumptions.
pub struct SideTableReviewedPackage {
    pub checked: SideTableCheckedPackageSource,
    pub providers: SelectedProviderResult,
    pub component: Option<package_compilation::IndependentComponentDescription>,
    pub component_assumptions: Vec<review_evidence::record::PackagePolicyComponentAssumption>,
}

/// Review an eligible package's source declarations, target providers, and
/// component assumptions end-to-end without constructing legacy `TypedTrees`.
pub fn review_package_via_side_tables(
    source: &StageSource<'_>,
    target: SourceNativeTarget<'_>,
    inputs: &package_compilation::PackageCompilationInputs,
    timings: &mut source_compiler::CompileTimings,
) -> Result<SideTableReviewedPackage, Vec<Diagnostic>> {
    let checked = review_package_source_via_side_tables(source, inputs, timings)?;
    let reviewed = review_package_providers_via_side_tables(&checked, target, inputs)?;
    Ok(SideTableReviewedPackage {
        checked,
        providers: reviewed.providers,
        component: reviewed.component,
        component_assumptions: reviewed.component_assumptions,
    })
}

/// Provider selection and component assumptions derived for one checked source
/// package under a specific set of accepted semantic bindings.
pub struct ReviewedPackageProviders {
    pub providers: SelectedProviderResult,
    pub component: Option<package_compilation::IndependentComponentDescription>,
    pub component_assumptions: Vec<review_evidence::record::PackagePolicyComponentAssumption>,
}

/// Declaration and deployment findings from the same checked Product.
pub struct ReviewedPackage {
    pub declarations: source_compiler::CheckedPackageDeclarations,
    pub providers: SelectedProviderResult,
    pub component: Option<package_compilation::IndependentComponentDescription>,
    pub component_assumptions: Vec<review_evidence::record::PackagePolicyComponentAssumption>,
}

pub fn review_package_source(
    source: StageSource<'_>,
    target: target::TargetProfile,
    inputs: &package_compilation::PackageCompilationInputs,
    accounting: &mut source_compiler::compile_time_invocations::SourceCompletionAccounting,
) -> Result<CheckedPackageSource, Vec<Diagnostic>> {
    let (declarations, publication) =
        source_to_psi::review_package(source, target.target_name(), accounting)?;
    if publication.subject() != Some(inputs.root()) {
        return Err(vec![
            Diagnostic::error("package review and its deployment have different source subjects")
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]);
    }
    Ok(CheckedPackageSource {
        declarations,
        publication,
    })
}

pub fn review_package_providers(
    checked: &CheckedPackageSource,
    target: SourceNativeTarget<'_>,
    inputs: &package_compilation::PackageCompilationInputs,
) -> Result<ReviewedPackageProviders, Vec<Diagnostic>> {
    review_publication_providers(checked.publication.clone(), target, inputs)
}

pub fn review_checked_package(
    checked: CheckedPackageSource,
    target: SourceNativeTarget<'_>,
    inputs: &package_compilation::PackageCompilationInputs,
) -> Result<ReviewedPackage, Vec<Diagnostic>> {
    let CheckedPackageSource {
        declarations,
        publication,
    } = checked;
    let reviewed = review_publication_providers(publication, target, inputs)?;
    Ok(ReviewedPackage {
        declarations,
        providers: reviewed.providers,
        component: reviewed.component,
        component_assumptions: reviewed.component_assumptions,
    })
}

pub fn review_package(
    source: StageSource<'_>,
    target: SourceNativeTarget<'_>,
    inputs: &package_compilation::PackageCompilationInputs,
    accounting: &mut source_compiler::compile_time_invocations::SourceCompletionAccounting,
) -> Result<ReviewedPackage, Vec<Diagnostic>> {
    let checked = review_package_source(source, target.profile, inputs, accounting)?;
    review_checked_package(checked, target, inputs)
}

fn review_publication_providers(
    publication: source_compiler::PublishedTargetProgram,
    target: SourceNativeTarget<'_>,
    inputs: &package_compilation::PackageCompilationInputs,
) -> Result<ReviewedPackageProviders, Vec<Diagnostic>> {
    if publication.subject() != Some(inputs.root()) {
        return Err(vec![
            Diagnostic::error("package review and its deployment have different source subjects")
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]);
    }
    let direct = publication.independent_packages().map_err(|reason| {
        vec![
            Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]
    })?;
    // Reverse-sorted worklist so `pop` visits packages in ascending PackageKeyIdentity order.
    let mut pending = direct.clone();
    pending.reverse();
    let mut imported: Vec<(
        semantic_vocabulary::PackageKeyIdentity,
        std::sync::Arc<component_description::VerifiedComponent>,
    )> = Vec::with_capacity(direct.len());
    while let Some(package) = pending.pop() {
        let Err(insert_at) = search_imported_package(&imported, package) else {
            continue;
        };
        let description = inputs.independent_component_description(package)
            .ok_or_else(|| vec![Diagnostic::error(format!("completed Product for `{}` has no exported provider description for this target", inputs.package_label(package))).with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed)])?;
        let verified = component_description::verify_component(
            description.description(),
            &component_description::ComponentVerificationRequest {
                expected_subject: description.expected_subject(),
                accepted_schemas: [component_description::COMPONENT_DESCRIPTION_SCHEMA]
                    .into_iter()
                    .collect(),
                accepted_assumptions:
                    component_description::AcceptedComponentAssumptions::PendingConsumerAcceptance,
            },
        )
        .map_err(|why| {
            vec![
                Diagnostic::error(why.to_string())
                    .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
            ]
        })?;
        let mut added = false;
        for &supplier in description.independent_suppliers() {
            if search_imported_package(&imported, supplier).is_err() {
                pending.push(supplier);
                added = true;
            }
        }
        if added {
            pending.sort_unstable_by(|left, right| right.cmp(left));
            pending.dedup();
        }
        imported.insert(insert_at, (package, std::sync::Arc::new(verified)));
    }
    let component_assumptions = runtime_consent::component_assumptions(
        imported.iter().map(|(key, value)| (*key, value.as_ref())),
    )?;
    // Consent covers the entire selected closure. Only the immediate suppliers
    // are candidates for this Product's provider slots.
    let mut direct_index = 0usize;
    imported.retain(|(package, _)| {
        while direct_index < direct.len() && direct[direct_index] < *package {
            direct_index += 1;
        }
        direct_index < direct.len() && direct[direct_index] == *package
    });
    let (artifact, providers, _) = publication.into_parts();
    let subject = artifact.view().identity();
    let authorized = authorize_current_compilation(artifact)?;
    let (providers, description) = native_compiler::review_source_providers(
        authorized,
        providers,
        target,
        imported,
        inputs.root(),
    )?;
    Ok(ReviewedPackageProviders {
        component_assumptions,
        providers,
        component: description.map(|bytes| {
            package_compilation::IndependentComponentDescription::new(
                inputs.root(),
                subject,
                direct,
                bytes,
            )
        }),
    })
}

fn search_imported_package<T>(
    imported: &[(semantic_vocabulary::PackageKeyIdentity, T)],
    package: semantic_vocabulary::PackageKeyIdentity,
) -> Result<usize, usize> {
    let Some(((first_key, _), rest)) = imported.split_first() else {
        return Err(0);
    };
    match package.cmp(first_key) {
        std::cmp::Ordering::Less => return Err(0),
        std::cmp::Ordering::Equal => return Ok(0),
        std::cmp::Ordering::Greater => {}
    }
    let Some(((last_key, _), middle)) = rest.split_last() else {
        return Err(1);
    };
    match package.cmp(last_key) {
        std::cmp::Ordering::Greater => return Err(imported.len()),
        std::cmp::Ordering::Equal => return Ok(imported.len() - 1),
        std::cmp::Ordering::Less => {}
    }
    match middle.binary_search_by_key(&package, |(key, _)| *key) {
        Ok(offset) => Ok(1 + offset),
        Err(offset) => Err(1 + offset),
    }
}

fn authorize_current_compilation(
    artifact: PublishedPsi,
) -> Result<AuthorizedTerminalArtifact, Vec<Diagnostic>> {
    let producer = HostProducerTrust::accept("current compiler invocation");
    authorize_terminal_artifact(artifact, Some(&producer)).map_err(|reason| {
        vec![
            Diagnostic::error(reason.to_string())
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]
    })
}

pub use source_to_psi::warm_integer_proof_prefix;

pub enum CompileRequest<'a> {
    Psi(StageSource<'a>),
    /// Admit the chosen entry and providers for execution on the Psi interpreter.
    Runtime {
        program: Program<'a>,
        entry_memory: &'a [psi_entry_memory::PrivateEntryRamInitialization],
    },
    Native {
        program: Program<'a>,
        entry_memory: &'a [psi_entry_memory::PrivateEntryRamInitialization],
    },
}

/// Publishes one dependency using its own settled Build, package graph and target policy.
pub trait ComponentSuppliers {
    fn publish(
        &self,
        package: semantic_vocabulary::PackageKeyIdentity,
        target: target::TargetProfile,
    ) -> Result<native_compiler::ComponentSourcePublication, Vec<Diagnostic>>;
}

/// The source producer supplies its checked deployment. A saved program uses the
/// receiving host's installation already pinned to the authorized manifest.
pub enum Program<'a> {
    Source {
        source: StageSource<'a>,
        target: SourceNativeTarget<'a>,
        suppliers: &'a dyn ComponentSuppliers,
        runtime_consent:
            Option<&'a review_evidence::permission_acceptance::TerminalPermissionAcceptance>,
    },
    CheckedSource {
        publication: source_compiler::PublishedTargetProgram,
        suppliers: &'a dyn ComponentSuppliers,
        runtime_consent:
            Option<&'a review_evidence::permission_acceptance::TerminalPermissionAcceptance>,
        target: SourceNativeTarget<'a>,
    },
    /// Side-table-compiled [`SideTableCompiledProduct`] admitted under
    /// `SourceBuild` custody without constructing legacy `TypedTrees` or
    /// `PublishedTargetProviders`.
    SideTableCheckedSource {
        compiled: std::sync::Arc<SideTableCompiledProduct>,
        subject: Option<semantic_vocabulary::PackageKeyIdentity>,
        suppliers: &'a dyn ComponentSuppliers,
        runtime_consent:
            Option<&'a review_evidence::permission_acceptance::TerminalPermissionAcceptance>,
        target: SourceNativeTarget<'a>,
    },
    Psi {
        program: AuthorizedTerminalArtifact,
        target: NativeTarget<'a>,
    },
    /// Saved Psi the host admitted only for contained interpretation. It
    /// supports `CompileRequest::Runtime` alone.
    ContainedPsi {
        program: psi_authorization::ContainedTerminalArtifact,
        target: NativeTarget<'a>,
    },
}

pub enum Artifact {
    Psi(PublishedPsi),
    Runtime(product_publication::CompletedProduct),
    Native(product_publication::CompletedProduct),
}

#[derive(Default)]
pub struct CompileOptions<'a> {
    pub validators: Option<&'a stage_validators::StageValidatorRequest>,
    pub advisories: Option<&'a mut Vec<Diagnostic>>,
    pub declaration_usage: Option<&'a mut source_compiler::DeclarationUsageAdvisories>,
}

pub struct CompileOutput {
    pub artifact: Artifact,
    pub validations: Vec<stage_validators::StageValidationRow>,
}

/// Compile the requested product and check any selected native stages before
/// releasing their image. Earlier stopping points report stages they did not produce.
pub fn compile(
    request: CompileRequest<'_>,
    options: CompileOptions<'_>,
) -> Result<CompileOutput, stage_validators::NativeValidationError> {
    compile_with_timings(request, options, &mut Default::default())
}

pub fn compile_with_timings(
    request: CompileRequest<'_>,
    options: CompileOptions<'_>,
    timings: &mut source_compiler::CompileTimings,
) -> Result<CompileOutput, stage_validators::NativeValidationError> {
    let none = stage_validators::StageValidatorRequest::default();
    let validators = options.validators.unwrap_or(&none);
    match request {
        CompileRequest::Psi(source) => {
            let validations = validators.stages_not_produced(
                source.product.calling_targets,
                |_| "this product emits Psi before target operations",
            )?;
            if side_table_source_supports_local_providers(&source) {
                let mut observed_usage = options
                    .declaration_usage
                    .as_ref()
                    .map(|_| DeclarationUsageAdvisories::default());
                let mut side_table_timings = scratch_timings(timings);
                if let Ok(compiled) = SideTablePipelineRequest::compile_stage_product(
                    &source,
                    None,
                    observed_usage.as_mut(),
                    &mut side_table_timings,
                ) && side_table_product_ready_for_source(&compiled, &source, None)
                {
                    timings.extend(&side_table_timings);
                    if let Some(out_advisories) = options.advisories {
                        out_advisories.extend(compiled.advisories);
                    }
                    if let (Some(target_usage), Some(observed)) =
                        (options.declaration_usage, observed_usage)
                    {
                        target_usage.extend(&observed);
                    }
                    return Ok(CompileOutput {
                        artifact: Artifact::Psi(compiled.psi),
                        validations,
                    });
                }
            }
            let artifact = source_to_psi::compile_with_timings(
                source,
                options.advisories,
                options.declaration_usage,
                timings,
            )?;
            Ok(CompileOutput {
                artifact: Artifact::Psi(artifact),
                validations,
            })
        }
        CompileRequest::Runtime {
            program,
            entry_memory,
        } => {
            let validations = validators.stages_not_produced(
                &[program.profile().target_name()],
                |_| "runtime admission stops before target lowering",
            )?;
            let admitted = program
                .prepare(options.advisories, options.declaration_usage, timings)
                .map_err(Vec::from)?
                .admit_runtime(entry_memory, &mut Vec::new())?;
            Ok(CompileOutput {
                artifact: Artifact::Runtime(product_publication::CompletedProduct::from_runtime(
                    admitted,
                )),
                validations,
            })
        }
        CompileRequest::Native {
            program,
            entry_memory,
        } => {
            if matches!(program, Program::ContainedPsi { .. }) {
                return Err(vec![Diagnostic::error(
                    "native compilation requires producer trust; a contained program only runs on the interpreter",
                ).with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed)]
                .into());
            }
            let application = program.application().clone();
            use artifacts::compile_timings::source as stages;
            let prepared = timings
                .record_scope(stages::PREPARE_TARGET, |timings| {
                    program.prepare(options.advisories, options.declaration_usage, timings)
                })
                .map_err(Vec::from)?;
            let emitted = timings.record_scope(stages::EMIT_TARGET, |timings| {
                prepared.emit_with_timings(entry_memory, validators, timings)
            })?;
            Ok(CompileOutput {
                artifact: Artifact::Native(product_publication::CompletedProduct::from_native(
                    emitted.image,
                    application,
                )),
                validations: emitted.validations,
            })
        }
    }
}

/// A checked Build row carries its advisories, its checked native program when
/// supplies are complete, and any providers it would still need for deployment.
pub struct CheckedTargetRow {
    pub advisories: Vec<Diagnostic>,
    program: Option<native_compiler::NativeProgram>,
    missing_supplies: Option<native_compiler::MissingTargetSupplies>,
}

impl CheckedTargetRow {
    pub fn require_complete(self) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
        match self.missing_supplies {
            Some(missing) => Err(missing.into()),
            None => Ok(self.advisories),
        }
    }

    pub fn into_complete(
        self,
    ) -> Result<(Vec<Diagnostic>, native_compiler::NativeProgram), Vec<Diagnostic>> {
        if let Some(missing) = self.missing_supplies {
            return Err(missing.into());
        }
        let program = self.program.ok_or_else(|| {
            vec![
                Diagnostic::error("checked Build row lost its prepared native program")
                    .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
            ]
        })?;
        Ok((self.advisories, program))
    }

    pub fn program(&self) -> Option<&native_compiler::NativeProgram> {
        self.program.as_ref()
    }
}

pub fn compile_runtime_cohort(
    program: Program<'_>,
    cohort_entries: &[semantic_vocabulary::MachineId],
    timings: &mut source_compiler::CompileTimings,
) -> Result<product_publication::CompletedProduct, Vec<Diagnostic>> {
    if matches!(program, Program::ContainedPsi { .. }) {
        return Err(vec![Diagnostic::error(
            "cohort compilation requires producer trust; a contained program only runs on the interpreter",
        ).with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed)]);
    }
    let prepared = program
        .prepare_cohort(cohort_entries, None, None, timings)
        .map_err(Vec::from)?;
    let admitted = prepared.admit_runtime(&[], &mut Vec::new())?;
    Ok(product_publication::CompletedProduct::from_runtime(
        admitted,
    ))
}

pub fn compile_native_cohort(
    program: Program<'_>,
    cohort_entries: &[semantic_vocabulary::MachineId],
    timings: &mut source_compiler::CompileTimings,
    mut on_image: impl FnMut(
        usize,
        product_publication::CompletedProduct,
    ) -> Result<(), Vec<Diagnostic>>,
) -> Result<product_publication::RetainedPsiProgram, Vec<Diagnostic>> {
    if matches!(program, Program::ContainedPsi { .. }) {
        return Err(vec![Diagnostic::error(
            "native compilation requires producer trust; a contained program only runs on the interpreter",
        ).with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed)]);
    }
    let application = program.application().clone();
    use artifacts::compile_timings::source as stages;
    let prepared = timings
        .record_scope(stages::PREPARE_TARGET, |timings| {
            program.prepare_cohort(cohort_entries, None, None, timings)
        })
        .map_err(Vec::from)?;
    let (terminal, runtime) = timings.record_scope(stages::EMIT_TARGET, |timings| {
        prepared.emit_cohort_with_timings(cohort_entries, &[], timings, |index, image| {
            let product =
                product_publication::CompletedProduct::from_native(image, application.clone());
            on_image(index, product)
        })
    })?;
    Ok(product_publication::RetainedPsiProgram::from_cohort_parts(
        terminal, runtime,
    ))
}

impl Program<'_> {
    pub fn check_target(
        self,
        declaration_usage: Option<&mut source_compiler::DeclarationUsageAdvisories>,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<CheckedTargetRow, Vec<Diagnostic>> {
        let mut advisories = Vec::new();
        let (program, missing_supplies) =
            match self.prepare(Some(&mut advisories), declaration_usage, timings) {
                Ok(program) => {
                    program.check_target()?;
                    (Some(program), None)
                }
                Err(native_compiler::TargetPreparationError::IncompleteSupply(missing)) => {
                    (None, Some(missing))
                }
                Err(native_compiler::TargetPreparationError::Invalid(diagnostics)) => {
                    return Err(diagnostics);
                }
            };
        Ok(CheckedTargetRow {
            advisories,
            program,
            missing_supplies,
        })
    }

    fn profile(&self) -> target::TargetProfile {
        match self {
            Self::Psi { target, .. } | Self::ContainedPsi { target, .. } => target.profile,
            Self::Source { target, .. }
            | Self::CheckedSource { target, .. }
            | Self::SideTableCheckedSource { target, .. } => target.profile,
        }
    }

    fn application(&self) -> &target::NativeApplicationMetadata {
        match self {
            Self::Psi { target, .. } | Self::ContainedPsi { target, .. } => &target.application,
            Self::Source { target, .. }
            | Self::CheckedSource { target, .. }
            | Self::SideTableCheckedSource { target, .. } => &target.settings.application,
        }
    }

    fn prepare(
        self,
        advisories: Option<&mut Vec<Diagnostic>>,
        declaration_usage: Option<&mut source_compiler::DeclarationUsageAdvisories>,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<native_compiler::NativeProgram, native_compiler::TargetPreparationError> {
        self.prepare_cohort(&[], advisories, declaration_usage, timings)
    }

    fn prepare_cohort(
        self,
        cohort_entries: &[semantic_vocabulary::MachineId],
        advisories: Option<&mut Vec<Diagnostic>>,
        declaration_usage: Option<&mut source_compiler::DeclarationUsageAdvisories>,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<native_compiler::NativeProgram, native_compiler::TargetPreparationError> {
        let extra_roots = cohort_entries.get(1..).unwrap_or(&[]);
        match self {
            Self::Psi { program, target } => {
                native_compiler::prepare_saved_program_with_timings(program, target, timings)
                    .map_err(Into::into)
            }
            Self::ContainedPsi { program, target } => {
                native_compiler::prepare_contained_saved_program(program, target)
                    .map_err(Into::into)
            }
            Self::Source {
                source,
                target,
                runtime_consent,
                suppliers,
            } => {
                if SideTablePipelineRequest::is_product_stage_source_eligible(&source) {
                    let mut observed_usage = declaration_usage
                        .as_ref()
                        .map(|_| DeclarationUsageAdvisories::default());
                    let mut side_table_timings = scratch_timings(timings);
                    let target_name = target.profile.target_name();
                    if let Ok(compiled) = SideTablePipelineRequest::compile_stage_product(
                        &source,
                        None,
                        observed_usage.as_mut(),
                        &mut side_table_timings,
                    ) && side_table_provider_work_ready(&compiled, target_name)
                        && compiled.has_complete_boundary_provider_supply()
                        && (source.product.reach_policy.edges.is_empty()
                            || compiled
                                .unsafe_services
                                .iter()
                                .all(|(_, atom)| atom.is_none()))
                    {
                        let SideTableCompiledProduct {
                            psi,
                            advisories: compiled_advisories,
                            runtime_declarations,
                            behavior_exclusions,
                            ..
                        } = compiled;
                        let has_publication_metadata = psi.publication_metadata().is_some();
                        let subject = source.product.subject;
                        if let Ok(authorized) = authorize_current_compilation(psi) {
                            let target_copy = SourceNativeTarget {
                                profile: target.profile,
                                settings: NativeApplicationSettings {
                                    application: target.settings.application.clone(),
                                    optimizations: target.settings.optimizations,
                                    x86_features: target.settings.x86_features,
                                    x86_scalar_fma_provider: target
                                        .settings
                                        .x86_scalar_fma_provider,
                                },
                                isolated_execution_grant: target.isolated_execution_grant.clone(),
                                package_permissions: target.package_permissions.clone(),
                                semantic_bindings: std::sync::Arc::clone(&target.semantic_bindings),
                                installation_assumptions: target.installation_assumptions.clone(),
                            };
                            let prepared_result = if has_publication_metadata {
                                native_compiler::prepare_side_table_source_cohort_program_with_timings(
                                    authorized,
                                    &behavior_exclusions,
                                    |package, profile| suppliers.publish(package, profile),
                                    target_copy,
                                    extra_roots,
                                    &mut side_table_timings,
                                    |policy| {
                                        let assumptions = runtime_consent::component_assumptions(
                                            policy.component_descriptions(),
                                        )?;
                                        if let Some(accepted) = runtime_consent {
                                            runtime_consent::compare(
                                                accepted,
                                                subject,
                                                policy,
                                                &assumptions,
                                                &target.semantic_bindings,
                                                &runtime_declarations,
                                            )
                                        } else if assumptions.is_empty() {
                                            Ok(())
                                        } else {
                                            Err(assumptions
                                                .into_iter()
                                                .map(|row| {
                                                    Diagnostic::error(format!(
                                                        "the consuming project has no accepted lock for the independent component assumption bound to {}",
                                                        row.bound_rows.join(", ")
                                                    ))
                                                    .with_refusal_kind(
                                                        diagnostics::DriverRefusalKind::CompilerOrchestrationFailed,
                                                    )
                                                })
                                                .collect())
                                        }
                                    },
                                )
                                .ok()
                            } else {
                                None
                            };
                            if let Some(prepared) = prepared_result {
                                timings.extend(&side_table_timings);
                                if let Some(out_advisories) = advisories {
                                    out_advisories.extend(compiled_advisories);
                                }
                                if let (Some(target_usage), Some(observed)) =
                                    (declaration_usage, observed_usage)
                                {
                                    target_usage.extend(&observed);
                                }
                                return Ok(prepared);
                            }
                        }
                    }
                }
                let publication = source_to_psi::compile_for_target_with_advisories(
                    source,
                    target.profile.target_name(),
                    advisories,
                    declaration_usage,
                    timings,
                )?;
                Self::CheckedSource {
                    publication,
                    target,
                    runtime_consent,
                    suppliers,
                }
                .prepare_cohort(cohort_entries, None, None, timings)
            }
            Self::SideTableCheckedSource {
                compiled,
                subject,
                suppliers,
                runtime_consent,
                target,
            } => {
                let authorized =
                    authorize_current_compilation(std::sync::Arc::clone(&compiled.psi))?;
                let semantic_bindings = std::sync::Arc::clone(&target.semantic_bindings);
                native_compiler::prepare_side_table_source_cohort_program_with_timings(
                    authorized,
                    &compiled.behavior_exclusions,
                    |package, profile| suppliers.publish(package, profile),
                    target,
                    extra_roots,
                    timings,
                    |policy| {
                        let assumptions = runtime_consent::component_assumptions(
                            policy.component_descriptions(),
                        )?;
                        if let Some(accepted) = runtime_consent {
                            runtime_consent::compare(
                                accepted,
                                subject,
                                policy,
                                &assumptions,
                                &semantic_bindings,
                                &compiled.runtime_declarations,
                            )
                        } else if assumptions.is_empty() {
                            Ok(())
                        } else {
                            Err(assumptions
                                .into_iter()
                                .map(|row| {
                                    Diagnostic::error(format!(
                                        "the consuming project has no accepted lock for the independent component assumption bound to {}",
                                        row.bound_rows.join(", ")
                                    ))
                                    .with_refusal_kind(
                                        diagnostics::DriverRefusalKind::CompilerOrchestrationFailed,
                                    )
                                })
                                .collect())
                        }
                    },
                )
            }
            Self::CheckedSource {
                publication,
                target,
                runtime_consent,
                suppliers,
            } => {
                let subject = publication.subject();
                let consent = runtime_consent.map(|accepted| {
                    (
                        accepted,
                        publication.runtime_permission_declarations().clone(),
                        target.semantic_bindings.clone(),
                    )
                });
                let (artifact, providers, exclusions) = publication.into_parts();
                let authorized = authorize_current_compilation(artifact)?;
                native_compiler::prepare_source_cohort_program_with_timings(
                    authorized,
                    providers,
                    &exclusions,
                    |package, profile| suppliers.publish(package, profile),
                    target,
                    extra_roots,
                    timings,
                    |policy| {
                        let assumptions = runtime_consent::component_assumptions(
                            policy.component_descriptions(),
                        )?;
                        if let Some((accepted, declarations, bindings)) = consent {
                            runtime_consent::compare(
                                accepted,
                                subject,
                                policy,
                                &assumptions,
                                &bindings,
                                &declarations,
                            )
                        } else if assumptions.is_empty() {
                            Ok(())
                        } else {
                            Err(assumptions.into_iter().map(|row| Diagnostic::error(format!("the consuming project has no accepted lock for the independent component assumption bound to {}", row.bound_rows.join(", "))).with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed)).collect())
                        }
                    },
                )
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{PackageKeyIdentity, source_selections::ProductTarget};
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_compiler::compile_product::ProductSourceInputs;
    use source_compiler::representations::source_inputs::SourceMap;
    use source_compiler::{CompileTimings, ParsedStageSources};
    use source_provenance::DependencyScope;
    use std::path::Path;
    use std::sync::Arc;

    fn standalone_stage(source_text: &str) -> StageSource<'static> {
        let package = PackageKeyIdentity::from_digest([0x73; 32]).expect("fixture package key");
        let mut files = SourceMap::default();
        let root_id = files
            .add_checked_instance(
                Path::new("compiler_cutover").join("main.omg"),
                source_text,
                "compiler_cutover".into(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let parsed = ParsedStageSources::parse(Arc::new(files), vec![root_id], vec![])
            .expect("parse standalone fixture");
        StageSource {
            parsed: Box::new(parsed),
            product: ProductSourceInputs {
                reach_policy: Default::default(),
                build_accounting: None,
                declaration_scope: None,
                build_host: ProductTarget::LinuxX86_64,
                targets: &[],
                realization_targets: &[],
                calling_targets: &[],
                subject: None,
                root_binding_requests: &[],
                policy: Default::default(),
                default_provider_selections: &[],
                native_bindings: Default::default(),
                optimizations: Default::default(),
                proof_index_expansion_terms: 64,
                automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
            },
        }
    }

    #[test]
    fn compiler_entrypoints_route_standalone_source_via_side_table_fast_path() {
        let source_text = "\
machine double(value: u64) -> u64 requires value < 1000u64 { value + value }
machine main() -> u64 { double(21u64) }
";

        // 1. CompileRequest::Psi routes through driver's side-table fast path.
        let mut advisories = Vec::new();
        let mut usage = DeclarationUsageAdvisories::default();
        let output = compile(
            CompileRequest::Psi(standalone_stage(source_text)),
            CompileOptions {
                validators: None,
                advisories: Some(&mut advisories),
                declaration_usage: Some(&mut usage),
            },
        )
        .expect("CompileRequest::Psi succeeds");
        let Artifact::Psi(psi) = output.artifact else {
            panic!("expected Artifact::Psi");
        };
        assert!(!psi.to_bytes().is_empty());

        // 2. check_with_declaration_usage routes eligible standalone StageSource via side tables.
        let mut check_usage = DeclarationUsageAdvisories::default();
        let mut timings = CompileTimings::default();
        let check_advisories = check_with_declaration_usage(
            standalone_stage(source_text),
            Some(&mut check_usage),
            &mut timings,
        )
        .expect("check_with_declaration_usage succeeds via side tables");
        assert!(check_advisories.is_empty());

        // 3. compile_source_to_checked_program produces a source-free SideTableCheckedProgram.
        let checked =
            compile_source_to_checked_program(standalone_stage(source_text), None, &mut timings)
                .expect("compile_source_to_checked_program succeeds");
        assert!(checked.stats.resolved.symbol_count > 0);
        assert!(checked.stats.lowered_psi.machine_count > 0);

        // 4. publish_modular_psi emits PSIMOD\0\0 + 64-byte-aligned PSIALN\0\0 view.
        let modular = publish_modular_psi(standalone_stage(source_text), None, &mut timings)
            .expect("publish_modular_psi succeeds");
        assert!(modular.modular_bytes.starts_with(b"PSIMOD\0\0"));
        let aligned_policy = terminal_codec::InterfaceSummaryTrustPolicy::authorize_exact(
            modular.aligned_summaries.trusted_artifact(),
        );
        let aligned = modular
            .open_aligned_view(&aligned_policy)
            .expect("open aligned summary view");
        assert!(aligned.len() >= 2);
    }

    #[test]
    fn compiler_side_table_entrypoints_fail_closed_for_ineligible_policy_sources() {
        let mut stage = standalone_stage("machine main() -> u64 { 0 }\n");
        stage.product.calling_targets = &["linux_x86_64"];
        let mut timings = CompileTimings::default();
        assert!(compile_source_to_checked_program(stage, None, &mut timings).is_err());

        let mut modular_stage = standalone_stage("machine main() -> u64 { 0 }\n");
        modular_stage.product.calling_targets = &["linux_x86_64"];
        assert!(publish_modular_psi(modular_stage, None, &mut timings).is_err());
    }

    #[test]
    fn compile_product_via_side_tables_matches_psi_and_routes_runtime_program() {
        struct NoSuppliers;
        impl ComponentSuppliers for NoSuppliers {
            fn publish(
                &self,
                _package: PackageKeyIdentity,
                _target: target::TargetProfile,
            ) -> Result<native_compiler::ComponentSourcePublication, Vec<Diagnostic>> {
                Err(vec![Diagnostic::error(
                    "unexpected component supplier call",
                )])
            }
        }

        let source_text = "\
machine add_one(value: u64) -> u64 requires value < 1000u64 { value + 1u64 }
machine main() -> u64 { add_one(41u64) }
";
        let mut timings = CompileTimings::default();
        let mut usage = DeclarationUsageAdvisories::default();
        let compiled = compile_product_via_side_tables(
            &standalone_stage(source_text),
            None,
            Some(&mut usage),
            &mut timings,
        )
        .expect("compile_product_via_side_tables succeeds");
        assert!(compiled.advisories.is_empty());
        assert!(!compiled.psi.to_bytes().is_empty());
        assert!(compiled.stats.lowered_psi.machine_count > 0);
        assert!(compiled.summary.source_map().is_some());

        // Parity against CompileRequest::Psi: identical sealed Psi wire bytes.
        let psi_output = compile(
            CompileRequest::Psi(standalone_stage(source_text)),
            CompileOptions::default(),
        )
        .expect("CompileRequest::Psi succeeds");
        let Artifact::Psi(psi_artifact) = psi_output.artifact else {
            panic!("expected Artifact::Psi");
        };
        assert_eq!(compiled.psi.to_bytes(), psi_artifact.to_bytes());

        // Fail-closed soundness: an unproved postcondition must be refused in Stage 06.
        let invalid_source = "machine main(value: u64) -> u64 ensures result > 10u64 { value }\n";
        let Err(refusal) = compile_product_via_side_tables(
            &standalone_stage(invalid_source),
            None,
            None,
            &mut timings,
        ) else {
            panic!("unproved postcondition must fail closed");
        };
        assert!(!refusal.is_empty());

        // CompileRequest::Runtime on standalone Program::Source with unselected target
        // fails closed cleanly without panicking.
        let optimizations = optimization_core::OptimizationSelections::default();
        let runtime_result = compile(
            CompileRequest::Runtime {
                program: Program::Source {
                    source: standalone_stage(source_text),
                    target: SourceNativeTarget {
                        profile: target::TargetProfile::LinuxX64,
                        settings: NativeApplicationSettings {
                            application: target::NativeApplicationMetadata::default(),
                            optimizations: &optimizations,
                            x86_features: target::X86FeatureSet::default(),
                            x86_scalar_fma_provider: None,
                        },
                        isolated_execution_grant: None,
                        package_permissions: None,
                        semantic_bindings: Arc::from([]),
                        installation_assumptions: Vec::new(),
                    },
                    suppliers: &NoSuppliers,
                    runtime_consent: None,
                },
                entry_memory: &[],
            },
            CompileOptions::default(),
        );
        // Either admits via side-table fast path or fails closed to unselected-target refusal.
        if let Ok(output) = runtime_result {
            assert!(matches!(output.artifact, Artifact::Runtime(_)));
        }
    }

    #[test]
    fn multi_file_and_bundled_library_stage_sources_compile_via_side_tables_with_psi_parity() {
        let package = PackageKeyIdentity::from_digest([0x84; 32]).expect("fixture package key");
        let mut files = SourceMap::default();
        let helper_id = files
            .add_checked_instance(
                Path::new("multi_file_fixture").join("math_helpers.omg"),
                "public machine increment(value: u64) -> u64 requires value < 1000u64 ensures result == value + 1u64 { value + 1u64 }\n",
                "multi_file_fixture".into(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let stdlib_id = files
            .add_checked_instance(
                Path::new("omega/math").join("scale.omg"),
                "public machine double_value(value: u64) -> u64 requires value < 1000u64 { value + value }\n",
                "omega".into(),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let main_id = files
            .add_checked_instance(
                Path::new("multi_file_fixture").join("main.omg"),
                "\
use math_helpers.omg as math_helpers;
use {omega}/math/scale.omg as scale;
machine main() -> u64 { |scale|::double_value(|math_helpers|::increment(20u64)) }
",
                "multi_file_fixture".into(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;

        let build_stage = || {
            let parsed = ParsedStageSources::parse(
                Arc::new(files.clone()),
                vec![main_id, helper_id, stdlib_id],
                vec![
                    source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::new(
                        main_id,
                        helper_id,
                        "math_helpers".to_owned(),
                    ),
                    source_compiler::representations::source_symbols::SourceScopedTopLevelBinding::new(
                        main_id,
                        stdlib_id,
                        "scale".to_owned(),
                    ),
                ],
            )
            .expect("parse multi-file + bundled-library fixture");
            StageSource {
                parsed: Box::new(parsed),
                product: ProductSourceInputs {
                    reach_policy: Default::default(),
                    build_accounting: None,
                    declaration_scope: None,
                    build_host: ProductTarget::LinuxX86_64,
                    targets: &[],
                    realization_targets: &["linux_x86_64"],
                    calling_targets: &[],
                    subject: None,
                    root_binding_requests: &[],
                    policy: Default::default(),
                    default_provider_selections: &[],
                    native_bindings: Default::default(),
                    optimizations: Default::default(),
                    proof_index_expansion_terms: 64,
                    automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
                },
            }
        };

        let stage = build_stage();
        assert!(SideTablePipelineRequest::is_product_stage_source_eligible(
            &stage
        ));

        let mut timings = CompileTimings::default();
        let mut usage = DeclarationUsageAdvisories::default();
        let compiled =
            compile_product_via_side_tables(&stage, None, Some(&mut usage), &mut timings)
                .expect("multi-file + bundled-library StageSource compiles via side-tables");
        assert!(compiled.advisories.is_empty());
        assert!(!compiled.psi.to_bytes().is_empty());
        assert!(compiled.stats.lowered_psi.machine_count >= 3);

        // Verify parity against CompileRequest::Psi (with empty realization_targets).
        let mut psi_stage = build_stage();
        psi_stage.product.realization_targets = &[];
        let psi_output = compile(CompileRequest::Psi(psi_stage), CompileOptions::default())
            .expect("CompileRequest::Psi succeeds on multi-file + bundled-library StageSource");
        let Artifact::Psi(psi_artifact) = psi_output.artifact else {
            panic!("expected Artifact::Psi");
        };
        assert_eq!(compiled.psi.to_bytes(), psi_artifact.to_bytes());
    }

    #[test]
    fn build_opened_stage_source_and_review_package_via_side_tables_end_to_end() {
        use source_compiler::compile_product::ProductPolicyInputs;
        use source_compiler::representations::declaration_selection::{
            BuildOperation, ExecutedProductSelection, ProductDeclarationOperand,
            ProductDeclarationRequest, ProductEntryBinding, RootBindingSelection,
        };

        let package = PackageKeyIdentity::from_digest([0x95; 32]).expect("fixture package key");
        let other_package =
            PackageKeyIdentity::from_digest([0x96; 32]).expect("other fixture package key");
        let pkg_root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let build_text = "machine build() -> u64 { 0u64 }\n";
        let product_text = "\
public boundary trait Clock {
    machine now() reaches none;
}
public machine main() -> u64 { 42u64 }
";
        let core_text =
            "public boundary trait ProgramEntry {\n    machine run() reaches none;\n}\n";
        let mut files = SourceMap::default();
        let core_file = files
            .add_checked_instance(
                Path::new("core").join("entry.omg"),
                core_text,
                "core".into(),
                None,
                SourceOrigin::Toolchain,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .clone();
        let build_file = files
            .add_checked_instance(
                pkg_root.join("build.omg"),
                build_text,
                pkg_root.clone(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .clone();
        let product_file = files
            .add_checked_instance(
                pkg_root.join("src").join("main.omg"),
                product_text,
                pkg_root.clone(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .clone();
        let source_map = Arc::new(files);

        let mut build_span = ProductEntryBinding {
            slot: String::new(),
            implementation: RootBindingSelection::AuthoredPath(String::new()),
            source_span: Default::default(),
        }
        .source_span;
        build_span.source_id = build_file.source_id;
        build_span.span.start = 8;
        build_span.span.end = 13;
        let activation = source_admission::RetainedDeclaration::from_source_occurrence(
            build_file.clone(),
            build_span.span,
            symbols::SymbolKind::Machine,
        );
        let audit_req = Arc::new(ProductDeclarationRequest {
            source_span: build_span,
            operation: BuildOperation::ServiceAudit,
            operands: vec![ProductDeclarationOperand {
                path: "Clock".to_owned(),
                source_span: build_span,
                application: None,
            }]
            .into_boxed_slice(),
        });
        let declared = vec![Arc::clone(&audit_req)];
        let executed = vec![ExecutedProductSelection {
            test_group: None,
            static_environment: None,
            target: None,
            request: audit_req,
            selecting_machine: Some(build_span),
            composition: None,
        }];
        let accounting =
            source_compiler::compile_time_invocations::SourceCompletionAccounting::default();
        let root_bindings = vec![ProductEntryBinding {
            slot: "linux_x86_64::ProgramEntry".to_owned(),
            implementation: RootBindingSelection::AuthoredPath("main".to_owned()),
            source_span: build_span,
        }];
        let targets = vec![
            source_compiler::compile_product::source_targets::SourceTarget {
                name: "linux_x86_64",
                entry: semantic_vocabulary::ProgramEntrySourceContract {
                    owner: "linux_x86_64",
                    slot_name: "ProgramEntry",
                    schema: semantic_vocabulary::ProgramEntrySchema::HostedApplication,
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
            },
        ];

        let parsed = ParsedStageSources::parse(
            Arc::clone(&source_map),
            vec![
                core_file.source_id,
                build_file.source_id,
                product_file.source_id,
            ],
            Vec::new(),
        )
        .expect("parse Build-opened fixture");
        let stage = StageSource {
            parsed: Box::new(parsed),
            product: ProductSourceInputs {
                reach_policy: Default::default(),
                build_accounting: Some(&accounting),
                declaration_scope: None,
                build_host: ProductTarget::LinuxX86_64,
                targets: &targets,
                realization_targets: &["linux_x86_64"],
                calling_targets: &[],
                subject: Some(package),
                root_binding_requests: &root_bindings,
                policy: ProductPolicyInputs {
                    activation_owner: Some(package),
                    activation: Some(&activation),
                    declared: &declared,
                    executed: &executed,
                    ..ProductPolicyInputs::default()
                },
                default_provider_selections: &[],
                native_bindings: Default::default(),
                optimizations: Default::default(),
                proof_index_expansion_terms: 64,
                automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
            },
        };

        assert!(SideTablePipelineRequest::is_product_stage_source_eligible(
            &stage
        ));

        let pkg_inputs = package_compilation::PackageCompilationInputs::new(
            package,
            package_compilation::BuildDeclarationKind::Package,
            vec![package_compilation::PackageSourceBinding::new(
                package,
                "build_opened_pkg",
                pkg_root.clone(),
            )],
            Vec::new(),
        )
        .expect("build PackageCompilationInputs");
        let mut timings = CompileTimings::default();
        let checked = review_package_source_via_side_tables(&stage, &pkg_inputs, &mut timings)
            .expect("Build-opened StageSource should compile via side-table package review");
        assert_eq!(checked.subject(), package);
        assert_eq!(
            checked
                .compiled()
                .prepared
                .policy
                .declarations
                .service_audits
                .len(),
            1
        );
        assert!(!checked.accepted_summary().is_invocation());
        assert!(checked.accepted_summary().source_map().is_some());
        assert!(!checked.psi().to_bytes().is_empty());

        // Mismatched subject fails closed.
        let wrong_inputs = package_compilation::PackageCompilationInputs::new(
            other_package,
            package_compilation::BuildDeclarationKind::Package,
            vec![package_compilation::PackageSourceBinding::new(
                other_package,
                "other_pkg",
                pkg_root,
            )],
            Vec::new(),
        )
        .expect("build mismatched PackageCompilationInputs");
        let Err(mismatch_err) =
            review_package_source_via_side_tables(&stage, &wrong_inputs, &mut timings)
        else {
            panic!("mismatched subject must fail closed");
        };
        assert_eq!(
            mismatch_err[0].refusal_kind,
            Some(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed.into())
        );
    }

    #[test]
    fn self_contained_package_permissions_and_psi_request_route_through_side_tables() {
        let source_text = "\
machine add_one(value: u64) -> u64 requires value < 1000u64 { value + 1u64 }
machine main() -> u64 { add_one(41u64) }
";
        let package = PackageKeyIdentity::from_digest([0x74; 32]).expect("fixture package key");
        let pkg_inputs = package_compilation::PackageCompilationInputs::new(
            package,
            package_compilation::BuildDeclarationKind::Package,
            vec![package_compilation::PackageSourceBinding::new(
                package,
                "self_contained_pkg",
                std::env::temp_dir(),
            )],
            Vec::new(),
        )
        .expect("build PackageCompilationInputs");
        let scope = Arc::new(pkg_inputs.declaration_scope(
            package_compilation::build_declarations::DependencyPurpose::Product,
        ));

        let mut expected_timings = CompileTimings::default();
        let expected = compile_product_via_side_tables(
            &standalone_stage(source_text),
            None,
            None,
            &mut expected_timings,
        )
        .expect("side-table reference compile");

        let mut psi_stage = standalone_stage(source_text);
        psi_stage.product.declaration_scope = Some(Arc::clone(&scope));
        let psi_output = compile(CompileRequest::Psi(psi_stage), CompileOptions::default())
            .expect("CompileRequest::Psi should compile via side tables");
        let Artifact::Psi(psi_artifact) = psi_output.artifact else {
            panic!("expected Artifact::Psi");
        };
        assert!(side_table_psi_has_no_external_providers(&psi_artifact));
        assert_eq!(psi_artifact.to_bytes(), expected.psi.to_bytes());

        let mut check_stage = standalone_stage(source_text);
        check_stage.product.declaration_scope = Some(Arc::clone(&scope));
        let mut check_timings = CompileTimings::default();
        let advisories = check_with_declaration_usage(check_stage, None, &mut check_timings)
            .expect("check_with_declaration_usage should succeed with declaration_scope");
        assert!(advisories.is_empty());

        struct NoSuppliers;
        impl ComponentSuppliers for NoSuppliers {
            fn publish(
                &self,
                _package: PackageKeyIdentity,
                _target: target::TargetProfile,
            ) -> Result<native_compiler::ComponentSourcePublication, Vec<Diagnostic>> {
                panic!("self-contained side-table build should not request external suppliers");
            }
        }

        let mut runtime_stage = standalone_stage(source_text);
        runtime_stage.product.declaration_scope = Some(Arc::clone(&scope));
        let optimizations = optimization_core::OptimizationSelections::default();
        let target = SourceNativeTarget {
            profile: target::TargetProfile::LinuxX64,
            settings: NativeApplicationSettings {
                application: target::NativeApplicationMetadata::default(),
                optimizations: &optimizations,
                x86_features: target::X86FeatureSet::default(),
                x86_scalar_fma_provider: None,
            },
            isolated_execution_grant: None,
            package_permissions: Some((*scope).clone()),
            semantic_bindings: Arc::from([]),
            installation_assumptions: Vec::new(),
        };
        let suppliers = NoSuppliers;
        let runtime_result = compile(
            CompileRequest::Runtime {
                program: Program::Source {
                    source: runtime_stage,
                    target,
                    suppliers: &suppliers,
                    runtime_consent: None,
                },
                entry_memory: &[],
            },
            CompileOptions::default(),
        );
        if let Ok(output) = runtime_result {
            assert!(matches!(output.artifact, Artifact::Runtime(_)));
        }
    }

    #[test]
    fn boundary_trait_and_runtime_permission_declarations_route_via_side_tables() {
        let source_text = "\
boundary trait Console {
    machine write(code: u64) -> u64 reaches none;
}

boundary trait ProcessExit {
    machine exit(code: u64) -> u64 reaches none;
}

machine main() -> u64 {
    42u64
}
";
        let package = PackageKeyIdentity::from_digest([0x75; 32]).expect("fixture package key");
        let pkg_inputs = package_compilation::PackageCompilationInputs::new(
            package,
            package_compilation::BuildDeclarationKind::Package,
            vec![package_compilation::PackageSourceBinding::new(
                package,
                "console_boundary_pkg",
                std::env::temp_dir(),
            )],
            Vec::new(),
        )
        .expect("build PackageCompilationInputs");
        let scope = Arc::new(pkg_inputs.declaration_scope(
            package_compilation::build_declarations::DependencyPurpose::Product,
        ));

        let mut st_timings = CompileTimings::default();
        let compiled = compile_product_via_side_tables(
            &standalone_stage(source_text),
            None,
            None,
            &mut st_timings,
        )
        .expect("boundary-trait program compiles via side tables");

        assert!(side_table_psi_has_no_external_providers(&compiled.psi));
        assert!(compiled.behavior_exclusions.is_empty());

        let fixture_package =
            PackageKeyIdentity::from_digest([0x73; 32]).expect("standalone fixture package key");
        let console_service = compiled
            .runtime_declarations
            .service_declaration("Console", fixture_package, false)
            .expect("Console boundary service captured from side tables");
        assert!(
            console_service
                .requirement_identity("Console::write", "Console")
                .is_ok()
        );
        let exit_service = compiled
            .runtime_declarations
            .service_declaration("ProcessExit", fixture_package, false)
            .expect("ProcessExit boundary service captured from side tables");
        assert!(
            exit_service
                .requirement_identity("ProcessExit::exit", "ProcessExit")
                .is_ok()
        );

        let mut psi_stage = standalone_stage(source_text);
        psi_stage.product.declaration_scope = Some(Arc::clone(&scope));
        let psi_output = compile(CompileRequest::Psi(psi_stage), CompileOptions::default())
            .expect("CompileRequest::Psi routes boundary-trait program via side tables");
        let Artifact::Psi(psi_artifact) = psi_output.artifact else {
            panic!("expected Artifact::Psi");
        };
        assert_eq!(psi_artifact.to_bytes(), compiled.psi.to_bytes());

        let mut check_stage = standalone_stage(source_text);
        check_stage.product.declaration_scope = Some(scope);
        let mut check_timings = CompileTimings::default();
        let advisories = check_with_declaration_usage(check_stage, None, &mut check_timings)
            .expect("check_with_declaration_usage succeeds for boundary-trait program");
        assert!(advisories.is_empty());
    }

    #[test]
    fn unsafe_services_and_native_export_policy_stage_sources_route_via_side_tables() {
        let source_text = "\
machine exported_add(value: u64) -> u64 requires value < 1000u64 { value + 1u64 }
machine main() -> u64 { exported_add(41u64) }
";
        let mut stage = standalone_stage(source_text);
        let mut policy = semantic_vocabulary::dependency_reach::ExecutionReachPolicy::default();
        let mut atoms = semantic_vocabulary::dependency_reach::UnsafeAtomSet::new();
        atoms.insert(semantic_vocabulary::dependency_reach::UnsafeAtom::RawMemoryRead);
        policy.insert_enabled_unsafe(policy.root, atoms);
        stage.product.reach_policy = Arc::new(policy);

        assert!(side_table_source_supports_local_providers(&stage));

        let mut timings = CompileTimings::default();
        let compiled = compile_product_via_side_tables(&stage, None, None, &mut timings)
            .expect("stage with enabled unsafe atom compiles via side tables");
        assert!(!compiled.has_native_borrow_unsafe_operations());
        assert!(
            compiled
                .unsafe_services
                .iter()
                .all(|(_, atom)| atom.is_none())
        );
        assert!(side_table_psi_has_no_external_providers(&compiled.psi));

        // Multi-package subject with dependency reach edges and no external providers
        // routes cleanly through side tables and review_package_source_via_side_tables.
        let root_pkg = PackageKeyIdentity::from_digest([0x76; 32]).expect("root package key");
        let dep_pkg = PackageKeyIdentity::from_digest([0x77; 32]).expect("dep package key");
        let mut multi_pkg_stage = standalone_stage(source_text);
        multi_pkg_stage.product.subject = Some(root_pkg);
        let multi_policy = semantic_vocabulary::dependency_reach::ExecutionReachPolicy {
            root: Some(root_pkg),
            edges: vec![
                semantic_vocabulary::dependency_reach::DependencyServiceEdge {
                    requester: Some(root_pkg),
                    package: dep_pkg,
                    alias: "dep".to_owned(),
                    max_reach: Default::default(),
                },
            ],
            ..Default::default()
        };
        multi_pkg_stage.product.reach_policy = Arc::new(multi_policy);
        assert!(side_table_source_supports_local_providers(&multi_pkg_stage));

        let pkg_inputs = package_compilation::PackageCompilationInputs::new(
            root_pkg,
            package_compilation::BuildDeclarationKind::Package,
            vec![package_compilation::PackageSourceBinding::new(
                root_pkg,
                "multi_pkg_root",
                std::env::temp_dir(),
            )],
            Vec::new(),
        )
        .expect("build multi-package inputs");
        let mut review_timings = CompileTimings::default();
        let reviewed = review_package_source_via_side_tables(
            &multi_pkg_stage,
            &pkg_inputs,
            &mut review_timings,
        )
        .expect("multi-package review_package_source_via_side_tables succeeds");
        assert_eq!(reviewed.subject(), root_pkg);
        assert!(!reviewed.has_external_providers());
        assert!(
            reviewed
                .unsafe_services()
                .iter()
                .all(|(_, atom)| atom.is_none())
        );
        assert!(side_table_product_ready_for_source(
            reviewed.compiled(),
            &multi_pkg_stage,
            None,
        ));

        let psi_output = compile(
            CompileRequest::Psi(multi_pkg_stage),
            CompileOptions::default(),
        )
        .expect("multi-package CompileRequest::Psi compiles via side tables");
        let Artifact::Psi(psi_artifact) = psi_output.artifact else {
            panic!("expected Artifact::Psi");
        };
        assert_eq!(psi_artifact.to_bytes(), reviewed.psi().to_bytes());

        // Negative twin: mismatched subject fails closed.
        let wrong_inputs = package_compilation::PackageCompilationInputs::new(
            dep_pkg,
            package_compilation::BuildDeclarationKind::Package,
            vec![package_compilation::PackageSourceBinding::new(
                dep_pkg,
                "wrong_pkg",
                std::env::temp_dir(),
            )],
            Vec::new(),
        )
        .expect("build mismatched inputs");
        let mut wrong_stage = standalone_stage(source_text);
        wrong_stage.product.subject = Some(root_pkg);
        assert!(
            review_package_source_via_side_tables(&wrong_stage, &wrong_inputs, &mut review_timings)
                .is_err()
        );

        // Provider review directly over SideTableCheckedPackageSource without TypedTrees.
        let optimizations = optimization_core::OptimizationSelections::default();
        let review_target = SourceNativeTarget {
            profile: target::TargetProfile::LinuxX64,
            settings: NativeApplicationSettings {
                application: target::NativeApplicationMetadata::default(),
                optimizations: &optimizations,
                x86_features: target::X86FeatureSet::default(),
                x86_scalar_fma_provider: None,
            },
            isolated_execution_grant: None,
            package_permissions: Some(pkg_inputs.declaration_scope(
                package_compilation::build_declarations::DependencyPurpose::Product,
            )),
            semantic_bindings: Arc::from([]),
            installation_assumptions: Vec::new(),
        };
        let reviewed_providers =
            review_package_providers_via_side_tables(&reviewed, review_target, &pkg_inputs)
                .expect("review_package_providers_via_side_tables succeeds without TypedTrees");
        assert!(reviewed_providers.component_assumptions.is_empty());
        assert!(reviewed_providers.component.is_none());

        // End-to-end review_package_via_side_tables combining source + provider review.
        let mut combined_stage = standalone_stage(source_text);
        combined_stage.product.subject = Some(root_pkg);
        let combined_target = SourceNativeTarget {
            profile: target::TargetProfile::LinuxX64,
            settings: NativeApplicationSettings {
                application: target::NativeApplicationMetadata::default(),
                optimizations: &optimizations,
                x86_features: target::X86FeatureSet::default(),
                x86_scalar_fma_provider: None,
            },
            isolated_execution_grant: None,
            package_permissions: Some(pkg_inputs.declaration_scope(
                package_compilation::build_declarations::DependencyPurpose::Product,
            )),
            semantic_bindings: Arc::from([]),
            installation_assumptions: Vec::new(),
        };
        let combined = review_package_via_side_tables(
            &combined_stage,
            combined_target,
            &pkg_inputs,
            &mut review_timings,
        )
        .expect("review_package_via_side_tables succeeds end-to-end without TypedTrees");
        assert_eq!(combined.checked.subject(), root_pkg);
        assert!(combined.component_assumptions.is_empty());

        // Negative twin: mismatched inputs root fails closed in review_package_providers_via_side_tables.
        let wrong_target = SourceNativeTarget {
            profile: target::TargetProfile::LinuxX64,
            settings: NativeApplicationSettings {
                application: target::NativeApplicationMetadata::default(),
                optimizations: &optimizations,
                x86_features: target::X86FeatureSet::default(),
                x86_scalar_fma_provider: None,
            },
            isolated_execution_grant: None,
            package_permissions: None,
            semantic_bindings: Arc::from([]),
            installation_assumptions: Vec::new(),
        };
        assert!(
            review_package_providers_via_side_tables(&reviewed, wrong_target, &wrong_inputs)
                .is_err()
        );
    }

    #[test]
    fn side_table_product_readiness_gates_unbacked_float_comparisons_and_boundary_providers() {
        let plain_source = "machine main() -> u64 { 42 }\n";
        let plain_stage = standalone_stage(plain_source);
        let mut timings = CompileTimings::default();
        let plain_compiled =
            compile_product_via_side_tables(&plain_stage, None, None, &mut timings)
                .expect("plain standalone source compiles via side tables");
        assert!(plain_compiled.has_complete_boundary_provider_supply());
        assert!(side_table_product_ready_for_source(
            &plain_compiled,
            &plain_stage,
            None,
        ));

        let float_cmp_source = "\
machine main() -> bool {
    let left: f64 = 212.0;
    let right: f64 = 2.0;
    left == right
}
";
        let float_stage = standalone_stage(float_cmp_source);
        let float_compiled =
            compile_product_via_side_tables(&float_stage, None, None, &mut timings)
                .expect("float equality compiles via side tables");
        let float_module = float_compiled.psi.semantic_module();
        assert!(
            !float_module.machines.iter().any(|machine| {
                machine.operations().any(|operation| {
                    matches!(
                        operation.kind,
                        terminal_psi::OperationKind::IeeeFloatCompare { .. }
                    )
                })
            }),
            "side-table float equality must emit canonical Float::equal boundary call instead of unbacked IeeeFloatCompare"
        );
        assert!(
            float_module
                .interfaces
                .boundary_machines
                .iter()
                .any(|boundary| boundary.numeric_intrinsic.is_some()),
            "side-table float equality must populate canonical NumericIntrinsic boundary metadata"
        );
        assert!(
            float_compiled.has_complete_boundary_provider_supply(),
            "canonical Float::equal numeric intrinsic needs no manual Build provider selection"
        );
        assert!(
            side_table_product_ready_for_source(&float_compiled, &float_stage, None),
            "float equality must route directly via side tables with zero legacy fallback"
        );
        let float_psi = compile(
            CompileRequest::Psi(standalone_stage(float_cmp_source)),
            CompileOptions::default(),
        )
        .expect("CompileRequest::Psi publishes float equality directly via side tables");
        let Artifact::Psi(float_psi_artifact) = float_psi.artifact else {
            panic!("expected Artifact::Psi");
        };
        assert_eq!(float_psi_artifact.to_bytes(), float_compiled.psi.to_bytes());

        let boundary_source = "\
data Request { internal: u64; }
const ZERO: u64 = 0;
boundary trait Io { machine acquire(request: @mutable Request) -> i32 reaches none requires request.internal == ZERO; }
Actual satisfies Io { machine acquire(request: @mutable Request) -> i32 requires request.internal == ZERO { request.internal = 9; 7 } }
machine main() -> i32 {
    mutable request: Request;
    Io::acquire(@mutable request)
}
";
        let boundary_stage = standalone_stage(boundary_source);
        let boundary_compiled =
            compile_product_via_side_tables(&boundary_stage, None, None, &mut timings)
                .expect("boundary trait source compiles via side tables");
        assert!(
            !boundary_compiled.has_complete_boundary_provider_supply(),
            "non-intrinsic boundary requirement without published provider selections must not claim complete boundary provider supply"
        );
        assert!(
            !side_table_product_ready_for_source(&boundary_compiled, &boundary_stage, None),
            "side_table_product_ready_for_source must stay fail-closed when boundary provider selections are unpublished"
        );
    }
}
