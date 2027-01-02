//! Compile one program from settled inputs. Project builds call this once per stage.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Mechanism (Notes Last Updated: 2026-12-17)
//
// We act as the public facade spanning Omega's two compiler pipelines:
//   - `source-to-psi` (`source_compiler`): target-neutral source ingestion,
//     resolution, typing, lowering, lowered-form checking, and Psi publication.
//   - `psi-to-code` (`native_compiler`): target-specific provider realization,
//     admission, ABI planning, instruction selection, and ELF/Mach-O/PE/Wasm emission.
//
// Every compilation enters through `compile` / `compile_with_timings` with one of
// three `CompileRequest` stopping points:
//   1. `CompileRequest::Psi(StageSource)` — stops at portable `PublishedPsi`.
//   2. `CompileRequest::Runtime { program, entry_memory }` — admits providers and
//      builds runtime provisions for the Psi interpreter without emitting native code.
//   3. `CompileRequest::Native { program, entry_memory }` — runs full native
//      emission and any requested independent stage validators before releasing
//      a `CompletedProduct`.
//
// Direct source and Build deployments share one checked product and the same
// native preparation, supplier publication and runtime consent checks.
//
// Package review checks the source once, then reviews providers for each deployment.
// Consent covers the full independent supplier closure. Only direct suppliers
// participate in the root package's provider selection.

// Scope Boundary
//
// We own cross-pipeline orchestration, host producer authorization of in-process
// `PublishedPsi` (`authorize_current_compilation`), runtime-consent handoff, and
// package-review coordination between the two pipelines. We own no parsing, proof
// checking, wire encoding, or machine-code generation; callers needing Build-script
// execution start at `project-build` (`build/project_build.rs`), and CLI dispatch
// lives in `application/src/main.rs`.

// Why `Program` separates `Psi` from `ContainedPsi` and package review splits
// source review from provider review:
//
// `Program::Psi` carries a host-authorized `AuthorizedTerminalArtifact` that may
// cross into native optimization and emission, whereas `Program::ContainedPsi`
// carries an artifact admitted only for contained interpretation and is rejected
// outside `CompileRequest::Runtime` (and cohort builders). Splitting
// `review_package_source` from `review_package_providers` lets callers check a
// package's source declarations once and re-run native provider review under
// different accepted binding sets without re-running stages 00-07.

// Lifecycle (compile one settled Build stage to native output):
//
//   1. Construct `StageSource` + `SourceNativeTarget` from Build planning.
//   2. Call `compile(CompileRequest::Native { program: Program::Source { .. }, entry_memory }, opts)`.
//   3. Inspect `CompileOutput { artifact: Artifact::Native(product), validations }`.
//      Passing `Program::ContainedPsi` to `CompileRequest::Native` is refused;
//      contained artifacts only run under `CompileRequest::Runtime`.

mod request_outcome;
mod runtime_consent;
pub use native_compiler::installed_completion_contract;
pub use provider_correspondence::trust::selected_provider_grants;
pub use request_outcome::CompilerRequestOutcome;
pub use runtime_consent::{
    RealizedServicePermissions, ReviewedServiceCandidate, reviewed_nominal_identity_from,
    reviewed_service_declaration_from,
};

use diagnostics::Diagnostic;
use native_compiler::ExecutionEngine;
use psi_authorization::{
    AuthorizedTerminalArtifact, HostProducerTrust, authorize_terminal_artifact,
};

pub use chi_to_psi;
pub use native_compiler::SelectedProviderResult;
pub use native_compiler::{
    COHORT_ENTRY_ENV_KEY, ComponentSourcePublication, NativeApplicationSettings, NativeEmission,
    NativeProgram, SavedProgramTarget as NativeTarget, SourceNativeTarget,
    TargetProviderInstallation, stage_validators,
};
use source_compiler as source_to_psi;
pub use source_compiler::compile_product::{
    SideTableCompiledProduct, compile_product_via_side_tables,
};
pub use source_compiler::registered_tests::TestSelection;
pub use source_compiler::{
    DeclarationUsageAdvisories, HOST_PACKAGE_NAME, HostCallee, HostEnvironmentBindings,
    MixedChiInput, MixedChiStubBinding, MixedCompiledProduct, PublishedPsi, RewriteSourceId,
    RewriteSpan, SideTableCheckedProgram, SideTablePipelineRequest, SourceRewriteAnalysis,
    SourceRewriteFinding, SourceRewriteFindingKind, SourceRewriteQuery, SourceRewriteSnapshot,
    SplicedChiMachines, StageSource, StagedSourceOverride, analyze_source_rewrites,
    check_syntax_via_side_tables, compile_mixed_source_and_chi,
    compile_mixed_source_and_chi_request, inspect, publish_syntax_via_side_tables,
    recheck_staged_source_rewrites,
};
pub use source_compiler::{InspectionLocation, SourceInspection, inspect_with_origins};

pub use source_compiler::check_with_declaration_usage;

/// Verify locked runtime permission consent for a prepared [`NativeProgram`]
/// against checked [`source_compiler::RuntimePermissionDeclarations`].
fn verify_runtime_consent(
    accepted: Option<&review_evidence::permission_acceptance::TerminalPermissionAcceptance>,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    program: &native_compiler::NativeProgram,
    semantic_bindings: &[build_providers::acceptance::AcceptedSemanticBinding],
    runtime_declarations: &source_compiler::RuntimePermissionDeclarations,
) -> Result<(), Vec<Diagnostic>> {
    let assumptions = runtime_consent::component_assumptions(program.component_descriptions())?;
    let Some(accepted) = accepted else {
        if assumptions.is_empty() {
            return Ok(());
        }
        return Err(assumptions.into_iter().map(|row| {
            Diagnostic::error(format!(
                "the consuming project has no accepted lock for the independent component assumption bound to {}",
                row.bound_rows.join(", ")
            ))
            .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed)
        }).collect());
    };
    runtime_consent::compare(
        accepted,
        subject,
        program,
        &assumptions,
        semantic_bindings,
        runtime_declarations,
    )
}

fn psi_has_no_external_providers(artifact: &PublishedPsi) -> bool {
    artifact
        .semantic_module()
        .interfaces
        .external_providers
        .is_empty()
}

/// The checked Product and declaration inventory retained across provider reviews.
pub struct CheckedPackageSource {
    subject: semantic_vocabulary::PackageKeyIdentity, // Root package key verified to match `PackageCompilationInputs::root()`.
    compiled: source_compiler::compile_product::ReviewedProduct, // Checked Psi, accepted summary, and target deployments from side tables.
    pub declarations: source_compiler::compile_product::PackageDeclarations, // Extracted boundary/service declarations for policy review.
}

impl CheckedPackageSource {
    pub fn subject(&self) -> semantic_vocabulary::PackageKeyIdentity {
        self.subject
    }

    pub fn compiled(&self) -> &source_compiler::compile_product::ReviewedProduct {
        &self.compiled
    }

    pub fn accepted_summary(&self) -> &source_compiler::publication::AcceptedTerminalSummary {
        &self.compiled.summary
    }

    pub fn psi(&self) -> &PublishedPsi {
        &self.compiled.psi
    }

    pub fn runtime_declarations(&self) -> &source_compiler::RuntimePermissionDeclarations {
        self.compiled.runtime_declarations()
    }

    pub fn unsafe_services(&self) -> &semantic_vocabulary::dependency_reach::UnsafeServices {
        self.compiled.unsafe_services()
    }

    pub fn has_external_providers(&self) -> bool {
        !psi_has_no_external_providers(&self.compiled.psi)
    }
}

/// Check a package before target bindings and supplier descriptions are available.
pub fn review_package_source(
    source: &StageSource<'_>,
    inputs: &package_compilation::PackageCompilationInputs,
    timings: &mut source_compiler::CompileTimings,
) -> Result<CheckedPackageSource, Vec<Diagnostic>> {
    if source.product.subject != Some(inputs.root()) {
        return Err(vec![
            Diagnostic::error("package review and its deployment have different source subjects")
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]);
    }
    let (compiled, declarations) =
        source_compiler::compile_product::compile_product_for_review(source, timings)?;
    Ok(CheckedPackageSource {
        declarations,
        subject: inputs.root(),
        compiled,
    })
}

/// Review provider selection and portable component assumptions directly from a
/// [`CheckedPackageSource`] using its Build-selected deployment when available.
pub fn review_package_providers(
    checked: &CheckedPackageSource,
    target: SourceNativeTarget<'_>,
    inputs: &package_compilation::PackageCompilationInputs,
) -> Result<ReviewedPackageProviders, Vec<Diagnostic>> {
    if checked.subject() != inputs.root() {
        return Err(vec![
            Diagnostic::error("package review and its deployment have different source subjects")
                .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]);
    }
    let target_name = target.profile.target_name();
    let (artifact, supply, direct) = match checked.compiled.deployment(target_name)? {
        Some(publication) => {
            if publication.subject() != Some(inputs.root()) {
                return Err(vec![
                    Diagnostic::error(
                        "package review and its deployment have different source subjects",
                    )
                    .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
                ]);
            }
            let direct =
                publication.independent_packages().map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::DriverRefusalKind::CompilerOrchestrationFailed,
                    )]
                })?;
            let (artifact, providers, _) = publication.into_parts();
            (
                artifact,
                native_compiler::SourceProviderInput::Deployment(Box::new(providers)),
                direct,
            )
        }
        None => {
            let direct = standalone_suppliers(checked.psi(), target_name)?;
            let bindings = checked.compiled.target_native_bindings(target_name)?;
            (
                std::sync::Arc::clone(checked.psi()),
                native_compiler::SourceProviderInput::Program(bindings),
                direct,
            )
        }
    };

    // :SupplierClosureFilter
    // Runtime consent must cover every transitive independent supplier in the
    // selected closure, so we walk and verify the full graph first, extract
    // `component_assumptions`, and then retain only immediate `direct` suppliers
    // as candidates for this Product's provider slots.
    let (imported, component_assumptions) = expand_verified_supplier_closure(&direct, inputs)?;
    let subject = artifact.view().identity();
    let authorized = authorize_current_compilation(artifact)?;
    let (providers, description) = native_compiler::review_source_providers(
        authorized,
        supply,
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

fn standalone_suppliers(
    artifact: &PublishedPsi,
    target_name: &str,
) -> Result<Vec<semantic_vocabulary::PackageKeyIdentity>, Vec<Diagnostic>> {
    let module = artifact.semantic_module();
    let mut direct: Vec<semantic_vocabulary::PackageKeyIdentity> = module
        .interfaces
        .provider_selections
        .iter()
        .filter(|selection| {
            selection.target.as_ref() == target_name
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

    Ok(direct)
}

/// Provider selection and component assumptions derived for one checked source
/// package under a specific set of accepted semantic bindings.
pub struct ReviewedPackageProviders {
    pub providers: SelectedProviderResult,
    pub component: Option<package_compilation::IndependentComponentDescription>,
    pub component_assumptions: Vec<review_evidence::record::PackagePolicyComponentAssumption>,
}

fn push_pending_suppliers_descending<T>(
    pending: &mut Vec<semantic_vocabulary::PackageKeyIdentity>,
    pending_strictly_desc: &mut bool,
    imported: &[(semantic_vocabulary::PackageKeyIdentity, T)],
    suppliers: &[semantic_vocabulary::PackageKeyIdentity],
) {
    let mut added = false;
    for &supplier in suppliers {
        if search_imported_package(imported, supplier).is_err() {
            if pending.is_empty() {
                *pending_strictly_desc = true;
            } else if *pending_strictly_desc && pending.last().is_some_and(|&top| top <= supplier) {
                *pending_strictly_desc = false;
            }
            pending.push(supplier);
            added = true;
        }
    }
    if added && pending.len() > 1 && !*pending_strictly_desc {
        pending.sort_unstable_by(|left, right| right.cmp(left));
        pending.dedup();
        *pending_strictly_desc = true;
    }
}

type DirectImportedProviders = Vec<(
    semantic_vocabulary::PackageKeyIdentity,
    std::sync::Arc<component_description::VerifiedComponent>,
)>;

fn expand_verified_supplier_closure(
    direct: &[semantic_vocabulary::PackageKeyIdentity],
    inputs: &package_compilation::PackageCompilationInputs,
) -> Result<
    (
        DirectImportedProviders,
        Vec<review_evidence::record::PackagePolicyComponentAssumption>,
    ),
    Vec<Diagnostic>,
> {
    // Reverse-sorted worklist so `pop` visits packages in ascending `PackageKeyIdentity` order.
    let mut pending = direct.to_vec();
    pending.reverse();
    let mut pending_strictly_desc = pending.windows(2).all(|pair| pair[0] > pair[1]);
    let mut imported: DirectImportedProviders = Vec::with_capacity(direct.len());
    while let Some(package) = pending.pop() {
        if pending.len() <= 1 {
            pending_strictly_desc = true;
        }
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
        push_pending_suppliers_descending(
            &mut pending,
            &mut pending_strictly_desc,
            &imported,
            description.independent_suppliers(),
        );
        let entry = (package, std::sync::Arc::new(verified));
        if insert_at == imported.len() {
            imported.push(entry);
        } else {
            imported.insert(insert_at, entry);
        }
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
    Ok((imported, component_assumptions))
}

// Fast-path endpoint checks before binary search so ascending worklist insertions
// (the common case when `pending` is popped in sorted order) hit O(1) append.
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

/// Authorize a [`chi_to_psi::ChiCompiledProgram`]'s Stage-06-checked [`PublishedPsi`]
/// for in-process native (`CompileRequest::Native`) or runtime (`CompileRequest::Runtime`)
/// compilation through [`Program::Psi`].
pub fn authorize_chi_program(
    compiled: &chi_to_psi::ChiCompiledProgram,
) -> Result<AuthorizedTerminalArtifact, Vec<Diagnostic>> {
    authorize_current_compilation(std::sync::Arc::clone(compiled.psi()))
}

/// Authorize a [`MixedCompiledProduct`]'s Stage-06-checked [`PublishedPsi`]
/// for in-process native (`CompileRequest::Native`) or runtime (`CompileRequest::Runtime`)
/// compilation through [`Program::Psi`].
pub fn authorize_mixed_program(
    compiled: &MixedCompiledProduct,
) -> Result<AuthorizedTerminalArtifact, Vec<Diagnostic>> {
    authorize_current_compilation(std::sync::Arc::clone(compiled.psi()))
}

pub use source_to_psi::{ProofSession, warm_integer_proof_prefix};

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
    /// A Build deployment admitted from the shared checked product.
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
    pub proof_session: Option<&'a ProofSession>,
    pub validators: Option<&'a stage_validators::StageValidatorRequest>, // None skips all independent stage validators (zero default overhead).
    pub advisories: Option<&'a mut Vec<Diagnostic>>, // Non-fatal source advisories collected when the caller requests them.
    pub declaration_usage: Option<&'a mut source_compiler::DeclarationUsageAdvisories>, // Optional declaration-usage tracking for lint/reporting callers.
    pub retain_object_readback: bool, // Keep final block spans and readback when callers inspect object statistics (e.g. `Optimizations::emit_report`).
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
            let artifact = source_to_psi::compile_with_proof_session(
                source,
                options.proof_session,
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
                .prepare_cohort(
                    ExecutionEngine::Psi,
                    &[],
                    options.advisories,
                    options.declaration_usage,
                    timings,
                )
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
            let prepared = if options.retain_object_readback {
                prepared.with_object_readback()
            } else {
                prepared
            };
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
    program: Option<native_compiler::NativeProgram>, // Populated iff `missing_supplies` is `None`.
    missing_supplies: Option<native_compiler::MissingTargetSupplies>, // Populated iff target preparation stopped on incomplete provider supplies.
}

impl CheckedTargetRow {
    pub fn require_complete(self) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
        if let Some(missing) = self.missing_supplies {
            Err(missing.into())
        } else {
            Ok(self.advisories)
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

/// Compile a checked registered-test roster. Only a multi-entry image needs
/// a native dispatcher. Provider demand always sees the whole roster.
pub fn compile_registered_tests(
    program: Program<'_>,
    entries: &[semantic_vocabulary::MachineId],
    engine: ExecutionEngine,
    timings: &mut source_compiler::CompileTimings,
) -> Result<product_publication::CompletedProduct, Vec<Diagnostic>> {
    use artifacts::compile_timings::source as stages;
    use product_publication::CompletedProduct;
    if entries.is_empty() || matches!(program, Program::ContainedPsi { .. }) {
        return Err(vec![
            Diagnostic::error(
                "registered tests require a nonempty roster and a producer-trusted program",
            )
            .with_refusal_kind(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed),
        ]);
    }
    let application = program.application().clone();
    let prepared = timings
        .record_scope(stages::PREPARE_TARGET, |timings| {
            program.prepare_cohort(engine, entries, None, None, timings)
        })
        .map_err(Vec::from)?;
    match engine {
        ExecutionEngine::Psi => prepared
            .admit_runtime(&[], &mut Vec::new())
            .map(CompletedProduct::from_runtime),
        ExecutionEngine::Native => {
            // Psi inspects the linked image before it runs the same entry.
            // This needs final function evidence even for a single test.
            let prepared = prepared.with_object_readback();
            let image = timings.record_scope(stages::EMIT_TARGET, |timings| {
                if entries.len() == 1 {
                    prepared
                        .emit_with_timings(&[], &Default::default(), timings)
                        .map(|emitted| emitted.image)
                        .map_err(stage_validators::NativeValidationError::into_diagnostics)
                } else {
                    prepared.emit_cohort_with_timings(entries, &[], timings)
                }
            })?;
            Ok(CompletedProduct::from_native(image, application))
        }
    }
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
            Self::Source { target, .. } | Self::SideTableCheckedSource { target, .. } => {
                target.profile
            }
        }
    }

    fn application(&self) -> &target::NativeApplicationMetadata {
        match self {
            Self::Psi { target, .. } | Self::ContainedPsi { target, .. } => &target.application,
            Self::Source { target, .. } | Self::SideTableCheckedSource { target, .. } => {
                &target.settings.application
            }
        }
    }

    fn prepare(
        self,
        advisories: Option<&mut Vec<Diagnostic>>,
        declaration_usage: Option<&mut source_compiler::DeclarationUsageAdvisories>,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<native_compiler::NativeProgram, native_compiler::TargetPreparationError> {
        self.prepare_cohort(
            ExecutionEngine::Native,
            &[],
            advisories,
            declaration_usage,
            timings,
        )
    }

    fn prepare_cohort(
        self,
        engine: ExecutionEngine,
        cohort_entries: &[semantic_vocabulary::MachineId],
        advisories: Option<&mut Vec<Diagnostic>>,
        declaration_usage: Option<&mut source_compiler::DeclarationUsageAdvisories>,
        timings: &mut source_compiler::CompileTimings,
    ) -> Result<native_compiler::NativeProgram, native_compiler::TargetPreparationError> {
        let (compiled, subject, suppliers, runtime_consent, target) = match self {
            Self::Psi { program, target } => {
                return native_compiler::prepare_saved_program_with_timings(
                    program,
                    target,
                    engine,
                    cohort_entries,
                    timings,
                )
                .map_err(Into::into);
            }
            Self::ContainedPsi { program, target } => {
                return native_compiler::prepare_contained_saved_program(program, target)
                    .map_err(Into::into);
            }
            Self::Source {
                source,
                target,
                runtime_consent,
                suppliers,
            } => {
                let name = target.profile.target_name();
                source_to_psi::verify_deployment(&source, name)?;
                let deployment = source
                    .compile_deployments(None, declaration_usage, timings)?
                    .for_target(name)?;
                if let Some(advisories) = advisories {
                    advisories.extend(deployment.compiled.advisories.iter().cloned());
                }
                (
                    deployment.compiled,
                    deployment.subject,
                    suppliers,
                    runtime_consent,
                    target,
                )
            }
            Self::SideTableCheckedSource {
                compiled,
                subject,
                suppliers,
                runtime_consent,
                target,
            } => (compiled, subject, suppliers, runtime_consent, target),
        };
        let target_name = target.profile.target_name();
        let (artifact, rebound_entry) = if let [single_entry] = cohort_entries
            && compiled
                .psi
                .semantic_module()
                .program_entry_contract(target_name)
                .is_ok_and(|contract| contract.entry != *single_entry)
        {
            let rebound = compiled
                .psi
                .with_program_entry(target_name, *single_entry)
                .map_err(|error| {
                    vec![Diagnostic::error(error.to_string()).with_refusal_kind(
                        diagnostics::DriverRefusalKind::CompilerOrchestrationFailed,
                    )]
                })?;
            (std::sync::Arc::new(rebound), true)
        } else {
            (std::sync::Arc::clone(&compiled.psi), false)
        };
        let authorized = authorize_current_compilation(artifact)?;
        let native_bindings = compiled.target_native_bindings(target_name)?;
        let semantic_bindings = std::sync::Arc::clone(&target.semantic_bindings);
        let precomputed_reach = (!rebound_entry)
            .then(|| compiled.settled_target_reach(target_name))
            .flatten()
            .map(|settled| native_compiler::PrecomputedProgramReach {
                identity: settled.identity,
                target: std::sync::Arc::from(settled.target.as_ref()),
                demand_roots: settled.demand_roots.clone(),
                selected_requirements: settled.selected_requirements.clone(),
                selected_covered_by_entries: settled.selected_covered_by_entries,
                numeric_support: settled.numeric_support.clone(),
                closed: settled.closed.clone(),
                analyses: settled.take_analyses(),
            });
        let behavior_exclusions = compiled.behavior_exclusions.clone();
        let runtime_declarations = compiled.runtime_declarations.clone();
        drop(compiled);
        worker_budget::purge_phase_memory();
        native_compiler::prepare_source_cohort_program(
            native_compiler::SourceCohortProgramRequest {
                authorization: authorized,
                exclusions: &behavior_exclusions,
                native_bindings,
                precomputed_reach,
                target,
                engine,
                test_entries: cohort_entries,
            },
            |package, profile| suppliers.publish(package, profile),
            timings,
            |policy| {
                verify_runtime_consent(
                    runtime_consent,
                    subject,
                    policy,
                    &semantic_bindings,
                    &runtime_declarations,
                )?;
                let module = policy.semantic_module();
                if module
                    .interfaces
                    .installed_interrupt_registrations
                    .is_empty()
                {
                    return Ok(Vec::new());
                }
                let proposal = policy.native_realization_proposal();
                let grants = runtime_declarations.installation_provider_grants(subject);
                selected_provider_grants(
                    &proposal.providers().selection,
                    &grants,
                    proposal.target_profile(),
                    module,
                    || Ok(proposal.providers().native_bindings.inputs()),
                )
                .map(|selected| selected.into_iter().map(|(position, _)| position).collect())
                .map_err(|error| vec![error])
            },
        )
    }
}

/// Register all compiler thread-local scratch drains with `worker_budget` so
/// phase-boundary memory purges release worker-pinned pools before `mi_collect`.
/// Reclaim freed allocator pages across worker threads at phase transitions.
pub fn purge_phase_memory() {
    worker_budget::purge_phase_memory();
}

pub fn register_phase_purge_hooks() {
    static REGISTERED: std::sync::Once = std::sync::Once::new();
    REGISTERED.call_once(|| {
        worker_budget::register_thread_local_purge_hook(
            source_compiler::purge_thread_local_scratch,
        );
        worker_budget::register_thread_local_purge_hook(
            native_compiler::purge_thread_local_scratch,
        );
    });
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

    fn linux_targets() -> Vec<source_compiler::compile_product::source_targets::SourceTarget> {
        vec![
            source_compiler::compile_product::source_targets::SourceTarget {
                name: "linux_x86_64",
                entry: semantic_vocabulary::ProgramEntrySourceContract {
                    owner: "linux_x86_64",
                    slot_name: "ProgramEntry",
                    schema: semantic_vocabulary::ProgramEntrySchema::HostedApplication,
                    semantic_arrival_requirement: "HostedProgramEntry::enter",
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
        ]
    }

    fn package_target<'a>(
        profile: target::TargetProfile,
        optimizations: &'a optimization_core::OptimizationSelections,
        inputs: &package_compilation::PackageCompilationInputs,
    ) -> SourceNativeTarget<'a> {
        SourceNativeTarget {
            profile,
            settings: NativeApplicationSettings {
                application: target::NativeApplicationMetadata::default(),
                optimizations,
                x86_features: target::X86FeatureSet::default(),
                x86_disabled_features: target::X86FeatureSet::default(),
                aarch64_features: target::Aarch64FeatureSet::default(),
                aarch64_disabled_features: target::Aarch64FeatureSet::default(),
                x86_scalar_fma_provider: None,
            },
            isolated_execution_grant: None,
            package_permissions: Some(inputs.declaration_scope(
                package_compilation::build_declarations::DependencyPurpose::Product,
            )),
            semantic_bindings: Arc::from([]),
            installation_assumptions: Vec::new(),
        }
    }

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
            parsed: std::sync::Arc::new(parsed),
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
    fn standalone_source_supports_portable_checked_and_modular_outputs() {
        let source_text = "\
machine double(value: u64) -> u64 requires value < 1000u64 { value + value }
machine main() -> u64 { double(21u64) }
";

        let mut advisories = Vec::new();
        let mut usage = DeclarationUsageAdvisories::default();
        let output = compile(
            CompileRequest::Psi(standalone_stage(source_text)),
            CompileOptions {
                proof_session: None,
                validators: None,
                advisories: Some(&mut advisories),
                declaration_usage: Some(&mut usage),
                retain_object_readback: false,
            },
        )
        .expect("CompileRequest::Psi succeeds");
        let Artifact::Psi(psi) = output.artifact else {
            panic!("expected Artifact::Psi");
        };
        assert!(!psi.to_bytes().is_empty());

        let mut check_usage = DeclarationUsageAdvisories::default();
        let mut timings = CompileTimings::default();
        let check_advisories = check_with_declaration_usage(
            standalone_stage(source_text),
            Some(&mut check_usage),
            &mut timings,
        )
        .expect("check_with_declaration_usage succeeds via side tables");
        assert!(check_advisories.is_empty());
    }

    #[test]
    fn compiled_product_matches_psi_and_refuses_unselected_runtime_target() {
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
        let Err(refusal) =
            compile_product_via_side_tables(&standalone_stage(invalid_source), None, &mut timings)
        else {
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
                            x86_disabled_features: target::X86FeatureSet::default(),
                            aarch64_features: target::Aarch64FeatureSet::default(),
                            aarch64_disabled_features: target::Aarch64FeatureSet::default(),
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
        let Err(stage_validators::NativeValidationError::Compilation(diagnostics)) = runtime_result
        else {
            panic!("unselected runtime target must be refused before preparation")
        };
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(
            diagnostics[0].refusal_kind,
            Some(diagnostics::DriverRefusalKind::UnselectedDeploymentTarget.into())
        );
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
                Path::new("omega/language/core/math").join("scale.omg"),
                "public machine double_value(value: u64) -> u64 requires value < 1000u64 { value + value }\n",
                "omega/language/core".into(),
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
use {omega}/language/core/math/scale.omg as scale;
machine main() -> u64 { |scale|::double_value(|math_helpers|::increment(20u64)) }
",
                "multi_file_fixture".into(),
                Some(package),
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;

        let targets = linux_targets();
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
                parsed: std::sync::Arc::new(parsed),
                product: ProductSourceInputs {
                    reach_policy: Default::default(),
                    build_accounting: None,
                    declaration_scope: None,
                    build_host: ProductTarget::LinuxX86_64,
                    targets: &targets,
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
        let mut timings = CompileTimings::default();
        let mut usage = DeclarationUsageAdvisories::default();
        let compiled = compile_product_via_side_tables(&stage, Some(&mut usage), &mut timings)
            .expect("multi-file + bundled-library StageSource compiles via side-tables");
        assert!(compiled.advisories.is_empty());
        assert!(!compiled.psi.to_bytes().is_empty());
        assert!(compiled.stats.lowered_psi.machine_count >= 3);

        let mut missing_profile = build_stage();
        missing_profile.product.targets = &[];
        let refusal = compile_product_via_side_tables(&missing_profile, None, &mut timings)
            .err()
            .expect("the requested realization needs a target profile");
        assert_eq!(
            refusal[0].refusal_kind,
            Some(diagnostics::DriverRefusalKind::UnknownTargetProfile.into())
        );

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
    fn build_opened_stage_source_and_package_review_end_to_end() {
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
public machine start() { }
";
        let installed_root = std::path::PathBuf::from("toolchain/linux_x86_64");
        let core_text =
            "public boundary trait HostedProgramEntry {\n    machine enter() reaches none;\n}\n";
        let mut files = SourceMap::default();
        let core_file = files
            .add_checked_instance(
                installed_root.join("entry/entry_shapes.omg"),
                core_text,
                installed_root.clone(),
                None,
                SourceOrigin::ToolchainContract,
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
        let relative_source = "entry.omg";
        let manifest_identity = "linux_x86_64";
        let schema = "public boundary trait EntryBoundary { machine run() reaches none; }";
        let entry_file = files
            .add_checked_instance(
                installed_root.join(relative_source),
                schema,
                installed_root.clone(),
                None,
                SourceOrigin::ToolchainContract,
                SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let source_map = Arc::new(files);

        let mut build_span = ProductEntryBinding {
            slot: Box::from(""),
            implementation: RootBindingSelection::AuthoredPath(Box::from("")),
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
                path: Box::from("Clock"),
                source_span: build_span,
                application: None,
            }]
            .into(),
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
            slot: Box::from("linux_x86_64::ProgramEntry"),
            implementation: RootBindingSelection::AuthoredPath(Box::from("main")),
            source_span: build_span,
        }];
        let mut targets = linux_targets();
        targets[0].boundary_schema = Some("linux_x86_64::EntryBoundary");
        targets[0].entry_contract = Some(
            source_compiler::compile_product::source_targets::SourceEntryContract {
                manifest_identity,
                relative_source,
                installed_root: installed_root.into_boxed_path(),
                package_owner: None,
                source_digest: source_provenance::entry_contract_digest(
                    manifest_identity,
                    relative_source,
                    schema.as_bytes(),
                ),
            },
        );

        let parsed = ParsedStageSources::parse(
            Arc::clone(&source_map),
            vec![
                core_file.source_id,
                entry_file,
                build_file.source_id,
                product_file.source_id,
            ],
            Vec::new(),
        )
        .expect("parse Build-opened fixture");
        let mut stage = StageSource {
            parsed: std::sync::Arc::new(parsed),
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
        let Err(invalid_entry) = review_package_source(&stage, &pkg_inputs, &mut timings) else {
            panic!("a hosted entry returning u64 must be rejected");
        };
        assert_eq!(
            invalid_entry[0].refusal_kind,
            Some(diagnostics::DriverRefusalKind::EntryContractInvalid.into())
        );
        let valid_bindings = [ProductEntryBinding {
            implementation: RootBindingSelection::AuthoredPath(Box::from("start")),
            ..root_bindings[0].clone()
        }];
        stage.product.root_binding_requests = &valid_bindings;
        let checked = review_package_source(&stage, &pkg_inputs, &mut timings)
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

        // A selected Build target cannot silently become a standalone review.
        let optimizations = optimization_core::OptimizationSelections::default();
        let unselected =
            package_target(target::TargetProfile::UefiX64, &optimizations, &pkg_inputs);
        let Err(errors) = review_package_providers(&checked, unselected, &pkg_inputs) else {
            panic!("review accepted an unselected deployment");
        };
        assert_eq!(
            errors[0].refusal_kind,
            Some(diagnostics::DriverRefusalKind::UnselectedDeploymentTarget.into())
        );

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
        let Err(mismatch_err) = review_package_source(&stage, &wrong_inputs, &mut timings) else {
            panic!("mismatched subject must fail closed");
        };
        assert_eq!(
            mismatch_err[0].refusal_kind,
            Some(diagnostics::DriverRefusalKind::CompilerOrchestrationFailed.into())
        );

        // Retaining the same file is insufficient when the recorded occurrence
        // no longer names the Build machine.
        let mut stale_span = build_span.span;
        stale_span.end -= 1;
        let stale = source_admission::RetainedDeclaration::from_source_occurrence(
            build_file,
            stale_span,
            symbols::SymbolKind::Machine,
        );
        stage.product.policy.activation = Some(&stale);
        let fresh = || StageSource {
            parsed: stage.parsed.clone(),
            product: stage.product.clone(),
        };
        let refused = |diagnostics: Vec<diagnostics::Diagnostic>| {
            assert!(
                diagnostics.iter().any(|diagnostic| diagnostic
                    .message
                    .contains("retained declaration is absent or changed")),
                "{diagnostics:?}"
            );
        };
        refused(
            source_to_psi::check(fresh(), &mut timings)
                .expect_err("check needs the exact Build occurrence"),
        );
        refused(
            fresh()
                .compile_deployments(None, None, &mut timings)
                .err()
                .expect("deployments need the exact Build occurrence"),
        );
        let cohort = [source_to_psi::registered_tests::TestBinding {
            test: valid_bindings[0].clone(),
            adapter: None,
        }];
        refused(
            source_to_psi::compile_product::compile_test_cohort(&stage, &cohort, &mut timings)
                .err()
                .expect("test compilation needs the exact Build occurrence"),
        );
        refused(
            source_to_psi::compile(stage, None)
                .expect_err("portable publication needs the exact Build occurrence"),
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
        assert!(psi_has_no_external_providers(&psi_artifact));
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
        // This source requests Linux but has no matching profile. Preserve that
        // row's refusal instead of retrying the standalone program.
        runtime_stage.product.calling_targets = &["linux_x86_64"];
        let optimizations = optimization_core::OptimizationSelections::default();
        let target = SourceNativeTarget {
            profile: target::TargetProfile::LinuxX64,
            settings: NativeApplicationSettings {
                application: target::NativeApplicationMetadata::default(),
                optimizations: &optimizations,
                x86_features: target::X86FeatureSet::default(),
                x86_disabled_features: target::X86FeatureSet::default(),
                aarch64_features: target::Aarch64FeatureSet::default(),
                aarch64_disabled_features: target::Aarch64FeatureSet::default(),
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
        let Err(stage_validators::NativeValidationError::Compilation(diagnostics)) = runtime_result
        else {
            panic!("a missing profile must be refused before preparation")
        };
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(
            diagnostics[0].refusal_kind,
            Some(diagnostics::DriverRefusalKind::UnknownTargetProfile.into())
        );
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
        let compiled =
            compile_product_via_side_tables(&standalone_stage(source_text), None, &mut st_timings)
                .expect("boundary-trait program compiles via side tables");

        assert!(psi_has_no_external_providers(&compiled.psi));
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

        let mut timings = CompileTimings::default();
        let compiled = compile_product_via_side_tables(&stage, None, &mut timings)
            .expect("stage with enabled unsafe atom compiles via side tables");
        assert!(!compiled.has_native_borrow_unsafe_operations());
        assert!(
            compiled
                .unsafe_services
                .iter()
                .all(|(_, atom)| atom.is_none())
        );
        assert!(psi_has_no_external_providers(&compiled.psi));

        // Multi-package subject with dependency reach edges and no external providers
        // routes cleanly through side tables and review_package_source.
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
                    alias: Arc::from("dep"),
                    max_reach: Default::default(),
                },
            ],
            ..Default::default()
        };
        multi_pkg_stage.product.reach_policy = Arc::new(multi_policy);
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
        let reviewed = review_package_source(&multi_pkg_stage, &pkg_inputs, &mut review_timings)
            .expect("multi-package review_package_source succeeds");
        assert_eq!(reviewed.subject(), root_pkg);
        assert!(!reviewed.has_external_providers());
        assert!(
            reviewed
                .unsafe_services()
                .iter()
                .all(|(_, atom)| atom.is_none())
        );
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
        assert!(review_package_source(&wrong_stage, &wrong_inputs, &mut review_timings).is_err());

        // Provider review directly over CheckedPackageSource without TypedTrees.
        let optimizations = optimization_core::OptimizationSelections::default();
        let review_target =
            || package_target(target::TargetProfile::LinuxX64, &optimizations, &pkg_inputs);
        let reviewed_providers = review_package_providers(&reviewed, review_target(), &pkg_inputs)
            .expect("review_package_providers succeeds without TypedTrees");
        assert!(reviewed_providers.component_assumptions.is_empty());
        assert!(reviewed_providers.component.is_none());

        // Reuse the checked Product for another review without opening the source again.
        let repeated = review_package_providers(&reviewed, review_target(), &pkg_inputs)
            .expect("provider review reuses the checked source");
        assert_eq!(reviewed.subject(), root_pkg);
        assert!(repeated.component.is_none());
        assert!(repeated.component_assumptions.is_empty());

        // Negative twin: mismatched inputs root fails closed in review_package_providers.
        assert!(review_package_providers(&reviewed, review_target(), &wrong_inputs).is_err());
    }

    #[test]
    fn side_table_float_equality_routes_directly_with_canonical_numeric_intrinsic() {
        let mut timings = CompileTimings::default();
        let float_cmp_source = "\
machine main() -> bool8 {
    let left: f64 = 212.0;
    let right: f64 = 2.0;
    left == right
}
";
        let float_stage = standalone_stage(float_cmp_source);
        let float_compiled = compile_product_via_side_tables(&float_stage, None, &mut timings)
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
        let float_psi = compile(
            CompileRequest::Psi(standalone_stage(float_cmp_source)),
            CompileOptions::default(),
        )
        .expect("CompileRequest::Psi publishes float equality directly via side tables");
        let Artifact::Psi(float_psi_artifact) = float_psi.artifact else {
            panic!("expected Artifact::Psi");
        };
        assert_eq!(float_psi_artifact.to_bytes(), float_compiled.psi.to_bytes());
    }

    #[test]
    fn pending_suppliers_worklist_fast_path_and_dedup() {
        let pkg = |byte: u8| {
            semantic_vocabulary::PackageKeyIdentity::from_digest([byte; 32])
                .expect("non-zero package key")
        };
        let mut pending = vec![pkg(30), pkg(20), pkg(10)];
        let mut strictly_desc = true;
        let imported = vec![(pkg(5), ())];

        // Strictly smaller pushes preserve strictly-descending order without sorting.
        push_pending_suppliers_descending(
            &mut pending,
            &mut strictly_desc,
            &imported,
            &[pkg(8), pkg(6), pkg(5)],
        );
        assert!(strictly_desc);
        assert_eq!(pending, vec![pkg(30), pkg(20), pkg(10), pkg(8), pkg(6)]);

        // Out-of-order and duplicate diamond pushes trigger sort + dedup and restore the invariant.
        push_pending_suppliers_descending(
            &mut pending,
            &mut strictly_desc,
            &imported,
            &[pkg(15), pkg(8), pkg(25), pkg(5), pkg(25)],
        );
        assert!(strictly_desc);
        assert_eq!(
            pending,
            vec![pkg(30), pkg(25), pkg(20), pkg(15), pkg(10), pkg(8), pkg(6)]
        );
    }
}
