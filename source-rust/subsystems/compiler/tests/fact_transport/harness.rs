//! Opaque-box compilation, wire tampering, execution parity, denominator
//! reporting, and M8 telemetry helpers for the `fact_transport` E2E suite.
// Support module for `fact_transport`: drives public compiler/runtime APIs,
// raw `PSIART\0\0` v4 / `PSIOEVD\0` mutators, and structured report/telemetry output.

use artifacts::compile_timings::CompileTimings;
use artifacts::compile_timings::counters::{CompileWorkCounters, compile_work_counters};
use build_model::accounting::BuildEvaluationSponsor;
use build_model::contracts::{
    BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity, TerminalStorageScheduleIdentity,
};
use compiler::stage_validators::{
    NativeValidationError, StageValidationRow, StageValidatorRequest,
};
use compiler::{Artifact, CompileOptions, CompileRequest, PublishedPsi};
use diagnostics::Diagnostic;
use package_compilation::BuildExecutionInputs;
use package_manager::operations::begin_local_project_preparation;
use package_manager::resolution::source::ExecutedSourceResolution;
use platform_custody::temporary_directory::TemporaryDirectory;
use project_build::{PlanningRequest, PlanningSources};
use psi_authorization::{
    HostProducerTrust, admit_contained_interpretation, authorize_terminal_artifact,
};
use semantic_vocabulary::{PackageKeyIdentity, source_selections::ProductTarget};
use source_admission::{SourceOrigin, SourceResolutionStratum};
use source_compiler::compile_product::ProductSourceInputs;
use source_compiler::representations::source_inputs::SourceMap;
use source_compiler::{ParsedStageSources, StageSource};
use source_provenance::DependencyScope;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};
use std::time::Instant;
use target::TargetProfile;
use terminal_codec::{
    CanonicalTerminalArtifact, EvidenceSeals, decode_operation_evidence, encode_operation_evidence,
};
use terminal_runtime::{
    TerminalDomainExitDelegation, TerminalExecutionStatus, TerminalFilesystemDelegation,
    TerminalNativeServiceDelegation, TerminalOutputLimits, TerminalProgramLaunchDelegation,
    TerminalRuntimeContainment, TerminalRuntimeError, TerminalRuntimeRequest,
};

/// Returns `true` when running the M7 strict end-state gate (`OMEGA_FACT_TRANSPORT_STRICT=1`).
pub fn is_strict_mode() -> bool {
    std::env::var("OMEGA_FACT_TRANSPORT_STRICT").is_ok_and(|value| value == "1")
}

/// Locates the repository root from `CARGO_MANIFEST_DIR` (`source-rust/subsystems/compiler`).
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("resolve repository root")
}

/// Path to `source-rust/subsystems/compiler/tests/fixtures/fact_transport/`.
pub fn fixtures_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/fact_transport")
}

/// Checks whether a `TerminalMachine` matches an expected source declaration name
/// (exact, `::suffix`, or `nominal(...,path(...::name))`) using the module's identity table.
pub fn machine_has_name(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    expected_name: &str,
) -> bool {
    let Some(declaration) = machine.declaration.as_ref() else {
        return false;
    };
    let Some(text) = module.identities.text(declaration.machine.identity()) else {
        return false;
    };
    let trimmed = text.trim_end_matches(')');
    let after_path = trimmed.rsplit("path(").next().unwrap_or(trimmed);
    let leaf = after_path.rsplit("::").next().unwrap_or(after_path);
    leaf == expected_name
}

/// Ensures bundled `source/library` is configured once for project builds.
pub fn configure_toolchain_library() {
    static CONFIGURED: OnceLock<()> = OnceLock::new();
    CONFIGURED.get_or_init(|| {
        package_compilation::toolchain_library::configure(&repo_root().join("source/library"))
            .expect("configure bundled toolchain library");
    });
}

/// Compile an in-memory `.omg` source string directly to `PublishedPsi` through the
/// public `compiler::compile(CompileRequest::Psi(..))` entrypoint.
pub fn compile_source_to_psi(source_text: &str) -> Result<PublishedPsi, Vec<Diagnostic>> {
    if source_text.contains("{omega}/") {
        return compile_single_file_project_to_psi(source_text);
    }

    let package = PackageKeyIdentity::from_digest([0x51; 32]).expect("valid package key");
    let mut files = SourceMap::default();
    let root_id = files
        .add_checked_instance(
            Path::new("fact_transport").join("main.omg"),
            source_text,
            "fact_transport".into(),
            Some(package),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;

    let indexing_path = repo_root().join("source/library/core/collections/indexing.omg");
    let indexing_source =
        std::fs::read_to_string(&indexing_path).expect("read bundled indexing.omg");
    let indexing_id = files
        .add_checked_instance(
            Path::new("core/collections/indexing.omg").to_path_buf(),
            indexing_source.as_str(),
            "core".into(),
            None,
            SourceOrigin::Toolchain,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .source_id;

    let parsed = ParsedStageSources::parse(Arc::new(files), vec![root_id, indexing_id], vec![])?;
    let stage_source = StageSource {
        parsed: Box::new(parsed),
        product: ProductSourceInputs {
            reach_policy: Default::default(),
            build_accounting: None,
            declaration_scope: None,
            build_host: ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: Some(package),
            root_binding_requests: &[],
            policy: Default::default(),
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms: 64,
            automatic_discharge: source_compiler::AutomaticDischargeMode::Default,
        },
    };

    let output = compiler::compile(CompileRequest::Psi(stage_source), CompileOptions::default())
        .map_err(NativeValidationError::into_diagnostics)?;
    match output.artifact {
        Artifact::Psi(published) => Ok(published),
        _ => panic!("expected Artifact::Psi from CompileRequest::Psi"),
    }
}

/// Compiles a single `.omg` file that imports `{omega}/...` modules via the standard
/// local project preparation and build planner.
pub fn compile_single_file_project_to_psi(
    source_text: &str,
) -> Result<PublishedPsi, Vec<Diagnostic>> {
    configure_toolchain_library();
    let temporary_directory = TemporaryDirectory::create("fact-transport-single", false)
        .expect("create temporary project dir");
    let main_path = temporary_directory.path().join("main.omg");
    std::fs::write(&main_path, source_text).expect("write temporary main.omg");

    let targets = [TargetProfile::LinuxX64];
    let acquired = begin_local_project_preparation(&main_path, &targets, true)
        .expect("prepare local project")
        .acquire_root()
        .expect("acquire single-file root");
    let prepared = project_build::prepare(
        PlanningRequest {
            root: &main_path,
            sources: PlanningSources::Captured(acquired.source_capture()),
            execution: BuildExecutionInputs::default(),
            artifact_only: false,
        },
        Default::default(),
        Default::default(),
    )
    .expect("prepare default build");
    let stage = project_build::interpret(prepared, &mut ()).expect("interpret default build");
    let product = stage.open_product(None).expect("open default product");
    let planned = product.product_stage(&targets).expect("plan product stage");
    let source = planned.source();
    let published =
        source_compiler::compile_for_target(source, TargetProfile::LinuxX64.target_name(), None)?;
    Ok(published.into_parts().0)
}

/// Reads an `.omg` fixture file relative to `tests/fixtures/fact_transport/` and compiles it to Psi.
pub fn compile_fixture_to_psi(relative_path: &str) -> Result<PublishedPsi, Vec<Diagnostic>> {
    let full_path = fixtures_root().join(relative_path);
    let source_text = std::fs::read_to_string(&full_path)
        .unwrap_or_else(|error| panic!("failed reading fixture {}: {error}", full_path.display()));
    compile_source_to_psi(&source_text)
}

/// Returns `true` iff `relative_path` fails with non-empty Stage 06 `Checking` diagnostics.
pub fn fixture_rejected_at_checking_stage(relative_path: &str) -> bool {
    matches!(
        compile_fixture_to_psi(relative_path),
        Err(diagnostics)
            if !diagnostics.is_empty()
                && diagnostics
                    .iter()
                    .all(|diagnostic| diagnostic.stage == Some(diagnostics::DiagnosticStage::Checking))
    )
}

/// Asserts that a negative twin fixture is rejected strictly by Stage 06 lowered-form checking
/// (never by Lexing, Parsing, Resolution, Typing, Preparation, Lowering, or unattributed errors).
pub fn compile_fixture_expect_rejected(relative_path: &str) -> Vec<Diagnostic> {
    match compile_fixture_to_psi(relative_path) {
        Ok(_) => panic!("negative twin fixture `{relative_path}` unexpectedly compiled cleanly"),
        Err(diagnostics) => {
            assert!(
                !diagnostics.is_empty(),
                "rejected fixture `{relative_path}` returned zero diagnostics"
            );
            assert!(
                diagnostics.iter().all(|diagnostic| {
                    diagnostic.stage == Some(diagnostics::DiagnosticStage::Checking)
                }),
                "negative twin `{relative_path}` failed outside Stage 06 Checking: {diagnostics:?}"
            );
            diagnostics
        }
    }
}

struct ProjectBuildServices<'a> {
    root: &'a package_manager::resolution::source::AcquiredBuildSource,
}

impl project_build::PlanningServices for ProjectBuildServices<'_> {
    fn query_dependencies(
        &mut self,
        _activation: &project_build::build_execution::TerminalBuildActivation,
        _query: &project_build::build_execution::host::bindings::BuildProductQuery,
    ) -> Result<
        Vec<package_compilation::source_imports::ProductQueryDependency>,
        project_build::build_execution::CompileFailure,
    > {
        Ok(Vec::new())
    }

    fn declared_source(
        &mut self,
        activation: &project_build::build_execution::TerminalBuildActivation,
    ) -> Result<
        Option<package_compilation::PackageCompilationInputs>,
        project_build::build_execution::CompileFailure,
    > {
        self.root
            .declared_source_inputs(activation)
            .map(Some)
            .map_err(|reason| vec![Diagnostic::error(reason)].into())
    }
}

/// Delta of `CompileWorkCounters` observed across one compilation pass.
#[derive(Debug, Clone, Copy, Default)]
pub struct WorkCountersDelta {
    pub kernel_verifications: u64,
    pub join_prepares: u64,
    pub compile_time_judgments: u64,
}

impl WorkCountersDelta {
    pub fn between(before: CompileWorkCounters, after: CompileWorkCounters) -> Self {
        Self {
            kernel_verifications: after
                .kernel_verifications
                .saturating_sub(before.kernel_verifications),
            join_prepares: after.join_prepares.saturating_sub(before.join_prepares),
            compile_time_judgments: after
                .compile_time_judgments
                .saturating_sub(before.compile_time_judgments),
        }
    }
}

/// Output bundle from compiling a `build.omg` project to both `.psi` and Linux x86-64 native.
pub struct ProjectBuildBundle {
    pub psi: PublishedPsi,
    pub psi_bytes: Vec<u8>,
    pub native_bytes: Vec<u8>,
    pub validations: Vec<StageValidationRow>,
    pub timings: CompileTimings,
    pub wall_ms: u128,
    pub counters: WorkCountersDelta,
    pub seal_count: usize,
}

fn plan_project_product(
    build_manifest_path: &Path,
    targets: &[TargetProfile],
) -> project_build::PlannedProduct {
    configure_toolchain_library();
    let project = begin_local_project_preparation(build_manifest_path, targets, true)
        .unwrap_or_else(|error| {
            panic!(
                "begin_local_project_preparation failed for {}: {error:?}",
                build_manifest_path.display()
            )
        });
    let acquired = project.acquire_root().expect("acquire project root");
    let prepared = project_build::prepare(
        PlanningRequest {
            root: &acquired.entry_path(),
            sources: PlanningSources::Captured(acquired.source_capture()),
            execution: BuildExecutionInputs::default(),
            artifact_only: false,
        },
        Default::default(),
        Default::default(),
    )
    .expect("prepare project build");
    let mut services = ProjectBuildServices { root: &acquired };
    let mut returned =
        project_build::interpret(prepared, &mut services).expect("interpret project build");

    let mut acquisitions = project
        .source_acquisitions()
        .expect("open source acquisitions");
    let acquired = acquisitions
        .retain_root(acquired)
        .expect("retain project root");
    let declaration = acquired
        .declare_build(returned.returned())
        .expect("declare build");
    let subject = declaration.identity();
    let mut next_step = declaration.resolve().expect("resolve build graph");
    let mut dependency_ordinal = 0usize;
    let resolved_graph = loop {
        match next_step {
            ExecutedSourceResolution::Complete(graph) => break graph,
            ExecutedSourceResolution::Request(pending) => {
                let package_manager::resolution::source::AcquiredSourceSelection::Source(source) =
                    acquisitions
                        .acquire_issued(
                            &acquired,
                            returned.returned().requests(),
                            package_compilation::build_declarations::DependencyPurpose::Product,
                            dependency_ordinal,
                        )
                        .expect("acquire issued dependency")
                else {
                    panic!("unexpected workspace dependency in fact_transport build");
                };
                dependency_ordinal += 1;
                match pending.select(source).expect("select dependency") {
                    package_manager::resolution::source::BuildSourceAcquisition::Reused(
                        _,
                        resolved,
                    ) => {
                        next_step = resolved;
                    }
                    package_manager::resolution::source::BuildSourceAcquisition::Execute(
                        dependency,
                    ) => {
                        let dependency_entry = dependency.entry_path();
                        let dependency_prepared = project_build::prepare(
                            PlanningRequest {
                                root: &dependency_entry,
                                sources: PlanningSources::Captured(dependency.source_capture()),
                                execution: BuildExecutionInputs::default(),
                                artifact_only: false,
                            },
                            Default::default(),
                            Default::default(),
                        )
                        .expect("prepare dependency build");
                        let dependency_stage = project_build::interpret(
                            dependency_prepared,
                            &mut ProjectBuildServices {
                                root: dependency.acquired_source(),
                            },
                        )
                        .expect("interpret dependency build");
                        let dependency_declaration = dependency
                            .acquired_source()
                            .declare_build(dependency_stage.returned())
                            .expect("declare dependency build");
                        let (_, resolved) = dependency
                            .complete_declared(&dependency_declaration)
                            .expect("complete dependency");
                        next_step = resolved;
                    }
                    package_manager::resolution::source::BuildSourceAcquisition::Workspace {
                        ..
                    } => panic!("unexpected workspace dependency"),
                }
            }
        }
    };

    let package_inputs = resolved_graph
        .join_source_result(
            subject,
            &mut returned.source_result().expect("source result"),
        )
        .expect("join source result");
    returned
        .open_product(Some(&package_inputs))
        .expect("open planned product")
}

/// Fallibly compile a project directory containing `build.omg` + `main.omg` to
/// `PublishedPsi` and Linux x86-64 native executable through the public compiler pipeline.
pub fn try_compile_project_to_psi_and_native(
    build_manifest_path: &Path,
    validators: Option<&StageValidatorRequest>,
    enable_timings: bool,
) -> Result<ProjectBuildBundle, NativeValidationError> {
    let profile = TargetProfile::LinuxX64;
    let targets = [profile];

    let counters_before = compile_work_counters();
    let started = Instant::now();
    let mut timings = if enable_timings {
        CompileTimings::enabled()
    } else {
        CompileTimings::default()
    };

    let planned_product = plan_project_product(build_manifest_path, &targets);
    let planned_stage = planned_product
        .product_stage(&targets)
        .expect("plan product stage");
    let program = planned_stage
        .program(profile, Vec::new())
        .expect("build target program with resolved providers");

    let output = compiler::compile_with_timings(
        CompileRequest::Native {
            program,
            entry_memory: &[],
        },
        CompileOptions {
            validators,
            ..Default::default()
        },
        &mut timings,
    )?;

    let wall_ms = started.elapsed().as_millis();
    let counters_after = compile_work_counters();
    let counters = WorkCountersDelta::between(counters_before, counters_after);

    let Artifact::Native(product) = output.artifact else {
        panic!("expected Artifact::Native");
    };
    let retained_psi = product
        .retained_native_artifact()
        .expect("retained native artifact")
        .psi_artifact();
    let psi_bytes = retained_psi.to_bytes();
    // Verify canonical roundtrip of the emitted Psi artifact bytes.
    let psi_artifact = Arc::new(
        CanonicalTerminalArtifact::from_bytes(&psi_bytes).expect("roundtrip canonical Psi bytes"),
    );
    let seal_count = psi_artifact
        .published_evidence()
        .map_or(0, |evidence| evidence.seals.len());

    let publish_directory =
        TemporaryDirectory::create("fact-transport-publish", false).expect("create publish dir");
    let published = product
        .publish(publish_directory.path(), publish_directory.path())
        .expect("publish native product");
    let executable_path = published
        .checked_native_executable_path()
        .expect("native executable path");
    let native_bytes =
        std::fs::read(executable_path).expect("read emitted native executable bytes");

    Ok(ProjectBuildBundle {
        psi: psi_artifact,
        psi_bytes,
        native_bytes,
        validations: output.validations,
        timings,
        wall_ms,
        counters,
        seal_count,
    })
}

/// Compile a project directory containing `build.omg` + `main.omg` to `PublishedPsi`
/// and Linux x86-64 native executable through the public compiler pipeline.
pub fn compile_project_to_psi_and_native(
    build_manifest_path: &Path,
    validators: Option<&StageValidatorRequest>,
    enable_timings: bool,
) -> ProjectBuildBundle {
    try_compile_project_to_psi_and_native(build_manifest_path, validators, enable_timings)
        .expect("compile project to Linux x86-64 native")
}

/// Live native body object + populated `RetainedStageInputs` produced by executing
/// the full Stage 02 -> Stage 04 -> Stage 05 -> Stage 06 -> Stage 07 -> Stage 08-12
/// native pipeline with `retain_original = true` for independent `published-objects` auditing.
pub struct RetainedNativeAuditBody {
    pub published: native_artifact::PublishedFragmentObject, // Final emitted fragment object audited by `published_object_verification`.
    pub archive: published_object_verification::RetainedStageInputs, // Real per-stage retained originals captured with `retain_original = true`.
}

/// Compile an authorized pure `CanonicalTerminalArtifact` through the real native
/// stage pipeline with retained originals enabled so E2E tests can invoke
/// `published_object_verification::verify_retained_fact_transport` LIVE on real
/// populated `RetainedStageInputs`.
pub fn emit_retained_native_body_for_audit(
    artifact: Arc<CanonicalTerminalArtifact>,
    profile: TargetProfile,
    selections: &optimization_core::OptimizationSelections,
) -> RetainedNativeAuditBody {
    // 1. Authorize artifact through the public trust gateway (never bypass).
    let trust = HostProducerTrust::accept("fact_transport retained-stage live audit");
    let admitted_terminal: psi_authorization::AdmittedTerminalArtifact =
        authorize_terminal_artifact(Arc::clone(&artifact), Some(&trust))
            .expect("authorize compiled artifact")
            .into();

    // 2. Stage 02 admission via provider-realization test_support.
    let entry = artifact
        .semantic_module()
        .entry
        .expect("compiled artifact has entry");
    let terminal_psi::TargetMachineCallable::Machine(bootstrap_entry) = entry else {
        panic!("expected direct machine entry for retained-stage audit");
    };
    let demands = terminal_psi::TerminalBoundaryApplicationDemands::new(
        artifact.manifest().semantic(),
        Vec::new(),
    )
    .expect("empty demands");
    let realizations =
        boundary_applications::TerminalBoundaryApplicationRealizations::new(&demands, Vec::new())
            .expect("empty realizations");
    let coverage =
        boundary_applications::TerminalBoundaryApplicationCoverage::new(demands, realizations)
            .expect("empty coverage");
    let selected_plans =
        build_providers::selections::SelectedProviderPlanFacts::from_selected_plans(Vec::new())
            .expect("empty selected plans");
    let adapters = provider_admission::retain_selected_provider_adapters(&selected_plans)
        .expect("empty adapters");
    let policy = provider_admission::current_terminal_authority_policy();
    let exclusions = native_behavior_exclusions::BehaviorExclusions::default();
    let admission = provider_realization::abstract_lowering::NativeAdmissionRequest {
        entry,
        private_entry_ram: &[],
        providers: provider_admission::ProviderAdmissionRequest {
            engine: provider_admission::ExecutionEngine::Native,
            native_bindings: &Default::default(),
            profile,
            bootstrap_entry,
            program_provider_context: None,
            installation_assumptions: &[],
            selected_provider_plans: &selected_plans,
            checked_adapters: &adapters,
            external_binding_rows: &[],
            settlements: &[],
            compiler_builtins: &[],
            native_callbacks: &[],
            installed_interrupts: &[],
            callback_occurrences: &[],
            installed_calling: &[],
            terminal_authority_policy: &policy,
            terminal_authority_permission_policy: &None,
            x86_scalar_fma_provider: None,
        },
        boundary_application_coverage: Some(&coverage),
        behavior_exclusions: &exclusions,
        verified_component_exclusions: &[],
        isolated_execution_grant: None,
    };
    let mut admitted =
        provider_realization::abstract_lowering::test_support::admit_native_realization(
            &admitted_terminal,
            &admission,
        )
        .expect("admit pure native realization");
    if let Some(evidence) = artifact.published_evidence() {
        admitted
            .input
            .attach_shared_evidence(Arc::clone(evidence))
            .expect("attach Stage 00 PSIOEVD evidence seals");
    }

    // 3. Stage 04 target lowering with retain_original = true.
    let target_output = target_lowering::lower_abstract_body(
        admitted.input.into_optimization_input(),
        selections,
        optimization_core::OptimizationWorkBudget::new(
            10_000_000, 10_000_000, 10_000_000, 10_000_000, 10_000_000,
        )
        .expect("valid optimization work budget"),
        target_lowering::OptimizedTargetLoweringRequest {
            target: profile.native_target(),
            settlements: &[],
            installation: admitted.providers.installation,
        },
        true,
    )
    .expect("lower abstract body with retained originals");
    let retained_target = target_output
        .replay
        .expect("retain_original=true must retain target operations");

    // 4. Stage 05 instruction selection -> Stage 06 selected rewrites -> Stage 07 register allocation.
    let selected =
        instruction_selection::select_instructions(instruction_selection::SelectionInput {
            body: target_output.plan,
            entry_execution: None,
            stack: Vec::new(),
        })
        .expect("select instructions");
    let optimized = selected_rewrites::optimize_selected_instructions(selected)
        .expect("optimize selected instructions");
    let allocation = register_allocation::stage_register_allocation(optimized.program)
        .expect("stage register allocation");

    // 5. Stage 08-12 entry planning -> encoding -> layout -> object publication.
    let prepared = entry_planning::plan(entry_planning::FunctionBodyPlanning(allocation.program))
        .expect("plan entry body");
    let bound = entry_planning::plan(entry_planning::FunctionBodyBinding {
        body: prepared,
        handlers: &entry_planning::RetainedHandlerMeasurements::default(),
        root: None,
    })
    .expect("bind entry body");
    let encoded = placement::encoding::encode(bound).expect("encode physical body");
    let retained_encoding = encoded.current().clone();
    let fragments = std::sync::atomic::AtomicU64::new(0);
    let resolution =
        placement::publish_function_body(encoded, &fragments).expect("publish function body");
    let projection =
        native_artifact::emit_fragment_object(resolution.published).expect("emit fragment object");
    let published = native_artifact::publish_fragment_object(
        projection,
        native_artifact::FragmentObjectPublicationRequest {
            runtime: None,
            physical_entry: None,
            hosted_entry: None,
            physical_originals: Default::default(),
            private_functions: &[],
            retain_composition_source: true,
        },
    )
    .expect("publish fragment object");

    // 6. Build REAL non-empty RetainedStageInputs.
    let retained = Box::new(published_object_verification::RetainedPhysicalInputs {
        target_operations: retained_target,
        selection: optimized.replay.expect("retained selection"),
        allocation: allocation.replay.expect("retained allocation"),
        machine: allocation.machine_replay.expect("retained machine"),
        encoding: retained_encoding,
        baseline_layout: resolution
            .baseline_for_audit
            .expect("retained baseline layout"),
    });
    let archive =
        published_object_verification::RetainedStageInputs::from_bodies(Some(retained), Vec::new())
            .expect("build retained stage inputs");

    RetainedNativeAuditBody { published, archive }
}

/// Compile a `build.omg` manifest to `PublishedPsi` only (faster for Tier 4 corpus checks
/// that inspect `PSIOEVD\0` seals and tamper controls, including workloads with external
/// target-package providers such as `codegen_heavy`).
pub fn compile_project_to_psi_only(build_manifest_path: &Path) -> (PublishedPsi, Vec<u8>) {
    let profile = TargetProfile::LinuxX64;
    let targets = [profile];
    let planned_product = plan_project_product(build_manifest_path, &targets);
    let planned_stage = planned_product
        .product_stage(&targets)
        .expect("plan product stage");
    let published_target =
        source_compiler::compile_for_target(planned_stage.source(), profile.target_name(), None)
            .expect("compile project source to target Psi");
    let (psi_artifact, _providers, _exclusions) = published_target.into_parts();
    let psi_bytes = psi_artifact.to_bytes();
    (psi_artifact, psi_bytes)
}

/// Execute emitted Linux x86-64 native executable bytes in an isolated temp directory
/// with stdin closed (`Stdio::null()`).
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn run_native_executable(native_bytes: &[u8]) -> (i32, Vec<u8>, Vec<u8>) {
    use std::os::unix::fs::PermissionsExt;
    use std::process::{Command, Stdio};

    let run_directory =
        TemporaryDirectory::create("fact-transport-native-run", false).expect("create run dir");
    let executable_path = run_directory.path().join("program");
    std::fs::write(&executable_path, native_bytes).expect("write native executable");
    std::fs::set_permissions(&executable_path, std::fs::Permissions::from_mode(0o755))
        .expect("chmod +x native executable");

    let output = Command::new(&executable_path)
        .stdin(Stdio::null())
        .output()
        .expect("execute native linux_x86_64 binary");
    let exit_code = output.status.code().unwrap_or(-1);
    (exit_code, output.stdout, output.stderr)
}

/// Execute a canonical `.psi` artifact through `terminal_runtime::execute` in either
/// authorized or contained mode, returning `(exit_code, stdout, stderr)`.
pub fn run_psi_artifact(
    artifact: &Arc<CanonicalTerminalArtifact>,
    contained: bool,
) -> Result<(i32, Vec<u8>, Vec<u8>), TerminalRuntimeError> {
    let output_limits = Some(TerminalOutputLimits {
        stdout_bytes: 1_048_576,
        stderr_bytes: 1_048_576,
        combined_bytes: 2_097_152,
    });

    let observation = if contained {
        let admitted = admit_contained_interpretation(Arc::clone(artifact))
            .expect("admit contained interpretation");
        let sponsor = BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(
                100_000_000,
                1,
                1,
                1,
                1_000_000,
                10_000_000,
                1_000_000,
                10_000_000,
            )
            .expect("valid sponsor limits"),
            EvaluationMeasurementIdentity::TerminalPsi {
                work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
                storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
            },
        )
        .expect("create evaluation sponsor");
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 100_000_000)
            .expect("begin invocation");
        let containment = TerminalRuntimeContainment {
            artifact: &admitted,
            account: &account,
        };
        terminal_runtime::execute(TerminalRuntimeRequest {
            entry: None,
            native_provider: None,
            native_services: TerminalNativeServiceDelegation::Unprovided,
            filesystem: TerminalFilesystemDelegation::StandardStreamsOnly,
            x86_flags: None,
            cpu_features: None,
            memory_ordering: None,
            artifact: admitted.artifact(),
            target: Some(TargetProfile::LinuxX64.target_name()),
            provisions: None,
            provider_proposal: None,
            work_budget: 100_000_000,
            domain_exit: TerminalDomainExitDelegation::IsolatedContainingDomain,
            output_limits,
            standard_input: None,
            clock: None,
            program_launch: TerminalProgramLaunchDelegation::Unprovided,
            guest_arguments: Vec::new(),
            containment: Some(containment),
        })?
    } else {
        let trust = HostProducerTrust::accept("fact_transport psi execution host");
        let authorized = authorize_terminal_artifact(Arc::clone(artifact), Some(&trust))
            .expect("authorize psi artifact");
        terminal_runtime::execute(TerminalRuntimeRequest {
            entry: None,
            native_provider: None,
            native_services: TerminalNativeServiceDelegation::Unprovided,
            filesystem: TerminalFilesystemDelegation::StandardStreamsOnly,
            x86_flags: None,
            cpu_features: None,
            memory_ordering: None,
            artifact: authorized.artifact(),
            target: Some(TargetProfile::LinuxX64.target_name()),
            provisions: None,
            provider_proposal: None,
            work_budget: 100_000_000,
            domain_exit: TerminalDomainExitDelegation::IsolatedContainingDomain,
            output_limits,
            standard_input: None,
            clock: None,
            program_launch: TerminalProgramLaunchDelegation::Unprovided,
            guest_arguments: Vec::new(),
            containment: None,
        })?
    };

    let exit_code = match observation.status {
        TerminalExecutionStatus::Complete(_) => 0,
        TerminalExecutionStatus::ExternalCompletion(completion) => completion.return_code,
        other => panic!("unexpected Psi execution status: {other:?}"),
    };
    Ok((exit_code, observation.stdout, observation.stderr))
}

/// Structural byte ranges of a serialized `PSIART\0\0` v4 published artifact.
#[derive(Debug, Clone)]
pub struct ParsedPsiArtV4 {
    pub semantic_range: Range<usize>, // Byte span of the sealed semantic Psi payload.
    pub optimization_range: Range<usize>, // Byte span of the `PSIOEXE\0` optimization record.
    pub publication_len_offset: usize, // Offset of the little-endian u64 `publication_len` header field to patch on mutation.
    pub publication_range: Range<usize>, // Byte span of the publication tail (metadata + optional `PSIOEVD\0`).
    pub metadata_range: Range<usize>,    // Byte span of publication metadata before `PSIOEVD\0`.
    pub evidence_range: Option<Range<usize>>, // Byte span of the optional `PSIOEVD\0` companion section.
}

/// Parse a `PSIART\0\0` v4 artifact header and publication section offsets directly
/// from canonical bytes (independent of `CanonicalTerminalArtifact`).
// @Volatile: hardcodes the `PSIART\0\0` v4 envelope layout (magic, u16 version=4,
// section lengths, debug tag, and `PSIOEVD\0` tail) so tamper tests do not rely on
// the production decoder; keep in sync with `terminal-codec` envelope changes.
pub fn parse_psiart_v4(bytes: &[u8]) -> ParsedPsiArtV4 {
    assert!(bytes.len() >= 35, "PSIART v4 buffer too short");
    assert_eq!(&bytes[0..8], b"PSIART\0\0", "missing PSIART magic");
    let format_marker = u16::from_le_bytes([bytes[8], bytes[9]]);
    assert_eq!(format_marker, 4, "expected PSIART v4 published marker");

    let semantic_len = u64::from_le_bytes(bytes[10..18].try_into().unwrap()) as usize;
    let optimization_len = u64::from_le_bytes(bytes[18..26].try_into().unwrap()) as usize;
    let debug_tag = bytes[26];
    let mut header_cursor = 27usize;
    let debug_len = if debug_tag == 1 {
        let debug_section_length =
            u64::from_le_bytes(bytes[header_cursor..header_cursor + 8].try_into().unwrap())
                as usize;
        header_cursor += 8;
        Some(debug_section_length)
    } else {
        assert_eq!(debug_tag, 0, "invalid debug tag");
        None
    };

    let publication_len_offset = header_cursor;
    let publication_len = u64::from_le_bytes(
        bytes[publication_len_offset..publication_len_offset + 8]
            .try_into()
            .unwrap(),
    ) as usize;
    let mut payload_cursor = publication_len_offset + 8;

    let semantic_range = payload_cursor..payload_cursor + semantic_len;
    payload_cursor += semantic_len;

    let optimization_range = payload_cursor..payload_cursor + optimization_len;
    payload_cursor += optimization_len;

    if let Some(debug_section_length) = debug_len {
        payload_cursor += debug_section_length;
    }

    let publication_range = payload_cursor..payload_cursor + publication_len;
    assert_eq!(
        publication_range.end,
        bytes.len(),
        "publication section must reach end of PSIART v4 buffer"
    );

    let metadata_len = u64::from_le_bytes(
        bytes[publication_range.start..publication_range.start + 8]
            .try_into()
            .unwrap(),
    ) as usize;
    let metadata_start = publication_range.start + 8;
    let metadata_range = metadata_start..metadata_start + metadata_len;
    let evidence_range = if metadata_range.end < publication_range.end {
        let range = metadata_range.end..publication_range.end;
        assert_eq!(
            &bytes[range.start..range.start + 8],
            b"PSIOEVD\0",
            "expected PSIOEVD magic"
        );
        Some(range)
    } else {
        None
    };

    ParsedPsiArtV4 {
        semantic_range,
        optimization_range,
        publication_len_offset,
        publication_range,
        metadata_range,
        evidence_range,
    }
}

/// Rebuild `PSIART\0\0` v4 bytes replacing the `PSIOEVD\0` tail with `new_evidence_bytes`
/// (or stripping `PSIOEVD\0` completely when `new_evidence_bytes` is empty).
pub fn replace_psioevd_section(bytes: &[u8], new_evidence_bytes: &[u8]) -> Vec<u8> {
    let parsed = parse_psiart_v4(bytes);
    let mut rebuilt = Vec::with_capacity(bytes.len() + new_evidence_bytes.len());
    rebuilt.extend_from_slice(&bytes[..parsed.metadata_range.end]);
    rebuilt.extend_from_slice(new_evidence_bytes);
    let new_publication_len =
        (parsed.metadata_range.end - parsed.publication_range.start) + new_evidence_bytes.len();
    rebuilt[parsed.publication_len_offset..parsed.publication_len_offset + 8]
        .copy_from_slice(&(new_publication_len as u64).to_le_bytes());
    rebuilt
}

/// `MUT-1` raw mutator: strip the `PSIOEVD\0` companion section cleanly from `PSIART\0\0` v4.
pub fn strip_psioevd_section(bytes: &[u8]) -> Vec<u8> {
    replace_psioevd_section(bytes, &[])
}

/// `MUT-6` raw mutator: flip 1 bit inside `PSIOEVD\0` at `offset_from_end` bytes before EOF.
pub fn flip_bit_in_psioevd(bytes: &[u8], offset_from_end: usize) -> Vec<u8> {
    let parsed = parse_psiart_v4(bytes);
    let evidence_range = parsed
        .evidence_range
        .expect("artifact must contain PSIOEVD section");
    let target_index = evidence_range
        .end
        .checked_sub(offset_from_end + 1)
        .expect("offset_from_end exceeds PSIOEVD bounds");
    assert!(target_index >= evidence_range.start);
    let mut mutated = bytes.to_vec();
    mutated[target_index] ^= 0x01;
    mutated
}

/// `MUT-6` raw mutator: truncate `trim_bytes` from `PSIOEVD\0` and update `publication_len`.
pub fn truncate_psioevd(bytes: &[u8], trim_bytes: usize) -> Vec<u8> {
    let parsed = parse_psiart_v4(bytes);
    let evidence_range = parsed
        .evidence_range
        .expect("artifact must contain PSIOEVD section");
    let evidence_slice = &bytes[evidence_range];
    let kept = evidence_slice.len().saturating_sub(trim_bytes);
    replace_psioevd_section(bytes, &evidence_slice[..kept])
}

/// `MUT-6` raw mutator: duplicate the first seal inside `PSIOEVD\0` by encoding a
/// duplicate-seal `EvidenceSeals` (or patching raw bytes if encoder forbids duplicates).
pub fn duplicate_first_seal_in_psioevd(bytes: &[u8]) -> Vec<u8> {
    let parsed = parse_psiart_v4(bytes);
    let evidence_range = parsed
        .evidence_range
        .expect("artifact must contain PSIOEVD section");
    let decoded: EvidenceSeals =
        decode_operation_evidence(&bytes[evidence_range]).expect("decode valid PSIOEVD");
    assert!(
        !decoded.seals.is_empty(),
        "need at least one seal to duplicate"
    );

    let mut duplicated = decoded.clone();
    let first_seal = decoded.seals[0].clone();
    duplicated.seals.make_mut().push(first_seal);
    let duplicated_bytes = encode_operation_evidence(&duplicated).expect("encode duplicated seals");
    replace_psioevd_section(bytes, &duplicated_bytes)
}

/// `MUT-6` raw mutator: transplant `donor_bytes`'s `PSIOEVD\0` into `target_bytes`,
/// optionally patching the 32-byte `program_fingerprint` header at offset `12..44`.
pub fn transplant_psioevd(
    target_bytes: &[u8],
    donor_bytes: &[u8],
    patch_fingerprint: bool,
) -> Vec<u8> {
    let target_parsed = parse_psiart_v4(target_bytes);
    let donor_parsed = parse_psiart_v4(donor_bytes);
    let donor_range = donor_parsed
        .evidence_range
        .expect("donor artifact must contain PSIOEVD section");
    let mut transplanted = donor_bytes[donor_range].to_vec();
    if patch_fingerprint {
        let target_range = target_parsed
            .evidence_range
            .expect("target artifact must contain PSIOEVD section");
        transplanted[12..44]
            .copy_from_slice(&target_bytes[target_range.start + 12..target_range.start + 44]);
    }
    replace_psioevd_section(target_bytes, &transplanted)
}

/// Read current process high-water RSS (`VmHWM`) in KiB from `/proc/self/status` on Linux.
pub fn read_proc_self_vm_hwm_kib() -> u64 {
    let Ok(status) = std::fs::read_to_string("/proc/self/status") else {
        return 0;
    };
    for line in status.lines() {
        if let Some(rest) = line.strip_prefix("VmHWM:")
            && let Some(number_token) = rest.split_whitespace().next()
            && let Ok(kib) = number_token.parse::<u64>()
        {
            return kib;
        }
    }
    0
}

/// Canonical structured accounting line matching `TEST_INFRA.md §5`.
#[derive(Debug, Clone, Default)]
pub struct FactTransportReportRow {
    pub implementation: &'static str,
    pub boundary: &'static str,
    pub workload: String,
    pub supported: usize,
    pub unsupported: usize,
    pub unresolved: usize,
    pub inapplicable: usize,
    pub facts_in: usize,
    pub preserved: usize,
    pub translated: usize,
    pub invalidated: usize,
    pub discharged: usize,
    pub provenance: usize,
    pub unexplained_loss: usize,
    pub avoidable_rediscovery: usize,
    pub invalidated_reused: usize,
    pub silent_substitution: usize,
}

impl FactTransportReportRow {
    pub fn format_line(&self) -> String {
        format!(
            "[fact-transport-report] impl={} boundary={} workload={} supported={} unsupported={} unresolved={} inapplicable={} facts_in={} preserved={} translated={} invalidated={} discharged={} provenance={} unexplained_loss={} avoidable_rediscovery={} invalidated_reused={} silent_substitution={}",
            self.implementation,
            self.boundary,
            self.workload,
            self.supported,
            self.unsupported,
            self.unresolved,
            self.inapplicable,
            self.facts_in,
            self.preserved,
            self.translated,
            self.invalidated,
            self.discharged,
            self.provenance,
            self.unexplained_loss,
            self.avoidable_rediscovery,
            self.invalidated_reused,
            self.silent_substitution,
        )
    }

    pub fn emit(&self) {
        println!("{}", self.format_line());
    }
}

/// Canonical structured `M8` resource & overhead telemetry line matching `TEST_INFRA.md §5`.
#[derive(Debug, Clone)]
pub struct FactTransportTelemetryRow {
    pub workload: String,
    pub mode: &'static str,
    pub wall_ms: u128,
    pub peak_rss_kib: u64,
    pub psi_bytes: usize,
    pub native_bytes: usize,
    pub seal_count: usize,
    pub kernel_verifications: u64,
    pub join_prepares: u64,
    pub compile_time_judgments: u64,
    pub byte_identical: bool,
}

impl FactTransportTelemetryRow {
    pub fn format_line(&self) -> String {
        format!(
            "[fact-transport-telemetry] workload={} mode={} wall_ms={} peak_rss_kib={} psi_bytes={} native_bytes={} seal_count={} kernel_verifications={} join_prepares={} compile_time_judgments={} byte_identical={}",
            self.workload,
            self.mode,
            self.wall_ms,
            self.peak_rss_kib,
            self.psi_bytes,
            self.native_bytes,
            self.seal_count,
            self.kernel_verifications,
            self.join_prepares,
            self.compile_time_judgments,
            self.byte_identical,
        )
    }

    pub fn emit(&self) {
        println!("{}", self.format_line());
    }
}

/// Canonical saved fixture `.psi` bytes already checked into the repository.
pub fn saved_scalar_route_psi_bytes() -> &'static [u8] {
    include_bytes!(
        "../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
    )
}
