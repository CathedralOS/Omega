// We retain and step a single source-issued `Build` activation through three
// types: `TerminalBuildHost` (one-shot factory), `TerminalBuildActivation`
// (live interpreter coroutine), and `ReturnedBuild` (settled ledger after
// normal return). One host mints a single invocation-local root receiver
// (`TerminalStructuralValue::minted(1, ...)`), wires the request, binding, and
// filesystem host adapters to that exact token, and enforces single startup
// with an atomic `started` guard so neither a second activation nor a
// guest-constructed struct of the same type can forge host requests.
//
// We expose `TerminalBuildActivation` as a caller-driven coroutine rather than
// a callback loop so the project Build driver can step it in work slices via
// `advance(additional_work)` while keeping the live `TerminalInstance` and
// `EvaluationInvocationAccount` suspended in place whenever the guest pauses on
// provider readiness (`Provide`), dependency preparation (`Prepare`), or a
// Product declaration query (`Query`). On normal return, `complete` extracts
// settings and project destination from borrowed entry `0`, closes the
// interpreter instance before draining host selections and logs, and returns
// `ReturnedBuild` for coordinator source-join settlement.
//
// :PoisonOnEntry — every mutating transition (`advance_diagnostic`,
// `answer_query`, `install_provider`, `dependency_prepared`) sets `self.state`
// to `ActivationState::Refused` before doing fallible work and restores
// `Running` or `Returned` only on success, so any partial failure permanently
// poisons the activation instead of letting later steps run over half-applied
// state.

mod arguments;
pub(crate) mod preparation;
mod project;
mod provider_installation;
mod source_join;
mod source_result;
pub use source_join::{BuildDependencySelection, DependencyBacking};
pub use source_result::BuildSourceResult;

use build_model::accounting::EvaluationInvocationAccount;
use build_model::work::EvaluationWorkMeter;
use package_compilation::normalized_build_settings::EvaluatedBuildSettings;
use source_compiler::publication::ProducedTerminalProgram;
use source_compiler::representations::declaration_selection::ExecutedBuildSelection;
use source_compiler::representations::declaration_selection::ExecutedEnumExclusion;
use source_compiler::representations::declaration_selection::ExecutedProductSelection;
use source_compiler::representations::declaration_selection::NativeBindingFormation;
use source_compiler::representations::declaration_selection::ProductDeclarationRequest;
use source_compiler::representations::declaration_selection::ProductEntryBinding;
use source_compiler::representations::declaration_selection::{
    ExecutedNativeBinding, ExecutedNativeExport,
};
use std::sync::Arc;
use terminal_interpreter::{
    TerminalExecutionResult, TerminalExecutionStatus, TerminalInstance, TerminalInstantiation,
    TerminalProgram, TerminalStructuralInputs, TerminalStructuralValue,
};

use crate::build_execution::host::bindings::TerminalBuildBindingHost;
use crate::build_execution::host::requests::{
    BuildValidationRequest, IssuedBuildRequest, TerminalBuildRequestHost,
};

pub(crate) fn measurement() -> build_model::contracts::EvaluationMeasurementIdentity {
    build_model::contracts::EvaluationMeasurementIdentity::TerminalPsi {
        work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
        storage_schedule: build_model::contracts::TerminalStorageScheduleIdentity::CURRENT,
    }
}

/// Seed `BuildPlan.proof.index_expansion_terms` to the default 64 on the
/// zero-initialized Build receiver so an untouched Build keeps 64 while an
/// authored assignment of 0 is observed and rejected
/// (`wiki/spec/build/configuration.md#proof-work-policy`).
fn default_proof_policy_override(
    program: &TerminalProgram<'_>,
    root_type: semantic_vocabulary::StructuralTypeId,
) -> Result<Option<terminal_interpreter::TerminalStructuralScalarFieldValue>, String> {
    let identities = &program.module().identities;
    let Some(declaration) = program.structural_type(root_type) else {
        return Ok(None);
    };
    let terminal_psi::StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Ok(None);
    };
    let Some(proof_field) = fields
        .iter()
        .find(|field| identities.text(field.identity) == Some("proof"))
    else {
        return Ok(None);
    };
    let terminal_psi::StructuralFieldType::Structural(proof_type) = proof_field.field_type else {
        return Err("BuildPlan.proof is not a structural record".to_owned());
    };
    let Some(proof_decl) = program.structural_type(proof_type) else {
        return Err("BuildPlan.proof lost its structural declaration".to_owned());
    };
    let terminal_psi::StructuralTypeShape::Record { fields, .. } = &proof_decl.shape else {
        return Err("BuildPlan.proof is not a record".to_owned());
    };
    let Some(terms_field) = fields
        .iter()
        .find(|field| identities.text(field.identity) == Some("index_expansion_terms"))
    else {
        return Err("BuildPlan.proof has no `index_expansion_terms` field".to_owned());
    };
    let scalar_type =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .map_err(|_| "u64 integer type for BuildPlan.proof.index_expansion_terms".to_owned())?;
    Ok(Some(
        terminal_interpreter::TerminalStructuralScalarFieldValue {
            argument_index: 0,
            path: vec![terminal_psi::StructuralPathSegment::Field(
                proof_field.identity,
            )],
            field: terms_field.id,
            value: terminal_interpreter::TerminalScalarValue::Integer {
                scalar_type,
                value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                    package_compilation::normalized_build_settings::DEFAULT_PROOF_INDEX_EXPANSION_TERMS,
                )),
            },
        },
    ))
}

fn require_source_acquisition<'a>(
    issued: Option<&'a OriginalBuildSources>,
    expected: &package_compilation::CapturedLocalSource,
) -> Result<&'a package_compilation::PackageBuildEntries, String> {
    issued
        .filter(|source| &source.capture == expected)
        .map(|source| &source.build_entries)
        .ok_or_else(|| {
            "Build declaration does not belong to this original source acquisition".into()
        })
}

/// The receiving source and the libraries selected before its Build was admitted.
pub(crate) struct OriginalBuildSources {
    pub(crate) build_entries: package_compilation::PackageBuildEntries,
    pub(crate) capture: package_compilation::CapturedLocalSource,
    pub(crate) libraries: Arc<[package_compilation::source_imports::SuppliedBuildLibrary]>,
}

pub struct ReturnedBuild {
    pub(crate) preparations: build_model::receipts::DependencyPreparations,
    pub(crate) helper_accounting:
        source_compiler::compile_time_invocations::SourceCompletionAccounting,
    account: EvaluationInvocationAccount,
    original_sources: Option<Arc<OriginalBuildSources>>,
    pub(crate) identity: terminal_codec::TerminalExecutionIdentity,
    destination: Option<project::Destination>,
    pub successor_directories: package_compilation::build_execution::BuildDirectoryMappings,
    successor_directory: Option<package_compilation::build_execution::SuccessorDirectory>,
    pub(crate) source_join: Option<Arc<package_compilation::PackageCompilationSourceInputs>>,
    pub(crate) requests: Vec<IssuedBuildRequest>,
    pub(crate) validation_requests: Vec<BuildValidationRequest>,
    pub(crate) validation_subjects: Vec<crate::build_execution::DependencyValidationSubject>,
    pub(crate) demanded_sources: Vec<BuildDependencySelection>,
    pub(crate) settings: EvaluatedBuildSettings,
    pub(crate) optimization_report:
        package_compilation::optimization_requests::OptimizationReportRequest,
    pub(crate) enabled_unsafe_atoms: language_core::core_vocabulary::UnsafeAtomSet,
    pub(crate) root_bindings: Vec<ProductEntryBinding>,
    pub(crate) product_selections: Vec<ExecutedProductSelection>,
    pub(crate) native_formations: Vec<NativeBindingFormation>,
    pub(crate) native_bindings: Vec<ExecutedNativeBinding>,
    pub(crate) native_exports: Vec<ExecutedNativeExport>,
    pub(crate) exclusions: Vec<ExecutedEnumExclusion>,
    pub(crate) declared_product_selections: Vec<Arc<ProductDeclarationRequest>>,
    pub(crate) output: crate::build_execution::host::requests::BuildRequestOutput,
    pub(crate) filesystem: Option<package_compilation::build_execution::BuildFilesystemEffects>,
}

impl ReturnedBuild {
    /// Authored output captured by this normally returned Build activation.
    pub fn captured_log(&self) -> &[u8] {
        self.output.log.as_bytes()
    }

    /// Replace this activation's issued coordinates with their frozen subjects after return.
    pub fn resolve_validation_requests(
        &mut self,
        mut resolve: impl FnMut(
            &[IssuedBuildRequest],
            &BuildValidationRequest,
        ) -> Result<
            crate::build_execution::DependencyValidationSubject,
            crate::build_execution::CompileFailure,
        >,
    ) -> Result<(), crate::build_execution::CompileFailure> {
        let prepares_build = self.successor_entry().is_some();
        for request in &self.validation_requests {
            let mut subject = resolve(&self.requests, request)?;
            if subject.purpose != request.purpose() {
                return Err(vec![
                    diagnostics::Diagnostic::error(
                        "validation subject changed its registration purpose",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
                ]
                .into());
            }
            // A preparation's immediate consumer is the interpreter for the successor.
            if prepares_build {
                subject.purpose = package_compilation::build_declarations::DependencyPurpose::Build;
            }
            if !self.validation_subjects.contains(&subject) {
                self.validation_subjects.push(subject);
            }
        }
        self.validation_requests.clear();
        Ok(())
    }

    pub fn has_dependency_validation(&self) -> bool {
        !self.validation_subjects.is_empty()
    }

    pub(crate) fn original_acquisition(&self) -> Option<&package_compilation::CapturedLocalSource> {
        self.original_sources
            .as_ref()
            .map(|sources| &sources.capture)
    }

    /// Check that the receiving source acquisition owns this declaration and request ledger.
    pub fn require_source_acquisition(
        &self,
        source: &package_compilation::CapturedLocalSource,
    ) -> Result<&package_compilation::PackageBuildEntries, String> {
        require_source_acquisition(self.original_sources.as_deref(), source)
    }

    pub fn source_result(&mut self) -> BuildSourceResult<'_> {
        BuildSourceResult::executed(self)
    }

    pub fn declaration(
        &self,
    ) -> Option<&package_compilation::build_declarations::BuildDeclaration> {
        self.destination
            .as_ref()
            .and_then(project::Destination::project)
    }

    pub fn successor_entry(
        &self,
    ) -> Option<&package_compilation::build_declarations::BuildEntryPath> {
        match self.destination.as_ref()? {
            project::Destination::Successor(path) => Some(path),
            project::Destination::Project(_) => None,
        }
    }

    pub fn successor_directory(
        &self,
    ) -> Option<&package_compilation::build_execution::SuccessorDirectory> {
        self.successor_directory.as_ref()
    }

    /// The default next source view is the immutable package this Build received.
    /// Issue the selection and its backing from the same completed activation.
    pub fn successor_source(
        &self,
    ) -> Result<
        (
            &package_compilation::build_declarations::BuildEntryPath,
            &package_compilation::CapturedLocalSource,
        ),
        String,
    > {
        let entry = self
            .successor_entry()
            .ok_or("only a preparing Build can supply a successor")?;
        let source = self
            .original_acquisition()
            .ok_or("the preparing Build has no issued source view for its successor")?;
        Ok((entry, source))
    }

    pub fn requests(&self) -> &[IssuedBuildRequest] {
        &self.requests
    }

    pub fn demanded_sources(&self) -> &[BuildDependencySelection] {
        &self.demanded_sources
    }
}

#[derive(Clone)]
pub(crate) enum AcceptedBuildOwner {
    Summary(Arc<source_compiler::publication::AcceptedTerminalSummary>),
}

impl AcceptedBuildOwner {
    pub(crate) fn source_map(
        &self,
    ) -> Option<Arc<source_compiler::representations::source_inputs::SourceMap>> {
        match self {
            Self::Summary(summary) => summary.source_map().cloned(),
        }
    }

    fn call_site_span(
        &self,
        machine: semantic_vocabulary::MachineId,
        site: terminal_psi::CallSite,
    ) -> Option<source_text::SourceSpan> {
        let sources = match self {
            Self::Summary(summary) => summary.closure().elaboration().sources.get(machine)?,
        };
        match site {
            terminal_psi::CallSite::Operation(id) => sources.operations.get(id),
            terminal_psi::CallSite::Edge(id) => sources.edges.get(id),
        }?
        .span()
    }
}

#[derive(Clone)]
pub(crate) enum HostBuildMachine {
    Summary {
        name: String,
        entry_span: Option<source_text::SourceSpan>,
        filesystem_reachable: bool,
    },
}

impl HostBuildMachine {
    pub(crate) fn name(&self) -> &str {
        match self {
            Self::Summary { name, .. } => name,
        }
    }

    pub(crate) fn filesystem_reachable(&self) -> bool {
        match self {
            Self::Summary {
                filesystem_reachable,
                ..
            } => *filesystem_reachable,
        }
    }

    pub(crate) fn receiver_for<'module>(
        &self,
        module: &'module terminal_psi::TerminalModule,
    ) -> Result<&'module terminal_psi::StructuralParameterDeclaration, String> {
        match self {
            Self::Summary { .. } => summary_receiver_for(module),
        }
    }

    fn extract_settings(
        &self,
        accepted: &AcceptedBuildOwner,
        instance: &TerminalInstance<'_, '_>,
    ) -> Result<
        (
            package_compilation::normalized_build_settings::EvaluatedBuildSettings,
            package_compilation::optimization_requests::OptimizationReportRequest,
        ),
        String,
    > {
        let parameter = self.receiver_for(instance.program().module())?;
        let initial = match self {
            Self::Summary { .. } => None,
        };
        let AcceptedBuildOwner::Summary(summary) = accepted;
        crate::build_settings::extract(
            instance,
            &summary.closure().elaboration().build_record_names,
            parameter,
            initial,
        )
    }
}

fn summary_receiver_for(
    module: &terminal_psi::TerminalModule,
) -> Result<&terminal_psi::StructuralParameterDeclaration, String> {
    if module.identities.invocation_scope().is_none() {
        return Err("Build host requires an Invocation publication".into());
    }
    let Some(semantic_vocabulary::TargetMachineCallable::Machine(machine_id)) = module.entry else {
        return Err("published Build invocation has no machine entry".into());
    };
    let entry = module
        .machine(machine_id)
        .ok_or("published Build entry is absent")?;
    let [parameter] = entry.structural_parameters.as_slice() else {
        return Err("published Build entry lost its one receiver".into());
    };
    if !entry.parameters.is_empty()
        || entry.parameter_order != [terminal_psi::BoundaryParameterKind::Structural]
        || parameter.position != 0
        || parameter.access != terminal_psi::StructuralAccess::MutableBorrow
    {
        return Err("published Build entry differs from its admitted mutable receiver".into());
    }
    terminal_psi::find_structural_type(&module.types.structural_types, parameter.structural_type)
        .ok_or("published Build receiver has no storage declaration")?;
    Ok(parameter)
}

pub struct TerminalBuildHost {
    arguments: Arc<[String]>,
    original_sources: Option<Arc<OriginalBuildSources>>,
    execution_purpose: artifacts::compile_timings::counters::BuildExecutionPurpose,
    produced: Arc<ProducedTerminalProgram>,
    accepted: AcceptedBuildOwner,
    providers:
        Arc<crate::build_execution::admission::provider_execution::BuildProviderInstallation>,
    account: EvaluationInvocationAccount,
    original: TerminalStructuralValue, // Minted once with id 1; host adapters reject any other receiver token.
    requests: Arc<TerminalBuildRequestHost>,
    bindings: Arc<TerminalBuildBindingHost>,
    filesystem: Arc<crate::build_execution::host::filesystem::TerminalBuildFilesystemHost>,
    started: std::sync::atomic::AtomicBool, // One-shot guard; `start` swaps to true and refuses any second call.
    execution_profile: Option<target::TargetProfile>,
    default_source: bool,
    default_sources: Option<Arc<package_compilation::PackageCompilationSourceInputs>>,
    machine: HostBuildMachine,
    entry_source_span: Option<source_text::SourceSpan>,
    source_map: Option<Arc<source_compiler::representations::source_inputs::SourceMap>>,
    resolved_provider_backings: Vec<source_compiler::ResolvedBuildProviderBacking>,
}

impl TerminalBuildHost {
    /// Construct a Build execution host directly from a source-free
    /// [`source_compiler::publication::AcceptedTerminalSummary`] and its
    /// [`ProducedTerminalProgram`] without touching legacy `TypedTrees`.
    pub fn from_accepted_summary(
        execution_purpose: artifacts::compile_timings::counters::BuildExecutionPurpose,
        produced: Arc<ProducedTerminalProgram>,
        accepted: Arc<source_compiler::publication::AcceptedTerminalSummary>,
        entry_name: String,
        entry_source_span: Option<source_text::SourceSpan>,
        account: &EvaluationInvocationAccount,
        filesystem_scope: &package_compilation::BuildMachineFilesystemScope,
        diagnostic_output_bytes: Option<u64>,
        execution_profile: Option<target::TargetProfile>,
        default_source: bool,
        arguments: Arc<[String]>,
    ) -> Result<Arc<Self>, String> {
        let providers = Arc::new(
            crate::build_execution::admission::provider_execution::BuildProviderInstallation::for_summary(
                &produced,
                diagnostic_output_bytes,
                filesystem_scope,
                &package_compilation::build_execution::BuildNetworkInvocation::Offline,
                std::path::Path::new("."),
            )
            .map_err(|errors| {
                errors
                    .into_iter()
                    .map(|error| error.message)
                    .collect::<Vec<_>>()
                    .join("; ")
            })?,
        );
        Self::init_with_owner(
            execution_purpose,
            produced,
            AcceptedBuildOwner::Summary(accepted),
            providers,
            account,
            HostBuildMachine::Summary {
                name: entry_name,
                entry_span: entry_source_span,
                filesystem_reachable: false,
            },
            entry_source_span,
            filesystem_scope,
            Arc::new(crate::build_execution::host::programs::ProgramInstallation::default()),
            package_compilation::build_execution::BuildNetworkInvocation::Offline,
            execution_profile,
            default_source,
            None,
            None,
            arguments,
            Vec::new(),
        )
    }

    pub(crate) fn from_admitted_summary(
        execution_purpose: artifacts::compile_timings::counters::BuildExecutionPurpose,
        produced: Arc<ProducedTerminalProgram>,
        accepted: Arc<source_compiler::publication::AcceptedTerminalSummary>,
        providers: Arc<
            crate::build_execution::admission::provider_execution::BuildProviderInstallation,
        >,
        account: &EvaluationInvocationAccount,
        machine: HostBuildMachine,
        entry_source_span: Option<source_text::SourceSpan>,
        filesystem_scope: &package_compilation::BuildMachineFilesystemScope,
        programs: Arc<crate::build_execution::host::programs::ProgramInstallation>,
        network: package_compilation::build_execution::BuildNetworkInvocation,
        execution_profile: Option<target::TargetProfile>,
        default_source: bool,
        default_sources: Option<Arc<package_compilation::PackageCompilationSourceInputs>>,
        original_sources: Option<Arc<OriginalBuildSources>>,
        arguments: Arc<[String]>,
        resolved_provider_backings: Vec<source_compiler::ResolvedBuildProviderBacking>,
    ) -> Result<Arc<Self>, String> {
        Self::init_with_owner(
            execution_purpose,
            produced,
            AcceptedBuildOwner::Summary(accepted),
            providers,
            account,
            machine,
            entry_source_span,
            filesystem_scope,
            programs,
            network,
            execution_profile,
            default_source,
            default_sources,
            original_sources,
            arguments,
            resolved_provider_backings,
        )
    }

    fn init_with_owner(
        execution_purpose: artifacts::compile_timings::counters::BuildExecutionPurpose,
        produced: Arc<ProducedTerminalProgram>,
        accepted: AcceptedBuildOwner,
        providers: Arc<
            crate::build_execution::admission::provider_execution::BuildProviderInstallation,
        >,
        account: &EvaluationInvocationAccount,
        machine: HostBuildMachine,
        entry_source_span: Option<source_text::SourceSpan>,
        filesystem_scope: &package_compilation::BuildMachineFilesystemScope,
        programs: Arc<crate::build_execution::host::programs::ProgramInstallation>,
        network: package_compilation::build_execution::BuildNetworkInvocation,
        execution_profile: Option<target::TargetProfile>,
        default_source: bool,
        default_sources: Option<Arc<package_compilation::PackageCompilationSourceInputs>>,
        original_sources: Option<Arc<OriginalBuildSources>>,
        arguments: Arc<[String]>,
        resolved_provider_backings: Vec<source_compiler::ResolvedBuildProviderBacking>,
    ) -> Result<Arc<Self>, String> {
        let artifact = produced.view();
        let parameter = machine.receiver_for(artifact.module())?;
        let entry = providers.program.entry().map_err(describe)?;
        // The evaluator is the build entry's caller, so it owes the entry's
        // `requires` clauses before it runs anything. It hands the entry a
        // Build it promises nothing about, so the only clauses it can owe
        // are ones true of the evaluator itself, such as its address width
        // (`requires address::Bound == 18446744073709551616`).
        match entry.unconditional_precondition()? {
            Some(true) => {}
            Some(false) => {
                return Err(
                    "the build entry's `requires` does not hold for this build evaluator".into(),
                );
            }
            None => {
                return Err(
                    "not supported yet: a build entry `requires` clause over its arguments; \
                     the evaluator establishes nothing about the Build it passes"
                        .into(),
                );
            }
        }
        // The evaluator is the only issuer of the Build it lends (guest code
        // cannot construct one), so the value it presents carries exactly the
        // memberships the entry's formal declares, its sealed fields' included.
        let mut original = TerminalStructuralValue::minted(
            1,
            parameter.structural_type,
            parameter.qualifications.clone(),
        );
        original.projected_qualifications = parameter.projected_qualifications.clone();
        let filesystem =
            crate::build_execution::host::filesystem::TerminalBuildFilesystemHost::new(
                &produced,
                &original,
                &providers.imports,
                account,
                filesystem_scope,
                machine.name(),
                programs.uses_files(),
            )?;
        let requests = TerminalBuildRequestHost::new(
            artifact,
            produced.build_requests(),
            programs,
            network,
            crate::build_execution::host::network::Datagrams::install(
                artifact.module(),
                providers
                    .network
                    .iter()
                    .map(|call| (call.access, call.peer, call.boundary)),
            )?,
            Arc::clone(&filesystem),
            original.clone(),
            providers.diagnostic_output_bytes,
            Some(account),
            original_sources
                .as_ref()
                .map(|sources| Arc::clone(&sources.libraries))
                .unwrap_or_default(),
        )?;
        let bindings = TerminalBuildBindingHost::new(
            artifact,
            produced.build_bindings(),
            produced.build_requests(),
            original.clone(),
            Some(account),
            requests.reflected_services(),
        )?;
        let source_map = accepted.source_map();
        Ok(Arc::new(Self {
            arguments,
            original_sources,
            execution_purpose,
            produced,
            accepted,
            providers,
            account: account.clone(),
            original,
            requests,
            bindings,
            filesystem,
            started: std::sync::atomic::AtomicBool::new(false),
            execution_profile,
            default_source,
            default_sources,
            machine,
            entry_source_span,
            source_map,
            resolved_provider_backings,
        }))
    }

    /// Returns `true` when this host was constructed from a source-free
    /// [`source_compiler::publication::AcceptedTerminalSummary`] without legacy `TypedTrees`.
    pub fn uses_side_table_summary(&self) -> bool {
        matches!(self.accepted, AcceptedBuildOwner::Summary(_))
    }

    pub fn start(
        self: &Arc<Self>,
        provide: impl FnMut(
            semantic_vocabulary::PackageKeyIdentity,
            &str,
        ) -> Result<
            source_compiler::publication::ProducedBuildProvider,
            crate::build_execution::CompileFailure,
        >,
    ) -> Result<TerminalBuildActivation, crate::build_execution::CompileFailure> {
        let refuse = |reason: String| {
            let mut error = diagnostics::Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid);
            error.source_span = self.entry_source_span;
            vec![error]
        };
        if self.started.swap(true, std::sync::atomic::Ordering::AcqRel) {
            return Err(refuse("Build host has already started its activation".into()).into());
        }
        let ready_providers = match &self.accepted {
            AcceptedBuildOwner::Summary(_) => provider_installation::check_backings_for_summary(
                &self.produced,
                &self.resolved_provider_backings,
                provide,
            )?,
        };
        let instance = self.instantiate().map_err(refuse)?;
        let work = build_model::work::sponsored_meter(self.account.clone(), Some(0))
            .map_err(|error| refuse(describe(error)))?;
        artifacts::compile_timings::counters::record_build_execution(self.execution_purpose);
        Ok(TerminalBuildActivation {
            preparations: Default::default(),
            instance,
            host: Arc::clone(self),
            ready_providers,
            work,
            state: ActivationState::Running,
            described_product: None,
            requests: Vec::new(),
            demanded_sources: Vec::new(),
            helper_accounting: Default::default(),
        })
    }

    fn instantiate(self: &Arc<Self>) -> Result<TerminalInstance<'static, 'static>, String> {
        let artifact = self.produced.view();
        let program = &self.providers.program;
        let proof_override = default_proof_policy_override(program, self.original.structural_type)?;
        let argument_override =
            arguments::initial_values(program, self.original.structural_type, &self.arguments)?;
        let mut instance = program
            .instantiate(TerminalInstantiation {
                float_evaluation:
                    terminal_interpreter::float_result_policy::FloatEvaluation::CompileTime,
                structural_inputs: TerminalStructuralInputs {
                    arguments: std::slice::from_ref(&self.original),
                    zero_initialized_arguments: &[0],
                    zero_initialized_sequence_overrides: argument_override.as_slice(),
                    zero_initialized_scalar_overrides: proof_override.as_slice(),
                    ..Default::default()
                },
                installation: Some(&self.providers.supplies),
                account: Some(&self.account),
                ..Default::default()
            })
            .map_err(describe)?;
        let module = artifact.module();
        for &(boundary, binding) in &self.providers.host_bindings {
            let declaration = module
                .boundary_machine(boundary)
                .ok_or("Build import has no Terminal declaration")?;
            match binding {
                crate::build_execution::admission::provider_execution::BuildHostBinding::Request => {
                    instance.bind_import(boundary, self.requests.adapter(declaration.into()))
                }
                crate::build_execution::admission::provider_execution::BuildHostBinding::Binding => {
                    instance.bind_import(boundary, self.bindings.adapter(declaration.into()))
                }
                crate::build_execution::admission::provider_execution::BuildHostBinding::Filesystem => {
                    instance.bind_import(boundary, self.filesystem.adapter(declaration.into()))
                }
            }
            .map_err(describe)?;
        }
        for boundary in instance.unbound_imports() {
            if contains_sorted(&self.providers.awaited, &boundary) {
                continue;
            }
            let operation = module
                .boundary_machine(boundary)
                .and_then(|declaration| module.identities.text(declaration.identity))
                .ok_or("Build import has no callable identity")?;
            return Err(format!(
                "Build import `{operation}` has no allowed host operation or installed provider"
            ));
        }

        Ok(instance)
    }
}

enum ActivationState {
    Running, // Live and eligible for `advance`, `answer_query`, `install_provider`, or `dependency_prepared`.
    Returned, // Guest returned normally; only `complete` is valid now.
    Refused, // Permanently poisoned after a failed or aborted transition.
}

pub struct TerminalBuildActivation {
    preparations: build_model::receipts::DependencyPreparations,
    instance: TerminalInstance<'static, 'static>,
    host: Arc<TerminalBuildHost>,
    ready_providers: Vec<(
        crate::build_execution::host::bindings::BuildProviderRequest,
        source_compiler::publication::ProducedBuildProvider,
    )>,
    work: EvaluationWorkMeter,
    state: ActivationState,
    described_product: Option<(
        package_compilation::build_declarations::BuildDeclarationKind,
        package_compilation::build_declarations::ProjectName,
    )>,
    requests: Vec<IssuedBuildRequest>,
    demanded_sources: Vec<BuildDependencySelection>,
    helper_accounting: source_compiler::compile_time_invocations::SourceCompletionAccounting,
}

/// The single reason the interpreter returned control to the planner.
pub enum TerminalBuildStep {
    Returned,
    NeedsWork,
    Provide,
    Prepare(crate::build_execution::host::requests::BuildDependencyPreparation),
    Query(Arc<crate::build_execution::host::bindings::BuildProductQuery>),
}

impl TerminalBuildActivation {
    /// Check the source capture that owns this activation.
    pub fn require_source_acquisition(
        &self,
        source: &package_compilation::CapturedLocalSource,
    ) -> Result<&package_compilation::PackageBuildEntries, String> {
        require_source_acquisition(self.host.original_sources.as_deref(), source)
    }

    pub fn helper_evaluation_accounting(
        &self,
    ) -> &source_compiler::compile_time_invocations::SourceCompletionAccounting {
        &self.helper_accounting
    }

    pub fn answer_query(
        &mut self,
        request: &crate::build_execution::host::bindings::BuildProductQuery,
        answer: crate::build_execution::host::bindings::BuildProductDescription,
        dependencies: &[BuildDependencySelection],
    ) -> Result<(), String> {
        if !matches!(self.state, ActivationState::Running) {
            return Err("Product query answer requires a live activation".into());
        }
        // :PoisonOnEntry
        self.state = ActivationState::Refused;
        if !dependencies.is_empty() {
            let product_dependency_count = self
                .requests
                .iter()
                .filter(|issued| {
                    matches!(
                        issued.request(),
                        package_compilation::build_declarations::BuildRequest::Dependency {
                            purpose:
                                package_compilation::build_declarations::DependencyPurpose::Product,
                            ..
                        }
                    )
                })
                .count();
            validate_query_dependency_ordinals(dependencies, product_dependency_count)?;
        }
        if request.operation.requires_named_source() {
            let current = self.project_declaration()?;
            let key = project::named_identity(&current)
                .ok_or("Product query requires a named product")?;
            if self
                .described_product
                .as_ref()
                .is_some_and(|issued| issued != &key)
            {
                return Err(
                    "Build changed the product that issued an earlier declaration description"
                        .into(),
                );
            }
            self.described_product = Some(key);
        }
        self.host.bindings.answer_query(request, answer)?;
        self.demanded_sources.extend_from_slice(dependencies);
        self.state = ActivationState::Running;
        Ok(())
    }

    /// A paused declaration query reads the product currently stored in this activation's plan.
    pub fn project_declaration(
        &self,
    ) -> Result<package_compilation::build_declarations::BuildDeclaration, String> {
        let current = project::destination(
            &self.instance,
            &self.host.machine,
            terminal_interpreter::TerminalObservationRoot::ArgumentAtHostCall(0),
            &self.requests,
            &self.host.requests,
        )
        .map_err(|reason| {
            format!("Product declaration query requires a named package or application: {reason}")
        })?;
        current
            .as_ref()
            .and_then(project::Destination::project)
            .cloned()
            .ok_or_else(|| "Build query requires a selected named Product".into())
    }

    pub fn requests(&self) -> &[IssuedBuildRequest] {
        &self.requests
    }

    pub fn view(&self) -> terminal_codec::TerminalExecutionView<'_> {
        self.host.produced.view()
    }

    pub fn install_provider(&mut self) -> Result<(), String> {
        if !matches!(self.state, ActivationState::Running) {
            return Err("Build provider installation requires a live readiness pause".into());
        }
        // :PoisonOnEntry
        self.state = ActivationState::Refused;
        let request = self
            .host
            .bindings
            .awaiting_provider()?
            .ok_or("Build has no provider readiness pause")?;
        let provider = self
            .ready_providers
            .iter()
            .find(|(selected, _)| selected == &request)
            .map(|(_, provider)| provider)
            .ok_or("Build provider wait has no checked implementation")?;
        if !self.host.bindings.has_installed_backing(provider)? {
            let profile = self.host.execution_profile.ok_or(
                "internal compiler error: Build provider installation has no execution profile",
            )?;
            let bindings = provider_installation::prepare(
                self.host.produced.view(),
                &request,
                provider,
                profile,
                &self.host.account,
                &mut self.helper_accounting,
            )?;
            for binding in bindings {
                self.instance.bind_component(binding)?;
            }
        }
        self.host.bindings.provider_installed(provider)?;
        self.state = ActivationState::Running;
        Ok(())
    }

    /// Answers the pause of `Build::prepare_dependency`: the coordinator
    /// acquired the awaited registration, ran its Build and prepared it as
    /// `selected`. The parked call completes on the next `advance`.
    pub fn dependency_prepared(
        &mut self,
        selected: BuildDependencySelection,
        inputs: [u8; 32],
        child_build_source: Option<[u8; 32]>,
        handoff: Option<[u8; 32]>,
    ) -> Result<(), String> {
        if !matches!(self.state, ActivationState::Running) {
            return Err("Build dependency preparation requires a live readiness pause".into());
        }
        // :PoisonOnEntry
        self.state = ActivationState::Refused;
        let awaited = self
            .host
            .requests
            .awaiting_preparation()?
            .ok_or("Build has no dependency preparation pause")?;
        if selected.purpose != awaited.purpose
            || selected.request_ordinal != awaited.request_ordinal
        {
            return Err(
                "prepared dependency differs from the registration the Build waits for".into(),
            );
        }
        self.host.requests.dependency_prepared()?;
        self.preparations.prepared(
            match selected.purpose {
                package_compilation::build_declarations::DependencyPurpose::Product => {
                    source_provenance::DependencyScope::Product
                }
                package_compilation::build_declarations::DependencyPurpose::Build => {
                    source_provenance::DependencyScope::Build
                }
            },
            selected.request_ordinal,
            selected.package,
            inputs,
            child_build_source,
            handoff,
        );
        if !self.demanded_sources.contains(&selected) {
            self.demanded_sources.push(selected);
        }
        self.state = ActivationState::Running;
        Ok(())
    }

    pub fn advance(&mut self, additional_work: u64) -> Result<TerminalBuildStep, String> {
        self.advance_diagnostic(additional_work)
            .map_err(|error| error.message)
    }

    /// Preserve a host refusal's authored call in the executing Build.
    pub fn advance_diagnostic(
        &mut self,
        additional_work: u64,
    ) -> Result<TerminalBuildStep, Box<diagnostics::Diagnostic>> {
        fn refusal(reason: impl Into<String>) -> Box<diagnostics::Diagnostic> {
            Box::new(
                diagnostics::Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid),
            )
        }

        match self.state {
            ActivationState::Returned => {
                return Err(refusal("Build activation has already returned"));
            }
            ActivationState::Refused => return Err(refusal("Build activation has already failed")),
            ActivationState::Running => {}
        }
        // :PoisonOnEntry
        self.state = ActivationState::Refused;
        self.work
            .replenish(additional_work)
            .map_err(|error| refusal(describe(error)))?;
        let status = self
            .instance
            .invoke(&mut self.work)
            .map_err(|error| Box::new(self.guest_diagnostic(error)))?;
        self.requests
            .extend(self.host.requests.drain_requests().map_err(refusal)?);
        let step = match status {
            TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit) => {
                TerminalBuildStep::Returned
            }
            TerminalExecutionStatus::SponsorExhausted(_) => TerminalBuildStep::NeedsWork,
            TerminalExecutionStatus::AwaitingEffect(_) => match (
                self.host.bindings.awaiting_provider().map_err(refusal)?,
                self.host.requests.awaiting_preparation().map_err(refusal)?,
            ) {
                (Some(_), None) => TerminalBuildStep::Provide,
                (None, Some(dependency)) => TerminalBuildStep::Prepare(dependency),
                (None, None) => {
                    return Err(refusal(
                        "internal compiler error: Build paused without a pending provider or dependency request",
                    ));
                }
                (Some(_), Some(_)) => {
                    return Err(refusal(
                        "one Build effect requested both a provider and a dependency",
                    ));
                }
            },
            TerminalExecutionStatus::HostComputationPending(_) => {
                let query = self
                    .host
                    .bindings
                    .awaiting_query()
                    .map_err(refusal)?
                    .ok_or_else(|| {
                        refusal(
                            "internal compiler error: Build paused without a pending Product query",
                        )
                    })?;
                TerminalBuildStep::Query(query)
            }
            other @ TerminalExecutionStatus::Complete(_)
            | other @ TerminalExecutionStatus::Crashed(_)
            | other @ TerminalExecutionStatus::ExternalCompletion(_) => {
                return Err(refusal(format!("Build did not return normally: {other:?}")));
            }
        };
        self.state = match &step {
            TerminalBuildStep::Returned => ActivationState::Returned,
            TerminalBuildStep::NeedsWork
            | TerminalBuildStep::Provide
            | TerminalBuildStep::Prepare(_)
            | TerminalBuildStep::Query(_) => ActivationState::Running,
        };
        Ok(step)
    }

    /// Dynamic Product queries run inside a prelude wrapper. Resolve names at
    /// the call that entered it, keeping the pending effect's identity intact.
    pub(crate) fn query_caller(&self) -> Option<source_text::SourceSpan> {
        self.instance
            .caller_sites()
            .next()
            .and_then(|(machine, site)| self.host.accepted.call_site_span(machine, site))
    }

    fn guest_diagnostic(
        &self,
        error: terminal_interpreter::TerminalInstanceError,
    ) -> diagnostics::Diagnostic {
        use terminal_interpreter::{TerminalInstanceError, TerminalInterpretError};
        let site = match &error {
            TerminalInstanceError::Synchronization(failure) => {
                Some((failure.machine, failure.operation, failure.to_string()))
            }
            TerminalInstanceError::Execution(TerminalInterpretError::ExecutionSite {
                machine,
                cause,
                ..
            }) => match cause.as_ref() {
                TerminalInterpretError::EffectRejected {
                    operation,
                    rejection,
                } => Some((*machine, *operation, rejection.reason.clone())),
                TerminalInterpretError::UnsuppliedErasedEntryInputs { .. }
                | TerminalInterpretError::ZeroInitializedArgumentInvalid { .. }
                | TerminalInterpretError::StructuralContentsArgumentInvalid { .. }
                | TerminalInterpretError::StructuralContentsResultInvalid { .. }
                | TerminalInterpretError::UnboundExternalCompletions { .. }
                | TerminalInterpretError::ExternalCompletion(_)
                | TerminalInterpretError::ExternalCompletionProviderReturned { .. }
                | TerminalInterpretError::NoNormalInvocationReturned { .. }
                | TerminalInterpretError::ScalarEntryQualificationUnsupported
                | TerminalInterpretError::HostAddressMixed
                | TerminalInterpretError::UnsupportedCapability(_)
                | TerminalInterpretError::UnsupportedSemanticVariant(_)
                | TerminalInterpretError::ScalarDescriptorNotRetained { .. }
                | TerminalInterpretError::ResidentStorage(_)
                | TerminalInterpretError::AffineFrontierMismatch
                | TerminalInterpretError::StructuralReturnAffineFrontierMismatch { .. }
                | TerminalInterpretError::UnsettledReturnFrontier { .. }
                | TerminalInterpretError::StructuralReturnClaimsMismatch { .. }
                | TerminalInterpretError::AffineProjectionNotRepresentable { .. }
                | TerminalInterpretError::AccessViewInputsRequireCustody
                | TerminalInterpretError::AccessReference(_)
                | TerminalInterpretError::AccessViewInputEstablishmentDuplicate { .. }
                | TerminalInterpretError::AccessViewInputEstablishmentUnexpected { .. }
                | TerminalInterpretError::AccessViewInputEstablishmentAliasing(_)
                | TerminalInterpretError::AccessViewReferent(_)
                | TerminalInterpretError::AccessViewInput(_)
                | TerminalInterpretError::ArgumentCount { .. }
                | TerminalInterpretError::ArgumentType { .. }
                | TerminalInterpretError::ArgumentIntegerOutsideType { .. }
                | TerminalInterpretError::StructuralArgumentCount { .. }
                | TerminalInterpretError::StructuralArgumentType { .. }
                | TerminalInterpretError::StructuralQualificationsNonCanonical
                | TerminalInterpretError::StructuralCallResultContract { .. }
                | TerminalInterpretError::StructuralArgumentPreparation { .. }
                | TerminalInterpretError::StructuralStorePreparation { .. }
                | TerminalInterpretError::ReferenceFormation { .. }
                | TerminalInterpretError::StructuralQualificationMissing(_)
                | TerminalInterpretError::StructuralArgumentAliasing(_)
                | TerminalInterpretError::StructuralPrimitiveValueCount { .. }
                | TerminalInterpretError::StructuralPrimitiveValueInvalid { .. }
                | TerminalInterpretError::StructuralPrimitiveValueType { .. }
                | TerminalInterpretError::StructuralPrimitiveStorageMissing(_)
                | TerminalInterpretError::StructuralIdentityExhausted
                | TerminalInterpretError::StructuralScalarFieldMissing { .. }
                | TerminalInterpretError::StructuralScalarFieldArgumentInvalid { .. }
                | TerminalInterpretError::StructuralBooleanFieldArgumentInvalid { .. }
                | TerminalInterpretError::StructuralBooleanFieldMissing { .. }
                | TerminalInterpretError::BoundaryQualificationMissing { .. }
                | TerminalInterpretError::ClaimTransferMismatch
                | TerminalInterpretError::OwnedValueCustodyMismatch { .. }
                | TerminalInterpretError::ContentTransformationMismatch(_)
                | TerminalInterpretError::ResourceProfile { .. }
                | TerminalInterpretError::ValueImage(_)
                | TerminalInterpretError::ValueImageGeometry(_)
                | TerminalInterpretError::CompletionReceiptMismatch
                | TerminalInterpretError::ProviderInstallationIdentityMismatch
                | TerminalInterpretError::FoldedConstantClosure(_)
                | TerminalInterpretError::InstallationServiceReach(_)
                | TerminalInterpretError::EntryResultObservation(_)
                | TerminalInterpretError::UnclosedScalarApplication(_)
                | TerminalInterpretError::ScalarApplicationEvaluation(_)
                | TerminalInterpretError::UnclosedArrayExtent(_)
                | TerminalInterpretError::TargetContextIdentityMismatch
                | TerminalInterpretError::TargetLayoutSelectionIdentityMismatch
                | TerminalInterpretError::TargetLayoutSelectionMissing(_)
                | TerminalInterpretError::TargetLayoutSelection(_)
                | TerminalInterpretError::TerminalEntry(_)
                | TerminalInterpretError::RuntimeSupplySelectionRejected { .. }
                | TerminalInterpretError::ProviderInstallationMissing(_)
                | TerminalInterpretError::VerifiedEntryMachineMissing
                | TerminalInterpretError::VerifiedCallTargetMissing(_)
                | TerminalInterpretError::VerifiedBoundaryMachineMissing(_)
                | TerminalInterpretError::VerifiedBlockMissing
                | TerminalInterpretError::VerifiedOperationMalformed { .. }
                | TerminalInterpretError::ScalarObligationViolated { .. }
                | TerminalInterpretError::VerifiedOperationContractInvalid { .. }
                | TerminalInterpretError::ExecutionSite { .. }
                | TerminalInterpretError::StructuralReplacement { .. }
                | TerminalInterpretError::VerifiedStructuralPlaceMissing(_)
                | TerminalInterpretError::VerifiedValueMissing(_)
                | TerminalInterpretError::BoundaryCrashNotPermitted { .. }
                | TerminalInterpretError::Crash(_)
                | TerminalInterpretError::Work(_)
                | TerminalInterpretError::Storage(_)
                | TerminalInterpretError::StorageAllocationFailed { .. } => None,
            },
            TerminalInstanceError::Closed
            | TerminalInstanceError::Discarded
            | TerminalInstanceError::UnboundImports { .. }
            | TerminalInstanceError::UnboundExternalCompletions { .. }
            | TerminalInstanceError::Execution(_) => None,
        };
        if let Some((machine, operation, message)) = site {
            let mut diagnostic = diagnostics::Diagnostic::error(message)
                .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid);
            let accepted = &self.host.accepted;
            if let Some(files) = self.host.source_map.as_ref() {
                // Build services run in toolchain helpers. Walk the actual callers
                // so repeated uses of one helper still point at the call that ran.
                use terminal_psi::CallSite;
                diagnostic.source_span = std::iter::once((machine, CallSite::Operation(operation)))
                    .chain(self.instance.caller_sites())
                    .find_map(|(machine, site)| {
                        let span = accepted.call_site_span(machine, site)?;
                        let file = files.file_at(span)?;
                        (!file.origin.is_toolchain()).then_some(span)
                    });
                package_compilation::attribute_diagnostics(
                    std::slice::from_mut(&mut diagnostic),
                    files,
                    None,
                );
            }
            return diagnostic;
        }
        diagnostics::Diagnostic::error(describe(error))
            .with_refusal_kind(diagnostics::BuildRefusalKind::BuildEvaluationInvalid)
    }

    pub fn complete(mut self) -> Result<ReturnedBuild, String> {
        if !matches!(self.state, ActivationState::Returned) {
            return Err("Build completion requires its normal interpreter return".into());
        }
        let (settings, optimization_report) = self
            .host
            .machine
            .extract_settings(&self.host.accepted, &self.instance)?;
        let destination = project::destination(
            &self.instance,
            &self.host.machine,
            terminal_interpreter::TerminalObservationRoot::ReturnedArgument(0),
            &self.requests,
            &self.host.requests,
        )?;
        let successor_directory = project::successor_directory(
            &self.instance,
            &self.host.machine,
            &self.host.filesystem,
        )?;
        let successor_directories = project::successor_directories(
            &self.instance,
            &self.host.machine,
            &self.host.filesystem,
        )?;
        if !successor_directories.is_empty()
            && !matches!(destination, Some(project::Destination::Successor(_)))
        {
            return Err("runtime directory handoff requires an interpreted Build product".into());
        }
        if successor_directory.is_some()
            && !matches!(destination, Some(project::Destination::Successor(_)))
        {
            return Err("package_root requires an interpreted Build product".into());
        }
        if self.host.default_source {
            if destination.is_some() || !self.requests.is_empty() {
                return Err("default Build changed the product supplied by its invoker".into());
            }
        } else if destination.is_none() {
            return Err("Build returned no project role".into());
        }
        if let Some(issued) = &self.described_product {
            let returned = destination
                .as_ref()
                .and_then(project::Destination::project)
                .and_then(project::named_identity);
            if returned.as_ref() != Some(issued) {
                return Err("returned Build product differs from the product that issued a declaration description".into());
            }
        }
        self.instance.close().map_err(describe)?;
        drop(self.instance);
        let mut root_bindings = Vec::new();
        let mut product_selections = Vec::new();
        let mut enabled_unsafe_atoms = language_core::core_vocabulary::UnsafeAtomSet::new();
        let mut exclusions = Vec::new();
        let mut native_bindings = Vec::new();
        let mut native_exports = Vec::new();
        for selection in self.host.bindings.take_executed()? {
            match selection {
                ExecutedBuildSelection::EnableUnsafe(atom) => {
                    enabled_unsafe_atoms.insert(atom);
                }
                ExecutedBuildSelection::Entry(binding) => root_bindings.push(binding),
                ExecutedBuildSelection::Exclusion(selection) => exclusions.push(selection),
                ExecutedBuildSelection::Native(selection) => native_bindings.push(selection),
                ExecutedBuildSelection::NativeExport(selection) => native_exports.push(selection),
                ExecutedBuildSelection::Declaration(selection) => {
                    product_selections.push(selection)
                }
            }
        }
        let declared_product_selections = self.host.bindings.declared();
        Ok(ReturnedBuild {
            preparations: self.preparations,
            helper_accounting: self.helper_accounting,
            account: self.host.account.clone(),
            original_sources: self.host.original_sources.clone(),
            identity: self.host.produced.view().custody_identity(),
            destination,
            successor_directory,
            successor_directories,
            source_join: self.host.default_sources.clone(),
            requests: self.requests,
            validation_requests: self.host.requests.validation_requests()?,
            validation_subjects: Vec::new(),
            demanded_sources: self.demanded_sources,
            settings,
            optimization_report,
            root_bindings,
            product_selections,
            native_bindings,
            native_exports,
            native_formations: self.host.bindings.native_formations(),
            exclusions,
            enabled_unsafe_atoms,
            declared_product_selections,
            output: self.host.requests.take_output()?,
            filesystem: self.host.filesystem.take_effects()?,
        })
    }
}

fn validate_query_dependency_ordinals(
    dependencies: &[BuildDependencySelection],
    product_dependency_count: usize,
) -> Result<(), String> {
    for selected in dependencies {
        if selected.purpose != package_compilation::build_declarations::DependencyPurpose::Product
            || selected.request_ordinal >= product_dependency_count
        {
            return Err("Product query dependency has no issued Product request".into());
        }
    }
    Ok(())
}

fn contains_sorted<T: Ord>(slice: &[T], target: &T) -> bool {
    let Some(first) = slice.first() else {
        return false;
    };
    match first.cmp(target) {
        std::cmp::Ordering::Equal => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return false;
    }
    match slice[last_index].cmp(target) {
        std::cmp::Ordering::Equal => true,
        std::cmp::Ordering::Less => false,
        std::cmp::Ordering::Greater => {
            last_index > 1 && slice[1..last_index].binary_search(target).is_ok()
        }
    }
}

fn describe(error: impl std::fmt::Debug) -> String {
    format!("Terminal Build: {error:?}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use package_compilation::build_declarations::DependencyPurpose;
    use semantic_vocabulary::PackageKeyIdentity;

    #[test]
    fn query_dependency_ordinals_require_product_purpose_within_issued_count() {
        let pkg = PackageKeyIdentity::from_digest([3; 32]).unwrap();
        let valid = [
            BuildDependencySelection {
                purpose: DependencyPurpose::Product,
                request_ordinal: 0,
                package: pkg,
            },
            BuildDependencySelection {
                purpose: DependencyPurpose::Product,
                request_ordinal: 1,
                package: pkg,
            },
        ];
        validate_query_dependency_ordinals(&valid, 2).unwrap();
        assert!(validate_query_dependency_ordinals(&valid, 1).is_err());

        let build_purpose = [BuildDependencySelection {
            purpose: DependencyPurpose::Build,
            request_ordinal: 0,
            package: pkg,
        }];
        assert!(validate_query_dependency_ordinals(&build_purpose, 2).is_err());
    }
}
