// We execute a canonical Terminal Psi program under an explicit isolated host
// root (`HostedTerminalProgram`, `execute_installed`).
//
// `HostedTerminalProgram::prepare` checks either host producer authorization or
// contained-interpretation admission, cross-checks `RuntimeExecutionProvisions`,
// target selection, and provider proposals, and admits target layouts and host
// boundary selections. `execute_installed_with_analysis` then establishes
// entry inputs, instantiates the program, binds host imports and child
// components, seals the instance inside `serial::Invocation`, and steps it in
// bounded `quantum` slices until completion or work-budget exhaustion.

// Scope boundary: no host capability is inferred from provider names, reach
// declarations, or artifact possession. Containing-domain exit, filesystem
// access, package-owned native services, and native provider workers all
// require explicit delegation on `TerminalRuntimeRequest`. Untrusted guests
// under `TerminalRuntimeContainment` are further confined by `require_containable`
// to no native providers/services, only standard-stream or mapped filesystems,
// and mandatory output limits. Guest storage never escapes and no placed host
// loans are admitted.

mod components;
mod entry;
#[path = "host_imports/host_imports.rs"]
mod host_imports;
mod serial;
pub use entry::{EstablishedEntry, establish as establish_host_entry, establish_private_entry_ram};
pub use host_imports::HostContext;

pub use host_imports::clock::{TerminalClockEnvironment, TerminalClockSnapshot};
pub use host_imports::compiler_invocation::{
    CompilerChiInput, CompilerChiOrigin, CompilerDiagnosticRecord, CompilerDiagnosticSeverity,
    CompilerInMemoryChiExpr, CompilerInMemoryChiExprNode, CompilerInMemoryChiMachine,
    CompilerInMemoryChiModule, CompilerInMemoryChiOverflowPolicy, CompilerInMemoryChiScalarType,
    CompilerInMemoryChiSecrecy, CompilerInMemoryChiStmt, CompilerInMemoryChiStmtNode,
    CompilerInMemoryChiType, CompilerInvocationHost, CompilerInvocationOutcome,
    CompilerProviderOutcome, CompilerStatusCode, CompilerTargetArchitecture,
    CompilerTargetEnvironment, CompilerTargetOperatingSystem, TerminalCompilerInvocationDelegation,
};
pub use host_imports::program_launch::{
    DEFAULT_RUNTIME_PROGRAM_TIMEOUT_MS, MAX_RUNTIME_PROGRAM_TIMEOUT_MS, RuntimeProgramGrant,
    RuntimeProgramLaunchTable, TerminalProgramLaunchDelegation,
};
pub use host_imports::provider_loader::{
    LoadedHostProvider, ProviderInvokeError, ProviderLoadHostError, ProviderLoadHostRequest,
    ProviderLoaderHost, ProviderOperationContract, ProviderRetirementReport,
    ProviderStructuralParameter, RuntimeCallableByteSliceArgument,
    TerminalProviderLoaderDelegation, invoke_verified_psi_export,
    invoke_verified_psi_scalar_export, native_provider_realization_identity,
};

#[derive(Clone, Copy, Default)]
pub enum TerminalDomainExitDelegation {
    #[default]
    Unprovided,
    IsolatedContainingDomain,
}

#[derive(Clone, Default)]
pub enum TerminalFilesystemDelegation {
    #[default]
    Unprovided,
    /// Only the sponsor's standard streams exist. A Linux descriptor call on any
    /// other number has the same EBADF result as in the bounded native child.
    StandardStreamsOnly,
    /// The host namespace as this process sees it, working directory included.
    HostNamespace,
    /// The host namespace with relative paths resolved beneath this directory
    /// rather than the process's working directory, so a harness can give each
    /// execution its own scratch directory. Kernel calls resolve against an
    /// open descriptor for it, and the native sponsor starts in it.
    HostDirectory(std::sync::Arc<std::path::Path>),
    /// Live directories issued for this Product under guest-visible paths.
    Mapped(platform_custody::directory_mappings::DirectoryMappings),
    /// A private in-memory namespace created empty for this execution, which
    /// a test runner supplies in place of the host's
    /// (wiki/spec/build/testing.md#group-configuration-and-authority). The
    /// guest's kernel filesystem calls reach only this state; nothing falls
    /// back to the host.
    Private {
        initial_files: InitialFiles,
        output_paths: std::sync::Arc<[std::sync::Arc<[u8]>]>,
        capture_bytes: usize,
    },
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub enum TerminalNativeServiceDelegation {
    #[default]
    Unprovided,
    MatchingHost,
}

use published_runtime_input::RuntimeExecutionProvisions as TerminalRuntimeProvisions;
use terminal_interpreter::{
    TerminalArtifactInterpretError, TerminalBindingRejection, TerminalExecutionStatus,
    TerminalInstanceError, TerminalInterpretError, TerminalProcessExitAdmission, TerminalProgram,
    TerminalRuntimeSupplies, TerminalRuntimeSupplyRequest,
};

/// Maximum bytes the sponsor will retain for one invocation and its components.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TerminalOutputLimits {
    pub stdout_bytes: usize,
    pub stderr_bytes: usize,
    pub combined_bytes: usize,
}

/// Run a guest the host admitted without producer trust
/// (`psi_authorization::admit_contained_interpretation`). Its storage is
/// charged to `account`, only adapters that serve contained execution bind,
/// and the request may grant no native provider, native services, filesystem
/// delegation or components. Output needs `output_limits`.
#[derive(Clone, Copy)]
pub struct TerminalRuntimeContainment<'program> {
    pub artifact: &'program psi_authorization::ContainedTerminalArtifact,
    pub account: &'program build_model::accounting::EvaluationInvocationAccount,
}

/// Host capabilities for execution of a canonical Terminal program.
///
/// ```compile_fail
/// fn inject(request: &mut terminal_runtime::TerminalRuntimeRequest<'_>) {
///     request.native_image = Some(([1u8; 32], vec![(1_u32, 0x1000_u64)]));
/// }
/// ```
pub struct TerminalRuntimeRequest<'program> {
    pub entry: Option<&'program psi_publication_records::CheckedProgramEntryTerminalReceipt>, // Optional retained entry from the Build companion.
    pub native_provider: Option<native_provider_runtime::NativeProviderCommand>, // Optional isolated native sponsor worker command.
    pub native_services: TerminalNativeServiceDelegation,
    pub filesystem: TerminalFilesystemDelegation,
    pub x86_flags: Option<terminal_interpreter::TerminalX86FlagsEnvironment>,
    pub cpu_features: Option<target::CpuFeatureSet>,
    pub memory_ordering: Option<terminal_interpreter::TerminalMemoryOrderingEnvironment>,
    pub artifact: &'program terminal_codec::CanonicalTerminalArtifact,
    pub target: Option<&'program str>, // Exact deployment tag admitted by this invocation.
    pub provisions: Option<&'program TerminalRuntimeProvisions>,
    pub provider_proposal:
        Option<&'program target_provider_admission::TerminalTargetProviderProposal>, // Checked candidate selection from the Build companion.
    pub work_budget: u64,
    pub domain_exit: TerminalDomainExitDelegation,
    pub output_limits: Option<TerminalOutputLimits>,
    pub standard_input: Option<TerminalStandardInput<'program>>, // Explicit finite replay stream; `None` supplies no stdin capability.
    pub clock: Option<TerminalClockEnvironment>,
    pub program_launch: TerminalProgramLaunchDelegation,
    pub compiler_invocation: TerminalCompilerInvocationDelegation<'program>,
    pub provider_loader: TerminalProviderLoaderDelegation,
    pub guest_arguments: Vec<std::sync::Arc<str>>,
    /// `None` runs an artifact this host trusts; see [`TerminalRuntimeContainment`].
    pub containment: Option<TerminalRuntimeContainment<'program>>,
}

/// Concrete standard-input stream supplied to an interpreted run without trait-object boxing.
pub enum TerminalStandardInput<'program> {
    Stdin(std::io::Stdin),
    File(std::fs::File),
    Slice(std::io::Cursor<&'program [u8]>),
    Owned(std::io::Cursor<Vec<u8>>),
}

impl std::io::Read for TerminalStandardInput<'_> {
    fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
        match self {
            Self::Stdin(stdin) => stdin.read(buffer),
            Self::File(file) => file.read(buffer),
            Self::Slice(cursor) => cursor.read(buffer),
            Self::Owned(cursor) => cursor.read(buffer),
        }
    }
}

/// Initial private-filesystem contents paired as `(relative_path, bytes)`.
pub type InitialFiles = Box<[(Vec<u8>, std::sync::Arc<[u8]>)]>;

/// Captured private-filesystem outputs sorted ascending by path bytes (last write wins).
pub type ObservedFiles = Vec<(Vec<u8>, Option<Vec<u8>>)>;

pub struct TerminalRuntimeObservation {
    /// Pre-invocation projection and installed dispatch facts, in lockstep.
    pub synchronization_dispatch: std::sync::Arc<str>,
    pub files: ObservedFiles,
    pub status: TerminalExecutionStatus,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub private_entry_ram: Vec<(u32, Vec<u8>)>,
    pub effects: Vec<terminal_interpreter::TerminalEffect>,
    pub work_usage: terminal_work::WorkUsage, // Logical work consumed, including independently executing children.
    pub work_suspensions: u64,                // Work pauses resumed by this sponsor.
    pub component_suspensions: u64, // Pauses where a producing child still owned its invocation.
}

#[derive(Debug)]
pub enum TerminalRuntimeError {
    MissingProvision {
        capability: &'static str,
        reason: std::sync::Arc<str>,
    },
    InvalidProvision(&'static str),
    UnsupportedSynchronization {
        machine: u64,
        tag: u8,
        fact: u8,
    },
    NativeArtifactInspection(std::sync::Arc<str>),
    PrivateFilesystemSetup(std::io::Error),
    FileObservation(std::io::Error),
    Artifact(TerminalArtifactInterpretError),
    Requirements(TerminalInterpretError),
    Binding(TerminalBindingRejection),
    ComponentBinding(std::sync::Arc<str>),
    Execution(TerminalInstanceError),
}

const NATIVE_PROVIDER_RETIREMENT: &str = "native-provider-retirement";

impl TerminalRuntimeError {
    pub fn comparison_unavailable(&self) -> bool {
        let interpretation = match self {
            Self::MissingProvision { .. } => return true,
            Self::Requirements(error)
            | Self::Artifact(TerminalArtifactInterpretError::Execution(error))
            | Self::Execution(TerminalInstanceError::Execution(error)) => error,
            Self::InvalidProvision(_)
            | Self::UnsupportedSynchronization { .. }
            | Self::NativeArtifactInspection(_)
            | Self::PrivateFilesystemSetup(_)
            | Self::FileObservation(_)
            | Self::Artifact(_)
            | Self::Binding(_)
            | Self::ComponentBinding(_)
            | Self::Execution(_) => return false,
        };
        matches!(
            interpretation,
            TerminalInterpretError::UnsupportedCapability(_)
                | TerminalInterpretError::UnsupportedSemanticVariant(_)
                | TerminalInterpretError::ScalarEntryQualificationUnsupported
                | TerminalInterpretError::AffineProjectionNotRepresentable { .. }
        )
    }

    pub fn sponsor_exhaustion(&self) -> Option<&str> {
        match self {
            Self::Execution(error) => error.sponsor_exhaustion(),
            Self::MissingProvision { .. }
            | Self::InvalidProvision(_)
            | Self::UnsupportedSynchronization { .. }
            | Self::NativeArtifactInspection(_)
            | Self::PrivateFilesystemSetup(_)
            | Self::FileObservation(_)
            | Self::Artifact(_)
            | Self::Requirements(_)
            | Self::Binding(_)
            | Self::ComponentBinding(_) => None,
        }
    }

    pub fn unavailable_before_guest_effects(&self) -> bool {
        match self {
            Self::Execution(_) => false,
            Self::MissingProvision { capability, .. }
                if *capability == NATIVE_PROVIDER_RETIREMENT =>
            {
                false
            }
            Self::MissingProvision { .. }
            | Self::InvalidProvision(_)
            | Self::UnsupportedSynchronization { .. }
            | Self::NativeArtifactInspection(_)
            | Self::PrivateFilesystemSetup(_)
            | Self::FileObservation(_)
            | Self::Artifact(_)
            | Self::Requirements(_)
            | Self::Binding(_)
            | Self::ComponentBinding(_) => self.comparison_unavailable(),
        }
    }

    pub fn missing(capability: &'static str, reason: impl Into<std::sync::Arc<str>>) -> Self {
        Self::MissingProvision {
            capability,
            reason: reason.into(),
        }
    }
}

impl std::fmt::Display for TerminalRuntimeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MissingProvision { capability, reason } => {
                write!(formatter, "{capability}: {reason}")
            }
            Self::InvalidProvision(reason) => formatter.write_str(reason),
            Self::UnsupportedSynchronization { machine, tag, fact } => write!(
                formatter,
                "Psi synchronization admission refused machine {machine}, tag {tag}, fact {fact}"
            ),
            Self::PrivateFilesystemSetup(error) => {
                write!(formatter, "cannot prepare private files: {error}")
            }
            Self::FileObservation(error) => {
                write!(formatter, "cannot observe declared files: {error}")
            }
            Self::NativeArtifactInspection(reason) => {
                write!(formatter, "native artifact inspection failed: {reason}")
            }
            Self::Artifact(error) => std::fmt::Display::fmt(error, formatter),
            Self::Requirements(error) => std::fmt::Display::fmt(error, formatter),
            Self::Binding(error) => write!(formatter, "runtime binding rejected: {error:?}"),
            Self::ComponentBinding(error) => {
                write!(formatter, "component binding rejected: {error}")
            }
            Self::Execution(error) => write!(formatter, "runtime execution failed: {error}"),
        }
    }
}

impl std::error::Error for TerminalRuntimeError {}

/// Run an embedded program with supplies checked by its interpreter instance.
/// The installed entry and all runtime provisions are checked before guest effects.
pub fn execute_installed(
    host: HostedTerminalProgram<'_>,
    installation: TerminalRuntimeSupplies,
    quantum: std::num::NonZeroU64,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    execute_installed_mode(host, installation, quantum, ObservationMode::Capture)
}

pub(crate) enum ObservationMode {
    Capture,
    Outputs,
    Stream,
}

pub(crate) fn execute_installed_mode(
    host: HostedTerminalProgram<'_>,
    installation: TerminalRuntimeSupplies,
    quantum: std::num::NonZeroU64,
    mode: ObservationMode,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    // Public embedders may pass supplies admitted for a different request.
    // Rebuild the expected selection from this host. Only the linked code
    // observations come from the embedder, and admission rechecks them.
    if host.admit_runtime_supplies(installation.native_code_layouts())? != installation {
        return Err(TerminalRuntimeError::InvalidProvision(
            "installed Psi supplies differ from the receiving host request",
        ));
    }
    let cohort_entry = host.cohort_entry;
    let scalar_admission = host
        .request
        .provisions
        .and_then(|provisions| provisions.scalar_applications());
    let program = host
        .program()
        .with_execution_context(Some(&installation), scalar_admission);
    let request = host.into_request();
    let callable_analysis = program.callable_analysis_for_installation(Some(&installation));
    execute_installed_with_analysis(
        &program,
        cohort_entry,
        request,
        installation,
        &callable_analysis,
        quantum,
        mode,
    )
}

pub(crate) fn execute_installed_with_analysis<'program>(
    program: &TerminalProgram<'program>,
    cohort_entry: Option<semantic_vocabulary::MachineId>,
    request: TerminalRuntimeRequest<'program>,
    mut installation: TerminalRuntimeSupplies,
    callable_analysis: &terminal_interpreter::TerminalCallableAnalysis<'_, 'program>,
    quantum: std::num::NonZeroU64,
    mode: ObservationMode,
) -> Result<TerminalRuntimeObservation, TerminalRuntimeError> {
    let stream_to_host_stdio = matches!(mode, ObservationMode::Stream);
    let component_products = request
        .provisions
        .map(|provisions| provisions.root_components())
        .transpose()
        .map_err(TerminalRuntimeError::InvalidProvision)?
        .unwrap_or_default();
    for component in &component_products {
        installation = installation
            .with_component_provider(component.selection())
            .map_err(TerminalRuntimeError::Requirements)?;
    }

    let installed_entry = program
        .entry_installed(&installation)
        .map_err(TerminalRuntimeError::Requirements)?;
    if let Some(selected) = cohort_entry {
        if installed_entry.machine != selected {
            return Err(TerminalRuntimeError::InvalidProvision(
                "installed cohort entry disagrees with the selected test entry",
            ));
        }
    } else if request
        .provisions
        .is_some_and(|provisions| provisions.entry() != installed_entry.machine)
    {
        return Err(TerminalRuntimeError::InvalidProvision(
            "runtime provisions name another installed executable entry",
        ));
    }
    // Synchronization checks the whole image. Even a standalone entry can
    // retain an exit in an unused provider. Resolve every site before asking
    // this invocation's isolated domain to admit the public requirements.
    installation.require_all_exit_sites();
    let scalar_admission = request
        .provisions
        .and_then(|provisions| provisions.scalar_applications());
    let requirements = program
        .execution_requirements(terminal_interpreter::TerminalExecutionRequirementsRequest {
            installation: Some(&installation),
            private_entry_ram: request
                .provisions
                .map(|provisions| provisions.private_entry_ram())
                .unwrap_or_default(),
            scalars: scalar_admission,
            callable_analysis: Some(callable_analysis),
            import_paths: None,
        })
        .map_err(TerminalRuntimeError::Requirements)?;
    if !requirements.missing_providers.is_empty() {
        return Err(TerminalRuntimeError::missing(
            "runtime-provider-installation",
            format!(
                "uninstalled exact provider slots {:?}",
                requirements.missing_providers
            ),
        ));
    }
    if !requirements.external_completions.is_empty()
        && matches!(
            request.domain_exit,
            TerminalDomainExitDelegation::Unprovided
        )
    {
        return Err(TerminalRuntimeError::missing(
            "process-exit-domain-delegation",
            "the host has not delegated exit of this isolated containing domain",
        ));
    }
    let arrival = establish_host_entry(
        program,
        &installation,
        request.provisions,
        &request.guest_arguments,
        request.containment.map(|containment| containment.account),
    )?;
    let inputs = arrival.inputs();
    let mut instance = program
        .instantiate_with_callable_analysis(
            terminal_interpreter::TerminalInstantiation {
                scalar_arguments: &[],
                structural_inputs: inputs,
                installation: Some(&installation),
                scalar_admission,
                account: request.containment.map(|containment| containment.account),
                ..Default::default()
            },
            callable_analysis,
        )
        .map_err(TerminalRuntimeError::Artifact)?;
    drop(arrival);
    if matches!(mode, ObservationMode::Stream | ObservationMode::Outputs) {
        instance.stop_recording_effects();
    }
    let target_profile = request
        .target
        .and_then(|name| target::TargetProfile::from_canonical_target_name(name).ok());
    let host = HostContext::new(
        request.standard_input,
        request.clock,
        request.native_provider,
        request.native_services,
        request.filesystem,
    )?
    .with_output_limits(request.output_limits)
    .with_program_launch(request.program_launch)
    .with_compiler_invocation(request.compiler_invocation)
    .with_provider_loader(request.provider_loader)
    .with_target_profile(target_profile)
    .with_guest_arguments(request.guest_arguments)
    .with_stream_to_host_stdio(stream_to_host_stdio)
    .with_allocation_account(request.containment.map(|containment| containment.account));
    let imports: std::borrow::Cow<'_, [semantic_vocabulary::BoundaryMachineId]> =
        if component_products.is_empty() {
            std::borrow::Cow::Borrowed(&requirements.imports)
        } else {
            let mut component_slots = component_products
                .iter()
                .map(|component| component.selection().receiving_boundary())
                .collect::<Vec<_>>();
            if component_slots.len() > 1
                && !component_slots.windows(2).all(|pair| pair[0] < pair[1])
            {
                if !component_slots.is_sorted() {
                    component_slots.sort_unstable();
                }
                component_slots.dedup();
            }
            let mut filtered = Vec::with_capacity(requirements.imports.len());
            if requirements.imports.is_sorted() {
                let mut slot_index = 0usize;
                for &boundary in &requirements.imports {
                    while slot_index < component_slots.len()
                        && component_slots[slot_index] < boundary
                    {
                        slot_index += 1;
                    }
                    if component_slots.get(slot_index) != Some(&boundary) {
                        filtered.push(boundary);
                    }
                }
            } else {
                let bounds = component_slots.first().copied().map(|first| {
                    let last_index = component_slots.len() - 1;
                    (first, last_index, component_slots[last_index])
                });
                for &boundary in &requirements.imports {
                    let present = bounds.is_some_and(|(first, last_index, last)| {
                        if boundary < first || boundary > last {
                            false
                        } else if boundary == first || boundary == last {
                            true
                        } else if last_index <= 1 {
                            false
                        } else {
                            component_slots[1..last_index]
                                .binary_search(&boundary)
                                .is_ok()
                        }
                    });
                    if !present {
                        filtered.push(boundary);
                    }
                }
            }
            std::borrow::Cow::Owned(filtered)
        };
    let adapters = host_imports::bind(
        program,
        &mut instance,
        request
            .provisions
            .map(|provisions| provisions.host_provisions()),
        &imports,
        &host,
    )?;
    for component in component_products {
        let provisions = request
            .provisions
            .ok_or(TerminalRuntimeError::InvalidProvision(
                "component has no receiving runtime provisions",
            ))?;
        let binding = host.prepare_component(
            component,
            provisions,
            request.x86_flags,
            request.cpu_features,
            request.memory_ordering,
        )?;
        instance
            .bind_component(binding)
            .map_err(|reason| TerminalRuntimeError::ComponentBinding(reason.into()))?;
    }
    for demand in &requirements.external_completions {
        let admission = TerminalProcessExitAdmission::admit_isolated_simulated_domain(
            &instance,
            demand.boundary,
        )
        .map_err(TerminalRuntimeError::Binding)?;
        instance
            .bind_external_completion(demand.boundary, admission)
            .map_err(TerminalRuntimeError::Binding)?;
    }
    // Consume the instance after the final binding. Only the checked owner
    // can start it or resume it on a later sponsor quantum.
    let mut invocation =
        serial::Invocation::prepare(instance, request.artifact, cohort_entry, &adapters)?;
    let first_quantum = request.work_budget.min(quantum.get());
    let mut remaining = request.work_budget - first_quantum;
    let mut work = terminal_work::WorkMeter::with_budget(first_quantum);
    let mut work_suspensions = 0u64;
    let mut component_suspensions = 0u64;
    let status = loop {
        let status = invocation
            .invoke(&mut work)
            .map_err(TerminalRuntimeError::Execution)?;
        if !matches!(status, TerminalExecutionStatus::SponsorExhausted(_)) || remaining == 0 {
            break status;
        }
        work_suspensions += 1;
        component_suspensions +=
            u64::from(invocation.instance().active_component_invocation_count() != 0);
        let additional = remaining.min(quantum.get());
        remaining -= additional;
        work.replenish(additional).map_err(|_| {
            TerminalRuntimeError::InvalidProvision("sponsor work replenishment overflows")
        })?;
    };
    let (stdout, stderr) = host.take_output()?;
    let private_entry_ram = invocation
        .instance()
        .observe_private_entry_ram()
        .map_err(TerminalRuntimeError::Execution)?;
    let effects = if stream_to_host_stdio {
        Vec::new()
    } else {
        invocation.instance().effects().to_vec()
    };
    let synchronization_dispatch = invocation.finish().into();
    host.finish_native_provider()?;
    Ok(TerminalRuntimeObservation {
        synchronization_dispatch,
        files: host.declared_files()?,
        work_usage: work.into_usage(),
        work_suspensions,
        component_suspensions,
        effects,
        private_entry_ram,
        status,
        stdout,
        stderr,
    })
}

fn require_containable(
    request: &TerminalRuntimeRequest<'_>,
    containment: TerminalRuntimeContainment<'_>,
) -> Result<(), TerminalRuntimeError> {
    let refuse = TerminalRuntimeError::InvalidProvision;
    if !std::ptr::eq(containment.artifact.artifact(), request.artifact) {
        return Err(refuse(
            "contained execution runs only the artifact its admission names",
        ));
    }
    if request.native_provider.is_some()
        || request.native_services != TerminalNativeServiceDelegation::Unprovided
    {
        return Err(refuse(
            "an untrusted guest cannot access native providers or services",
        ));
    }
    if request.compiler_invocation.is_granted() {
        return Err(refuse(
            "an untrusted guest cannot access host CompilerInvocation",
        ));
    }
    if request.provider_loader.is_granted() {
        return Err(refuse(
            "an untrusted guest cannot access host ProviderLoader",
        ));
    }
    if !matches!(
        request.filesystem,
        TerminalFilesystemDelegation::Unprovided
            | TerminalFilesystemDelegation::StandardStreamsOnly
            | TerminalFilesystemDelegation::Mapped(_)
    ) {
        return Err(refuse(
            "an untrusted guest can only access mapped directories",
        ));
    }
    if request.output_limits.is_none() {
        return Err(refuse("contained execution requires output limits"));
    }
    Ok(())
}

/// Host-authorized free-Unit entry selected inside a shared test cohort artifact.
#[derive(Clone, Copy)]
pub struct CohortTestEntry {
    terminal_psi: terminal_psi::TerminalPsiIdentity,
    entry: semantic_vocabulary::MachineId,
}

impl CohortTestEntry {
    pub fn from_authorized(
        artifact: &psi_authorization::AuthorizedTerminalArtifact,
        entry: semantic_vocabulary::MachineId,
    ) -> Result<Self, &'static str> {
        let module = artifact.artifact().semantic_module();
        let machine = module
            .machine(entry)
            .ok_or("cohort test entry is absent from its Terminal module")?;
        if !machine.parameters.is_empty()
            || !machine.structural_parameters.is_empty()
            || machine.result != terminal_psi::TerminalMachineResult::Unit
        {
            return Err("cohort test entry must be a free Unit machine");
        }
        Ok(Self {
            terminal_psi: artifact.artifact().view().identity(),
            entry,
        })
    }

    pub const fn machine(self) -> semantic_vocabulary::MachineId {
        self.entry
    }

    pub(crate) const fn terminal_psi(self) -> terminal_psi::TerminalPsiIdentity {
        self.terminal_psi
    }
}

/// Checked host choices for PSI's explicit low-level installation API.
pub struct HostedTerminalProgram<'program> {
    request: TerminalRuntimeRequest<'program>,
    program: TerminalProgram<'program>, // Authorized or contained; never unverified bytes.
    providers:
        Option<std::borrow::Cow<'program, psi_provider_selections::AdmittedProviderSelections>>,
    host_boundaries: host_imports::HostBoundarySelections,
    target_machines: Option<terminal_interpreter::TerminalTargetContext>,
    target_layouts: Option<terminal_interpreter::AdmittedTargetLayouts>,
    cohort_entry: Option<semantic_vocabulary::MachineId>, // Overrides default entry only for shared test cohorts.
}

impl<'program> HostedTerminalProgram<'program> {
    pub fn prepare(
        request: TerminalRuntimeRequest<'program>,
    ) -> Result<Self, TerminalRuntimeError> {
        Self::prepare_internal(request, None)
    }

    pub fn prepare_cohort_entry(
        request: TerminalRuntimeRequest<'program>,
        cohort_entry: CohortTestEntry,
    ) -> Result<Self, TerminalRuntimeError> {
        if request.containment.is_some() || request.entry.is_some() {
            return Err(TerminalRuntimeError::InvalidProvision(
                "cohort entry selection requires a host-authorized program without an explicit receipt",
            ));
        }
        Self::prepare_internal(request, Some(cohort_entry))
    }

    fn prepare_internal(
        request: TerminalRuntimeRequest<'program>,
        cohort_entry: Option<CohortTestEntry>,
    ) -> Result<Self, TerminalRuntimeError> {
        let artifact = request.artifact.view();
        // Received Psi executes only after the host authorized its exact
        // artifact and producer (`psi_authorization::authorize_terminal_artifact`),
        // or admitted it for contained interpretation.
        let program = match request.containment {
            Some(containment) => {
                require_containable(&request, containment)?;
                TerminalProgram::admit_contained(containment.artifact)
            }
            None => TerminalProgram::borrow(artifact).map_err(|_| {
                TerminalRuntimeError::InvalidProvision(
                    "received Psi requires the host's authorization of its exact artifact and producer",
                )
            })?,
        };
        if let Some(entry) = request.entry {
            if entry.terminal_psi_identity() != program.terminal_psi() {
                return Err(TerminalRuntimeError::InvalidProvision(
                    "explicit entry names another Terminal artifact",
                ));
            }
            if request
                .provisions
                .is_some_and(|provisions| provisions.entry() != entry.terminal_entry())
            {
                return Err(TerminalRuntimeError::InvalidProvision(
                    "explicit entry and runtime provisions disagree",
                ));
            }
        }
        if let Some(provisions) = request.provisions
            && !provisions.matches_artifact(request.artifact)
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "runtime provisions name another Terminal program or entry",
            ));
        }
        if let (Some(provisions), Some(target)) = (request.provisions, request.target)
            && provisions.target_slot().owner.target_name() != target
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "runtime provisions name another deployment target",
            ));
        }
        let retained_installation = request.provisions.and_then(|provisions| {
            provisions
                .scalar_applications()
                .map(|completed| completed.primary().providers())
                .or_else(|| provisions.installation())
        });
        let proposed_installation = request
            .provider_proposal
            .map(|proposal| {
                if proposal.terminal_psi != artifact.identity()
                    || request.target != Some(proposal.target.as_ref())
                {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "provider proposal names another Terminal artifact or deployment target",
                    ));
                }
                let selection = proposal.selection.as_ref().map_err(|reasons| {
                    TerminalRuntimeError::missing("target-provider-selection", reasons.join("; "))
                })?;
                selection
                    .admit(artifact, &proposal.target)
                    .map_err(|error| {
                        TerminalRuntimeError::missing("target-provider-selection", error)
                    })
            })
            .transpose()?;
        if let (Some(retained), Some(proposed)) =
            (retained_installation, proposed_installation.as_ref())
            && retained != proposed
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "runtime provisions and explicit provider proposal disagree",
            ));
        }
        let execution_target = request.target.or_else(|| {
            request
                .provisions
                .map(|provisions| provisions.target_slot().owner.target_name())
        });
        let target_machines = execution_target
            .map(|target| terminal_interpreter::terminal_target_context(artifact, target));
        let target_layouts = target_machines
            .as_ref()
            .map(|selected| {
                let facts = layout_target_facts(selected.target())?;
                terminal_interpreter::admit_target_layouts(artifact, selected, &facts)
            })
            .transpose()
            .map_err(|error| {
                TerminalRuntimeError::Requirements(TerminalInterpretError::TargetLayoutSelection(
                    error,
                ))
            })?;
        let host_boundaries = request
            .provisions
            .map_or_else(Default::default, |provisions| {
                host_imports::HostBoundarySelections::from_provisions(
                    &program,
                    provisions.host_provisions(),
                )
            });

        let providers = proposed_installation
            .map(std::borrow::Cow::Owned)
            .or_else(|| retained_installation.map(std::borrow::Cow::Borrowed));
        let cohort_entry = match cohort_entry {
            Some(selected) => {
                if selected.terminal_psi != program.terminal_psi()
                    || request
                        .provisions
                        .is_some_and(|provisions| !provisions.private_entry_ram().is_empty())
                {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "cohort entry names another Terminal artifact or private entry storage",
                    ));
                }
                Some(selected.entry)
            }
            None => None,
        };
        Ok(Self {
            request,
            program,
            providers,
            host_boundaries,
            target_machines,
            target_layouts,
            cohort_entry,
        })
    }

    pub fn request(&self) -> &TerminalRuntimeRequest<'program> {
        &self.request
    }

    pub fn into_request(self) -> TerminalRuntimeRequest<'program> {
        self.request
    }

    pub fn program(&self) -> &TerminalProgram<'program> {
        &self.program
    }

    pub(crate) fn admit_runtime_supplies(
        &self,
        native_code_layouts: Option<&terminal_interpreter::TerminalNativeCodeLayoutEnvironment>,
    ) -> Result<terminal_interpreter::TerminalRuntimeSupplies, TerminalRuntimeError> {
        let supplies = self
            .program
            .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
                native_code_layouts,
                ..self.supplies()
            })
            .map_err(TerminalRuntimeError::Requirements)?;
        admit_cpu_feature_observations(supplies, self.request.cpu_features)
    }

    pub fn supplies(&self) -> TerminalRuntimeSupplyRequest<'_> {
        let request = &self.request;
        TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: request.x86_flags,
            memory_ordering: request.memory_ordering,
            entry: self
                .cohort_entry
                .or_else(|| request.entry.map(|entry| entry.terminal_entry()))
                .or_else(|| request.provisions.map(|provisions| provisions.entry()))
                .map(terminal_psi::TargetMachineCallable::Machine),
            installation: self.providers.as_deref(),
            host_imports: &self.host_boundaries.imports,
            external_completions: &self.host_boundaries.external_completions,
            target_machines: self.target_machines.as_ref(),
            target_layouts: self.target_layouts.as_ref(),
        }
    }
}

fn admit_cpu_feature_observations(
    supplies: TerminalRuntimeSupplies,
    features: Option<target::CpuFeatureSet>,
) -> Result<TerminalRuntimeSupplies, TerminalRuntimeError> {
    let Some(features) = features else {
        return Ok(supplies);
    };
    use terminal_interpreter::TerminalProcessorStateEnvironment;
    let model = match features {
        target::CpuFeatureSet::X86_64(_) => TerminalProcessorStateEnvironment::x86_64(),
        target::CpuFeatureSet::Aarch64(_) => TerminalProcessorStateEnvironment::aarch64(),
    };
    model
        .with_cpu_features(features)
        .and_then(|model| supplies.with_processor_state(model))
        .map_err(TerminalRuntimeError::Requirements)
}

pub fn capture_host_cpu_features(target: &str) -> Option<target::CpuFeatureSet> {
    let profile = target::TargetProfile::from_canonical_target_name(target).ok()?;
    runtime_abi::capture_host_cpu_features(profile)
}

pub fn capture_host_x86_flags(
    target: &str,
) -> Result<Option<terminal_interpreter::TerminalX86FlagsEnvironment>, TerminalRuntimeError> {
    if !terminal_psi::RegisterTargetApplicability::X86_64.accepts_target_name(target) {
        return Ok(None);
    }
    let Some(image) = runtime_abi::capture_host_x86_flags() else {
        return Ok(None);
    };
    terminal_interpreter::TerminalX86FlagsEnvironment::new(image)
        .map(Some)
        .map_err(TerminalRuntimeError::Requirements)
}

fn layout_target_facts(
    name: &str,
) -> Result<psi_target_layouts::LayoutTargetFacts, psi_target_layouts::TargetLayoutSelectionError> {
    target::TargetProfile::from_canonical_target_name(name)
        .map_err(|reason| {
            psi_target_layouts::TargetLayoutSelectionError::InvalidTargetInput(
                reason.to_string().into(),
            )
        })?
        .layout_target_facts()
        .ok_or_else(|| {
            psi_target_layouts::TargetLayoutSelectionError::InvalidTargetInput(
                "selected target has no representation context".into(),
            )
        })
}

#[cfg(test)]
mod unavailability_tests {
    use super::{NATIVE_PROVIDER_RETIREMENT, TerminalRuntimeError};

    #[test]
    fn only_refusals_before_the_guest_runs_are_standalone_unavailability() {
        let before = TerminalRuntimeError::missing("runtime-provider-installation", "absent");
        assert!(before.comparison_unavailable());
        assert!(before.unavailable_before_guest_effects());
        let after = TerminalRuntimeError::missing(NATIVE_PROVIDER_RETIREMENT, "worker failed");
        assert!(after.comparison_unavailable());
        assert!(!after.unavailable_before_guest_effects());
        let malformed = TerminalRuntimeError::InvalidProvision("malformed");
        assert!(!malformed.unavailable_before_guest_effects());
    }
}

#[cfg(test)]
mod containment_tests {
    use super::*;
    use build_model::accounting::BuildEvaluationSponsor;
    use build_model::contracts::{
        BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
        TerminalStorageScheduleIdentity,
    };
    use std::sync::Arc;

    const LIMITS: TerminalOutputLimits = TerminalOutputLimits {
        stdout_bytes: 1024,
        stderr_bytes: 1024,
        combined_bytes: 2048,
    };

    fn request<'program>(
        artifact: &'program terminal_codec::CanonicalTerminalArtifact,
        containment: TerminalRuntimeContainment<'program>,
    ) -> TerminalRuntimeRequest<'program> {
        TerminalRuntimeRequest {
            entry: None,
            native_provider: None,
            native_services: TerminalNativeServiceDelegation::Unprovided,
            filesystem: TerminalFilesystemDelegation::Unprovided,
            x86_flags: None,
            cpu_features: None,
            memory_ordering: None,
            artifact,
            target: None,
            provisions: None,
            provider_proposal: None,
            work_budget: 1_000_000,
            domain_exit: TerminalDomainExitDelegation::Unprovided,
            output_limits: Some(LIMITS),
            standard_input: None,
            clock: None,
            program_launch: TerminalProgramLaunchDelegation::Unprovided,
            compiler_invocation: TerminalCompilerInvocationDelegation::Unprovided,
            provider_loader: TerminalProviderLoaderDelegation::Unprovided,
            guest_arguments: Vec::new(),
            containment: Some(containment),
        }
    }

    // A received artifact the host does not trust runs only on the contained
    // route, and that route refuses every grant it cannot contain.
    #[test]
    fn an_untrusted_artifact_runs_only_with_containable_grants() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let received =
            Arc::new(terminal_codec::CanonicalTerminalArtifact::from_bytes(bytes).unwrap());
        let contained =
            psi_authorization::admit_contained_interpretation(Arc::clone(&received)).unwrap();
        let sponsor = BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(
                1_000_000, 1, 1, 1, 100_000, 1_000_000, 100_000, 1_000_000,
            )
            .unwrap(),
            EvaluationMeasurementIdentity::TerminalPsi {
                work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
                storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
            },
        )
        .unwrap();
        let account = sponsor
            .begin_invocation(sponsor.measurement(), 1_000_000)
            .unwrap();
        let containment = TerminalRuntimeContainment {
            artifact: &contained,
            account: &account,
        };

        // The received copy itself is never trusted.
        let mut trusted = request(&received, containment);
        trusted.containment = None;
        assert!(matches!(
            HostedTerminalProgram::prepare(trusted),
            Err(TerminalRuntimeError::InvalidProvision(_))
        ));
        assert!(matches!(
            HostedTerminalProgram::prepare(request(&received, containment)),
            Err(TerminalRuntimeError::InvalidProvision(
                "contained execution runs only the artifact its admission names"
            ))
        ));
        let refused = |change: fn(&mut TerminalRuntimeRequest<'_>)| {
            let mut request = request(contained.artifact(), containment);
            change(&mut request);
            matches!(
                HostedTerminalProgram::prepare(request),
                Err(TerminalRuntimeError::InvalidProvision(_))
            )
        };
        assert!(refused(|request| {
            request.native_services = TerminalNativeServiceDelegation::MatchingHost;
        }));
        assert!(refused(|request| {
            request.filesystem = TerminalFilesystemDelegation::HostNamespace;
        }));
        assert!(refused(|request| request.output_limits = None));

        // Even an independently admitted selection of the same default
        // machine is not a grant to override the receiving entry policy.
        let host = HostedTerminalProgram::prepare(request(contained.artifact(), containment))
            .expect("valid contained host");
        let mut different = host.supplies();
        assert!(different.entry.is_none());
        different.entry = host.program().module().entry;
        assert!(different.entry.is_some());
        let alternate = host.program().admit_runtime_supplies(different).unwrap();
        assert!(matches!(
            execute_installed(host, alternate, std::num::NonZeroU64::MAX),
            Err(TerminalRuntimeError::InvalidProvision(
                "installed Psi supplies differ from the receiving host request"
            ))
        ));
        // A namespace of standard streams alone reaches no host descriptor.
        assert!(!refused(|request| {
            request.filesystem = TerminalFilesystemDelegation::StandardStreamsOnly;
        }));
        // Mapped directories confine every path beneath their handles.
        assert!(!refused(|request| {
            request.filesystem = TerminalFilesystemDelegation::Mapped(Default::default());
        }));

        let observation = crate::execute(request(contained.artifact(), containment)).unwrap();
        assert!(matches!(
            observation.status,
            TerminalExecutionStatus::Complete(_)
        ));
    }
}
