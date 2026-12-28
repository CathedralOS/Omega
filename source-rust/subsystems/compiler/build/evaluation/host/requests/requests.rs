// Project requests, dependency registrations, validations, logs, datagrams, and
// program launches for an admitted Terminal Build activation.
//
// Source production authenticates protocol declarations and exact call sites,
// and each activation authenticates its original compiler-issued `Build`
// receiver (or projected `Build.log` facet) before accepting guest arguments.
// We validate all borrowed UTF-8, identifier, and workspace-member-path inputs
// before reserving accounting storage or copying request payloads.
//
// `ActivationHandles` packs opaque handle identities into `[1 << 62, 1 << 63)`:
// bit 62 is the band tag, bits 22..62 hold a process-wide monotonic 40-bit
// `activation_id`, bit 21 distinguishes `Registration` vs `InputBinding`, and
// bits 0..21 hold the dense table slot. Handles from sibling or expired
// activations therefore never collide or resolve here, and kind confusion is
// rejected in O(1).
//
// The coordinator drains `IssuedBuildRequest` items between execution steps to
// start dependency work while owning the final role, alias, and dependency join.
// Draining requests does not release payload accounting: each
// `IssuedBuildRequest` carries its own storage lease, and `BuildLog` retains
// its line leases until normal-return settlement charges result custody and
// publishes the log bytes.

use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use package_compilation::build_declarations::{
    BuildDependencySource, BuildRequest, DependencyPurpose, ProjectName,
};
mod dependency_options;
mod input_bindings;
mod output;
mod workspace;
pub(crate) use dependency_options::ReflectedServices;
pub use input_bindings::FrozenBuildBinding;
use input_bindings::InputBindings;
pub(crate) use output::BuildRequestOutput;
use source_compiler::publication::{
    TerminalBuildRequestCall, TerminalBuildRequestOperation as Operation, TerminalBuildRequests,
};
use std::sync::{Arc, Mutex};
use terminal_interpreter::{
    TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
    TerminalImportAdapter, TerminalImportSignature, TerminalScalarValue, TerminalStructuralValue,
};

// Dedicated opaque-identity band `[1 << 62, 1 << 63)`: disjoint from guest
// allocations (`0..`), workspace snapshots (`1 << 59`), reflected services
// (`1 << 60`), dependency options (`1 << 61`), and descending filesystem/query
// markers (`u64::MAX` down).
const ACTIVATION_HANDLE_TAG: u64 = 1 << 62;
const ACTIVATION_ID_SHIFT: u32 = 22;
const ACTIVATION_ID_LIMIT: u64 = 1 << 40;
const HANDLE_KIND_BIT: u64 = 1 << 21;
const HANDLE_SLOT_MASK: u64 = HANDLE_KIND_BIT - 1;
const REGISTRATIONS_POISONED: &str = "Build registration lock was poisoned";
const VALIDATIONS_POISONED: &str = "Build validation lock was poisoned";

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ActivationHandleKind {
    Registration,
    InputBinding,
}

/// Mints and authenticates opaque handles bound to one Build activation.
/// Handles from another live or expired activation carry a different
/// activation identity and never resolve in this host.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct ActivationHandles {
    activation_id: u64,
}

impl ActivationHandles {
    pub(super) fn allocate() -> Result<Self, String> {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        let activation_id = NEXT
            .try_update(
                std::sync::atomic::Ordering::Relaxed,
                std::sync::atomic::Ordering::Relaxed,
                |current| (current + 1 < ACTIVATION_ID_LIMIT).then_some(current + 1),
            )
            .map_err(|_| "Build activation handle space is exhausted".to_owned())?;
        Ok(Self { activation_id })
    }

    fn prefix(self, kind: ActivationHandleKind) -> u64 {
        let kind_bits = match kind {
            ActivationHandleKind::Registration => 0,
            ActivationHandleKind::InputBinding => HANDLE_KIND_BIT,
        };
        ACTIVATION_HANDLE_TAG | (self.activation_id << ACTIVATION_ID_SHIFT) | kind_bits
    }

    pub(super) fn mint(
        self,
        kind: ActivationHandleKind,
        slot: usize,
        structural_type: semantic_vocabulary::StructuralTypeId,
    ) -> Result<TerminalStructuralValue, TerminalEffectRejection> {
        let slot = u64::try_from(slot)
            .ok()
            .filter(|slot| *slot <= HANDLE_SLOT_MASK)
            .ok_or_else(|| {
                TerminalEffectRejection::new("Build activation handle space is exhausted")
            })?;
        Ok(TerminalStructuralValue::minted(
            self.prefix(kind) | slot,
            structural_type,
            Vec::new(),
        ))
    }

    pub(super) fn slot(
        self,
        kind: ActivationHandleKind,
        marker: &TerminalStructuralValue,
    ) -> Option<usize> {
        if (marker.opaque_identity & !HANDLE_SLOT_MASK) != self.prefix(kind) {
            return None;
        }
        usize::try_from(marker.opaque_identity & HANDLE_SLOT_MASK).ok()
    }
}

pub struct IssuedBuildRequest {
    request: BuildRequest,
    backing: crate::build_execution::DependencyBacking, // Delegated programs, directory remaps, filesystem view, and network grant.
    _storage: Option<EvaluationStorageLease>, // Keeps request payload charged to the emitting Build until dropped.
}

impl IssuedBuildRequest {
    pub fn forwarded(&self) -> Option<&FrozenBuildBinding> {
        self.backing.frozen.as_ref()
    }

    pub fn dependency_backing(&self) -> &crate::build_execution::DependencyBacking {
        &self.backing
    }

    pub fn request(&self) -> &BuildRequest {
        &self.request
    }
}

/// The package occurrence the executing Build explicitly selected for a full check.
#[derive(Clone, PartialEq, Eq)]
pub enum BuildValidationRequest {
    Registered {
        purpose: DependencyPurpose,
        ordinal: usize,
    },
    Incoming(FrozenBuildBinding),
}

impl BuildValidationRequest {
    pub fn purpose(&self) -> DependencyPurpose {
        match self {
            Self::Registered { purpose, .. } => *purpose,
            Self::Incoming(_) => DependencyPurpose::Build,
        }
    }
}

pub struct TerminalBuildRequestHost {
    network: package_compilation::build_execution::BuildNetworkInvocation,
    datagrams: Option<super::network::Datagrams>,
    programs: Arc<super::programs::ProgramInstallation>,
    filesystem: Arc<super::filesystem::TerminalBuildFilesystemHost>,
    handles: ActivationHandles, // Unique 40-bit activation tag for minting/checking registration & binding handles.
    inputs: InputBindings,
    options: dependency_options::IssuedDependencyOptions,
    workspace: workspace::WorkspaceCatalogs,
    artifact: terminal_codec::TerminalExecutionIdentity,
    calls: Arc<[TerminalBuildRequestCall]>,
    calls_by_site: Vec<(source_compiler::publication::BuildCallSite, usize)>, // Sorted by `BuildCallSite` for O(log N) lookup.
    action_by_boundary: Vec<(semantic_vocabulary::BoundaryMachineId, Operation)>, // First action per `BoundaryMachineId`.
    original: TerminalStructuralValue,
    account: Option<EvaluationInvocationAccount>,
    requests: Mutex<Vec<IssuedBuildRequest>>, // Drained incrementally by the coordinator between interpreter steps.
    registrations: Mutex<Registrations>,
    validations: Mutex<Vec<BuildValidationRequest>>,
    output: Mutex<BuildRequestOutput>,
    original_log: Option<TerminalStructuralValue>, // Projected `Build.log` facet, resolved only if `LogLine` is called.
    diagnostic_output_bytes: Option<u64>,
}

/// One dependency registration this activation issued a marker for. The
/// marker is the only value that names the registration: the guest holds a
/// copy, and `Build::prepare_dependency` hands one back.
struct Registration {
    marker: TerminalStructuralValue,
    purpose: DependencyPurpose,
    /// Position among the activation's requests of the same purpose, the
    /// coordinate the coordinator acquires an issued request by.
    request_ordinal: usize,
    prepared: bool,
    _storage: Option<EvaluationStorageLease>,
}

#[derive(Default)]
struct Registrations {
    issued: Vec<Registration>,
    /// The registration a parked `Build::prepare_dependency` waits for.
    awaiting: Option<usize>,
}

impl Registrations {
    fn position(
        &self,
        handles: ActivationHandles,
        marker: &TerminalStructuralValue,
    ) -> Option<usize> {
        let index = handles.slot(ActivationHandleKind::Registration, marker)?;
        (&self.issued.get(index)?.marker == marker).then_some(index)
    }
}

/// The registered dependency a parked Build waits to have prepared.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuildDependencyPreparation {
    pub purpose: DependencyPurpose,
    /// Position among the activation's issued requests of `purpose`.
    pub request_ordinal: usize,
}

impl TerminalBuildRequestHost {
    pub(crate) fn new(
        artifact: terminal_codec::TerminalExecutionView<'_>,
        requests: &TerminalBuildRequests,
        programs: Arc<super::programs::ProgramInstallation>,
        network: package_compilation::build_execution::BuildNetworkInvocation,
        datagrams: Option<super::network::Datagrams>,
        filesystem: Arc<super::filesystem::TerminalBuildFilesystemHost>,
        original: TerminalStructuralValue,
        diagnostic_output_bytes: Option<u64>,
        account: Option<&EvaluationInvocationAccount>,
        libraries: Arc<[package_compilation::source_imports::SuppliedBuildLibrary]>,
    ) -> Result<Arc<Self>, String> {
        let calls = requests
            .calls_for(artifact)
            .ok_or("Build requests belong to another Terminal artifact")?;
        let original_log = if calls.iter().any(|call| call.action == Operation::LogLine) {
            Some(build_facet(artifact, &original, "log")?)
        } else {
            None
        };
        let handles = ActivationHandles::allocate()?;
        let mut calls_by_site: Vec<(source_compiler::publication::BuildCallSite, usize)> = calls
            .iter()
            .enumerate()
            .map(|(call_index, call)| (call.site, call_index))
            .collect();
        if !calls_by_site.is_sorted_by_key(|(site, _)| *site) {
            calls_by_site.sort_by_key(|(site, _)| *site);
        }
        let mut action_by_boundary: Vec<(semantic_vocabulary::BoundaryMachineId, Operation)> =
            calls
                .iter()
                .map(|call| (call.site.boundary, call.action))
                .collect();
        if !action_by_boundary.is_sorted_by_key(|(boundary, _)| *boundary) {
            action_by_boundary.sort_by_key(|(boundary, _)| *boundary);
        }
        action_by_boundary.dedup_by_key(|(boundary, _)| *boundary);
        Ok(Arc::new(Self {
            network,
            datagrams,
            programs,
            filesystem,
            artifact: artifact.custody_identity(),
            calls: Arc::clone(calls),
            calls_by_site,
            action_by_boundary,
            handles,
            inputs: InputBindings::new(handles, libraries),
            workspace: Default::default(),
            options: dependency_options::IssuedDependencyOptions::from_module(
                artifact.module(),
                calls
                    .iter()
                    .any(|call| call.action == Operation::ExtendReach),
            )?,
            original,
            account: account.cloned(),
            requests: Mutex::new(Vec::new()),
            registrations: Mutex::new(Registrations::default()),
            validations: Mutex::new(Vec::new()),
            output: Mutex::default(),
            original_log,
            diagnostic_output_bytes,
        }))
    }

    pub(crate) fn reflected_services(&self) -> Arc<ReflectedServices> {
        Arc::clone(&self.options.reflections)
    }

    fn call_at(&self, effect: &TerminalEffect) -> Option<&TerminalBuildRequestCall> {
        let site = crate::build_execution::host::effect_call_site(effect)?;
        let start = self
            .calls_by_site
            .partition_point(|(candidate, _)| *candidate < site);
        self.calls_by_site
            .get(start)
            .filter(|(candidate, _)| *candidate == site)
            .map(|&(_, call_index)| &self.calls[call_index])
    }

    fn has_call_at_site(
        &self,
        site: source_compiler::publication::BuildCallSite,
        predicate: impl Fn(&TerminalBuildRequestCall) -> bool,
    ) -> bool {
        let start = self
            .calls_by_site
            .partition_point(|(candidate, _)| *candidate < site);
        self.calls_by_site[start..]
            .iter()
            .take_while(|(candidate, _)| *candidate == site)
            .any(|&(_, call_index)| predicate(&self.calls[call_index]))
    }

    fn action_for_boundary(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<Operation> {
        self.action_by_boundary
            .binary_search_by_key(&boundary, |(candidate, _)| *candidate)
            .ok()
            .map(|position| self.action_by_boundary[position].1)
    }

    pub(crate) fn workspace_members(
        &self,
        marker: &TerminalStructuralValue,
    ) -> Result<Vec<package_compilation::build_declarations::WorkspaceMemberPath>, String> {
        self.workspace.paths(marker)
    }

    pub fn adapter(
        self: &Arc<Self>,
        signature: TerminalImportSignature,
    ) -> TerminalBuildRequestAdapter {
        TerminalBuildRequestAdapter {
            host: Arc::clone(self),
            signature,
        }
    }

    pub fn drain_requests(&self) -> Result<Vec<IssuedBuildRequest>, String> {
        let mut requests = self
            .requests
            .lock()
            .map_err(|_| "Build request activation lock was poisoned")?;
        Ok(std::mem::take(&mut *requests))
    }

    /// The registration a parked `Build::prepare_dependency` call waits
    /// for, until `dependency_prepared` answers it.
    pub(crate) fn awaiting_preparation(
        &self,
    ) -> Result<Option<BuildDependencyPreparation>, String> {
        let registrations = self
            .registrations
            .lock()
            .map_err(|_| REGISTRATIONS_POISONED)?;
        Ok(registrations.awaiting.map(|position| {
            let registration = &registrations.issued[position];
            BuildDependencyPreparation {
                purpose: registration.purpose,
                request_ordinal: registration.request_ordinal,
            }
        }))
    }

    /// The coordinator prepared the awaited registration; the parked call
    /// completes when the activation is next advanced.
    pub(crate) fn dependency_prepared(&self) -> Result<(), String> {
        let mut registrations = self
            .registrations
            .lock()
            .map_err(|_| REGISTRATIONS_POISONED)?;
        let position = registrations
            .awaiting
            .take()
            .ok_or("Build has no dependency preparation pause")?;
        registrations.issued[position].prepared = true;
        Ok(())
    }

    fn output(&self) -> Result<std::sync::MutexGuard<'_, BuildRequestOutput>, &'static str> {
        self.output
            .lock()
            .map_err(|_| "Build request output lock was poisoned")
    }

    fn record_validation(
        &self,
        request: BuildValidationRequest,
    ) -> Result<(), TerminalEffectRejection> {
        let mut validations = self
            .validations
            .lock()
            .map_err(|_| TerminalEffectRejection::new(VALIDATIONS_POISONED))?;
        if !validations.contains(&request) {
            validations.try_reserve(1).map_err(|_| {
                TerminalEffectRejection::new("cannot retain Build validation request")
            })?;
            validations.push(request);
        }
        Ok(())
    }

    pub(crate) fn validation_requests(&self) -> Result<Vec<BuildValidationRequest>, String> {
        let validations = self.validations.lock().map_err(|_| VALIDATIONS_POISONED)?;
        Ok(validations.clone())
    }

    pub(crate) fn take_output(&self) -> Result<BuildRequestOutput, String> {
        let mut output = self.output()?;
        Ok(std::mem::take(&mut *output))
    }
}

pub(crate) fn build_facet(
    artifact: terminal_codec::TerminalExecutionView<'_>,
    original: &TerminalStructuralValue,
    name: &str,
) -> Result<TerminalStructuralValue, String> {
    let module = artifact.module();
    let declaration = terminal_psi::find_structural_type(
        &module.types.structural_types,
        original.structural_type,
    )
    .ok_or("Build receiver lost its declaration")?;
    let terminal_psi::StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Err("Build receiver is not a record".into());
    };
    let mut selected = fields
        .iter()
        .filter(|field| module.identities.text(field.identity) == Some(name));
    let field = selected
        .next()
        .ok_or_else(|| format!("Build receiver has no {name} facet"))?;
    if selected.next().is_some() {
        return Err(format!("Build receiver has multiple {name} facets"));
    }
    let terminal_psi::StructuralFieldType::Structural(structural_type) = field.field_type else {
        return Err(format!("Build {name} facet is not structural"));
    };
    let mut log =
        TerminalStructuralValue::minted(original.opaque_identity, structural_type, Vec::new());
    log.path = original.path.clone();
    log.path
        .push(terminal_psi::StructuralPathSegment::Field(field.identity));
    Ok(log)
}

pub struct TerminalBuildRequestAdapter {
    host: Arc<TerminalBuildRequestHost>,
    signature: TerminalImportSignature,
}

impl TerminalImportAdapter for TerminalBuildRequestAdapter {
    fn serves_build_transfer(
        &self,
        program: &terminal_codec::TerminalExecutionIdentity,
        transfer: &terminal_codec::BuildTransfer,
    ) -> bool {
        let is_wait = matches!(transfer, terminal_codec::BuildTransfer::Wait(_));
        self.host.artifact == *program
            && self.host.has_call_at_site(transfer.site(), |call| {
                is_wait == (call.action == Operation::PrepareDependency)
            })
    }

    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }
}

impl TerminalBuildRequestAdapter {
    /// Authenticate the receiver and extract the single opaque handle operand
    /// passed to a unit-returning Build handle operation.
    fn single_handle_operand<'a>(
        &self,
        effect: &'a TerminalEffect,
    ) -> Result<&'a TerminalStructuralValue, TerminalEffectRejection> {
        let refuse = TerminalEffectRejection::new;
        let TerminalEffect::BoundaryCall {
            arguments,
            structural_arguments,
            byte_sequence_arguments,
            result,
            ..
        } = effect
        else {
            return Err(refuse("not a Build request effect"));
        };
        let [receiver, marker] = structural_arguments.as_slice() else {
            return Err(refuse(
                "Build registration operation has an invalid argument roster",
            ));
        };
        if !arguments.is_empty()
            || byte_sequence_arguments.as_slice() != [None, None]
            || *result != terminal_psi::BoundaryMachineResult::Unit
        {
            return Err(refuse(
                "Build registration operation differs from its protocol",
            ));
        }
        if receiver != &self.host.original {
            return Err(refuse(
                "project requests require the original compiler-issued Build receiver",
            ));
        }
        Ok(marker)
    }

    fn authenticate_registration(
        &self,
        marker: &TerminalStructuralValue,
        registrations: &Registrations,
        action: Operation,
    ) -> Result<usize, TerminalEffectRejection> {
        registrations
            .position(self.host.handles, marker)
            .ok_or_else(|| {
                let operation = if action == Operation::ValidateDependency {
                    "Build::validate"
                } else {
                    "Build::prepare_dependency"
                };
                TerminalEffectRejection::new(format!("{operation} requires a registration this activation issued; an authored `DependencyRegistration {{}}` names none"))
            })
    }

    /// Authenticate the receiver and the registration named by a Build operation.
    fn registration(
        &self,
        effect: &TerminalEffect,
        registrations: &Registrations,
        action: Operation,
    ) -> Result<usize, TerminalEffectRejection> {
        let marker = self.single_handle_operand(effect)?;
        self.authenticate_registration(marker, registrations, action)
    }

    /// Authenticate a `Build::validate` operand (registered dependency or
    /// incoming `PackageBinding`) against this activation's issued handles.
    fn validate_operand(
        &self,
        effect: &TerminalEffect,
        action: Operation,
    ) -> Result<BuildValidationRequest, TerminalEffectRejection> {
        let operand = self.single_handle_operand(effect)?;
        match action {
            Operation::ValidateDependency => {
                let registrations = self
                    .host
                    .registrations
                    .lock()
                    .map_err(|_| TerminalEffectRejection::new(REGISTRATIONS_POISONED))?;
                let position = self.authenticate_registration(operand, &registrations, action)?;
                let registration = &registrations.issued[position];
                Ok(BuildValidationRequest::Registered {
                    purpose: registration.purpose,
                    ordinal: registration.request_ordinal,
                })
            }
            Operation::ValidateBinding => {
                let binding = self.host.inputs.require(operand)?;
                Ok(BuildValidationRequest::Incoming(binding))
            }
            Operation::SendDatagram
            | Operation::ReceiveDatagram
            | Operation::LaunchProgram
            | Operation::ArtifactOnly
            | Operation::InheritNetwork
            | Operation::DelegateProgram
            | Operation::RemapDirectory
            | Operation::PathDependency
            | Operation::BundledDependency
            | Operation::GitDependency
            | Operation::InputBinding
            | Operation::AddBinding
            | Operation::ExtendReach
            | Operation::ExtendWorkspace
            | Operation::CopyBytes
            | Operation::PrepareDependency
            | Operation::LogLine
            | Operation::ConfigureTestFixture
            | Operation::ConfigureTestEngine
            | Operation::ConfigureTestTag
            | Operation::SandboxWrite => Err(TerminalEffectRejection::new(
                "Build validation received an unsupported operation",
            )),
        }
    }
}

impl TerminalEffectHandler for TerminalBuildRequestAdapter {
    fn poll_effect_readiness(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<bool, TerminalEffectRejection> {
        crate::build_execution::host::require_effect_owner(effect, &self.host.artifact)?;
        let refuse = TerminalEffectRejection::new;
        let call = self
            .host
            .call_at(effect)
            .ok_or_else(|| refuse("Build request has no source-issued protocol call"))?;
        if call.action != Operation::PrepareDependency {
            return Ok(true);
        }
        let mut registrations = self
            .host
            .registrations
            .lock()
            .map_err(|_| refuse(REGISTRATIONS_POISONED))?;
        let position = self.registration(effect, &registrations, call.action)?;
        if registrations.issued[position].prepared {
            return Ok(true);
        }
        if registrations
            .awaiting
            .is_some_and(|awaiting| awaiting != position)
        {
            return Err(refuse(
                "Build activation already awaits another dependency preparation",
            ));
        }
        registrations.awaiting = Some(position);
        Ok(false)
    }

    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        let action = self.host.action_for_boundary(boundary);
        let arguments: &[usize] = match action {
            Some(Operation::LaunchProgram) => &[1],
            Some(Operation::DelegateProgram) => &[2],
            _ => &[],
        };
        terminal_interpreter::TerminalCallStorageRequirements {
            arguments,
            original: false,
        }
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (bytes, storage) = memory.into_buffers()?;
        crate::build_execution::host::require_effect_owner(effect, &self.host.artifact)?;
        let refuse = TerminalEffectRejection::new;
        let TerminalEffect::BoundaryCall {
            arguments,
            structural_arguments,
            byte_sequence_arguments,
            result,
            ..
        } = effect
        else {
            return Err(refuse("not a Build request effect"));
        };
        let call = self
            .host
            .call_at(effect)
            .ok_or_else(|| refuse("Build request has no source-issued protocol call"))?;
        if call.action == Operation::LaunchProgram {
            if !bytes.is_empty() {
                return Err(TerminalEffectRejection::new(
                    "program arguments may only borrow immutable byte views",
                ));
            }
            let path = byte_sequence_arguments
                .first()
                .and_then(Option::as_deref)
                .ok_or_else(|| {
                    TerminalEffectRejection::new("program launch lost its logical path argument")
                })?;
            return self
                .host
                .programs
                .run(path, storage, &self.host.filesystem)
                .map_err(TerminalEffectRejection::new);
        }
        if call.action == Operation::DelegateProgram {
            if !bytes.is_empty() {
                return Err(refuse("program delegation paths must be immutable"));
            }
            if !arguments.is_empty()
                || structural_arguments.len() != 3
                || structural_arguments.first() != Some(&self.host.original)
            {
                return Err(refuse(
                    "program delegation requires the original compiler-issued Build receiver",
                ));
            }
            let terminal_psi::BoundaryMachineResult::Structural(result_ty) = result else {
                return Err(refuse(
                    "Build program delegation requires its opaque result",
                ));
            };
            let paths = crate::build_execution::host::programs::read_borrowed_byte_views(
                storage,
                2,
                256,
                1 << 20,
                "program delegation",
            )
            .map_err(TerminalEffectRejection::new)?
            .ok_or_else(|| refuse("program delegation list exceeds its host budget"))?;
            let mut marker = structural_arguments[1].clone();
            for raw in paths {
                let text = std::str::from_utf8(&raw)
                    .map_err(|_| refuse("delegated program path must be UTF-8"))?;
                marker = self.host.options.delegate_program(
                    &marker,
                    text,
                    result_ty.structural_type,
                    self.host.account.as_ref(),
                )?;
            }
            return Ok(TerminalEffectResult::Structural(marker));
        }
        if call.action == Operation::ReceiveDatagram {
            let [buffer] = bytes else {
                return Err(TerminalEffectRejection::new(
                    "datagram receive needs one writable byte window",
                ));
            };
            if !storage.is_empty() || buffer.argument_index() != 0 {
                return Err(TerminalEffectRejection::new(
                    "unexpected storage in datagram receive",
                ));
            }
            let peer = self.host.datagrams.as_ref().ok_or_else(|| {
                TerminalEffectRejection::new("Build receive has no admitted network peer")
            })?;
            return peer.receive(buffer.bytes_mut());
        }
        if !bytes.is_empty() || !storage.is_empty() {
            return Err(TerminalEffectRejection::new(
                "unexpected storage in a Build request",
            ));
        }
        if call.action == Operation::SendDatagram {
            let (
                [],
                [_, _],
                [Some(peer_bytes), Some(bytes)],
                terminal_psi::BoundaryMachineResult::Scalar(result),
            ) = (
                arguments.as_slice(),
                structural_arguments.as_slice(),
                byte_sequence_arguments.as_slice(),
                result,
            )
            else {
                return Err(refuse(
                    "internal compiler error: network send does not match its expected signature",
                ));
            };
            if result.scalar_type
                != semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )
            {
                return Err(refuse("network send must return a boolean"));
            }
            let datagrams = self
                .host
                .datagrams
                .as_ref()
                .ok_or_else(|| refuse("Build send has no allowed network grant"))?;
            return Ok(TerminalEffectResult::Scalar(
                TerminalScalarValue::BooleanBits(
                    datagrams.send(peer_bytes, bytes)?,
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
            ));
        }
        if call.action == Operation::SandboxWrite {
            let ([], [_], [Some(bytes)], terminal_psi::BoundaryMachineResult::Unit) = (
                arguments.as_slice(),
                structural_arguments.as_slice(),
                byte_sequence_arguments.as_slice(),
                result,
            ) else {
                return Err(refuse(
                    "internal compiler error: sandbox output does not match its expected signature",
                ));
            };
            let limit = self.host.diagnostic_output_bytes.ok_or_else(|| {
                refuse("internal compiler error: Build has no configured diagnostic sink")
            })?;
            self.host
                .output()
                .map_err(TerminalEffectRejection::new)?
                .write_stream(bytes, limit, self.host.account.as_ref())
                .map_err(TerminalEffectRejection::new)?;
            return Ok(TerminalEffectResult::Unit);
        }
        if call.action == Operation::LogLine {
            let [facet, _] = structural_arguments.as_slice() else {
                return Err(refuse("Build log request has an invalid argument roster"));
            };
            let [None, Some(bytes)] = byte_sequence_arguments.as_slice() else {
                return Err(refuse("Build log request has no byte payload"));
            };
            if !arguments.is_empty() || *result != terminal_psi::BoundaryMachineResult::Unit {
                return Err(refuse("Build log request differs from its protocol"));
            }
            if self.host.original_log.as_ref() != Some(facet) {
                return Err(refuse(
                    "build logging requires the activation's compiler-issued BuildLog facet",
                ));
            }
            self.host
                .output()
                .map_err(TerminalEffectRejection::new)?
                .log
                .append(bytes, true, self.host.account.as_ref())
                .map_err(TerminalEffectRejection::new)?;
            return Ok(TerminalEffectResult::Unit);
        }
        if matches!(
            call.action,
            Operation::ValidateDependency | Operation::ValidateBinding
        ) {
            let request = self.validate_operand(effect, call.action)?;
            self.host.record_validation(request)?;
            return Ok(TerminalEffectResult::Unit);
        }
        if call.action == Operation::PrepareDependency {
            let registrations = self
                .host
                .registrations
                .lock()
                .map_err(|_| refuse(REGISTRATIONS_POISONED))?;
            let position = self.registration(effect, &registrations, call.action)?;
            if !registrations.issued[position].prepared {
                return Err(refuse(
                    "Build dependency preparation requires its completed preparation",
                ));
            }
            return Ok(TerminalEffectResult::Unit);
        }
        if call.action == Operation::InheritNetwork {
            let ([], [], [], terminal_psi::BoundaryMachineResult::Structural(result)) = (
                arguments.as_slice(),
                structural_arguments.as_slice(),
                byte_sequence_arguments.as_slice(),
                result,
            ) else {
                return Err(refuse(
                    "dependency delegation requires a checked selection and an opaque result",
                ));
            };
            let marker = self
                .host
                .options
                .inherit_network(result.structural_type, self.host.account.as_ref())?;
            return Ok(TerminalEffectResult::Structural(marker));
        }
        let returns_structural = matches!(
            call.action,
            Operation::PathDependency
                | Operation::BundledDependency
                | Operation::GitDependency
                | Operation::InputBinding
                | Operation::AddBinding
                | Operation::ExtendReach
                | Operation::DelegateProgram
                | Operation::RemapDirectory
                | Operation::ExtendWorkspace
                | Operation::CopyBytes
        );
        if structural_arguments.first() != Some(&self.host.original)
            || byte_sequence_arguments.first() != Some(&None)
            || structural_arguments.len() != byte_sequence_arguments.len()
            || returns_structural
                != matches!(result, terminal_psi::BoundaryMachineResult::Structural(_))
            || (!returns_structural && *result != terminal_psi::BoundaryMachineResult::Unit)
        {
            return Err(refuse(
                "project requests require the original compiler-issued Build receiver",
            ));
        }
        let text = |position: usize| -> Result<&str, TerminalEffectRejection> {
            let bytes = byte_sequence_arguments
                .get(position)
                .and_then(Option::as_deref)
                .ok_or_else(|| refuse("Build request lost an evaluated byte argument"))?;
            std::str::from_utf8(bytes).map_err(|_| refuse("Build request text is not UTF-8"))
        };
        let name = |value: &str| -> Result<(), TerminalEffectRejection> {
            if ProjectName::is_valid(value) {
                Ok(())
            } else {
                Err(refuse(
                    "Build project name or alias is not a valid identifier",
                ))
            }
        };
        let (scalar_count, structural_count) = match call.action {
            Operation::LaunchProgram | Operation::DelegateProgram => {
                return Err(refuse("program call lost its borrowed argument list"));
            }
            Operation::ArtifactOnly => (0, 1),
            Operation::InputBinding | Operation::CopyBytes => (0, 2),
            Operation::AddBinding => (0, 3),
            Operation::ExtendReach | Operation::ExtendWorkspace => (0, 3),
            Operation::RemapDirectory => (0, 4),
            Operation::PathDependency | Operation::BundledDependency => (1, 5),
            Operation::GitDependency => (2, 7),
            Operation::InheritNetwork
            | Operation::ConfigureTestFixture
            | Operation::ConfigureTestEngine
            | Operation::ConfigureTestTag
            | Operation::SendDatagram
            | Operation::ReceiveDatagram
            | Operation::SandboxWrite
            | Operation::LogLine
            | Operation::PrepareDependency
            | Operation::ValidateBinding
            | Operation::ValidateDependency => {
                return Err(refuse("Build request did not complete its host request"));
            }
        };
        if arguments.len() != scalar_count || structural_arguments.len() != structural_count {
            return Err(refuse(
                "Build request argument roster differs from its protocol",
            ));
        }
        if call.action == Operation::CopyBytes {
            let bytes = byte_sequence_arguments[1]
                .as_deref()
                .ok_or_else(|| refuse("Build byte storage requires a byte view"))?;
            return terminal_interpreter::TerminalByteSequenceValue::copy(
                bytes,
                self.host.account.as_ref(),
            )
            .map(TerminalEffectResult::ByteSequence)
            .map_err(|error| TerminalEffectRejection::new(format!("Build byte storage: {error}")));
        }
        if call.action == Operation::InputBinding {
            let terminal_psi::BoundaryMachineResult::Structural(binding) = result else {
                return Err(refuse("Build input binding requires its opaque result"));
            };
            return self
                .host
                .inputs
                .select(
                    text(1)?,
                    binding.structural_type,
                    self.host.account.as_ref(),
                )
                .map(TerminalEffectResult::Structural);
        }
        if call.action == Operation::ExtendWorkspace {
            let terminal_psi::BoundaryMachineResult::Structural(result) = result else {
                return Err(refuse(
                    "workspace member extension requires a snapshot result",
                ));
            };
            let [None, None, Some(path)] = byte_sequence_arguments.as_slice() else {
                return Err(refuse(
                    "workspace member extension requires its pathname bytes",
                ));
            };
            return self
                .host
                .workspace
                .extend(
                    &structural_arguments[1],
                    path,
                    result.structural_type,
                    self.host.account.as_ref(),
                )
                .map(TerminalEffectResult::Structural);
        }
        if call.action == Operation::ExtendReach {
            let terminal_psi::BoundaryMachineResult::Structural(result) = result else {
                return Err(refuse("Build service set requires its opaque result"));
            };
            return self
                .host
                .options
                .extend(
                    &structural_arguments[1],
                    &structural_arguments[2],
                    result.structural_type,
                    self.host.account.as_ref(),
                )
                .map(TerminalEffectResult::Structural);
        }
        if call.action == Operation::RemapDirectory {
            let terminal_psi::BoundaryMachineResult::Structural(result) = result else {
                return Err(refuse("Build directory remap requires its opaque result"));
            };
            return self
                .host
                .options
                .remap_directory(
                    &structural_arguments[1],
                    text(2)?,
                    text(3)?,
                    result.structural_type,
                    self.host.account.as_ref(),
                )
                .map(TerminalEffectResult::Structural);
        }
        let (options, delegated_filesystem) = match call.action {
            Operation::PathDependency | Operation::BundledDependency | Operation::GitDependency => {
                let structural_argument_count = structural_arguments.len();
                let opts = self.host.options.get(
                    structural_arguments
                        .get(structural_argument_count.wrapping_sub(2))
                        .ok_or_else(|| refuse("Build dependency lost its registration options"))?,
                )?;
                let fs = self
                    .host
                    .filesystem
                    .resolve_delegated_filesystem(
                        structural_arguments
                            .get(structural_argument_count.wrapping_sub(1))
                            .ok_or_else(|| {
                                refuse("Build dependency lost its delegated filesystem")
                            })?,
                    )
                    .map_err(TerminalEffectRejection::new)?;
                (opts, fs)
            }
            Operation::AddBinding => (
                self.host.options.get(
                    structural_arguments
                        .last()
                        .ok_or_else(|| refuse("Build dependency lost its registration options"))?,
                )?,
                None,
            ),
            Operation::SendDatagram
            | Operation::ReceiveDatagram
            | Operation::LaunchProgram
            | Operation::ArtifactOnly
            | Operation::InheritNetwork
            | Operation::DelegateProgram
            | Operation::RemapDirectory
            | Operation::InputBinding
            | Operation::ExtendReach
            | Operation::ExtendWorkspace
            | Operation::CopyBytes
            | Operation::PrepareDependency
            | Operation::ValidateDependency
            | Operation::ValidateBinding
            | Operation::LogLine
            | Operation::ConfigureTestFixture
            | Operation::ConfigureTestEngine
            | Operation::ConfigureTestTag
            | Operation::SandboxWrite => (Default::default(), None),
        };
        let max_reach = options.reach;
        let programs = self
            .host
            .programs
            .delegate(
                &options.programs,
                &options.directory_remaps,
                &self.host.filesystem,
            )
            .map_err(TerminalEffectRejection::new)?;
        let mut directories = package_compilation::BuildDirectoryMappings::default();
        for (from, to) in &options.directory_remaps {
            if let Some(remapped) = self
                .host
                .filesystem
                .try_forward_readonly_directory(from, to)
                .map_err(TerminalEffectRejection::new)?
            {
                for (guest, mapping) in remapped.entries() {
                    directories
                        .insert(guest, mapping.backing().clone(), mapping.access())
                        .map_err(|error| {
                            TerminalEffectRejection::new(format!(
                                "invalid child directory remap `{guest}`: {error}"
                            ))
                        })?;
                }
            }
        }
        let forwarded = if call.action == Operation::AddBinding {
            if byte_sequence_arguments[1].is_some() {
                return Err(refuse(
                    "Build dependency registration requires a PackageBinding",
                ));
            }
            let binding = self.host.inputs.require(&structural_arguments[1])?;
            if !max_reach.is_subset_of(binding.library().max_reach()) {
                return Err(refuse(
                    "forwarded dependency exceeds its incoming max_reach",
                ));
            }
            Some(binding)
        } else {
            None
        };
        let flag = |position: usize| -> Result<bool, TerminalEffectRejection> {
            match arguments.get(position) {
                Some(TerminalScalarValue::BooleanBits(value, _)) => Ok(*value),
                _ => Err(refuse("Build request flag is not Boolean")),
            }
        };
        match call.action {
            Operation::PathDependency | Operation::BundledDependency | Operation::GitDependency => {
                if flag(0)? {
                    let alias = text(1)?;
                    if !ProjectName::is_valid(alias) {
                        return Err(TerminalEffectRejection::new(format!(
                            "Build dependency alias `{}` must start with an ASCII lowercase letter and use only ASCII lowercase letters, digits, and single interior underscores",
                            alias.escape_debug()
                        )));
                    }
                } else if !text(1)?.is_empty() {
                    return Err(refuse("implicit dependency alias carries unexpected text"));
                }
                text(2)?;
                if call.action == Operation::GitDependency {
                    text(3)?;
                    if flag(1)? {
                        name(text(4)?)?;
                    } else if !text(4)?.is_empty() {
                        return Err(refuse("root package selection carries unexpected text"));
                    }
                }
            }
            Operation::SendDatagram
            | Operation::ReceiveDatagram
            | Operation::LaunchProgram
            | Operation::ArtifactOnly
            | Operation::InheritNetwork
            | Operation::DelegateProgram
            | Operation::RemapDirectory
            | Operation::InputBinding
            | Operation::AddBinding
            | Operation::ExtendReach
            | Operation::ExtendWorkspace
            | Operation::CopyBytes
            | Operation::PrepareDependency
            | Operation::ValidateDependency
            | Operation::ValidateBinding
            | Operation::LogLine
            | Operation::ConfigureTestFixture
            | Operation::ConfigureTestEngine
            | Operation::ConfigureTestTag
            | Operation::SandboxWrite => {}
        }
        let mut retained_text: Vec<&str> = max_reach
            .services()
            .chain(max_reach.deferred_service_paths())
            .collect();
        if let Some(BuildRequest::Dependency { alias, source, .. }) = forwarded
            .as_ref()
            .map(|binding| binding.library().request())
        {
            retained_text.extend(alias.as_ref().map(ProjectName::as_str));
            match source {
                BuildDependencySource::Path(path) => retained_text.push(path),
                BuildDependencySource::Bundled(name) => retained_text.push(name.as_str()),
                BuildDependencySource::Git {
                    repository,
                    revision,
                    package,
                } => {
                    retained_text.extend([repository.as_ref(), revision.as_ref()]);
                    retained_text.extend(package.as_ref().map(ProjectName::as_str));
                }
            }
        }
        let payload = byte_sequence_arguments
            .iter()
            .flatten()
            .map(|bytes| bytes.len())
            .chain(retained_text.into_iter().map(str::len))
            .try_fold(0u64, |total, length| {
                total.checked_add(u64::try_from(length).ok()?)
            })
            .ok_or_else(|| refuse("Build request payload count overflowed"))?;
        let storage = self
            .host
            .account
            .as_ref()
            .map(|account| account.reserve_site(0, 1, payload))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("Build request storage: {error:?}"))
            })?;
        let copy = |value: &str| -> Result<String, TerminalEffectRejection> {
            let mut copied = String::new();
            copied
                .try_reserve_exact(value.len())
                .map_err(|_| refuse("cannot retain Build request text"))?;
            copied.push_str(value);
            Ok(copied)
        };
        let project_name =
            |value: &str| ProjectName::parse(copy(value)?).map_err(TerminalEffectRejection::new);
        let request = match call.action {
            Operation::LaunchProgram => {
                return Err(refuse("program call lost its borrowed argument list"));
            }
            Operation::ConfigureTestFixture
            | Operation::ConfigureTestEngine
            | Operation::ConfigureTestTag
            | Operation::SendDatagram
            | Operation::ReceiveDatagram
            | Operation::SandboxWrite
            | Operation::LogLine
            | Operation::PrepareDependency
            | Operation::ValidateBinding
            | Operation::ValidateDependency => {
                return Err(refuse("Build request did not complete its host request"));
            }
            Operation::ArtifactOnly => BuildRequest::ArtifactOnly,
            Operation::InputBinding
            | Operation::CopyBytes
            | Operation::ExtendWorkspace
            | Operation::ExtendReach
            | Operation::DelegateProgram
            | Operation::RemapDirectory
            | Operation::InheritNetwork => {
                return Err(refuse(
                    "Build input binding or service set already returned",
                ));
            }
            Operation::AddBinding => {
                let Some(BuildRequest::Dependency { alias, source, .. }) = forwarded
                    .as_ref()
                    .map(|binding| binding.library().request())
                else {
                    return Err(refuse("Build input binding lost its frozen dependency"));
                };
                BuildRequest::Dependency {
                    purpose: DependencyPurpose::Product,
                    max_reach,
                    alias: alias.clone(),
                    source: source.clone(),
                }
            }
            Operation::PathDependency | Operation::BundledDependency | Operation::GitDependency => {
                BuildRequest::Dependency {
                    max_reach,
                    purpose: DependencyPurpose::Product,
                    alias: if flag(0)? {
                        Some(project_name(text(1)?)?)
                    } else {
                        None
                    },
                    source: if call.action == Operation::PathDependency {
                        BuildDependencySource::Path(copy(text(2)?)?.into_boxed_str())
                    } else if call.action == Operation::BundledDependency {
                        BuildDependencySource::Bundled(project_name(text(2)?)?)
                    } else {
                        BuildDependencySource::Git {
                            repository: copy(text(2)?)?.into_boxed_str(),
                            revision: copy(text(3)?)?.into_boxed_str(),
                            package: if flag(1)? {
                                Some(project_name(text(4)?)?)
                            } else {
                                None
                            },
                        }
                    },
                }
            }
        };
        let mut requests = self
            .host
            .requests
            .lock()
            .map_err(|_| refuse("Build request activation lock was poisoned"))?;
        requests
            .try_reserve(1)
            .map_err(|_| refuse("cannot retain Build request row"))?;
        let registered = match (&request, result) {
            (
                BuildRequest::Dependency { purpose, .. },
                terminal_psi::BoundaryMachineResult::Structural(result),
            ) => Some((*purpose, result.structural_type)),
            _ => None,
        };
        requests.push(IssuedBuildRequest {
            request,
            backing: crate::build_execution::DependencyBacking {
                frozen: forwarded,
                programs,
                directories,
                delegated_filesystem,
                network: (options.inherit_network && self.host.network.is_granted())
                    .then(|| Arc::new(self.host.network)),
            },
            _storage: storage,
        });
        let Some((purpose, structural_type)) = registered else {
            return Ok(TerminalEffectResult::Unit);
        };
        let mut registrations = self
            .host
            .registrations
            .lock()
            .map_err(|_| refuse(REGISTRATIONS_POISONED))?;
        registrations
            .issued
            .try_reserve(1)
            .map_err(|_| refuse("cannot retain Build dependency registration"))?;
        let storage = self
            .host
            .account
            .as_ref()
            .map(|account| account.reserve_site(0, 1, 0))
            .transpose()
            .map_err(|error| {
                TerminalEffectRejection::new(format!("Build registration storage: {error:?}"))
            })?;
        let marker = self.host.handles.mint(
            ActivationHandleKind::Registration,
            registrations.issued.len(),
            structural_type,
        )?;
        let request_ordinal = registrations
            .issued
            .iter()
            .filter(|registration| registration.purpose == purpose)
            .count();
        registrations.issued.push(Registration {
            marker: marker.clone(),
            purpose,
            request_ordinal,
            prepared: false,
            _storage: storage,
        });
        Ok(TerminalEffectResult::Structural(marker))
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ACTIVATION_HANDLE_TAG, ActivationHandleKind, ActivationHandles, Registration, Registrations,
    };
    use package_compilation::build_declarations::DependencyPurpose;
    use semantic_vocabulary::StructuralTypeId;
    use terminal_interpreter::TerminalStructuralValue;

    #[test]
    fn activation_handles_reject_foreign_expired_kind_confused_and_fabricated_markers() {
        let binding_type = StructuralTypeId::new(7).unwrap();
        let registration_type = StructuralTypeId::new(8).unwrap();

        let (expired_binding, expired_registration) = {
            let expired = ActivationHandles::allocate().unwrap();
            let binding = expired
                .mint(ActivationHandleKind::InputBinding, 0, binding_type)
                .unwrap();
            let registration = expired
                .mint(ActivationHandleKind::Registration, 0, registration_type)
                .unwrap();
            assert_eq!(
                expired.slot(ActivationHandleKind::InputBinding, &binding),
                Some(0)
            );
            assert_eq!(
                expired.slot(ActivationHandleKind::Registration, &registration),
                Some(0)
            );
            (binding, registration)
        };

        let current = ActivationHandles::allocate().unwrap();
        let own_binding = current
            .mint(ActivationHandleKind::InputBinding, 0, binding_type)
            .unwrap();
        let own_registration = current
            .mint(ActivationHandleKind::Registration, 0, registration_type)
            .unwrap();

        // Both activations minted slot 0 with the exact same structural type,
        // yet their opaque identities remain disjoint and inside the dedicated band.
        assert_ne!(expired_binding.opaque_identity, own_binding.opaque_identity);
        assert_ne!(
            expired_registration.opaque_identity,
            own_registration.opaque_identity
        );
        for marker in [
            &expired_binding,
            &expired_registration,
            &own_binding,
            &own_registration,
        ] {
            assert!(
                (ACTIVATION_HANDLE_TAG..(1u64 << 63)).contains(&marker.opaque_identity),
                "handle {:#x} escaped its reserved band",
                marker.opaque_identity
            );
        }

        // Foreign / expired activation handles never resolve in the current activation.
        assert_eq!(
            current.slot(ActivationHandleKind::InputBinding, &expired_binding),
            None
        );
        assert_eq!(
            current.slot(ActivationHandleKind::Registration, &expired_registration),
            None
        );

        // Kind confusion is rejected even within the same activation.
        assert_eq!(
            current.slot(ActivationHandleKind::InputBinding, &own_registration),
            None
        );
        assert_eq!(
            current.slot(ActivationHandleKind::Registration, &own_binding),
            None
        );

        // Guest-constructed empty records and other host marker bands are rejected.
        for forged in [
            0u64,
            1,
            42,
            1 << 59,
            1 << 60,
            1 << 61,
            u64::MAX - 1,
            u64::MAX,
        ] {
            let marker = TerminalStructuralValue::minted(forged, binding_type, Vec::new());
            assert_eq!(
                current.slot(ActivationHandleKind::InputBinding, &marker),
                None
            );
            assert_eq!(
                current.slot(ActivationHandleKind::Registration, &marker),
                None
            );
        }
    }

    #[test]
    fn registrations_reject_a_marker_from_another_activation_with_the_same_slot_and_type() {
        let structural_type_id = StructuralTypeId::new(11).unwrap();
        let first = ActivationHandles::allocate().unwrap();
        let second = ActivationHandles::allocate().unwrap();

        let first_marker = first
            .mint(ActivationHandleKind::Registration, 0, structural_type_id)
            .unwrap();
        let second_marker = second
            .mint(ActivationHandleKind::Registration, 0, structural_type_id)
            .unwrap();

        let table = Registrations {
            issued: vec![Registration {
                marker: second_marker.clone(),
                purpose: DependencyPurpose::Product,
                request_ordinal: 0,
                prepared: false,
                _storage: None,
            }],
            awaiting: None,
        };

        assert_eq!(table.position(second, &second_marker), Some(0));
        assert_eq!(table.position(second, &first_marker), None);
        let binding_marker = second
            .mint(ActivationHandleKind::InputBinding, 0, structural_type_id)
            .unwrap();
        assert_eq!(table.position(second, &binding_marker), None);
    }
}
