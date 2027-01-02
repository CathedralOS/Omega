//! Follow the machines, callbacks and provider boundaries reachable for a selected target entry.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Mechanism (Notes Last Updated: 2026-12-18)
//
// `derive_native_scope` walks the checked `TerminalModule` from the selected
// `entry` plus any `extra_roots` (for cohorts or shared-library exports) to
// produce the closed `NativeExecutionScope`:
//   1. We pre-sort flat index tables (`function_positions`, `boundaries`,
//      `selected_by_req`, `candidates_by_boundary`, `callback_entries`) so every
//      edge lookup during traversal is a binary search over contiguous slices.
//   2. A stack worklist (`pending: Vec<(MachineId, bool)>`) visits every
//      reachable machine along direct calls, `SelectMachine` descriptors,
//      `MachineAddress` / `EstablishNativeCodeLayout` / MSR entry writes,
//      affine cleanup actions, installed interrupt helpers, reached callback
//      registrars, prepared workers, and selected local provider candidates.
//   3. A packed byte array (`machine_flags`) tracks `FLAG_VISITED` and
//      `FLAG_DIRECT_ONLY`. Every incoming edge is classified — even to an
//      already-visited machine — so any non-direct use (entry root, export,
//      callback, address-taken, contract-bearing call) clears `FLAG_DIRECT_ONLY`.
//      Machines with `assembly_exit` are also excluded from `direct_only`.
//   4. For each visited machine we verify `assembly_target_requirement`, reject
//      inline-assembly/hardware-privilege operations and static interrupt
//      handlers on WebAssembly targets, and bind scalar assembly returns and
//      x86-64 hardware entries via `assembly_returns`.

// Scope Boundary
//
// We compute target-specific reachability, `direct_only` calling eligibility,
// and assembly-exit plans over an already-checked `TerminalModule`. We never
// lower operations, evaluate scalar constants, or perform provider admission.

#[path = "assembly_returns/assembly_returns.rs"]
mod assembly_returns;
pub mod live_blocks;

use native_execution_reach::{ExecutionReach, ReachedCallback};
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use target_bound_program::{NativeExecutionScope, NativeScopeBinding, SelectedProviderAdapter};
use terminal_psi::{OperationKind, TerminalModule, Terminator};
#[cfg(test)]
use terminal_semantics::closed_owned_sequence_bounds;

/// Follow the selected entry and provider edges in the checked program.
pub fn derive_native_scope(
    binding: NativeScopeBinding<'_>,
) -> Result<NativeExecutionScope, Vec<diagnostics::Diagnostic>> {
    let reach = TargetReach::derive(ScopeInputs {
        profile: binding.profile(),
        artifact: binding.artifact(),
        entry: binding.entry(),
        extra_roots: binding.extra_roots(),
        cohort_exits: &binding.selected_exit_boundaries(),
        adapters: binding.local_adapters(),
        callbacks: binding.callbacks(),
    })
    .map_err(|reason| {
        vec![
            diagnostics::Diagnostic::error(reason.to_string())
                .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
        ]
    })?;
    binding
        .bind_target_reach(
            reach.emitted,
            reach.direct_only,
            reach.selected_candidate_positions,
            reach.assembly_returns,
            reach.assembly_hardware_entries,
            reach.verbatim_machines,
            reach.prepared_workers,
        )
        .map_err(|reason| {
            vec![
                diagnostics::Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ExecutionScopeInvalid),
            ]
        })
}

/// Sources of native calls for one checked proposal and entry.
struct ScopeInputs<'a> {
    profile: target::TargetProfile,
    artifact: terminal_codec::TerminalArtifactView<'a>,
    entry: MachineId,
    extra_roots: &'a [MachineId],
    cohort_exits: &'a [BoundaryMachineId],
    adapters: &'a [SelectedProviderAdapter],
    callbacks: &'a [provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal],
}

struct TargetReach {
    direct_only: Vec<MachineId>, // Visited machines reached solely by direct contract-free calls with no `assembly_exit`.
    prepared_workers: Vec<target_bound_program::PreparedWorker>,
    assembly_returns: Vec<target_bound_program::AssemblyCallingPlan>,
    assembly_hardware_entries: Vec<target_bound_program::AssemblyHardwareEntryPlan>,
    verbatim_machines: Vec<MachineId>,
    emitted: ExecutionReach,
    selected_candidate_positions: Vec<usize>, // Indices into `module.interfaces.provider_candidates`.
}

#[derive(Debug)]
pub enum NativeExecutionScopeError {
    TargetContext(std::sync::Arc<str>),
    InstalledInterrupt(std::sync::Arc<str>),
    MissingMachine(MachineId),
    InvalidMachineDescriptor {
        descriptor: semantic_vocabulary::MachineDescriptorId,
        reason: &'static str,
    },
    MissingBoundary(BoundaryMachineId),
    MissingSelectedCheckedProvider(BoundaryMachineId),
    CompetingSelectedCheckedProviders(BoundaryMachineId),
}

impl std::fmt::Display for NativeExecutionScopeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::TargetContext(error) | Self::InstalledInterrupt(error) => {
                formatter.write_str(error)
            }
            Self::InvalidMachineDescriptor { descriptor, reason } => write!(
                formatter,
                "native machine selection {descriptor:?}: {reason}"
            ),
            Self::MissingMachine(machine) => write!(
                formatter,
                "native execution scope reaches absent machine {machine:?}"
            ),
            Self::MissingBoundary(boundary) => write!(
                formatter,
                "native execution scope reaches absent boundary {boundary:?}"
            ),
            Self::MissingSelectedCheckedProvider(boundary) => write!(
                formatter,
                "native execution scope has no selected checked provider for {boundary:?}"
            ),
            Self::CompetingSelectedCheckedProviders(boundary) => write!(
                formatter,
                "native execution scope has competing selected checked providers for {boundary:?}"
            ),
        }
    }
}

impl std::error::Error for NativeExecutionScopeError {}

struct ScopeBoundaryIndex<'a> {
    artifact: terminal_codec::TerminalArtifactView<'a>,
    prepared_workers: Vec<target_bound_program::PreparedWorker>,
    reached: Vec<bool>, // Parallel with `boundaries`; prevents re-retaining a boundary.
    selected_candidate_positions: Vec<usize>,
    boundaries: Vec<(BoundaryMachineId, bool)>, // Sorted by ID; flag is `PreparedWorker::is_preparation`.
    dense_boundary_slots: Vec<u32>, // Dense `BoundaryMachineId -> index` table (`u32::MAX` sentinel).
    candidates_by_boundary: Vec<(
        BoundaryMachineId,
        usize,
        &'a terminal_psi::ProviderCandidateConformance,
    )>, // Sorted by `BoundaryMachineId` for range partitioning.
    selected_by_req: Vec<(&'a str, &'a SelectedProviderAdapter)>, // Sorted by `requirement_identity`.
}

struct DenseMachineIndex {
    sorted: Vec<(MachineId, usize)>, // Sorted `(MachineId, module.machines position)` fallback table.
    dense_slots: Vec<u32>, // Dense `MachineId -> index in module.machines` (`u32::MAX` sentinel).
}

impl DenseMachineIndex {
    fn build(machines: &[terminal_psi::TerminalMachine]) -> Self {
        let mut sorted = machines
            .iter()
            .enumerate()
            .map(|(position, machine)| (machine.id, position))
            .collect::<Vec<_>>();
        if !sorted.is_sorted_by_key(|(machine, _)| *machine) {
            sorted.sort_unstable_by_key(|(machine, _)| *machine);
        }
        let max_bound = machines.len().saturating_mul(4).saturating_add(64);
        let max_in_bound = sorted
            .iter()
            .filter_map(|&(machine, _)| usize::try_from(machine.get()).ok())
            .filter(|&raw| raw < max_bound)
            .max()
            .map_or(0, |max_id| max_id + 1);
        let mut dense_slots = vec![u32::MAX; max_in_bound];
        for &(machine, position) in &sorted {
            if let Ok(raw) = usize::try_from(machine.get())
                && raw < dense_slots.len()
                && let Ok(slot) = u32::try_from(position)
            {
                dense_slots[raw] = slot;
            }
        }
        Self {
            sorted,
            dense_slots,
        }
    }

    #[inline]
    fn lookup_position(&self, machine: MachineId) -> Option<usize> {
        if let Ok(raw) = usize::try_from(machine.get())
            && let Some(&slot) = self.dense_slots.get(raw)
        {
            return (slot != u32::MAX).then_some(slot as usize);
        }
        self.sorted
            .binary_search_by_key(&machine, |(identity, _)| *identity)
            .ok()
            .map(|position| self.sorted[position].1)
    }
}

/// Advisory microarchitectural hints and host CPU-feature probes have no
/// privileged side effects and lower on WebAssembly to no-ops or constant `false`.
/// Every other `RegisterAccessEvent` (and any event carrying a hardware service)
/// fails closed.
const fn wasm_allows_register_access(
    service: Option<semantic_vocabulary::ServiceId>,
    event: &terminal_psi::RegisterAccessEvent,
) -> bool {
    if service.is_some() {
        return false;
    }
    match event {
        terminal_psi::RegisterAccessEvent::PrefetchRead { .. }
        | terminal_psi::RegisterAccessEvent::CpuPause
        | terminal_psi::RegisterAccessEvent::CpuNop
        | terminal_psi::RegisterAccessEvent::CpuFeatureProbe(_) => true,
        terminal_psi::RegisterAccessEvent::ProcessorHalt
        | terminal_psi::RegisterAccessEvent::Aarch64ReadDit
        | terminal_psi::RegisterAccessEvent::Aarch64EnableDit
        | terminal_psi::RegisterAccessEvent::Aarch64RestoreDit { .. }
        | terminal_psi::RegisterAccessEvent::Aarch64SpeculationBarrier
        | terminal_psi::RegisterAccessEvent::SwapGsBase
        | terminal_psi::RegisterAccessEvent::SoftwareInterrupt { .. }
        | terminal_psi::RegisterAccessEvent::MemoryFence { .. }
        | terminal_psi::RegisterAccessEvent::InterruptControl { .. }
        | terminal_psi::RegisterAccessEvent::Read { .. }
        | terminal_psi::RegisterAccessEvent::Write { .. }
        | terminal_psi::RegisterAccessEvent::PortRead { .. }
        | terminal_psi::RegisterAccessEvent::PortWrite { .. }
        | terminal_psi::RegisterAccessEvent::PortRead16 { .. }
        | terminal_psi::RegisterAccessEvent::PortWrite16 { .. }
        | terminal_psi::RegisterAccessEvent::PortRead32 { .. }
        | terminal_psi::RegisterAccessEvent::PortWrite32 { .. }
        | terminal_psi::RegisterAccessEvent::ModelSpecificRead { .. }
        | terminal_psi::RegisterAccessEvent::ModelSpecificWrite { .. }
        | terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite { .. }
        | terminal_psi::RegisterAccessEvent::TimeStampCounterRead => false,
    }
}

impl TargetReach {
    fn derive(input: ScopeInputs<'_>) -> Result<Self, NativeExecutionScopeError> {
        let ScopeInputs {
            profile,
            artifact,
            entry,
            extra_roots,
            cohort_exits,
            adapters: selected,
            callbacks,
        } = input;
        let target = profile.target_name();
        let module = artifact.module();
        let machine_index = DenseMachineIndex::build(&module.machines);
        let mut boundaries = module
            .interfaces
            .boundary_machines
            .iter()
            .map(|row| {
                (
                    row.id,
                    target_bound_program::PreparedWorker::is_preparation(row),
                )
            })
            .collect::<Vec<_>>();
        if !boundaries.is_sorted_by_key(|row| row.0) {
            boundaries.sort_unstable_by_key(|row| row.0);
        }
        let boundary_bound = boundaries.len().saturating_mul(4).saturating_add(64);
        let max_boundary_in_bound = boundaries
            .iter()
            .filter_map(|&(boundary, _)| usize::try_from(boundary.get()).ok())
            .filter(|&raw| raw < boundary_bound)
            .max()
            .map_or(0, |max_id| max_id + 1);
        let mut dense_boundary_slots = vec![u32::MAX; max_boundary_in_bound];
        for (slot_index, &(boundary, _)) in boundaries.iter().enumerate() {
            if let Ok(raw) = usize::try_from(boundary.get())
                && raw < dense_boundary_slots.len()
                && let Ok(slot) = u32::try_from(slot_index)
            {
                dense_boundary_slots[raw] = slot;
            }
        }
        let mut selected_by_req: Vec<(&str, &SelectedProviderAdapter)> = selected
            .iter()
            .map(|row| (row.requirement_identity.as_ref(), row))
            .collect();
        if !selected_by_req.is_sorted_by_key(|(req, _)| *req) {
            selected_by_req.sort_unstable_by_key(|(req, _)| *req);
        }
        let candidates_by_boundary = if selected_by_req.is_empty() {
            Vec::new()
        } else {
            let mut rows = module
                .interfaces
                .provider_candidates
                .iter()
                .enumerate()
                .map(|(position, candidate)| (candidate.boundary, position, candidate))
                .collect::<Vec<_>>();
            if !rows.is_sorted_by_key(|(boundary, _, _)| *boundary) {
                rows.sort_by_key(|(boundary, _, _)| *boundary);
            }
            rows
        };
        let reached = vec![false; boundaries.len()];
        let mut index = ScopeBoundaryIndex {
            artifact,
            prepared_workers: Vec::new(),
            reached,
            selected_candidate_positions: Vec::new(),
            boundaries,
            dense_boundary_slots,
            candidates_by_boundary,
            selected_by_req,
        };
        let installed_helpers =
            provider_correspondence::CallbackProviderDeclarations::installed_helper_roots(module);
        // Resolve each occurrence once. A registrar's local operation number
        // identifies its callback entries only together with the owning machine.
        let callback_entries = if callbacks.is_empty() {
            Vec::new()
        } else {
            let mut entries = Vec::with_capacity(callbacks.len());
            for (position, callback) in callbacks.iter().enumerate() {
                let application = module
                    .callback_application(callback.application_index())
                    .ok_or_else(|| {
                        NativeExecutionScopeError::TargetContext(
                            "callback occurrence lost its canonical application".into(),
                        )
                    })?;
                if application.registrar != callback.terminal_operation() {
                    return Err(NativeExecutionScopeError::TargetContext(
                        "callback occurrence changed its canonical registrar operation".into(),
                    ));
                }
                entries.push((
                    (application.registrar_machine, application.registrar),
                    position,
                ));
            }
            if !entries.is_sorted_by_key(|(key, _)| *key) {
                entries.sort_by_key(|(key, _)| *key);
            }
            entries
        };
        let mut reached_callbacks = if callbacks.is_empty() {
            Vec::new()
        } else {
            vec![false; callbacks.len()]
        };
        // Pack per-machine visited and direct_only flags into one flat byte table.
        // Classify every incoming edge, including edges to already visited
        // bodies. An export, callback or address use overrides any direct call.
        const FLAG_SCANNED: u8 = 1 << 2;
        const FLAG_VISITED: u8 = 1 << 0;
        const FLAG_DIRECT_ONLY: u8 = 1 << 1;
        let mut machine_flags = vec![FLAG_DIRECT_ONLY; module.machines.len()];
        let mut pending = Vec::with_capacity(1 + extra_roots.len());
        pending.push((entry, false));
        pending.extend(extra_roots.iter().map(|&id| (id, false)));
        for &boundary in cohort_exits {
            index.retain_boundary(module, &machine_index, boundary, &mut pending)?;
        }
        let mut machines = Vec::new();
        let mut assembly_returns = Vec::new();
        let mut assembly_hardware_entries = Vec::new();
        let mut verbatim_machines = Vec::new();
        enum Edge {
            Machine(MachineId, bool),
            Callback(usize),
            Boundary(BoundaryMachineId),
        }
        let scan =
            |body: &terminal_psi::TerminalMachine,
             emit: &mut dyn FnMut(Edge) -> Result<(), NativeExecutionScopeError>| {
                let live = live_blocks::LiveBlocks::compute(target, body);
                for (block_index, block) in body.blocks.iter().enumerate() {
                    if !live.reachable[block_index] {
                        continue;
                    }
                    if profile.is_wasm() && block.assembly_exit.is_some() {
                        return Err(NativeExecutionScopeError::TargetContext(format!(
                        "checked inline assembly exits are not supported on WebAssembly target `{target}`"
                    ).into()));
                    }
                    for operation in &block.operations {
                        if profile.is_wasm() {
                            if !installed_helpers.is_empty()
                                && installed_helpers
                                    .binary_search_by_key(
                                        &(body.id, operation.id),
                                        |(operation_key, _)| *operation_key,
                                    )
                                    .is_ok()
                            {
                                return Err(NativeExecutionScopeError::InstalledInterrupt(format!(
                                "static interrupt handlers are not supported on WebAssembly target `{target}`"
                            ).into()));
                            }
                            if matches!(
                                &operation.kind,
                                OperationKind::ActivateTaskRegister { .. }
                                    | OperationKind::ReadTaskRegister { .. }
                                    | OperationKind::ReloadSegmentDescriptors { .. }
                                    | OperationKind::ReadSegmentSelector { .. }
                                    | OperationKind::GlobalDescriptorTable { .. }
                                    | OperationKind::FxState { .. }
                                    | OperationKind::PortWrite { .. }
                            ) || matches!(
                                &operation.kind,
                                OperationKind::RegisterAccess { service, event }
                                    if !wasm_allows_register_access(*service, event)
                            ) {
                                return Err(NativeExecutionScopeError::TargetContext(format!(
                                "raw inline assembly and hardware privilege operations are not supported on WebAssembly target `{target}`"
                            ).into()));
                            }
                        }
                        if let OperationKind::BoundaryCall { .. } = operation.kind {
                            if !installed_helpers.is_empty()
                                && let Ok(position) = installed_helpers.binary_search_by_key(
                                    &(body.id, operation.id),
                                    |(operation, _)| *operation,
                                )
                            {
                                for &helper in installed_helpers[position]
                                    .1
                                    .as_ref()
                                    .map_err(|reason| {
                                        NativeExecutionScopeError::InstalledInterrupt(
                                            std::sync::Arc::from(reason.as_str()),
                                        )
                                    })?
                                    .iter()
                                {
                                    emit(Edge::Machine(helper, false))?;
                                }
                            }
                            if !callback_entries.is_empty() {
                                let key = (body.id, operation.id);
                                let start = callback_entries
                                    .partition_point(|(entry_key, _)| *entry_key < key);
                                for &(_, position) in callback_entries[start..]
                                    .iter()
                                    .take_while(|(entry_key, _)| *entry_key == key)
                                {
                                    emit(Edge::Callback(position))?;
                                }
                            }
                        }
                        if let Some(invocation) = operation.kind.module_invocation() {
                            emit(Edge::Machine(
                                invocation.callee,
                                invocation.required_contract.is_none(),
                            ))?;
                        }
                        match &operation.kind {
                            OperationKind::SelectMachine { descriptor } => {
                                let invalid =
                                    |reason| NativeExecutionScopeError::InvalidMachineDescriptor {
                                        descriptor: *descriptor,
                                        reason,
                                    };
                                let selected =
                                    module
                                        .execution
                                        .callables
                                        .descriptor(*descriptor)
                                        .ok_or_else(|| invalid("selected descriptor is absent"))?;
                                if operation.result.scalar().map(|value| value.scalar_type)
                                    != Some(semantic_vocabulary::ScalarType::Callable(
                                        selected.contract,
                                    ))
                                    || module
                                        .execution
                                        .callables
                                        .contract(selected.contract)
                                        .is_none()
                                {
                                    return Err(invalid(
                                        "selected descriptor changes its callable contract",
                                    ));
                                }
                                emit(Edge::Machine(selected.machine, false))?;
                            }
                            OperationKind::EstablishNativeCodeLayout { machine }
                            | OperationKind::MachineAddress { machine } => {
                                emit(Edge::Machine(*machine, false))?
                            }
                            OperationKind::RegisterAccess {
                                event:
                                    terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite {
                                        target,
                                        ..
                                    },
                                ..
                            } => emit(Edge::Machine(*target, false))?,
                            OperationKind::BoundaryCall { boundary, .. } => {
                                emit(Edge::Boundary(*boundary))?;
                            }
                            OperationKind::CpuSupports { .. }
                            | OperationKind::ActivateTaskRegister { .. }
                            | OperationKind::PackedIntegerUnary { .. }
                            | OperationKind::PackedIntegerBinary { .. }
                            | OperationKind::PackedIntegerTernary { .. }
                            | OperationKind::PackedFloatUnary { .. }
                            | OperationKind::PackedFloatBinary { .. }
                            | OperationKind::PackedFloatTernary { .. }
                            | OperationKind::ReadTaskRegister { .. }
                            | OperationKind::ReloadSegmentDescriptors { .. }
                            | OperationKind::ReadSegmentSelector { .. }
                            | OperationKind::ReadScalarApplication { .. }
                            | OperationKind::BorrowAt { .. }
                            | OperationKind::UpgradeMutability { .. }
                            | OperationKind::StorageAddress { .. }
                            | OperationKind::StorageAlignment { .. }
                            | OperationKind::FixedArrayLength { .. }
                            | OperationKind::GlobalDescriptorTable { .. }
                            | OperationKind::FxState { .. }
                            | OperationKind::EstablishAccessReference { .. }
                            | OperationKind::EstablishReference { .. }
                            | OperationKind::ReleaseReference { .. }
                            | OperationKind::EstablishScalarArray { .. }
                            | OperationKind::EstablishActivationClaim { .. }
                            | OperationKind::ReleaseActivationClaim { .. }
                            | OperationKind::SplitActivationClaim { .. }
                            | OperationKind::MergeActivationClaim { .. }
                            | OperationKind::EstablishStructuralArray { .. }
                            | OperationKind::EstablishZeroedStructural { .. }
                            | OperationKind::EstablishStructuralLocal { .. }
                            | OperationKind::EstablishPrimitiveLocal { .. }
                            | OperationKind::PrimitiveScalarRead { .. }
                            | OperationKind::StructuralByteSequenceFieldLength { .. }
                            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                            | OperationKind::WriteOnlyPrimitiveStore { .. }
                            | OperationKind::ByteSequenceStore { .. }
                            | OperationKind::StructuralByteSequenceFieldStore { .. }
                            | OperationKind::StructuralByteViewFieldStore { .. }
                            | OperationKind::StructuralByteSequenceFieldRead { .. }
                            | OperationKind::StructuralScalarFieldStore { .. }
                            | OperationKind::MoveStructuralField { .. }
                            | OperationKind::StoreStructuralField { .. }
                            | OperationKind::EstablishScalarCase { .. }
                            | OperationKind::EstablishStructuralCase { .. }
                            | OperationKind::StructuralCaseMembership { .. }
                            | OperationKind::MoveStructuralValue { .. }
                            | OperationKind::DecomposeStructuralValue { .. }
                            | OperationKind::TransformContent { .. }
                            | OperationKind::StructuralLeafCopy { .. }
                            | OperationKind::StructuralCaseLeafCopy { .. }
                            | OperationKind::EstablishByteSequenceConcatenation { .. }
                            | OperationKind::EstablishByteSequenceLiteral { .. }
                            | OperationKind::ByteSequenceLength { .. }
                            | OperationKind::ByteSequenceRead { .. }
                            | OperationKind::ByteSequenceWrite { .. }
                            | OperationKind::ByteSequenceSubslice { .. }
                            | OperationKind::ByteSequencePredicate { .. }
                            | OperationKind::ByteSequenceEqual { .. }
                            | OperationKind::EstablishElementView { .. }
                            | OperationKind::EstablishMutableElementView { .. }
                            | OperationKind::ElementViewLength { .. }
                            | OperationKind::ElementViewRead { .. }
                            | OperationKind::ElementViewSubslice { .. }
                            | OperationKind::ElementViewFixedArray { .. }
                            | OperationKind::ElementViewWrite { .. }
                            | OperationKind::EstablishTrivialAffineLocal { .. }
                            | OperationKind::EstablishRecord { .. }
                            | OperationKind::CallMachine { .. }
                            | OperationKind::Call { .. }
                            | OperationKind::CallUnit { .. }
                            | OperationKind::CallStructuralScalar { .. }
                            | OperationKind::CallStructural { .. }
                            | OperationKind::CallStructuralWithScalarArguments { .. }
                            | OperationKind::PortWrite { .. }
                            | OperationKind::RegisterAccess { .. }
                            | OperationKind::IntegerConstant { .. }
                            | OperationKind::BooleanConstant { .. }
                            | OperationKind::IeeeFloatConstant { .. }
                            | OperationKind::FloatResultPolicy { .. }
                            | OperationKind::IeeeFloatCompare { .. }
                            | OperationKind::ScalarRepresentationView { .. }
                            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                            | OperationKind::ScalarStructuralField { .. }
                            | OperationKind::BooleanNot { .. }
                            | OperationKind::BooleanEqual { .. }
                            | OperationKind::IntegerEqual { .. }
                            | OperationKind::IntegerLessThan { .. }
                            | OperationKind::IntegerLessOrEqual { .. }
                            | OperationKind::IntegerBitwiseNot { .. }
                            | OperationKind::IntegerBitOp { .. }
                            | OperationKind::IntegerWiden { .. }
                            | OperationKind::IntegerExactCast { .. }
                            | OperationKind::IntegerBitwiseAnd { .. }
                            | OperationKind::IntegerBitwiseOr { .. }
                            | OperationKind::IntegerBitwiseXor { .. }
                            | OperationKind::WrappingIntegerShiftLeft { .. }
                            | OperationKind::WrappingIntegerShiftRight { .. }
                            | OperationKind::ExactIntegerShiftLeft { .. }
                            | OperationKind::ExactIntegerShiftRight { .. }
                            | OperationKind::ExactIntegerAdd { .. }
                            | OperationKind::ExactIntegerSubtract { .. }
                            | OperationKind::ExactIntegerMultiply { .. }
                            | OperationKind::ExactIntegerDivide { .. }
                            | OperationKind::ExactIntegerRemainder { .. }
                            | OperationKind::WrappingIntegerDivide { .. }
                            | OperationKind::WrappingIntegerRemainder { .. }
                            | OperationKind::SaturatingIntegerDivide { .. }
                            | OperationKind::SaturatingIntegerRemainder { .. }
                            | OperationKind::WrappingIntegerAdd { .. }
                            | OperationKind::SaturatingIntegerAdd { .. }
                            | OperationKind::WrappingIntegerSubtract { .. }
                            | OperationKind::SaturatingIntegerSubtract { .. }
                            | OperationKind::WrappingIntegerMultiply { .. }
                            | OperationKind::SaturatingIntegerMultiply { .. }
                            | OperationKind::TrappingInteger { .. }
                            | OperationKind::AtomicAccess { .. }
                            | OperationKind::ScalarSelect { .. }
                            | OperationKind::ScalarClassify { .. }
                            | OperationKind::ScalarDeclassify { .. }
                            | OperationKind::ReclassifyStorage { .. }
                            | OperationKind::AtomicFence { .. } => {}
                        }
                    }
                    match (&block.terminator, live.folded_conditionals[block_index]) {
                        (
                            Terminator::Conditional {
                                when_true,
                                when_false,
                                ..
                            },
                            Some(taken),
                        ) => {
                            let edge = if taken { when_true } else { when_false };
                            for action in &edge.cleanup_actions {
                                if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(
                                    cleanup,
                                ) = action
                                {
                                    emit(Edge::Machine(cleanup.cleanup_machine, false))?;
                                }
                            }
                        }
                        _ => {
                            for (_, cleanup) in block.terminator.cleanup_rosters() {
                                for action in cleanup {
                                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(
                                        cleanup,
                                    ) = action
                                    {
                                        emit(Edge::Machine(cleanup.cleanup_machine, false))?;
                                    }
                                }
                            }
                        }
                    }
                    if let Some(invocation) = block.terminator.module_invocation() {
                        emit(Edge::Machine(
                            invocation.callee,
                            invocation.required_contract.is_none(),
                        ))?;
                    }
                    if let Terminator::ExternalCompletion { boundary, .. } = block.terminator {
                        emit(Edge::Boundary(boundary))?;
                    }
                }
                Ok(())
            };
        use target_bound_program::worker_budget;
        let workers = worker_budget::current_workers();
        let mut scanned = Vec::new();
        let mut batch = Vec::new();
        // Only scan known reachable bodies. Store results by machine position,
        // then apply them in DFS order, including errors after earlier boundaries.
        while let Some((machine, is_direct)) = pending.pop() {
            let function_position = machine_index
                .lookup_position(machine)
                .ok_or(NativeExecutionScopeError::MissingMachine(machine))?;
            if !is_direct {
                machine_flags[function_position] &= !FLAG_DIRECT_ONLY;
            }
            if (machine_flags[function_position] & FLAG_VISITED) != 0 {
                continue;
            }
            if workers > 1
                && pending.len() >= 3
                && machine_flags[function_position] & FLAG_SCANNED == 0
            {
                let start = pending.len().saturating_sub(workers * 4);
                batch.clear();
                batch.push(function_position);
                machine_flags[function_position] |= FLAG_SCANNED;
                for &(id, _) in &pending[start..] {
                    if let Some(position) = machine_index.lookup_position(id)
                        && machine_flags[position] & (FLAG_VISITED | FLAG_SCANNED) == 0
                    {
                        machine_flags[position] |= FLAG_SCANNED;
                        batch.push(position);
                    }
                }
                if batch.len() >= 4 {
                    if scanned.is_empty() {
                        scanned.resize_with(module.machines.len(), || None);
                    }
                    batch.sort_unstable_by_key(|&position| module.machines[position].id);
                    let results = worker_budget::run_units(
                        &batch,
                        workers,
                        || (),
                        |(), _, &position| {
                            let mut edges = Vec::new();
                            let hydrated_body =
                                module.machine_body(position).map(|(slab, span)| {
                                    let mut hydrated = module.machines[position].clone();
                                    hydrated.blocks = slab.materialize_blocks(span).into();
                                    hydrated
                                });
                            let body_ref =
                                hydrated_body.as_ref().unwrap_or(&module.machines[position]);
                            let outcome = scan(body_ref, &mut |edge| {
                                edges.push(edge);
                                Ok(())
                            });
                            (edges, outcome)
                        },
                    );
                    for (&position, result) in batch.iter().zip(results) {
                        scanned[position] = Some(result);
                    }
                } else {
                    for &position in &batch {
                        machine_flags[position] &= !FLAG_SCANNED;
                    }
                }
            }
            machine_flags[function_position] &= !FLAG_SCANNED;
            machine_flags[function_position] |= FLAG_VISITED;
            machines.push(machine);
            let hydrated_body = module.machine_body(function_position).map(|(slab, span)| {
                let mut hydrated = module.machines[function_position].clone();
                hydrated.blocks = slab.materialize_blocks(span).into();
                hydrated
            });
            let body = hydrated_body
                .as_ref()
                .unwrap_or(&module.machines[function_position]);
            if body.assembly_verbatim {
                verbatim_machines.push(machine);
            }
            let requirement = body.assembly_target_requirement;
            if !requirement.accepts_target_name(target) {
                let declared = body
                    .declaration
                    .as_ref()
                    .and_then(|row| module.identities.text(row.machine.identity()))
                    .map_or_else(|| format!("{machine:?}"), |name| format!("`{name}`"));
                let architecture = requirement.architecture_name();
                return Err(NativeExecutionScopeError::TargetContext(format!(
                    "reachable machine {declared} contains checked assembly that requires {architecture}; the selected target is `{target}`"
                ).into()));
            }
            if body
                .blocks
                .iter()
                .any(|block| block.assembly_exit.is_some())
            {
                if let Some(plan) =
                    assembly_returns::bind(profile, module, body).map_err(|reason| {
                        NativeExecutionScopeError::TargetContext(
                            format!("assembly return in machine {machine:?}: {reason}").into(),
                        )
                    })?
                {
                    assembly_returns.push(plan);
                }
                if let Some(plan) = assembly_returns::bind_hardware_entry(profile, module, body)
                    .map_err(|reason| {
                        NativeExecutionScopeError::TargetContext(
                            format!("hardware-entry assembly in machine {machine:?}: {reason}")
                                .into(),
                        )
                    })?
                {
                    assembly_hardware_entries.push(plan);
                }
            }
            let mut apply = |edge| {
                match edge {
                    Edge::Machine(id, direct) => pending.push((id, direct)),
                    Edge::Callback(position) => {
                        reached_callbacks[position] = true;
                        pending
                            .push((callbacks[position].callback_thunk_artifact().entry(), false));
                    }
                    Edge::Boundary(boundary) => {
                        index.retain_boundary(module, &machine_index, boundary, &mut pending)?
                    }
                }
                Ok(())
            };
            if let Some((edges, outcome)) =
                scanned.get_mut(function_position).and_then(Option::take)
            {
                for edge in edges {
                    apply(edge)?;
                }
                outcome?;
            } else {
                scan(body, &mut apply)?;
            }
        }
        let reached_boundaries = index
            .boundaries
            .iter()
            .zip(index.reached)
            .filter_map(|((id, _), reached)| reached.then_some(*id))
            .collect();
        let emitted = ExecutionReach::new(
            machines,
            reached_boundaries,
            callbacks
                .iter()
                .zip(reached_callbacks)
                .filter_map(|(callback, reached)| {
                    reached.then_some(ReachedCallback {
                        application_index: callback.application_index(),
                        terminal_operation: callback.terminal_operation(),
                    })
                })
                .collect(),
        );
        let direct_only = machine_index
            .sorted
            .into_iter()
            .filter_map(|(id, position)| {
                let has_no_assembly_exit = if let Some((slab, span)) = module.machine_body(position)
                {
                    (0..slab.blocks(span).len())
                        .all(|block_pos| slab.block_fields(span, block_pos).assembly_exit.is_none())
                } else {
                    module.machines[position]
                        .blocks
                        .iter()
                        .all(|block| block.assembly_exit.is_none())
                };
                (machine_flags[position] == (FLAG_VISITED | FLAG_DIRECT_ONLY)
                    && has_no_assembly_exit)
                    .then_some(id)
            })
            .collect();
        Ok(Self {
            direct_only,
            assembly_returns,
            assembly_hardware_entries,
            verbatim_machines,
            prepared_workers: index.prepared_workers,
            emitted,
            selected_candidate_positions: index.selected_candidate_positions,
        })
    }
}

impl ScopeBoundaryIndex<'_> {
    fn retain_boundary(
        &mut self,
        module: &TerminalModule,
        machine_index: &DenseMachineIndex,
        boundary: BoundaryMachineId,
        pending: &mut Vec<(MachineId, bool)>,
    ) -> Result<(), NativeExecutionScopeError> {
        let index = if let Ok(raw) = usize::try_from(boundary.get())
            && let Some(&slot) = self.dense_boundary_slots.get(raw)
        {
            if slot == u32::MAX {
                return Err(NativeExecutionScopeError::MissingBoundary(boundary));
            }
            slot as usize
        } else {
            self.boundaries
                .binary_search_by_key(&boundary, |row| row.0)
                .map_err(|_| NativeExecutionScopeError::MissingBoundary(boundary))?
        };
        if std::mem::replace(&mut self.reached[index], true) {
            return Ok(());
        }
        if self.boundaries[index].1 {
            let worker =
                target_bound_program::PreparedWorker::for_boundary(self.artifact, boundary)
                    .map_err(|reason| NativeExecutionScopeError::TargetContext(reason.into()))?;
            // Preparation executes nothing. Keep the separately entered worker
            // and its callees in the image for a later step by this owner.
            pending.push((worker.shape().selected.entry_machine, false));
            self.prepared_workers.push(worker);
            return Ok(());
        }
        if self.selected_by_req.is_empty() || self.candidates_by_boundary.is_empty() {
            return Ok(());
        }
        let start = self
            .candidates_by_boundary
            .partition_point(|(candidate_boundary, _, _)| *candidate_boundary < boundary);
        let end = start
            + self.candidates_by_boundary[start..]
                .partition_point(|(candidate_boundary, _, _)| *candidate_boundary == boundary);
        let candidates = &self.candidates_by_boundary[start..end];
        if candidates.is_empty() {
            return Ok(());
        }
        let mut any_req_selected = false;
        let mut matched: Option<(usize, MachineId)> = None;
        for &(_, candidate_position, candidate) in candidates {
            let Some(req) = module.identities.text(candidate.requirement_identity) else {
                continue;
            };
            let rows = self.selected_rows(req);
            if rows.is_empty() {
                continue;
            }
            any_req_selected = true;
            if machine_index.lookup_position(candidate.candidate).is_none() {
                continue;
            }
            let provider_text = module.identities.text(candidate.provider_identity);
            let provider_decl_text = module
                .identities
                .text(candidate.provider_declaration.identity());
            let candidate_text = module.identities.text(candidate.candidate_identity);
            let is_match = rows.iter().any(|(_, row)| {
                provider_text == Some(row.provider_identity.as_ref())
                    && provider_decl_text == Some(row.provider_declaration.as_ref())
                    && candidate_text == Some(row.machine_identity.as_ref())
            });
            if is_match {
                if matched.is_some() {
                    return Err(
                        NativeExecutionScopeError::CompetingSelectedCheckedProviders(boundary),
                    );
                }
                matched = Some((candidate_position, candidate.candidate));
            }
        }
        if !any_req_selected {
            return Ok(());
        }
        let Some((candidate_pos, candidate_machine)) = matched else {
            return Err(NativeExecutionScopeError::MissingSelectedCheckedProvider(
                boundary,
            ));
        };
        self.selected_candidate_positions.push(candidate_pos);
        pending.push((candidate_machine, false));
        Ok(())
    }

    fn selected_rows(&self, requirement: &str) -> &[(&str, &SelectedProviderAdapter)] {
        let start = self
            .selected_by_req
            .partition_point(|(req, _)| *req < requirement);
        let end =
            start + self.selected_by_req[start..].partition_point(|(req, _)| *req == requirement);
        &self.selected_by_req[start..end]
    }
}

#[cfg(test)]
mod tests;
