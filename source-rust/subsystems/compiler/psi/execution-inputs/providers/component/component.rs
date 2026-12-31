//! Match the selected provider contract and carry its symbolic token waits
//! into the receiver. Only an installation for this receiver can supply facts.

mod memberships;

use semantic_vocabulary::{BoundaryMachineId, MachineId};
use terminal_codec::{TerminalArtifactView, TerminalExecutionIdentity, TerminalExecutionView};
use terminal_psi::TerminalPsiIdentity;
use terminal_semantics::synchronization::{
    PrivateWaitFailure, ProgressScope, TokenCall, TokenSummary, component_tokens,
    token_wait_failure,
};

use crate::{
    AdmittedProviderSelections, ProviderInstallationSelection, admit_provider_installation,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AdmittedComponentProvider {
    receiver: TerminalExecutionIdentity,
    receiving_boundary: BoundaryMachineId,
    provider: TerminalPsiIdentity,
    provider_boundary: BoundaryMachineId,
    candidate: MachineId,
    selection: AdmittedProviderSelections,
    progress: std::sync::Arc<TokenSummary>, // Cached synchronization/progress classification of `candidate` in `provider`.
    input_memberships: memberships::InputMemberships, // Per-parameter `(receiver_domain, provider_domain)` maps.
    result_memberships: memberships::Memberships, // `(provider_domain, receiver_domain)` map for structural results.
}

impl AdmittedComponentProvider {
    pub const fn receiver(&self) -> &TerminalExecutionIdentity {
        &self.receiver
    }
    pub const fn receiving_boundary(&self) -> BoundaryMachineId {
        self.receiving_boundary
    }
    pub const fn provider(&self) -> TerminalPsiIdentity {
        self.provider
    }
    pub const fn provider_boundary(&self) -> BoundaryMachineId {
        self.provider_boundary
    }
    pub const fn candidate(&self) -> MachineId {
        self.candidate
    }
    pub const fn selection(&self) -> &AdmittedProviderSelections {
        &self.selection
    }

    /// A nested invocation may rely on its caller only when the receiving
    /// judgment checked the exact projected input obligation.
    pub fn invocation_scope(&self) -> ProgressScope {
        self.progress.invocation_scope()
    }

    pub fn input_membership(
        &self,
        input: usize,
        domain: semantic_vocabulary::StructuralDomainId,
    ) -> Option<semantic_vocabulary::StructuralDomainId> {
        self.input_memberships
            .get(input)?
            .iter()
            .find(|(source, _)| *source == domain)
            .map(|(_, target)| *target)
    }
    pub fn result_membership(
        &self,
        domain: semantic_vocabulary::StructuralDomainId,
    ) -> Option<semantic_vocabulary::StructuralDomainId> {
        self.result_memberships
            .iter()
            .find(|(source, _)| *source == domain)
            .map(|(_, target)| *target)
    }
}

pub fn admit_component_provider<'receiver>(
    receiver: impl Into<TerminalExecutionView<'receiver>>,
    receiving_boundary: BoundaryMachineId,
    provider: TerminalArtifactView<'_>,
    selected: &ProviderInstallationSelection,
) -> Result<AdmittedComponentProvider, String> {
    let receiver = receiver.into();
    let receiving = receiver
        .module()
        .boundary_machine(receiving_boundary)
        .ok_or("component import names no receiving boundary")?;
    let supplying = provider
        .module()
        .boundary_machine(selected.boundary)
        .ok_or("component export names no producing boundary")?;
    if receiving.role != terminal_psi::BoundaryDeclarationRole::Callable
        || supplying.role != terminal_psi::BoundaryDeclarationRole::Callable
    {
        return Err("component import/export must name callable boundaries".into());
    }
    let left = &receiver.module().identities;
    let right = &provider.module().identities;
    if !left
        .text(receiving.identity)
        .zip(right.text(supplying.identity))
        .is_some_and(|(left, right)| !left.is_empty() && left == right)
        || !receiving
            .owner
            .same_identity_as(left, &supplying.owner, right)
    {
        return Err("component import/export name different requirement declarations".into());
    }
    let (Some(receiving_contract), Some(supplying_contract)) =
        (&receiving.declaration, &supplying.declaration)
    else {
        return Err("component import/export lacks a checked callable contract".into());
    };
    if !receiving_contract.same_identity_as(
        receiver.module(),
        supplying_contract,
        provider.module(),
    ) || receiving.kind != supplying.kind
        || receiving.numeric_intrinsic != supplying.numeric_intrinsic
        || receiving.completion != supplying.completion
        || receiving.unconditional_termination != supplying.unconditional_termination
        || receiving.parameter_order != supplying.parameter_order
        || receiving.scalar_parameters != supplying.scalar_parameters
    {
        return Err("component import/export checked callable contracts differ".into());
    }
    if supplying.crash_routes.iter().any(|supplied_bucket| {
        !receiving
            .crash_routes
            .iter()
            .any(|allowed_bucket| allowed_bucket.cause == supplied_bucket.cause)
    }) {
        return Err("component export declares a crash cause the receiver does not allow".into());
    }
    if !terminal_semantics::same_boundary_memberships(
        receiver.module(),
        receiving,
        provider.module(),
        supplying,
    )? {
        return Err("component import/export input or normal-result memberships differ".into());
    }
    if !terminal_semantics::boundary_result_lifetimes_match(
        receiver.module(),
        receiving,
        provider.module(),
        supplying,
    )
    .map_err(str::to_owned)?
    {
        return Err("component import/export declared result lifetimes differ".into());
    }
    let selection = admit_provider_installation(provider, std::slice::from_ref(selected))
        .map_err(|error| format!("component export provider admission: {error:?}"))?;
    let input_memberships = memberships::admit_input_memberships(
        receiver.module(),
        receiving,
        provider.module(),
        supplying,
    )?;
    let result_memberships = memberships::admit_result_memberships(
        receiver.module(),
        receiving,
        provider.module(),
        supplying,
    )?;
    Ok(AdmittedComponentProvider {
        receiver: receiver.custody_identity(),
        receiving_boundary,
        provider: provider.identity(),
        provider_boundary: selected.boundary,
        candidate: selected.candidate,
        selection,
        progress: std::sync::Arc::new(component_tokens(provider.module(), selected.candidate)),
        input_memberships,
        result_memberships,
    })
}

/// Check calls from the supplied starting point with the installed provider bodies.
/// A readiness starting point describes a conditional suffix. Only the receiving
/// interpreter can attest that its own activation actually reached those sites.
/// Only a selection admitted for this receiver can describe one of its calls.
/// Missing, opaque and unrecognized suppliers leave that call unknown.
pub fn invocation_progress_failure<'a, 'receiver, 'start>(
    receiver: impl Into<TerminalExecutionView<'receiver>>,
    start: impl Into<terminal_semantics::synchronization::ProgressStart<'start>>,
    scope: ProgressScope,
    installed: impl IntoIterator<Item = &'a AdmittedComponentProvider>,
    local: impl Fn(BoundaryMachineId) -> Option<MachineId>,
) -> Option<PrivateWaitFailure> {
    let receiver = receiver.into();
    let identity = receiver.custody_identity();
    let mut imports: Vec<_> = installed
        .into_iter()
        .filter(|supplier| supplier.receiver() == &identity)
        .collect();
    if imports.len() > 1 && !imports.is_sorted_by_key(|supplier| supplier.receiving_boundary) {
        imports.sort_unstable_by_key(|supplier| supplier.receiving_boundary);
    }
    let start = start.into();
    if imports.is_empty()
        && let terminal_semantics::synchronization::ProgressStart::Entry(entry) = start
        && prove_token_free_entry_progress(receiver.module(), entry, &local)
    {
        return None;
    }
    token_wait_failure(receiver.module(), Some(start), scope, |slot| {
        if imports.is_empty()
            || slot < imports[0].receiving_boundary
            || slot > imports[imports.len() - 1].receiving_boundary
        {
            return local(slot).map(TokenCall::Local);
        }
        let first = if imports[0].receiving_boundary == slot {
            0
        } else if imports.len() == 1 {
            return local(slot).map(TokenCall::Local);
        } else {
            1 + imports[1..].partition_point(|supplier| supplier.receiving_boundary < slot)
        };
        let Some(supplier) = imports
            .get(first)
            .filter(|supplier| supplier.receiving_boundary == slot)
        else {
            return local(slot).map(TokenCall::Local);
        };
        if imports
            .get(first + 1)
            .is_some_and(|other| other.receiving_boundary == slot)
        {
            return Some(TokenCall::UnresolvedImport);
        }
        Some(TokenCall::Imported(supplier.progress.clone()))
    })
}

/// Fail-closed fast path for `invocation_progress_failure`: returns `true`
/// only when it proves that `token_wait_failure` cannot emit any held sync
/// token, task obligation, escape, unknown callback, or overlapping-field
/// failure for `entry` with no imported components.
///
/// Walks only the machines, boundaries, and structural types reachable from
/// `entry` (relying on `TerminalExecutionView`'s canonical sorted tables),
/// falling back to the full `token_wait_failure` analysis whenever any
/// reachable construct touches synchronization tokens, tasks, callbacks,
/// dynamic machine calls, or core synchronization operations.
fn prove_token_free_entry_progress(
    module: &terminal_psi::TerminalModule,
    entry: MachineId,
    local: &impl Fn(BoundaryMachineId) -> Option<MachineId>,
) -> bool {
    if !module
        .interfaces
        .installed_interrupt_registrations
        .is_empty()
    {
        return false;
    }
    if terminal_psi::OverlappingFields::from_applications(
        &module.layouts.target_layout_applications,
    )
    .is_err()
    {
        return false;
    }
    let machines = &module.machines;
    let boundaries = &module.interfaces.boundary_machines;
    let structural_types = &module.types.structural_types;
    fn build_dense_u32(ids: impl Iterator<Item = u64>, count: usize) -> Vec<u32> {
        let bound = count.saturating_mul(4).saturating_add(64);
        let mut table: Vec<u32> = Vec::new();
        for (slot_index, raw_id) in ids.enumerate() {
            if let Ok(raw) = usize::try_from(raw_id)
                && raw < bound
                && let Ok(slot) = u32::try_from(slot_index)
            {
                if raw >= table.len() {
                    table.resize(raw + 1, u32::MAX);
                }
                table[raw] = slot;
            }
        }
        table
    }
    let dense_machine_slots = build_dense_u32(
        machines.iter().map(|machine| machine.id.get()),
        machines.len(),
    );
    let lookup_machine = |id: MachineId| -> Option<usize> {
        if let Ok(raw) = usize::try_from(id.get())
            && let Some(&slot) = dense_machine_slots.get(raw)
        {
            return (slot != u32::MAX).then_some(slot as usize);
        }
        machines
            .binary_search_by_key(&id, |machine| machine.id)
            .ok()
    };
    let dense_type_slots = build_dense_u32(
        structural_types.iter().map(|row| row.id.get()),
        structural_types.len(),
    );
    let lookup_structural_type = |id: semantic_vocabulary::StructuralTypeId| -> Option<usize> {
        if let Ok(raw) = usize::try_from(id.get())
            && let Some(&slot) = dense_type_slots.get(raw)
        {
            return (slot != u32::MAX).then_some(slot as usize);
        }
        structural_types
            .binary_search_by_key(&id, |row| row.id)
            .ok()
    };
    let is_token_or_task_declaration = |declaration: &str| -> bool {
        matches!(
            declaration,
            "toolchain::Guard"
                | "toolchain::ReleaseSeal"
                | "toolchain::Obligation"
                | "toolchain::Completion"
                | "toolchain::FulfillmentSeal"
                | "toolchain::ChannelSender"
                | "toolchain::CloseSeal"
                | "toolchain::ChannelReceiver"
                | "toolchain::ReceiverCloseSeal"
                | "toolchain::Channel"
                | "toolchain::Permit"
                | "toolchain::CapacitySeal"
                | "toolchain::InterruptMaskGuard"
        ) || declaration.contains("concurrency/task.omg::Task")
    };
    let Some(entry_slot) = lookup_machine(entry) else {
        return false;
    };
    let has_any_token_type = structural_types.iter().any(|declaration| {
        module
            .identities
            .text(declaration.declaration_identity)
            .is_some_and(is_token_or_task_declaration)
    });
    let boundary_forbidden: Vec<bool> = boundaries
        .iter()
        .map(|boundary_decl| {
            if let Some(declaration) = &boundary_decl.declaration
                && (matches!(
                    declaration.execution,
                    terminal_psi::CheckedBoundaryExecution::OwnedActivation(_)
                ) || declaration.execution.static_interrupt_operation().is_some())
            {
                return true;
            }
            module
                .identities
                .text(boundary_decl.identity)
                .is_some_and(|name| {
                    name == "TaskRuntime::start"
                        || name.starts_with("TaskRuntime::start#")
                        || name == "TaskRuntime::try_start"
                        || name.starts_with("TaskRuntime::try_start#")
                        || name == "TaskLifecycle::finish"
                        || name.starts_with("TaskLifecycle::finish#")
                        || name == "TaskLifecycle::request_cancel"
                        || name.starts_with("TaskLifecycle::request_cancel#")
                })
        })
        .collect();
    let dense_boundary_slots =
        build_dense_u32(boundaries.iter().map(|row| row.id.get()), boundaries.len());
    let lookup_boundary_slot = |id: BoundaryMachineId| -> Option<usize> {
        if let Ok(raw) = usize::try_from(id.get())
            && let Some(&slot) = dense_boundary_slots.get(raw)
        {
            return (slot != u32::MAX).then_some(slot as usize);
        }
        boundaries.binary_search_by_key(&id, |row| row.id).ok()
    };
    let mut callback_sites: Vec<(MachineId, semantic_vocabulary::OperationId)> = module
        .interfaces
        .callback_applications
        .iter()
        .map(|application| (application.registrar_machine, application.registrar))
        .collect();
    if callback_sites.len() > 1 {
        callback_sites.sort_unstable();
        callback_sites.dedup();
    }
    const SMALL_VISITED_LIMIT: usize = 32;
    let mark_visited =
        |slot: usize, small: &mut Vec<usize>, dense: &mut Vec<bool>, total: usize| -> bool {
            if !dense.is_empty() {
                let visited = &mut dense[slot];
                if *visited {
                    return false;
                }
                *visited = true;
                return true;
            }
            if small.contains(&slot) {
                return false;
            }
            if small.len() < SMALL_VISITED_LIMIT {
                small.push(slot);
                return true;
            }
            dense.resize(total, false);
            for &existing in small.iter() {
                dense[existing] = true;
            }
            small.clear();
            dense[slot] = true;
            true
        };
    let mut visited_machines_small: Vec<usize> = Vec::with_capacity(16);
    let mut visited_machines_dense: Vec<bool> = Vec::new();
    let mut visited_types_small: Vec<usize> = Vec::new();
    let mut visited_types_dense: Vec<bool> = Vec::new();
    let mut type_worklist: Vec<semantic_vocabulary::StructuralTypeId> = Vec::new();
    let mut check_types = |type_worklist: &mut Vec<semantic_vocabulary::StructuralTypeId>| -> bool {
        while let Some(type_id) = type_worklist.pop() {
            let Some(type_slot) = lookup_structural_type(type_id) else {
                return false;
            };
            if !mark_visited(
                type_slot,
                &mut visited_types_small,
                &mut visited_types_dense,
                structural_types.len(),
            ) {
                continue;
            }
            let declaration = &structural_types[type_slot];
            if let Some(name) = module.identities.text(declaration.declaration_identity)
                && is_token_or_task_declaration(name)
            {
                return false;
            }
            match &declaration.shape {
                terminal_psi::StructuralTypeShape::FixedArray { element, .. }
                | terminal_psi::StructuralTypeShape::ElementView { element, .. }
                | terminal_psi::StructuralTypeShape::Reference {
                    referent: element, ..
                } => type_worklist.push(*element),
                terminal_psi::StructuralTypeShape::Record { .. }
                | terminal_psi::StructuralTypeShape::Sum { .. }
                | terminal_psi::StructuralTypeShape::Mixed { .. }
                | terminal_psi::StructuralTypeShape::TargetSum { .. } => {
                    for field in declaration.shape.fields() {
                        if let Some(child) =
                            field.field_type.as_structural().or(field.inline_carrier)
                        {
                            type_worklist.push(child);
                        }
                    }
                }
                terminal_psi::StructuralTypeShape::Opaque
                | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                | terminal_psi::StructuralTypeShape::ByteSequence(_)
                | terminal_psi::StructuralTypeShape::AtomicCell(_)
                | terminal_psi::StructuralTypeShape::TypeParameter => {}
            }
        }
        true
    };
    let has_callbacks = !callback_sites.is_empty();
    let scan_machine = |slot: usize,
                        next_slots: &mut Vec<usize>,
                        reached_boundaries: &mut Vec<BoundaryMachineId>,
                        next_types: &mut Vec<semantic_vocabulary::StructuralTypeId>|
     -> bool {
        let machine = &machines[slot];
        if let Some(declaration) = &machine.declaration
            && let Some(owner) = module.identities.text(declaration.machine.identity())
            && owner.contains("concurrency/synchronization.omg::")
        {
            return false;
        }
        if has_any_token_type {
            next_types.extend(
                machine
                    .structural_parameters
                    .iter()
                    .map(|parameter| parameter.structural_type),
            );
            if let Some(result) = machine.result.structural() {
                next_types.push(result.structural_type);
            }
        }
        for block in &machine.blocks {
            if has_any_token_type {
                next_types.extend(
                    block
                        .structural_parameters
                        .iter()
                        .map(|parameter| parameter.structural_type),
                );
            }
            for operation in &block.operations {
                if has_any_token_type && let Some(result) = operation.result.structural() {
                    next_types.push(result.structural_type);
                }
                match &operation.kind {
                    terminal_psi::OperationKind::CallMachine { .. }
                    | terminal_psi::OperationKind::SelectMachine { .. }
                    | terminal_psi::OperationKind::RegisterAccess {
                        event: terminal_psi::RegisterAccessEvent::InterruptControl { .. },
                        ..
                    } => return false,
                    terminal_psi::OperationKind::BoundaryCall { boundary, .. } => {
                        if has_callbacks
                            && callback_sites
                                .binary_search(&(machine.id, operation.id))
                                .is_ok()
                        {
                            return false;
                        }
                        let Some(boundary_slot) = lookup_boundary_slot(*boundary) else {
                            return false;
                        };
                        if boundary_forbidden[boundary_slot] {
                            return false;
                        }
                        reached_boundaries.push(*boundary);
                    }
                    terminal_psi::OperationKind::Call { callee, .. }
                    | terminal_psi::OperationKind::CallUnit { callee, .. }
                    | terminal_psi::OperationKind::CallStructuralScalar { callee, .. }
                    | terminal_psi::OperationKind::CallStructural { callee, .. }
                    | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                        callee,
                        ..
                    } => {
                        let Some(callee_slot) = lookup_machine(*callee) else {
                            return false;
                        };
                        next_slots.push(callee_slot);
                    }
                    terminal_psi::OperationKind::CpuSupports { .. }
                    | terminal_psi::OperationKind::ActivateTaskRegister { .. }
                    | terminal_psi::OperationKind::PackedIntegerUnary { .. }
                    | terminal_psi::OperationKind::PackedIntegerBinary { .. }
                    | terminal_psi::OperationKind::PackedIntegerTernary { .. }
                    | terminal_psi::OperationKind::PackedFloatUnary { .. }
                    | terminal_psi::OperationKind::PackedFloatBinary { .. }
                    | terminal_psi::OperationKind::PackedFloatTernary { .. }
                    | terminal_psi::OperationKind::ReadTaskRegister { .. }
                    | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
                    | terminal_psi::OperationKind::ReadSegmentSelector { .. }
                    | terminal_psi::OperationKind::ReadScalarApplication { .. }
                    | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
                    | terminal_psi::OperationKind::MachineAddress { .. }
                    | terminal_psi::OperationKind::BorrowAt { .. }
                    | terminal_psi::OperationKind::UpgradeMutability { .. }
                    | terminal_psi::OperationKind::StorageAddress { .. }
                    | terminal_psi::OperationKind::StorageAlignment { .. }
                    | terminal_psi::OperationKind::FixedArrayLength { .. }
                    | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                    | terminal_psi::OperationKind::FxState { .. }
                    | terminal_psi::OperationKind::EstablishAccessReference { .. }
                    | terminal_psi::OperationKind::EstablishReference { .. }
                    | terminal_psi::OperationKind::ReleaseReference { .. }
                    | terminal_psi::OperationKind::EstablishScalarArray { .. }
                    | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                    | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                    | terminal_psi::OperationKind::SplitActivationClaim { .. }
                    | terminal_psi::OperationKind::MergeActivationClaim { .. }
                    | terminal_psi::OperationKind::EstablishStructuralArray { .. }
                    | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
                    | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
                    | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
                    | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
                    | terminal_psi::OperationKind::ByteSequenceStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
                    | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
                    | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
                    | terminal_psi::OperationKind::MoveStructuralField { .. }
                    | terminal_psi::OperationKind::StoreStructuralField { .. }
                    | terminal_psi::OperationKind::EstablishScalarCase { .. }
                    | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                    | terminal_psi::OperationKind::StructuralCaseMembership { .. }
                    | terminal_psi::OperationKind::MoveStructuralValue { .. }
                    | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
                    | terminal_psi::OperationKind::TransformContent { .. }
                    | terminal_psi::OperationKind::StructuralLeafCopy { .. }
                    | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
                    | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
                    | terminal_psi::OperationKind::ByteSequenceLength { .. }
                    | terminal_psi::OperationKind::ByteSequenceRead { .. }
                    | terminal_psi::OperationKind::ByteSequenceWrite { .. }
                    | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
                    | terminal_psi::OperationKind::ByteSequencePredicate { .. }
                    | terminal_psi::OperationKind::ByteSequenceEqual { .. }
                    | terminal_psi::OperationKind::EstablishElementView { .. }
                    | terminal_psi::OperationKind::EstablishMutableElementView { .. }
                    | terminal_psi::OperationKind::ElementViewLength { .. }
                    | terminal_psi::OperationKind::ElementViewRead { .. }
                    | terminal_psi::OperationKind::ElementViewSubslice { .. }
                    | terminal_psi::OperationKind::ElementViewFixedArray { .. }
                    | terminal_psi::OperationKind::ElementViewWrite { .. }
                    | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                    | terminal_psi::OperationKind::EstablishRecord { .. }
                    | terminal_psi::OperationKind::PortWrite { .. }
                    | terminal_psi::OperationKind::RegisterAccess { .. }
                    | terminal_psi::OperationKind::IntegerConstant { .. }
                    | terminal_psi::OperationKind::BooleanConstant { .. }
                    | terminal_psi::OperationKind::IeeeFloatConstant { .. }
                    | terminal_psi::OperationKind::FloatResultPolicy { .. }
                    | terminal_psi::OperationKind::IeeeFloatCompare { .. }
                    | terminal_psi::OperationKind::ScalarRepresentationView { .. }
                    | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | terminal_psi::OperationKind::ScalarStructuralField { .. }
                    | terminal_psi::OperationKind::BooleanNot { .. }
                    | terminal_psi::OperationKind::BooleanEqual { .. }
                    | terminal_psi::OperationKind::IntegerEqual { .. }
                    | terminal_psi::OperationKind::IntegerLessThan { .. }
                    | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
                    | terminal_psi::OperationKind::IntegerBitOp { .. }
                    | terminal_psi::OperationKind::IntegerWiden { .. }
                    | terminal_psi::OperationKind::IntegerExactCast { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
                    | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
                    | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
                    | terminal_psi::OperationKind::ExactIntegerAdd { .. }
                    | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
                    | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
                    | terminal_psi::OperationKind::ExactIntegerDivide { .. }
                    | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
                    | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
                    | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
                    | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
                    | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
                    | terminal_psi::OperationKind::TrappingInteger { .. }
                    | terminal_psi::OperationKind::AtomicAccess { .. }
                    | terminal_psi::OperationKind::ScalarSelect { .. }
                    | terminal_psi::OperationKind::ScalarClassify { .. }
                    | terminal_psi::OperationKind::ScalarDeclassify { .. }
                    | terminal_psi::OperationKind::ReclassifyStorage { .. }
                    | terminal_psi::OperationKind::AtomicFence { .. } => {}
                }
            }
            match &block.terminator {
                terminal_psi::Terminator::ExternalCompletion { boundary, .. } => {
                    let Some(boundary_slot) = lookup_boundary_slot(*boundary) else {
                        return false;
                    };
                    if boundary_forbidden[boundary_slot] {
                        return false;
                    }
                    reached_boundaries.push(*boundary);
                }
                terminal_psi::Terminator::InvokeNoNormal { callee, .. } => {
                    let Some(callee_slot) = lookup_machine(*callee) else {
                        return false;
                    };
                    next_slots.push(callee_slot);
                }
                terminal_psi::Terminator::Jump { .. }
                | terminal_psi::Terminator::Conditional { .. }
                | terminal_psi::Terminator::StructuralCase { .. }
                | terminal_psi::Terminator::Return { .. }
                | terminal_psi::Terminator::ReturnUnit { .. }
                | terminal_psi::Terminator::ReturnStructural { .. }
                | terminal_psi::Terminator::Crash { .. }
                | terminal_psi::Terminator::EliminateEmpty { .. }
                | terminal_psi::Terminator::PrivilegeExit { .. } => {}
            }
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    if let Some(callee) = action.invoked_machine() {
                        let Some(callee_slot) = lookup_machine(callee) else {
                            return false;
                        };
                        next_slots.push(callee_slot);
                    }
                }
            }
        }
        true
    };
    let _ = mark_visited(
        entry_slot,
        &mut visited_machines_small,
        &mut visited_machines_dense,
        machines.len(),
    );
    let workers = worker_budget::current_workers().max(1);
    let mut frontier = vec![entry_slot];
    let mut next_frontier: Vec<usize> = Vec::new();
    let mut local_slots: Vec<usize> = Vec::new();
    let mut local_boundaries: Vec<BoundaryMachineId> = Vec::new();
    let mut visited_boundaries = vec![false; boundaries.len()];
    while !frontier.is_empty() {
        next_frontier.clear();
        let mut merge_machine =
            |slots: &[usize],
             reached: &[BoundaryMachineId],
             types: &mut Vec<semantic_vocabulary::StructuralTypeId>| {
                for &callee_slot in slots {
                    if mark_visited(
                        callee_slot,
                        &mut visited_machines_small,
                        &mut visited_machines_dense,
                        machines.len(),
                    ) {
                        next_frontier.push(callee_slot);
                    }
                }
                for &boundary in reached {
                    let Some(boundary_slot) = lookup_boundary_slot(boundary) else {
                        return false;
                    };
                    if std::mem::replace(&mut visited_boundaries[boundary_slot], true) {
                        continue;
                    }
                    if let Some(callee) = local(boundary) {
                        let Some(callee_slot) = lookup_machine(callee) else {
                            return false;
                        };
                        if mark_visited(
                            callee_slot,
                            &mut visited_machines_small,
                            &mut visited_machines_dense,
                            machines.len(),
                        ) {
                            next_frontier.push(callee_slot);
                        }
                    }
                }
                !has_any_token_type || check_types(types)
            };
        if workers <= 1 || frontier.len() < 4 {
            for &slot in &frontier {
                local_slots.clear();
                local_boundaries.clear();
                if !scan_machine(
                    slot,
                    &mut local_slots,
                    &mut local_boundaries,
                    &mut type_worklist,
                ) {
                    return false;
                }
                if !merge_machine(&local_slots, &local_boundaries, &mut type_worklist) {
                    return false;
                }
            }
        } else {
            use worker_budget::prelude::*;
            let chunk_size = frontier.len().div_ceil(workers).max(1);
            let wave_outcomes = frontier
                .par_chunks(chunk_size)
                .map(|chunk| {
                    let mut chunk_slots = Vec::new();
                    let mut chunk_boundaries = Vec::new();
                    let mut chunk_types = Vec::new();
                    let mut ends = Vec::with_capacity(chunk.len());
                    for &slot in chunk {
                        if !scan_machine(
                            slot,
                            &mut chunk_slots,
                            &mut chunk_boundaries,
                            &mut chunk_types,
                        ) {
                            break;
                        }
                        ends.push((chunk_slots.len(), chunk_boundaries.len(), chunk_types.len()));
                    }
                    (ends, chunk_slots, chunk_boundaries, chunk_types)
                })
                .collect_vec();
            // Preserve the serial order of direct calls, local boundary calls,
            // type checks and refusals, even within a single worker chunk.
            for (chunk, (ends, slots, reached, types)) in
                frontier.chunks(chunk_size).zip(wave_outcomes)
            {
                let mut start = (0, 0, 0);
                let complete = ends.len() == chunk.len();
                for end in ends {
                    type_worklist.extend_from_slice(&types[start.2..end.2]);
                    if !merge_machine(
                        &slots[start.0..end.0],
                        &reached[start.1..end.1],
                        &mut type_worklist,
                    ) {
                        return false;
                    }
                    start = end;
                }
                if !complete {
                    return false;
                }
            }
        }
        std::mem::swap(&mut frontier, &mut next_frontier);
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BlockId, ContractId, EdgeId, Termination};
    use terminal_psi::{
        Block, BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryMachineResult, BoundaryRequirementKind, CheckedBoundaryCallable,
        CheckedBoundaryExecution, CheckedMachineDeclaration, MachineContract,
        NominalDeclarationIdentity, ProviderCandidateConformance, ProviderRefinement,
        ProviderSignature, RegisterTargetApplicability, TerminalIdentityTableBuilder,
        TerminalMachine, TerminalModule, Terminator,
    };

    fn component_artifact(
        role: BoundaryDeclarationRole,
        kind: BoundaryRequirementKind,
    ) -> (
        terminal_codec::CanonicalTerminalArtifact,
        BoundaryMachineId,
        ProviderInstallationSelection,
    ) {
        let boundary_id = BoundaryMachineId::new(1).unwrap();
        let entry_id = MachineId::new(1).unwrap();
        let candidate_id = MachineId::new(2).unwrap();
        let mut module = TerminalModule::for_entry(entry_id);
        let mut identities = TerminalIdentityTableBuilder::default();
        let req_id = identities.intern("pkg::Work::run");
        let prov_id = identities.intern("pkg::Impl::run");
        let prov_declaration = identities.intern("pkg::Impl");
        let owner_id = identities.intern("pkg::Work");
        module.identities = identities.build();

        let nominal_owner = NominalDeclarationIdentity::new(owner_id);
        module
            .interfaces
            .boundary_machines
            .push(BoundaryMachineDeclaration {
                id: boundary_id,
                identity: req_id,
                owner: nominal_owner.clone(),
                role,
                kind,
                completion: BoundaryCompletion::NormalReturn,
                unconditional_termination: true,
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
                result_lifetimes: None,
                requires: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service: None,
                published_service_ceiling: Vec::new(),
                published_synchronous_entries: Vec::new(),
                declaration: Some(CheckedBoundaryCallable {
                    service_declaration: [1; 32],
                    execution: CheckedBoundaryExecution::Provider,
                    method_arguments: Vec::new(),
                    operational_dependencies: None,
                    source: CheckedMachineDeclaration {
                        crypto_round: None,
                        machine: nominal_owner.clone(),
                        state: nominal_owner,
                        semantic_declaration: req_id,
                        callable: req_id,
                        result_type: req_id,
                        parameter_types: Vec::new(),
                        contract: [1; 32],
                        published_may_suspend: false,
                        published_may_block: false,
                        specialization: None,
                    },
                }),
                numeric_intrinsic: None,
            });

        let empty_machine = |id: MachineId, contract_id: u64| {
            let mut contract = MachineContract::empty(ContractId::new(contract_id).unwrap());
            contract.termination = Termination::Terminates;
            let entry_block = BlockId::new(1).unwrap();
            TerminalMachine {
                id,
                entry: entry_block,
                blocks: vec![Block::plain(
                    entry_block,
                    Vec::new(),
                    Terminator::ReturnUnit {
                        edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new().into(),
                    },
                )]
                .into(),
                contract,
                assembly_target_requirement: RegisterTargetApplicability::Any,
                assembly_verbatim: false,
                attachment: None,
                ranked_scc: None,
                call_formations: Default::default(),
                structural_places: Default::default(),
                block_entry_claims: Default::default(),
                loan_completions: Default::default(),
                content_identity_reshuffles: Default::default(),
                content_partition_compositions: Default::default(),
            }
        };
        module.machines.push(empty_machine(entry_id, 1));
        module.machines.push(empty_machine(candidate_id, 2));

        module
            .interfaces
            .provider_candidates
            .push(ProviderCandidateConformance {
                boundary: boundary_id,
                requirement_identity: req_id,
                source_requirement_identity: req_id,
                declaration_application: Default::default(),
                receiving_application: Default::default(),
                receiving_region_arguments: Vec::new(),
                provider_identity: prov_id,
                provider_declaration: NominalDeclarationIdentity::new(prov_declaration),
                candidate_identity: prov_id,
                source_candidate_identity: prov_id,
                source_candidate_package_identity: None,
                candidate: candidate_id,
                signature: ProviderSignature {
                    parameters: Vec::new(),
                },
                refinement: ProviderRefinement {
                    positional_parameters: Vec::new(),
                    required_domains: Vec::new(),
                    realized_service_ceiling: Vec::new(),
                },
            });

        let code = terminal_codec::ClosedTerminalModule::new(module).unwrap();
        let identity = code.identity();
        let record = terminal_codec::PsiOptimizationExecutionRecord::new(
            Default::default(),
            identity,
            identity,
        )
        .unwrap();
        let artifact =
            terminal_codec::CanonicalTerminalArtifact::from_closed_parts(code, record, None)
                .unwrap();
        let selection = ProviderInstallationSelection {
            boundary: boundary_id,
            provider_identity: "pkg::Impl::run".into(),
            provider_declaration: "pkg::Impl".into(),
            candidate: candidate_id,
        };
        (artifact, boundary_id, selection)
    }

    #[test]
    fn admit_component_provider_rejects_non_callable_role_and_kind_mismatch() {
        let (callable, slot, selection) = component_artifact(
            BoundaryDeclarationRole::Callable,
            BoundaryRequirementKind::Trait,
        );
        assert!(
            admit_component_provider(callable.view(), slot, callable.view(), &selection).is_ok()
        );

        let (evidence, _, _) = component_artifact(
            BoundaryDeclarationRole::ContractEvidence,
            BoundaryRequirementKind::Trait,
        );
        let role_err = admit_component_provider(evidence.view(), slot, callable.view(), &selection)
            .unwrap_err();
        assert!(role_err.contains("callable boundaries"), "{role_err}");

        let (operator_kind, _, _) = component_artifact(
            BoundaryDeclarationRole::Callable,
            BoundaryRequirementKind::Operator,
        );
        let kind_err =
            admit_component_provider(callable.view(), slot, operator_kind.view(), &selection)
                .unwrap_err();
        assert!(kind_err.contains("callable contracts differ"), "{kind_err}");
    }

    #[test]
    fn admit_component_provider_rejects_disallowed_export_crash_causes() {
        let (receiver, slot, selection) = component_artifact(
            BoundaryDeclarationRole::Callable,
            BoundaryRequirementKind::Trait,
        );
        let mut crashing_module = receiver.view().module().clone();
        crashing_module.interfaces.boundary_machines[0]
            .crash_routes
            .push(terminal_psi::CrashRouteBucket {
                cause: semantic_vocabulary::CrashCause::Trap,
                alternatives: vec![terminal_psi::CrashRouteGuard::Truth],
            });
        let code = terminal_codec::ClosedTerminalModule::new(crashing_module).unwrap();
        let identity = code.identity();
        let record = terminal_codec::PsiOptimizationExecutionRecord::new(
            Default::default(),
            identity,
            identity,
        )
        .unwrap();
        let crashing_provider =
            terminal_codec::CanonicalTerminalArtifact::from_closed_parts(code, record, None)
                .unwrap();

        let err =
            admit_component_provider(receiver.view(), slot, crashing_provider.view(), &selection)
                .unwrap_err();
        assert!(err.contains("crash cause"), "{err}");
        // Matching crash causes on both sides remain admitted.
        assert!(
            admit_component_provider(
                crashing_provider.view(),
                slot,
                crashing_provider.view(),
                &selection,
            )
            .is_ok()
        );
    }

    #[test]
    fn prove_token_free_entry_progress_is_reachability_scoped_and_fails_closed() {
        let (artifact, boundary_id, _) = component_artifact(
            BoundaryDeclarationRole::Callable,
            BoundaryRequirementKind::Trait,
        );
        let module = artifact.view().module();
        let entry = MachineId::new(1).unwrap();
        assert!(prove_token_free_entry_progress(module, entry, &|_| None));

        // An unreachable synchronization machine must not force a false negative on a token-free entry.
        let mut with_unreachable_sync = module.clone();
        let mut sync_machine = with_unreachable_sync.machines[0].clone();
        let sync_id = MachineId::new(3).unwrap();
        sync_machine.id = sync_id;
        let mut table = TerminalIdentityTableBuilder::for_invocation();
        for index in 0u32..16 {
            if let Some(text) = with_unreachable_sync
                .identities
                .text(terminal_psi::TerminalIdentityIndex(index))
            {
                table.intern(text);
            }
        }
        let sync_name = table.intern("concurrency/synchronization.omg::Channel::send");
        with_unreachable_sync.identities = table.build();
        let nominal_sync = NominalDeclarationIdentity::new(sync_name);
        sync_machine.declaration = Some(CheckedMachineDeclaration {
            crypto_round: None,
            machine: nominal_sync.clone(),
            state: nominal_sync,
            semantic_declaration: sync_name,
            callable: sync_name,
            result_type: sync_name,
            parameter_types: Vec::new(),
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        });
        with_unreachable_sync.machines.push(sync_machine);
        assert!(prove_token_free_entry_progress(
            &with_unreachable_sync,
            entry,
            &|_| None
        ));

        // Reaching that synchronization machine via ExternalCompletion must fail closed (`false`).
        with_unreachable_sync.machines[0].blocks[0].terminator = Terminator::ExternalCompletion {
            edge: EdgeId::new(2).unwrap(),
            boundary: boundary_id,
            kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
            frontier_lower_bound: Vec::new().into(),
        };
        assert!(!prove_token_free_entry_progress(
            &with_unreachable_sync,
            entry,
            &|b| (b == boundary_id).then_some(sync_id)
        ));
    }
    #[test]
    fn token_free_frontiers_agree_across_budgets() {
        let (artifact, _, _) = component_artifact(
            BoundaryDeclarationRole::Callable,
            BoundaryRequirementKind::Trait,
        );
        let mut module = artifact.view().module().clone();
        let entry = MachineId::new(1).unwrap();
        for identity in 3..=20 {
            let mut body = module.machines[0].clone();
            body.id = MachineId::new(identity).unwrap();
            module.machines.push(body);
        }
        for identity in 3..=20 {
            module.machines[0].blocks[0]
                .operations
                .push(terminal_psi::Operation::unsuspended(
                    semantic_vocabulary::OperationId::new(identity).unwrap(),
                    terminal_psi::OperationResult::Unit,
                    terminal_psi::OperationKind::Call {
                        callee: MachineId::new(identity).unwrap(),
                        arguments: Vec::new().into(),
                        erased_arguments: Vec::new().into(),
                        erased_proof_arguments: Vec::new().into(),
                        requirement_obligations: Vec::new().into(),
                        crash_continuations: Vec::new().into(),
                    },
                ));
        }
        let check = |module: &TerminalModule, expected| {
            for workers in [1, 16] {
                assert_eq!(
                    worker_budget::ExecutionBudget::with_workers(workers)
                        .unwrap()
                        .run(|| prove_token_free_entry_progress(module, entry, &|_| None)),
                    expected
                );
            }
        };
        check(&module, true);
        let mut invalid = module.machines[0].blocks[0].operations[0].clone();
        if let terminal_psi::OperationKind::Call { callee, .. } = &mut invalid.kind {
            *callee = MachineId::new(100).unwrap();
        }
        module.machines[15].blocks[0].operations.push(invalid);
        check(&module, false);
    }
}
