// Whole-module synchronization row traversal and operation classification.

use super::SynchronizationRow;
use super::admission::{
    borrow_reach_matches, declared_policies, has_registrar, review_registrations,
};
use super::transfers;
use semantic_vocabulary::ExternalCompletionKind;
use terminal_psi::{OperationKind, TargetMachineCallable, TerminalModule, Terminator};

/// Visit the same ordered rows for publication, reload and pre-invocation
/// dispatch classification. No reachability pruning or observed effects.
pub fn visit(
    module: &TerminalModule,
    record: impl FnMut(Option<&terminal_psi::TerminalMachine>, SynchronizationRow),
) {
    visit_inventory(module, module.entry, false, record);
}

/// An installed serial entry cannot execute a registrar. Check the whole
/// registration inventory first, then close the entry over every possible
/// local target, including cleanup, descriptor and provider calls.
fn serial_closure(
    module: &TerminalModule,
    entry: Option<TargetMachineCallable>,
) -> Option<Vec<bool>> {
    let Some(TargetMachineCallable::Machine(root)) = entry else {
        return None;
    };
    let applications = &module.interfaces.callback_applications;
    if declared_policies(module).any(|policy| policy == root)
        || !module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
        || review_registrations(module).is_err()
    {
        return None;
    }
    let live = installation_closure(module, root)?;
    for application in applications {
        if live[module.machine_position(application.registrar_machine)?] {
            return None;
        }
    }
    Some(live)
}

/// Follow every possible local callee. An absent target or unmodeled
/// activation cannot establish dormancy.
pub(super) fn installation_closure(
    module: &TerminalModule,
    root: semantic_vocabulary::MachineId,
) -> Option<Vec<bool>> {
    use terminal_psi::TerminalAffineCleanupAction as Cleanup;
    let mut seen = vec![false; module.machines.len()];
    let mut pending = vec![root];
    let mut catalog = false;
    while let Some(id) = pending.pop() {
        let index = module.machine_position(id)?;
        if std::mem::replace(&mut seen[index], true) {
            continue;
        }
        let body = &module.machines[index];
        pending.extend(body.module_invocations().map(|call| call.inputs.callee));
        for call in body.boundary_invocations() {
            if !module
                .boundary_machine(call.boundary)
                .is_some_and(|boundary| {
                    !matches!(
                        boundary.declaration.as_ref().map(|decl| decl.execution),
                        Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(_))
                    )
                })
            {
                return None;
            }
            pending.extend(
                module
                    .interfaces
                    .provider_candidates
                    .iter()
                    .filter(|candidate| candidate.boundary == call.boundary)
                    .map(|candidate| candidate.candidate),
            );
        }
        if !catalog
            && body
                .operations()
                .any(|instruction| instruction.kind.callable_invocation().is_some())
        {
            catalog = true;
            pending.extend(
                module
                    .execution
                    .callables
                    .descriptors
                    .iter()
                    .map(|descriptor| descriptor.machine),
            );
        }
        for block in &body.blocks {
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    match action {
                        Cleanup::InvokeOwned(call) => pending.push(call.cleanup_machine),
                        Cleanup::RetireHome(_)
                        | Cleanup::DiscardRoot(_)
                        | Cleanup::DiscardResidual(_) => {}
                    }
                }
            }
        }
    }
    Some(seen)
}

/// Recheck dormancy at the actual installed root. Publication and artifact
/// projections retain the global registration obligation.
pub fn visit_at(
    module: &TerminalModule,
    entry: Option<TargetMachineCallable>,
    record: impl FnMut(Option<&terminal_psi::TerminalMachine>, SynchronizationRow),
) {
    visit_inventory(module, entry, true, record);
}

pub(super) struct CatalogLocalAdmission {
    static_descriptors_local: bool,
    has_static_descriptors: bool,
    provider_loader_contracts: Box<[semantic_vocabulary::CallableContractId]>,
}

impl CatalogLocalAdmission {
    pub(super) fn inspect(module: &TerminalModule) -> Self {
        let descriptors = &module.execution.callables.descriptors;
        let has_static_descriptors = !descriptors.is_empty();
        let static_descriptors_local = if !has_static_descriptors {
            true
        } else {
            let mut ids: Vec<_> = module.machines.iter().map(|machine| machine.id).collect();
            if !ids.is_sorted() {
                ids.sort_unstable();
            }
            descriptors
                .iter()
                .all(|descriptor| ids.binary_search(&descriptor.machine).is_ok())
        };
        let mut contracts = Vec::new();
        for boundary in &module.interfaces.boundary_machines {
            if let Some(terminal_semantics::HostedProviderLoaderShape {
                operations:
                    terminal_semantics::ProviderOperationsShape::CallableRecord { operations, .. },
                ..
            }) = terminal_semantics::hosted_provider_loader(module, boundary)
            {
                for operation in operations.iter() {
                    contracts.push(operation.contract_id);
                }
            }
        }
        contracts.sort_unstable();
        contracts.dedup();
        Self {
            static_descriptors_local,
            has_static_descriptors,
            provider_loader_contracts: contracts.into_boxed_slice(),
        }
    }

    pub(super) fn admits(&self, contract: Option<semantic_vocabulary::CallableContractId>) -> bool {
        self.static_descriptors_local
            && (self.has_static_descriptors
                || contract
                    .is_some_and(|id| self.provider_loader_contracts.binary_search(&id).is_ok()))
    }
}

pub(super) fn visit_inventory(
    module: &TerminalModule,
    entry: Option<TargetMachineCallable>,
    serial: bool,
    mut record: impl FnMut(Option<&terminal_psi::TerminalMachine>, SynchronizationRow),
) {
    let closure = std::cell::LazyCell::new(|| serial_closure(module, entry));
    let caller = matches!(entry, Some(TargetMachineCallable::Machine(id)) if module.caller_owned_transfers(id));
    // Ordinary modules without claims or suspension rows need no second walk.
    let transfer = std::cell::LazyCell::new(|| caller || transfers::direct(module, &[]));
    emit_global_rows(
        module,
        entry,
        serial && closure.is_some(),
        caller,
        || *transfer,
        &mut |row| record(None, row),
    );
    // Compute the catalog obligation once, and only for modules with
    // indirect calls. Every static descriptor must select a local body, and
    // an empty static catalog is only admitted for contracts produced by an
    // authenticated `{omega}/language/core/types/provider.omg`
    // `ProviderLoader::load_provider` boundary.
    let catalog_admission = std::cell::LazyCell::new(|| CatalogLocalAdmission::inspect(module));
    for (index, machine) in module.machines.iter().enumerate() {
        let dormant = serial && closure.as_ref().is_some_and(|seen| !seen[index]);
        emit_machine_rows(
            module,
            machine,
            serial,
            dormant,
            |contract| catalog_admission.admits(contract),
            || *transfer,
            &mut |owner, row| record(Some(owner), row),
        );
    }
}

pub(super) fn emit_global_rows(
    module: &TerminalModule,
    entry: Option<TargetMachineCallable>,
    dormant_serial_closure: bool,
    caller: bool,
    transfer: impl FnOnce() -> bool,
    emit: &mut impl FnMut(SynchronizationRow),
) {
    use SynchronizationRow::*;
    let execution = &module.execution;
    let interfaces = &module.interfaces;
    match entry {
        Some(TargetMachineCallable::Boundary(_)) => emit(Other(38)),
        Some(TargetMachineCallable::Machine(id))
            if module.machines.iter().any(|machine| machine.id == id) => {}
        _ => emit(Other(255)),
    }
    if !caller && !execution.task_activation_demands.is_empty() {
        emit(Other(122));
    }
    if (execution.suspension_call_plan_count != 0
        || !execution.suspension_call_sites.is_empty()
        || !execution.suspension_call_plans.is_empty())
        && !transfer()
    {
        emit(Other(121));
    }
    if (!interfaces.callback_applications.is_empty() || has_registrar(module))
        && !dormant_serial_closure
    {
        emit(Other(152));
    }
    if !interfaces.installed_interrupt_registrations.is_empty() {
        emit(Other(153));
    }
}

pub(super) fn emit_machine_rows<'a>(
    module: &'a TerminalModule,
    machine: &'a terminal_psi::TerminalMachine,
    serial: bool,
    dormant: bool,
    local: impl Fn(Option<semantic_vocabulary::CallableContractId>) -> bool,
    transfer: impl Fn() -> bool,
    record: &mut impl FnMut(&'a terminal_psi::TerminalMachine, SynchronizationRow),
) {
    use SynchronizationRow::*;
    if machine.blocks.is_empty() {
        record(machine, Other(255));
    }
    for block in &machine.blocks {
        for instruction in &block.operations {
            let row = match operation(&instruction.kind) {
                Other(141) if serial && modeled_processor_effect(machine, instruction) => Other(0),
                Other(141)
                    if dormant
                        && matches!(
                            instruction.kind,
                            OperationKind::RegisterAccess {
                                service: None,
                                event: terminal_psi::RegisterAccessEvent::CpuPause
                                    | terminal_psi::RegisterAccessEvent::CpuNop
                                    | terminal_psi::RegisterAccessEvent::Aarch64EnableDit
                                    | terminal_psi::RegisterAccessEvent::Aarch64RestoreDit { .. }
                                    | terminal_psi::RegisterAccessEvent::Aarch64SpeculationBarrier
                                    | terminal_psi::RegisterAccessEvent::PrefetchRead { .. },
                            }
                        )
                        && instruction.result == terminal_psi::OperationResult::Unit =>
                {
                    Other(0)
                }
                Other(77) if borrow_reach_matches(module, machine, instruction) => AddressBorrow,
                Other(78) if borrow_reach_matches(module, machine, instruction) => {
                    MutabilityUpgrade
                }
                row @ (Other(_) | AddressBorrow | MutabilityUpgrade | MayBlock | CallerTransfer
                | Atomic(_) | Fence(_) | CatalogCall | BoundaryCall(_) | ProcessExit(_)) => row,
            };
            let call_contract =
                if let OperationKind::CallMachine { contract, .. } = instruction.kind {
                    Some(contract)
                } else {
                    None
                };
            record(
                machine,
                if matches!(row, Other(125 | 126)) && transfer() {
                    CallerTransfer
                } else if row == CatalogCall && !local(call_contract) {
                    Other(111)
                } else {
                    row
                },
            );
            if instruction.suspension_crossing.is_some() {
                record(
                    machine,
                    if transfer() {
                        CallerTransfer
                    } else {
                        Other(121)
                    },
                );
            }
        }
        record(
            machine,
            match block.terminator {
                Terminator::ExternalCompletion {
                    boundary,
                    kind: ExternalCompletionKind::ProcessExit,
                    ..
                } => ProcessExit(boundary),
                Terminator::PrivilegeExit { .. } => Other(142),
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. } => Other(0),
            },
        );
        if let Some(exit) = &block.assembly_exit {
            use terminal_psi::AssemblyExitConstraint;
            match exit {
                AssemblyExitConstraint::Adjacent { .. }
                | AssemblyExitConstraint::ScalarReturn(_) => record(machine, Other(0)),
                AssemblyExitConstraint::HardwareEntryExit(_) => record(machine, Other(142)),
            }
        }
    }
    if machine.published_may_suspend || machine.declared_must_block || machine.declared_must_suspend
    {
        record(
            machine,
            if transfer() {
                CallerTransfer
            } else {
                Other(121)
            },
        );
    } else if machine.published_may_block {
        record(machine, MayBlock);
    }
}

fn modeled_processor_effect(
    machine: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
) -> bool {
    use terminal_psi::{RegisterAccessEvent, RegisterTargetApplicability};
    if let OperationKind::RegisterAccess {
        service: None,
        event: RegisterAccessEvent::MemoryFence { kind },
    } = &operation.kind
    {
        return machine.assembly_target_requirement == kind.target()
            && operation.result == terminal_psi::OperationResult::Unit
            && operation.static_reach_binding.is_none()
            && operation.required_contract.is_none()
            && operation.suspension_crossing.is_none();
    }
    if let OperationKind::RegisterAccess {
        service: None,
        event:
            RegisterAccessEvent::Aarch64ReadDit
            | RegisterAccessEvent::Aarch64EnableDit
            | RegisterAccessEvent::Aarch64RestoreDit { .. }
            | RegisterAccessEvent::Aarch64SpeculationBarrier,
    } = &operation.kind
    {
        return machine.assembly_target_requirement == RegisterTargetApplicability::Aarch64
            && operation.static_reach_binding.is_none()
            && operation.required_contract.is_none()
            && operation.suspension_crossing.is_none();
    }
    if let OperationKind::RegisterAccess {
        service: None,
        event: RegisterAccessEvent::CpuNop,
    } = &operation.kind
    {
        return operation.result == terminal_psi::OperationResult::Unit
            && operation.static_reach_binding.is_none()
            && operation.required_contract.is_none()
            && operation.suspension_crossing.is_none();
    }
    machine.assembly_target_requirement != RegisterTargetApplicability::Any
        && matches!(
            &operation.kind,
            OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::Read { .. }
                        | RegisterAccessEvent::Write { .. }
                        | RegisterAccessEvent::ModelSpecificRead { .. }
                        | RegisterAccessEvent::ModelSpecificWrite { .. }
                        | RegisterAccessEvent::InterruptControl { .. },
                    ..
                }
        )
}

// Force a decision when either the operation or the atomic vocabulary
// grows. Direct calls stay inside the full module scan. An indirect call,
// provider or hardware boundary always needs a separate argument.
pub(super) fn operation(kind: &OperationKind) -> SynchronizationRow {
    use OperationKind::*;
    SynchronizationRow::Other(match kind {
        AtomicAccess { event, .. } if event.ordering_is_legal() => {
            return SynchronizationRow::Atomic(*event);
        }
        AtomicAccess { .. } => 255,
        AtomicFence { ordering } => return SynchronizationRow::Fence(*ordering),
        EstablishActivationClaim { .. }
        | SplitActivationClaim { .. }
        | MergeActivationClaim { .. } => 125,
        ReleaseActivationClaim { .. } => 126,
        CallMachine { .. } => return SynchronizationRow::CatalogCall,
        BoundaryCall { boundary, .. } => return SynchronizationRow::BoundaryCall(*boundary),
        ActivateTaskRegister { .. }
        | ReadTaskRegister { .. }
        | ReloadSegmentDescriptors { .. }
        | ReadSegmentSelector { .. }
        | GlobalDescriptorTable { .. }
        | FxState { .. }
        | RegisterAccess { .. }
        | PortWrite { .. } => 141,
        BorrowAt { .. } => 77,
        UpgradeMutability { .. } => 78,
        CpuSupports { .. }
        | ScalarSelect { .. }
        | ScalarClassify { .. }
        | ScalarDeclassify { .. }
        | ReclassifyStorage { .. }
        | PackedIntegerUnary { .. }
        | PackedIntegerBinary { .. }
        | PackedIntegerTernary { .. }
        | PackedFloatUnary { .. }
        | PackedFloatBinary { .. }
        | PackedFloatTernary { .. }
        | ReadScalarApplication { .. }
        | EstablishNativeCodeLayout { .. }
        | MachineAddress { .. }
        | StorageAddress { .. }
        | StorageAlignment { .. }
        | FixedArrayLength { .. }
        | EstablishAccessReference { .. }
        | EstablishReference { .. }
        | ReleaseReference { .. }
        | EstablishScalarArray { .. }
        | EstablishStructuralArray { .. }
        | EstablishZeroedStructural { .. }
        | EstablishStructuralLocal { .. }
        | EstablishPrimitiveLocal { .. }
        | PrimitiveScalarRead { .. }
        | StructuralByteSequenceFieldLength { .. }
        | StructuralByteSequenceFieldByteStore { .. }
        | WriteOnlyPrimitiveStore { .. }
        | ByteSequenceStore { .. }
        | StructuralByteSequenceFieldStore { .. }
        | StructuralByteViewFieldStore { .. }
        | StructuralByteSequenceFieldRead { .. }
        | StructuralScalarFieldStore { .. }
        | MoveStructuralField { .. }
        | StoreStructuralField { .. }
        | EstablishScalarCase { .. }
        | EstablishStructuralCase { .. }
        | StructuralCaseMembership { .. }
        | MoveStructuralValue { .. }
        | DecomposeStructuralValue { .. }
        | TransformContent { .. }
        | StructuralLeafCopy { .. }
        | StructuralCaseLeafCopy { .. }
        | EstablishByteSequenceConcatenation { .. }
        | EstablishByteSequenceLiteral { .. }
        | ByteSequenceLength { .. }
        | ByteSequenceRead { .. }
        | ByteSequenceWrite { .. }
        | ByteSequenceSubslice { .. }
        | ByteSequencePredicate { .. }
        | ByteSequenceEqual { .. }
        | EstablishElementView { .. }
        | EstablishMutableElementView { .. }
        | ElementViewLength { .. }
        | ElementViewRead { .. }
        | ElementViewSubslice { .. }
        | ElementViewFixedArray { .. }
        | ElementViewWrite { .. }
        | EstablishTrivialAffineLocal { .. }
        | EstablishRecord { .. }
        | SelectMachine { .. }
        | Call { .. }
        | CallUnit { .. }
        | CallStructuralScalar { .. }
        | CallStructural { .. }
        | CallStructuralWithScalarArguments { .. }
        | IntegerConstant { .. }
        | BooleanConstant { .. }
        | IeeeFloatConstant { .. }
        | FloatResultPolicy { .. }
        | IeeeFloatCompare { .. }
        | ScalarRepresentationView { .. }
        | NearestIeeeFloatFusedMultiplyAdd { .. }
        | ScalarStructuralField { .. }
        | BooleanNot { .. }
        | BooleanEqual { .. }
        | IntegerEqual { .. }
        | IntegerLessThan { .. }
        | IntegerLessOrEqual { .. }
        | IntegerBitwiseNot { .. }
        | IntegerBitOp { .. }
        | IntegerWiden { .. }
        | IntegerExactCast { .. }
        | IntegerBitwiseAnd { .. }
        | IntegerBitwiseOr { .. }
        | IntegerBitwiseXor { .. }
        | WrappingIntegerShiftLeft { .. }
        | WrappingIntegerShiftRight { .. }
        | ExactIntegerShiftLeft { .. }
        | ExactIntegerShiftRight { .. }
        | ExactIntegerAdd { .. }
        | ExactIntegerSubtract { .. }
        | ExactIntegerMultiply { .. }
        | ExactIntegerDivide { .. }
        | ExactIntegerRemainder { .. }
        | WrappingIntegerDivide { .. }
        | WrappingIntegerRemainder { .. }
        | SaturatingIntegerDivide { .. }
        | SaturatingIntegerRemainder { .. }
        | WrappingIntegerAdd { .. }
        | SaturatingIntegerAdd { .. }
        | WrappingIntegerSubtract { .. }
        | SaturatingIntegerSubtract { .. }
        | WrappingIntegerMultiply { .. }
        | SaturatingIntegerMultiply { .. }
        | TrappingInteger { .. } => 0,
    })
}
