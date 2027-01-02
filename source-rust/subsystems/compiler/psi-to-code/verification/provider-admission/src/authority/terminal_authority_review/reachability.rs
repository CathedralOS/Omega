// Support module walking the synchronous call graph to collect reachable
// boundaries and checked physical/register/interrupt authority uses.

use abstract_operations::{AbstractFunction, AbstractOperation};
use arena::IdSet;
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};
use terminal_authority_receipts::{
    CheckedPhysicalTerminalMechanismIdentity, TerminalAuthorityClosureLeafOrigin,
    TerminalMechanismIdentity,
};
use terminal_psi::RegisterTargetApplicability;

use super::{PhysicalAuthorityUse, physical_authority_use};

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ReachableCheckedOperation {
    pub(crate) origin: TerminalAuthorityClosureLeafOrigin,
    pub(crate) service: semantic_vocabulary::ServiceId,
    pub(crate) mechanism: TerminalMechanismIdentity,
}

pub(crate) struct ReachableAuthorityEdges {
    pub(crate) boundaries: Vec<BoundaryMachineId>,
    pub(crate) checked_operations: Vec<ReachableCheckedOperation>,
}

enum FunctionIndex<'a> {
    Direct(&'a [AbstractFunction]),
    Sorted(Vec<(MachineId, &'a AbstractFunction)>),
}

impl<'a> FunctionIndex<'a> {
    fn build(functions: &'a [AbstractFunction]) -> Result<Self, String> {
        if functions.len() <= 1
            || functions
                .windows(2)
                .all(|pair| pair[0].machine < pair[1].machine)
        {
            return Ok(Self::Direct(functions));
        }
        let mut sorted: Vec<_> = functions
            .iter()
            .map(|function| (function.machine, function))
            .collect();
        sorted.sort_unstable_by_key(|(machine, _)| *machine);
        if let Some(pair) = sorted.windows(2).find(|pair| pair[0].0 == pair[1].0) {
            return Err(format!(
                "abstract operation plan repeats machine {:?}",
                pair[0].0
            ));
        }
        Ok(Self::Sorted(sorted))
    }

    fn get(&self, machine: MachineId) -> Option<&'a AbstractFunction> {
        match self {
            Self::Direct(functions) => functions
                .binary_search_by_key(&machine, |function| function.machine)
                .ok()
                .map(|index| &functions[index]),
            Self::Sorted(functions) => functions
                .binary_search_by_key(&machine, |(id, _)| *id)
                .ok()
                .map(|index| functions[index].1),
        }
    }

    fn contains(&self, machine: MachineId) -> bool {
        self.get(machine).is_some()
    }
}

enum InstalledScopeIndex<'a> {
    Direct(&'a [crate::AdmittedInstalledInterruptScope]),
    Sorted(Vec<&'a crate::AdmittedInstalledInterruptScope>),
}

impl<'a> InstalledScopeIndex<'a> {
    fn build(scopes: &'a [crate::AdmittedInstalledInterruptScope]) -> Result<Self, String> {
        if scopes.len() <= 1
            || scopes.windows(2).all(|pair| {
                (pair[0].machine(), pair[0].operation()) < (pair[1].machine(), pair[1].operation())
            })
        {
            return Ok(Self::Direct(scopes));
        }
        let mut sorted: Vec<_> = scopes.iter().collect();
        sorted.sort_unstable_by_key(|scope| (scope.machine(), scope.operation()));
        if sorted.windows(2).any(|pair| {
            (pair[0].machine(), pair[0].operation()) == (pair[1].machine(), pair[1].operation())
        }) {
            return Err("authority review repeats an installed Scope operation".into());
        }
        Ok(Self::Sorted(sorted))
    }

    fn get(
        &self,
        operation: (MachineId, OperationId),
    ) -> Option<&'a crate::AdmittedInstalledInterruptScope> {
        match self {
            Self::Direct(scopes) => scopes
                .binary_search_by_key(&operation, |scope| (scope.machine(), scope.operation()))
                .ok()
                .map(|index| &scopes[index]),
            Self::Sorted(scopes) => scopes
                .binary_search_by_key(&operation, |scope| (scope.machine(), scope.operation()))
                .ok()
                .map(|index| scopes[index]),
        }
    }
}

#[derive(Clone)]
struct CachedRootReach {
    boundaries: std::sync::Arc<[BoundaryMachineId]>,
    machines: std::sync::Arc<[MachineId]>,
}

#[derive(Clone)]
struct CachedMachineAuthority {
    pending_machines: std::sync::Arc<[MachineId]>,
    checked_operations: std::sync::Arc<[ReachableCheckedOperation]>,
}

pub(crate) struct AuthorityGraph<'a> {
    input: &'a crate::AdmissionSource<'a>,
    functions: FunctionIndex<'a>, // Indexed by `MachineId`; zero-alloc when plan functions are already strictly sorted.
    target_profile: target::TargetProfile,
    installed_scopes: InstalledScopeIndex<'a>, // Indexed by `(MachineId, OperationId)` for O(log N) install-site lookup.
    has_install_boundary: bool, // Fast-path guard so we skip boundary-declaration lookups when no `Install` boundary exists.
    callback_targets: Vec<((MachineId, OperationId), MachineId)>, // Sorted unique `((registrar_machine, registrar_op), callback_body)` edges.
    root_reach_cache: std::cell::RefCell<arena::FlatFnvMap<u64, CachedRootReach>>, // Memoized `from_root_with_callback_invocations` per unique root.
    machine_authority_cache: std::cell::RefCell<arena::FlatFnvMap<u64, CachedMachineAuthority>>, // Memoized per-machine static authority edges across repeated reviews.
}

impl<'a> AuthorityGraph<'a> {
    /// `analyses` are the admitted program's shared analyses, or `None` when
    /// they could not be built.
    pub(crate) fn new(
        input: &'a crate::AdmissionSource<'a>,
        _analyses: Option<&'a terminal_semantics::ModuleAnalyses<'_>>,
        target_profile: target::TargetProfile,
        installed: &'a crate::AdmittedInstalledInterruptCohort,
    ) -> Result<Self, String> {
        let plan = input.plan();
        let functions = FunctionIndex::build(&plan.functions)?;
        if !functions.contains(plan.entry) {
            return Err(format!(
                "abstract operation plan entry {:?} has no function",
                plan.entry
            ));
        }
        if installed.psi() != plan.psi {
            return Err("authority review installation belongs to another Terminal program".into());
        }
        let installed_scopes = InstalledScopeIndex::build(installed.scopes())?;
        let module = input.module();
        let has_install_boundary = module.interfaces.boundary_machines.iter().any(|row| {
            row.declaration
                .as_ref()
                .and_then(|row| row.execution.static_interrupt_operation())
                == Some(language_core::static_interrupts::StaticInterruptOperation::Install)
        });
        let mut callback_targets = Vec::new();
        if !module.interfaces.callback_applications.is_empty() {
            let mut machines_by_callable: Vec<(terminal_psi::TerminalIdentityIndex, usize)> =
                module
                    .machines
                    .iter()
                    .enumerate()
                    .filter_map(|(index, machine)| {
                        let decl = machine.declaration.as_ref()?;
                        functions
                            .contains(machine.id)
                            .then_some((decl.callable, index))
                    })
                    .collect();
            if machines_by_callable.len() > 1
                && !machines_by_callable.is_sorted_by_key(|(callable, _)| *callable)
            {
                machines_by_callable.sort_unstable_by_key(|(callable, _)| *callable);
            }
            for callback in &module.interfaces.callback_applications {
                let start = machines_by_callable
                    .partition_point(|(callable, _)| *callable < callback.body.callable);
                for &(callable, index) in &machines_by_callable[start..] {
                    if callable != callback.body.callable {
                        break;
                    }
                    let candidate = &module.machines[index];
                    if candidate.declaration.as_ref() == Some(&callback.body) {
                        callback_targets.push((
                            (callback.registrar_machine, callback.registrar),
                            candidate.id,
                        ));
                    }
                }
            }
            if callback_targets.len() > 1 {
                if !callback_targets.is_sorted() {
                    callback_targets.sort_unstable();
                }
                callback_targets.dedup();
            }
        }
        Ok(Self {
            input,
            functions,
            target_profile,
            installed_scopes,
            has_install_boundary,
            callback_targets,
            root_reach_cache: std::cell::RefCell::new(arena::FlatFnvMap::default()),
            machine_authority_cache: std::cell::RefCell::new(arena::FlatFnvMap::default()),
        })
    }

    fn cached_root_reach(&self, root: MachineId) -> Result<CachedRootReach, String> {
        let key = root.get();
        if let Some(cached) = self.root_reach_cache.borrow().get(key) {
            return Ok(cached.clone());
        }
        // Walk the target-scoped `AbstractFunction` bodies so statically
        // unreachable target-specific conditional arms already pruned in
        // Stage 00 do not pull absent machines into authority review, while
        // any live call to an absent machine still fails closed in `scan`.
        let mut stack = vec![root];
        let mut seen_machines = IdSet::default();
        let mut seen_boundaries = IdSet::default();
        let mut machines = Vec::new();
        let mut boundaries = Vec::new();
        while let Some(machine) = stack.pop() {
            if !seen_machines.insert(machine) {
                continue;
            }
            machines.push(machine);
            let Some(function) = self.functions.get(machine) else {
                continue;
            };
            for operation in function.operations() {
                if let Some(invocation) = operation.module_invocation() {
                    stack.push(invocation.callee);
                }
                for (_, cleanup) in operation.cleanup_rosters() {
                    for action in cleanup {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                        {
                            stack.push(cleanup.cleanup_machine);
                        }
                    }
                }
                if let AbstractOperation::BoundaryCall { boundary, .. }
                | AbstractOperation::ExternalCompletion { boundary, .. } = operation
                {
                    if seen_boundaries.insert(*boundary) {
                        boundaries.push(*boundary);
                    }
                } else if let AbstractOperation::EstablishNativeCodeLayout {
                    machine: target, ..
                }
                | AbstractOperation::MachineAddress {
                    machine: target, ..
                }
                | AbstractOperation::RegisterAccess {
                    event: terminal_psi::RegisterAccessEvent::ModelSpecificEntryWrite { target, .. },
                    ..
                } = operation
                {
                    stack.push(*target);
                }
            }
        }
        let entry = CachedRootReach {
            boundaries: std::sync::Arc::from(boundaries),
            machines: std::sync::Arc::from(machines),
        };
        self.root_reach_cache
            .borrow_mut()
            .insert(key, entry.clone());
        Ok(entry)
    }

    fn machine_scanner(&self) -> MachineAuthorityScanner<'a, '_> {
        MachineAuthorityScanner {
            input: self.input,
            functions: &self.functions,
            target_profile: self.target_profile,
            installed_scopes: &self.installed_scopes,
            has_install_boundary: self.has_install_boundary,
            callback_targets: &self.callback_targets,
        }
    }

    pub(crate) fn reachable_authority_edges<Workers: crate::AdmissionWorkers>(
        &self,
        entry: MachineId,
    ) -> Result<ReachableAuthorityEdges, String> {
        let mut pending = vec![entry];
        let mut expanded_roots = IdSet::default();
        let mut visited = IdSet::default();
        let mut seen_boundaries = IdSet::default();
        let mut boundaries = Vec::new();
        let mut checked_operations = Vec::new();
        let module = self.input.module();
        while let Some(root) = pending.pop() {
            // This graph and its bindings are fixed for the review. A repeated
            // standalone root yields the same closure, whose boundaries and
            // machines have already been processed. A machine seen only as a
            // callee still needs its own root walk for callback arguments.
            // Deduplicate on pop to preserve first-visit and refusal order.
            if !expanded_roots.insert(root) {
                continue;
            }
            // Any concrete callback passed to an unresolved callable formal is
            // already pushed to `pending` when its caller's `SelectMachine` or
            // registrar site is visited below.
            let reached = self.cached_root_reach(root)?;
            for &boundary in reached.boundaries.iter() {
                if !seen_boundaries.insert(boundary) {
                    continue;
                }
                boundaries.push(boundary);
                let declaration = module
                    .boundary_machine(boundary)
                    .ok_or("authority graph has no reached boundary")?;
                if declaration.declaration.as_ref().is_some_and(|boundary_decl| {
                    matches!(
                        boundary_decl.execution,
                        terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                            language_core::sealed_intrinsics::ActivationOperation::StepFixed
                                | language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress
                                | language_core::sealed_intrinsics::ActivationOperation::StepSplit
                                | language_core::sealed_intrinsics::ActivationOperation::StepSplitProgress,
                        )
                    )
                }) {
                    // Preparation takes custody without running the body. Each
                    // reached step must admit the exact worker it can start or resume.
                    let preparation = terminal_semantics::calls::owned_activation::preparation_for(
                        module,
                        declaration,
                    )?;
                    let step = terminal_semantics::calls::owned_activation::step_shape(
                        module,
                        declaration,
                        preparation,
                    )?;
                    pending.push(step.selected.entry_machine);
                }
            }
            let mut new_machines = Vec::new();
            for &machine in reached.machines.iter() {
                if visited.insert(machine) {
                    new_machines.push(machine);
                }
            }
            if new_machines.is_empty() {
                continue;
            }
            // Resolve any uncached machines in parallel in each wave,
            // then apply results in exact traversal order so
            // visitation and refusal order stay identical to serial execution.
            let mut uncached_machines = Vec::new();
            {
                let cache = self.machine_authority_cache.borrow();
                for &machine in &new_machines {
                    if cache.get(machine.get()).is_none() {
                        uncached_machines.push(machine);
                    }
                }
            }
            let view = self.machine_scanner();
            let mut scanned =
                scan_wave::<Workers>(&uncached_machines, |machine| view.scan(machine));
            for machine in new_machines {
                let summary = if let Some(cached) = self
                    .machine_authority_cache
                    .borrow()
                    .get(machine.get())
                    .cloned()
                {
                    cached
                } else {
                    let (scanned_machine, outcome) = scanned
                        .next()
                        .expect("each uncached machine has an ordered outcome");
                    assert_eq!(scanned_machine, machine);
                    let summary = outcome?;
                    self.machine_authority_cache
                        .borrow_mut()
                        .insert(machine.get(), summary.clone());
                    summary
                };
                pending.extend(summary.pending_machines.iter().copied());
                checked_operations.extend(summary.checked_operations.iter().cloned());
            }
        }
        if boundaries.len() > 1 && !boundaries.is_sorted() {
            boundaries.sort_unstable();
        }
        dedup_checked_operations(&mut checked_operations)?;
        Ok(ReachableAuthorityEdges {
            boundaries,
            checked_operations,
        })
    }
}

fn scan_wave<Workers: crate::AdmissionWorkers>(
    machines: &[MachineId],
    scan: impl Fn(MachineId) -> Result<CachedMachineAuthority, String> + Sync + Send,
) -> impl Iterator<Item = (MachineId, Result<CachedMachineAuthority, String>)> {
    crate::admission::ordered_ranges::<Workers, _>(machines.len(), |range| {
        machines[range]
            .iter()
            .map(|&machine| (machine, scan(machine)))
            .collect::<Vec<_>>()
    })
    .into_iter()
    .flatten()
}

struct MachineAuthorityScanner<'a, 'b> {
    input: &'a crate::AdmissionSource<'a>,
    functions: &'b FunctionIndex<'a>,
    target_profile: target::TargetProfile,
    installed_scopes: &'b InstalledScopeIndex<'a>,
    has_install_boundary: bool,
    callback_targets: &'b [((MachineId, OperationId), MachineId)],
}

impl<'a> MachineAuthorityScanner<'a, '_> {
    fn scan(&self, machine: MachineId) -> Result<CachedMachineAuthority, String> {
        let function = self
            .functions
            .get(machine)
            .ok_or_else(|| format!("reachable internal call names absent machine {machine:?}"))?;
        let module = self.input.module();
        let mut pending_machines = Vec::new();
        let mut checked_operations = Vec::new();
        let mut scalars = None;
        for operation in function.operations() {
            if self.has_install_boundary
                && let AbstractOperation::BoundaryCall {
                    boundary,
                    psi_operation,
                    ..
                } = operation
                && module
                    .boundary_machine(*boundary)
                    .and_then(|row| row.declaration.as_ref())
                    .and_then(|row| row.execution.static_interrupt_operation())
                    == Some(language_core::static_interrupts::StaticInterruptOperation::Install)
            {
                let scope = self
                    .installed_scopes
                    .get((machine, *psi_operation))
                    .filter(|scope| scope.boundary() == *boundary)
                    .ok_or_else(|| {
                        format!(
                            "installation {psi_operation:?} has no exact admitted authority inputs"
                        )
                    })?;
                let origin = TerminalAuthorityClosureLeafOrigin::CheckedIntrinsic {
                    machine,
                    operation: *psi_operation,
                };
                let mechanism =
                    native_intrinsics::CompilerIntrinsicExecutionIdentity::StaticInterrupt(
                        language_core::static_interrupts::StaticInterruptOperation::Install,
                    )
                    .into();
                record_checked_operation(
                    &mut checked_operations,
                    ReachableCheckedOperation {
                        origin,
                        service: scope.service(),
                        mechanism,
                    },
                )?;
                pending_machines.extend([scope.validator(), scope.work()]);
            }
            match operation {
                AbstractOperation::SelectMachine { descriptor, .. } => {
                    let selected = module
                        .execution
                        .callables
                        .descriptor(*descriptor)
                        .ok_or_else(|| {
                            format!(
                                "reachable machine {machine:?} selects absent machine descriptor {descriptor:?}"
                            )
                        })?;
                    pending_machines.push(selected.machine);
                }
                AbstractOperation::BoundaryCall { psi_operation, .. } => {
                    if !self.callback_targets.is_empty() {
                        let key = (machine, *psi_operation);
                        let start = self
                            .callback_targets
                            .partition_point(|(site, _)| *site < key);
                        for &(site, target) in &self.callback_targets[start..] {
                            if site != key {
                                break;
                            }
                            pending_machines.push(target);
                        }
                    }
                }
                AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ObserveStorageLocation { .. }
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishStructuralArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::ByteSequenceStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::EstablishElementView { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::MoveStructuralField { .. }
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | AbstractOperation::PackedIntegerUnary { .. }
                | AbstractOperation::PackedIntegerBinary { .. }
                | AbstractOperation::PackedFloatUnary { .. }
                | AbstractOperation::PackedFloatBinary { .. }
                | AbstractOperation::PackedIntegerTernary { .. }
                | AbstractOperation::PackedFloatTernary { .. }
                | AbstractOperation::StructuralLeafCopy { .. }
                | AbstractOperation::StoreStructuralField { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::EstablishCase { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::EstablishRecord { .. }
                | AbstractOperation::CallStructural { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::WideIntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::ScalarSelect { .. }
                | AbstractOperation::ScalarClassify { .. }
                | AbstractOperation::ScalarDeclassify { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::Jump { .. }
                | AbstractOperation::Conditional { .. }
                | AbstractOperation::StructuralCase { .. }
                | AbstractOperation::Return { .. }
                | AbstractOperation::ReturnUnit { .. }
                | AbstractOperation::ReturnStructural { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::PrivilegeExit { .. } => {}
            }
            match physical_authority_use(operation) {
                PhysicalAuthorityUse::None => {}
                PhysicalAuthorityUse::CheckedPortWrite {
                    service,
                    port,
                    operation,
                } => {
                    if self.target_profile.native_target().architecture
                        != target::Architecture::X86_64
                    {
                        return Err(format!(
                            "reachable machine {machine:?} uses x86 PortWrite on non-x86 target profile `{}`",
                            self.target_profile.target_name(),
                        ));
                    }
                    let mechanism: TerminalMechanismIdentity =
                        CheckedPhysicalTerminalMechanismIdentity::port_write(
                            self.target_profile,
                            port,
                        )
                        .into();
                    let origin =
                        TerminalAuthorityClosureLeafOrigin::CheckedPhysical { machine, operation };
                    record_checked_operation(
                        &mut checked_operations,
                        ReachableCheckedOperation {
                            origin,
                            service,
                            mechanism,
                        },
                    )?;
                }
                PhysicalAuthorityUse::CheckedRegister {
                    service,
                    register_operation,
                    port_value,
                    operation,
                } => {
                    let target_architecture = self.target_profile.native_target().architecture;
                    let portable_cpu_hint = matches!(
                        register_operation,
                        terminal_psi::RegisterOperation::CpuPause
                            | terminal_psi::RegisterOperation::CpuNop
                            | terminal_psi::RegisterOperation::PrefetchRead { .. }
                    ) && matches!(
                        target_architecture,
                        target::Architecture::X86_64
                            | target::Architecture::Aarch64
                            | target::Architecture::Wasm32
                            | target::Architecture::Wasm64
                    );
                    let wasm_cpu_feature_probe = matches!(
                        register_operation,
                        terminal_psi::RegisterOperation::CpuFeatureProbe(_)
                    ) && matches!(
                        target_architecture,
                        target::Architecture::Wasm32 | target::Architecture::Wasm64
                    );
                    if !portable_cpu_hint
                        && !wasm_cpu_feature_probe
                        && !matches!(
                            (
                                register_operation.target_applicability(),
                                target_architecture,
                            ),
                            (
                                RegisterTargetApplicability::Aarch64,
                                target::Architecture::Aarch64
                            ) | (
                                RegisterTargetApplicability::X86_64,
                                target::Architecture::X86_64
                            )
                        )
                    {
                        let architecture = register_operation
                            .target_applicability()
                            .architecture_name();
                        return Err(format!(
                            "reachable machine {machine:?} uses {architecture} register access outside its target profile `{}`",
                            self.target_profile.target_name(),
                        ));
                    }
                    if matches!(
                        register_operation,
                        terminal_psi::RegisterOperation::InterruptControl(_)
                            | terminal_psi::RegisterOperation::SystemRead(
                                terminal_psi::SystemRegister::Control(
                                    language_core::inline_assembly::AsmControlRegister::Cr3
                                )
                            )
                            | terminal_psi::RegisterOperation::SystemWrite(
                                terminal_psi::SystemRegister::Control(
                                    language_core::inline_assembly::AsmControlRegister::Cr3
                                )
                            )
                    ) && self.target_profile != target::TargetProfile::UefiX64
                    {
                        return Err(format!(
                            "reachable machine {machine:?} uses privileged machine/interrupt control outside a privileged firmware target (`{}`)",
                            self.target_profile.target_name(),
                        ));
                    }
                    if service.is_some() != register_operation.requires_service_authority() {
                        return Err(format!(
                            "register access {operation:?} disagrees with catalog service authority"
                        ));
                    }
                    let Some(service) = service else {
                        continue;
                    };
                    if let Some(port_value) = port_value
                        && matches!(
                            register_operation,
                            terminal_psi::RegisterOperation::PortWrite
                                | terminal_psi::RegisterOperation::PortWrite16
                                | terminal_psi::RegisterOperation::PortWrite32
                        )
                        && let Some(terminal_machine) = module.machine(machine)
                        && let Some((_, semantic_vocabulary::IntegerValue::Unsigned(raw))) = scalars
                            .get_or_insert_with(|| {
                                terminal_semantics::MachineScalarIndex::new(terminal_machine)
                            })
                            .constant_value(port_value)
                        && let Ok(fixed_port) = u16::try_from(raw)
                    {
                        let mechanism: TerminalMechanismIdentity =
                            CheckedPhysicalTerminalMechanismIdentity::port_write(
                                self.target_profile,
                                fixed_port,
                            )
                            .into();
                        let origin = TerminalAuthorityClosureLeafOrigin::CheckedPhysical {
                            machine,
                            operation,
                        };
                        record_checked_operation(
                            &mut checked_operations,
                            ReachableCheckedOperation {
                                origin,
                                service,
                                mechanism,
                            },
                        )?;
                        continue;
                    }
                    let intrinsic =
                        native_intrinsics::CompilerIntrinsicExecutionIdentity::checked_register(
                            register_operation,
                        )
                        .ok_or_else(|| {
                            format!(
                                "register access {operation:?} has no admitted compiler catalog identity"
                            )
                        })?;
                    let origin =
                        TerminalAuthorityClosureLeafOrigin::CheckedIntrinsic { machine, operation };
                    let mechanism = intrinsic.into();
                    record_checked_operation(
                        &mut checked_operations,
                        ReachableCheckedOperation {
                            origin,
                            service,
                            mechanism,
                        },
                    )?;
                }
                PhysicalAuthorityUse::CheckedPrivilegeExit {
                    machine_control,
                    interrupt_control,
                    kind,
                    edge,
                } => {
                    let register_operation = terminal_psi::RegisterOperation::PrivilegeExit(kind);
                    if self.target_profile.native_target().architecture
                        != target::Architecture::X86_64
                    {
                        return Err(format!(
                            "reachable machine {machine:?} uses x86_64 privilege exit outside its target profile `{}`",
                            self.target_profile.target_name(),
                        ));
                    }
                    if self.target_profile != target::TargetProfile::UefiX64 {
                        return Err(format!(
                            "reachable machine {machine:?} uses privilege exit outside a privileged firmware target (`{}`)",
                            self.target_profile.target_name(),
                        ));
                    }
                    let _ = interrupt_control;
                    let intrinsic =
                        native_intrinsics::CompilerIntrinsicExecutionIdentity::checked_register(
                            register_operation,
                        )
                        .ok_or_else(|| {
                            format!(
                                "privilege exit {edge:?} has no admitted compiler catalog identity"
                            )
                        })?;
                    let origin =
                        TerminalAuthorityClosureLeafOrigin::CheckedTerminator { machine, edge };
                    let mechanism = intrinsic.into();
                    record_checked_operation(
                        &mut checked_operations,
                        ReachableCheckedOperation {
                            origin,
                            service: machine_control,
                            mechanism,
                        },
                    )?;
                }
            }
        }
        Ok(CachedMachineAuthority {
            pending_machines: std::sync::Arc::from(pending_machines),
            checked_operations: std::sync::Arc::from(checked_operations),
        })
    }
}

fn record_checked_operation(
    operations: &mut Vec<ReachableCheckedOperation>,
    instruction: ReachableCheckedOperation,
) -> Result<(), String> {
    instruction
        .origin
        .checked_root_site()
        .ok_or_else(|| "checked operation has no machine/operation custody".to_owned())?;
    operations.push(instruction);
    Ok(())
}

fn dedup_checked_operations(operations: &mut Vec<ReachableCheckedOperation>) -> Result<(), String> {
    if operations.len() <= 1 {
        return Ok(());
    }
    let strictly_sorted = operations
        .windows(2)
        .all(|pair| pair[0].origin.checked_root_site() < pair[1].origin.checked_root_site());
    if strictly_sorted {
        return Ok(());
    }
    if !operations.is_sorted_by_key(|operation| operation.origin.checked_root_site()) {
        operations.sort_unstable_by_key(|operation| operation.origin.checked_root_site());
    }
    let mut write = 1usize;
    for read in 1..operations.len() {
        let prev_site = operations[write - 1].origin.checked_root_site();
        let cur_site = operations[read].origin.checked_root_site();
        if prev_site == cur_site {
            if operations[write - 1] != operations[read] {
                return Err(format!(
                    "checked operation {:?} claims distinct mechanisms or services",
                    cur_site.expect("recorded checked operations always have a root site")
                ));
            }
            continue;
        }
        if write != read {
            operations.swap(write, read);
        }
        write += 1;
    }
    operations.truncate(write);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::ServiceId;

    fn physical_op(machine: u64, op: u64, service: u64, port: u16) -> ReachableCheckedOperation {
        ReachableCheckedOperation {
            origin: TerminalAuthorityClosureLeafOrigin::CheckedPhysical {
                machine: MachineId::new(machine).unwrap(),
                operation: OperationId::new(op).unwrap(),
            },
            service: ServiceId::new(service).unwrap(),
            mechanism: CheckedPhysicalTerminalMechanismIdentity::port_write(
                target::TargetProfile::LinuxX64,
                port,
            )
            .into(),
        }
    }

    struct SplitWave;
    impl crate::AdmissionWorkers for SplitWave {
        fn map_ranges<Row: Send>(
            count: usize,
            run: impl Fn(std::ops::Range<usize>) -> Row + Sync + Send,
        ) -> Vec<Row> {
            std::thread::scope(|scope| {
                let first = scope.spawn(|| run(0..count / 2));
                let second = run(count / 2..count);
                vec![first.join().unwrap(), second]
            })
        }
    }

    #[test]
    fn parallel_wave_preserves_authority_edges_and_first_refusal() {
        fn collect<Workers: crate::AdmissionWorkers>(
            reject: bool,
        ) -> Result<Vec<ReachableCheckedOperation>, String> {
            let machines = [4, 2, 1, 3].map(|id| MachineId::new(id).unwrap());
            let mut edges = Vec::new();
            for (_, outcome) in scan_wave::<Workers>(&machines, |machine| {
                if reject && machine.get() <= 2 {
                    return Err(format!("refused {machine}"));
                }
                Ok(CachedMachineAuthority {
                    pending_machines: Default::default(),
                    checked_operations: [physical_op(machine.get(), 1, 1, 0x3f8)].into(),
                })
            }) {
                edges.extend_from_slice(&outcome?.checked_operations);
            }
            dedup_checked_operations(&mut edges)?;
            Ok(edges)
        }
        for reject in [false, true] {
            let serial = collect::<crate::admission::SerialAdmission>(reject);
            assert_eq!(serial, collect::<SplitWave>(reject));
            if reject {
                assert_eq!(serial.unwrap_err(), "refused 2");
            } else {
                assert_eq!(serial.unwrap().len(), 4);
            }
        }
    }

    #[test]
    fn dedup_checked_operations_handles_sorted_unsorted_and_conflicts_in_place() {
        // Strictly sorted fast path leaves all operations intact.
        let mut sorted = vec![
            physical_op(1, 1, 1, 0x3f8),
            physical_op(1, 2, 1, 0x2f8),
            physical_op(2, 1, 1, 0x3f8),
        ];
        let expected = sorted.clone();
        dedup_checked_operations(&mut sorted).unwrap();
        assert_eq!(sorted, expected);

        // Unsorted with exact duplicates compacts in place into canonical site order.
        let mut dup = vec![
            physical_op(2, 1, 1, 0x3f8),
            physical_op(1, 2, 1, 0x2f8),
            physical_op(2, 1, 1, 0x3f8),
            physical_op(1, 1, 1, 0x3f8),
            physical_op(1, 2, 1, 0x2f8),
        ];
        dedup_checked_operations(&mut dup).unwrap();
        assert_eq!(dup, expected);

        // Conflicting mechanism at the same checked root site fails closed.
        let mut conflict = vec![
            physical_op(2, 1, 1, 0x3f8),
            physical_op(1, 1, 1, 0x3f8),
            physical_op(2, 1, 1, 0x2f8),
        ];
        assert!(dedup_checked_operations(&mut conflict).is_err());

        // Missing checked root site fails closed on record.
        let mut ops = Vec::new();
        assert!(
            record_checked_operation(
                &mut ops,
                ReachableCheckedOperation {
                    origin: TerminalAuthorityClosureLeafOrigin::SelectedBoundary,
                    service: ServiceId::new(1).unwrap(),
                    mechanism: CheckedPhysicalTerminalMechanismIdentity::port_write(
                        target::TargetProfile::LinuxX64,
                        0x3f8,
                    )
                    .into(),
                },
            )
            .is_err()
        );
    }
}
