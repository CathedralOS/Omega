// Computes a read-only, in-memory upper bound of outgoing boundary operations, service authorities, hardware accesses, assumptions, and coverage gaps reachable from one entry of a checked Product.

use build_providers::plans::{
    EvaluatedNativeBinding, ProviderBinding, ProviderPlan, ProviderPlanDigest, ProviderPlanRow,
};
use diagnostics::Diagnostic;
use semantic_vocabulary::source_selections::CompositionMode;
use semantic_vocabulary::{BoundaryMachineId, MachineId, ServiceId};
use std::fmt;
use std::sync::Arc;
use target::TargetProfile;
use terminal_psi::{OperationKind, TerminalMachine, TerminalModule};
use terminal_semantics::callable_values::{
    CallableBoundaryImplementation, ReachedCallableTarget, reachable_callable_invocations,
};

/// Identifies one entry belonging to a checked Product.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckedEntry {
    /// The checked deployment's bound program entry (for example `main`).
    ProductRoot,
    /// An explicit checked machine ID in the deployment's Terminal Psi module.
    Machine(MachineId),
    /// An exact callable in the checked deployment's identity table.
    Callable(terminal_psi::TerminalIdentityIndex),
}

/// How an outgoing boundary operation is bound in the checked deployment.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum OutgoingOperationBinding {
    /// Fixed local checked Omega implementation selected for this deployment.
    SelectedLocal {
        provider: Arc<str>,
        machine: Arc<str>,
    },
    /// Replaceable provider (independent component import or installation-bound
    /// requirement). Authority accounts for every implementation allowed by the
    /// replacement contract, not only one currently installed body.
    Replaceable {
        provider: Option<Arc<str>>,
        replacement_ceiling: Vec<Arc<str>>,
    },
    /// Compiler intrinsic with a closed target realization.
    CompilerIntrinsic { machine: Arc<str> },
    /// Opaque external or foreign binding (import, syscall, or function field).
    /// Uses the admitted boundary contract and records the assumption on which
    /// the bound depends.
    OpaqueExternal { kind: Arc<str>, detail: Arc<str> },
    /// Boundary requirement with no selected provider binding in this checked
    /// deployment.
    Unresolved,
}

/// One boundary operation reachable from the queried entry.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct OutgoingBoundaryOperation {
    pub boundary_id: BoundaryMachineId,
    pub boundary_identity: Arc<str>,
    pub binding: OutgoingOperationBinding,
    /// Service authorities attributed to this operation, closed under
    /// boundary-parent relationships.
    pub services: Vec<Arc<str>>,
}

/// An assumption on which the reported upper bound depends.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct OutgoingOperationAssumption {
    pub subject: Arc<str>,
    pub detail: Arc<str>,
}

/// A site where the analysis loses a complete upper bound.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CoverageGap {
    pub caller: Arc<str>,
    pub target: Arc<str>,
    pub reason: Arc<str>,
}

/// Distinguishes a complete upper bound from incomplete coverage.
/// Only `Complete` with empty operations and empty authority establishes absence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OutgoingCoverage {
    Complete,
    Incomplete(Vec<CoverageGap>),
}

/// Typed, read-only summary of outgoing operations and authority reachable from
/// one entry of a checked Product on one target.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CheckedEntryOutgoingOperations {
    pub target: TargetProfile,
    pub entry_machine_id: MachineId,
    pub entry_identity: Arc<str>,
    pub reached_machines: Vec<Arc<str>>,
    pub operations: Vec<OutgoingBoundaryOperation>,
    /// Union of service authorities reachable from this entry, closed under
    /// boundary-parent relationships (including intrinsic native-borrow
    /// authority).
    pub services: Vec<Arc<str>>,
    /// Direct hardware port writes `(service, port, value)` reached from this entry.
    pub port_writes: Vec<(Arc<str>, u16, u8)>,
    /// Direct control, segment, or descriptor register accesses `(service, operation)`.
    pub register_accesses: Vec<(Arc<str>, Arc<str>)>,
    /// Assumptions on which the reported upper bound depends.
    pub assumptions: Vec<OutgoingOperationAssumption>,
    pub coverage: OutgoingCoverage,
}

impl CheckedEntryOutgoingOperations {
    /// True when the result is a complete upper bound with no coverage gaps.
    pub fn is_complete(&self) -> bool {
        matches!(self.coverage, OutgoingCoverage::Complete)
    }

    /// Only a complete empty bound establishes absence of outgoing operations
    /// and authority.
    pub fn is_complete_empty(&self) -> bool {
        self.is_complete()
            && self.operations.is_empty()
            && self.services.is_empty()
            && self.port_writes.is_empty()
            && self.register_accesses.is_empty()
    }
}

/// Flat table indexed by dense `BoundaryMachineId` values.
struct BoundaryTable<T> {
    slots: Vec<Option<T>>, // Indexed directly by `BoundaryMachineId::get()`; grows on demand.
}

impl<T> BoundaryTable<T> {
    fn new(capacity: usize) -> Self {
        let mut slots = Vec::with_capacity(capacity);
        slots.resize_with(capacity, || None);
        Self { slots }
    }

    fn slot_index(id: BoundaryMachineId) -> usize {
        usize::try_from(id.get()).unwrap_or(usize::MAX)
    }

    fn get(&self, id: BoundaryMachineId) -> Option<&T> {
        self.slots
            .get(Self::slot_index(id))
            .and_then(Option::as_ref)
    }

    fn contains(&self, id: BoundaryMachineId) -> bool {
        self.get(id).is_some()
    }

    fn insert(&mut self, id: BoundaryMachineId, value: T) {
        let index = Self::slot_index(id);
        if index >= self.slots.len() {
            self.slots.resize_with(index + 1, || None);
        }
        self.slots[index] = Some(value);
    }

    fn insert_if_absent(&mut self, id: BoundaryMachineId, value: T) {
        let index = Self::slot_index(id);
        if index >= self.slots.len() {
            self.slots.resize_with(index + 1, || None);
        }
        if self.slots[index].is_none() {
            self.slots[index] = Some(value);
        }
    }

    fn into_values(self) -> Vec<T> {
        self.slots.into_iter().flatten().collect()
    }
}

pub(super) fn query_checked_entry(
    program: &compiler::NativeProgram,
    target: TargetProfile,
    entry: CheckedEntry,
) -> Result<CheckedEntryOutgoingOperations, Vec<Diagnostic>> {
    let module = program.semantic_module();
    let proposal = program.native_realization_proposal();
    let entry_machine_id = resolve_entry_machine(module, program, entry)?;
    let entry_identity = machine_label(module, entry_machine_id);
    let boundary_capacity = module
        .interfaces
        .boundary_machines
        .iter()
        .map(|decl| usize::try_from(decl.id.get()).unwrap_or(0) + 1)
        .max()
        .unwrap_or(0);

    // Iterate in reverse before sorting and deduping so the last declaration wins
    // if two boundary declarations share an identity string.
    let mut boundary_by_identity: Vec<(&str, BoundaryMachineId)> = module
        .interfaces
        .boundary_machines
        .iter()
        .rev()
        .filter_map(|decl| Some((module.identities.text(decl.identity)?, decl.id)))
        .collect();
    if boundary_by_identity.len() > 1 {
        if !boundary_by_identity.is_sorted_by_key(|&(name, _)| name) {
            boundary_by_identity.sort_by_key(|&(name, _)| name);
        }
        boundary_by_identity.dedup_by_key(|entry| entry.0);
    }
    let lookup_boundary = |name: &str| -> Option<BoundaryMachineId> {
        lookup_sorted_by(&boundary_by_identity, |&(entry, _)| entry.cmp(name))
            .map(|slot| boundary_by_identity[slot].1)
    };

    let mut imported_by_digest: Vec<(ProviderPlanDigest, usize)> = proposal
        .component_imports()
        .iter()
        .enumerate()
        .map(|(import_index, import)| (import.plan(), import_index))
        .collect();
    if imported_by_digest.len() > 1 {
        if !imported_by_digest.is_sorted_by_key(|&(digest, _)| digest) {
            imported_by_digest.sort_by_key(|&(digest, _)| digest);
        }
        imported_by_digest.dedup_by_key(|entry| entry.0);
    }

    let mut plan_rows_by_boundary: BoundaryTable<(&ProviderPlan, &ProviderPlanRow)> =
        BoundaryTable::new(boundary_capacity);
    for plan in proposal.providers().selection.plans() {
        for row in &plan.rows {
            let requirement = plan.identities.text(row.requirement_identity);
            for alias in proposal
                .providers()
                .selection
                .selected_row_requirement_identities(plan.report_fingerprint(), requirement)
            {
                if let Some(boundary_id) = lookup_boundary(alias) {
                    plan_rows_by_boundary.insert_if_absent(boundary_id, (plan, row));
                }
            }
            if let Some(boundary_id) = lookup_boundary(requirement) {
                plan_rows_by_boundary.insert_if_absent(boundary_id, (plan, row));
            }
        }
    }
    for leaf in &proposal.providers().direct_boundary_leaves {
        for row in &leaf.plan.rows {
            let requirement = leaf.plan.identities.text(row.requirement_identity);
            if let Some(boundary_id) = lookup_boundary(requirement) {
                plan_rows_by_boundary.insert_if_absent(boundary_id, (&leaf.plan, row));
            }
        }
    }

    let mut native_bindings_by_boundary: BoundaryTable<&EvaluatedNativeBinding> =
        BoundaryTable::new(boundary_capacity);
    for row in proposal.providers().native_bindings.rows.iter() {
        native_bindings_by_boundary.insert_if_absent(row.boundary, &row.binding);
    }

    let mut local_adapters: BoundaryTable<(Arc<str>, Arc<str>, MachineId)> =
        BoundaryTable::new(boundary_capacity);
    let mut replaceable_selections: BoundaryTable<Arc<str>> = BoundaryTable::new(boundary_capacity);
    let mut implementations: Vec<CallableBoundaryImplementation> = Vec::new();
    let checked_adapters = proposal.providers().checked_adapters.rows();
    let candidates_by_boundary =
        if checked_adapters.is_empty() || module.interfaces.provider_candidates.is_empty() {
            Vec::new()
        } else {
            let mut by_boundary: Vec<(BoundaryMachineId, usize)> = module
                .interfaces
                .provider_candidates
                .iter()
                .enumerate()
                .map(|(candidate_index, candidate)| (candidate.boundary, candidate_index))
                .collect();
            if by_boundary.len() > 1 && !by_boundary.is_sorted_by_key(|&(boundary, _)| boundary) {
                by_boundary.sort_by_key(|&(boundary, _)| boundary);
            }
            by_boundary
        };
    for adapter in checked_adapters {
        // Independent component imports are replaceable at deployment time, so skip
        // registering their currently installed body as a fixed local adapter; they
        // must be bounded by their replacement contract ceiling instead.
        if lookup_sorted_by(&imported_by_digest, |&(digest, _)| {
            digest.cmp(&adapter.provider_plan_digest)
        })
        .is_some()
        {
            continue;
        }
        let Some(boundary_id) = lookup_boundary(adapter.requirement_identity.as_ref()) else {
            continue;
        };
        if let Some(machine_id) = resolve_adapter_machine(
            module,
            &candidates_by_boundary,
            boundary_id,
            &adapter.provider_identity,
            &adapter.machine_identity,
        ) {
            local_adapters.insert(
                boundary_id,
                (
                    Arc::clone(&adapter.provider_identity),
                    Arc::clone(&adapter.machine_identity),
                    machine_id,
                ),
            );
            implementations.push(CallableBoundaryImplementation {
                boundary: boundary_id,
                machine: machine_id,
            });
        }
    }
    // Also honor target provider selections retained on the checked module for
    // entries that are separate from `ProductRoot` (such as maintenance entries).
    let target_name = target.target_name();
    if !module.interfaces.provider_candidates.is_empty()
        && module
            .interfaces
            .provider_selections
            .iter()
            .any(|selection| selection.target.as_ref() == target_name)
    {
        let mut candidates_by_provider: Vec<(_, usize)> = module
            .interfaces
            .provider_candidates
            .iter()
            .enumerate()
            .map(|(candidate_index, candidate)| (candidate.provider_identity, candidate_index))
            .collect();
        if candidates_by_provider.len() > 1
            && !candidates_by_provider.is_sorted_by_key(|&(provider_identity, _)| provider_identity)
        {
            candidates_by_provider.sort_by_key(|&(provider_identity, _)| provider_identity);
        }
        for selection in &module.interfaces.provider_selections {
            if selection.target.as_ref() != target_name {
                continue;
            }
            let Some(provider_identity) = module.identities.text(selection.provider_identity)
            else {
                continue;
            };
            let provider_identity: Arc<str> = Arc::from(provider_identity);
            let start = first_sorted_index_by(&candidates_by_provider, |&(identity, _)| {
                identity < selection.provider_identity
            });
            for &(_, candidate_index) in candidates_by_provider[start..]
                .iter()
                .take_while(|&&(identity, _)| identity == selection.provider_identity)
            {
                let candidate = &module.interfaces.provider_candidates[candidate_index];
                if selection.composition_mode == CompositionMode::Independent {
                    replaceable_selections
                        .insert_if_absent(candidate.boundary, Arc::clone(&provider_identity));
                } else if !local_adapters.contains(candidate.boundary) {
                    let machine_identity: Arc<str> = module
                        .identities
                        .text(candidate.candidate_identity)
                        .unwrap_or_default()
                        .into();
                    local_adapters.insert(
                        candidate.boundary,
                        (
                            Arc::clone(&provider_identity),
                            machine_identity,
                            candidate.candidate,
                        ),
                    );
                    implementations.push(CallableBoundaryImplementation {
                        boundary: candidate.boundary,
                        machine: candidate.candidate,
                    });
                }
            }
        }
    }
    if implementations.len() > 1 {
        if !implementations.is_sorted_by_key(|row| (row.boundary, row.machine)) {
            implementations.sort_unstable_by_key(|row| (row.boundary, row.machine));
        }
        implementations.dedup_by_key(|row| (row.boundary, row.machine));
    }

    let analyses =
        terminal_semantics::synchronous_calls::call_analyses(module).map_err(|error| {
            OutgoingAnalysisError::AnalyzeOutgoing {
                entry: &entry_identity,
                err: &error,
            }
            .into_diagnostics()
        })?;
    let graph = analyses
        .calls()
        .with_boundary_calls(
            implementations
                .iter()
                .map(|row| (row.boundary, row.machine)),
        )
        .map_err(|error| {
            OutgoingAnalysisError::BuildCallGraph {
                entry: &entry_identity,
                err: &error,
            }
            .into_diagnostics()
        })?;
    let scalar_roots = graph
        .scalar_evaluation_roots(&[entry_machine_id], Some(target.target_name()))
        .map_err(|error| {
            OutgoingAnalysisError::ScalarRoots {
                entry: &entry_identity,
                err: &error,
            }
            .into_diagnostics()
        })?;

    let mut roots = vec![entry_machine_id];
    let mut scalar_boundaries: Vec<BoundaryMachineId> = Vec::new();
    for root in scalar_roots {
        match root {
            semantic_vocabulary::TargetMachineCallable::Machine(machine) => roots.push(machine),
            semantic_vocabulary::TargetMachineCallable::Boundary(boundary) => {
                scalar_boundaries.push(boundary);
                let slot = first_sorted_index_by(&implementations, |row| row.boundary < boundary);
                if let Some(row) = implementations.get(slot)
                    && row.boundary == boundary
                {
                    roots.push(row.machine);
                }
            }
        }
    }
    sort_dedup_unstable(&mut roots);

    let values = analyses
        .bound_callable_values(&implementations)
        .map_err(|error| {
            OutgoingAnalysisError::ResolveCallableValues {
                entry: &entry_identity,
                err: &error,
            }
            .into_diagnostics()
        })?;
    let reached = reachable_callable_invocations(&values, roots).map_err(|error| {
        OutgoingAnalysisError::ReachableInvocations {
            entry: &entry_identity,
            err: &error,
        }
        .into_diagnostics()
    })?;

    let mut operations: BoundaryTable<OutgoingBoundaryOperation> =
        BoundaryTable::new(boundary_capacity);
    let mut all_services: Vec<Arc<str>> = Vec::new();
    let mut assumptions: Vec<OutgoingOperationAssumption> = Vec::new();
    let mut gaps: Vec<CoverageGap> = Vec::new();

    let mut classify_boundary = |caller_machine: Option<MachineId>,
                                 boundary_id: BoundaryMachineId| {
        let caller_label = || match caller_machine {
            Some(machine_id) => machine_label(module, machine_id),
            None => Arc::clone(&entry_identity),
        };
        let Some(boundary) = module.boundary_machine(boundary_id) else {
            gaps.push(CoverageGap {
                caller: caller_label(),
                target: Label::Boundary(boundary_id).to_string().into(),
                reason: "reached boundary invocation has no declaration in Psi".into(),
            });
            return;
        };
        let boundary_identity: Arc<str> = module
            .identities
            .text(boundary.identity)
            .unwrap_or_default()
            .into();

        let imported = plan_rows_by_boundary
            .get(boundary_id)
            .and_then(|(plan, _)| {
                let digest = plan.identity_digest();
                lookup_sorted_by(&imported_by_digest, |&(entry_digest, _)| {
                    entry_digest.cmp(&digest)
                })
                .map(|slot| {
                    let import_index = imported_by_digest[slot].1;
                    (plan, &proposal.component_imports()[import_index])
                })
            });

        let (binding, op_services) = if let Some((plan, import)) = imported {
            let mut ceiling = collect_replacement_ceiling(module, boundary, &boundary_identity);
            let verified = import.component();
            let verified_module = verified.module();
            for service_id in &verified_module.interfaces.root_service_reach.concrete {
                collect_service_with_parents(verified_module, *service_id, &mut ceiling);
            }
            for dependency in &verified_module
                .interfaces
                .root_service_reach
                .installation_dependencies
            {
                for service_id in &dependency.upper_bound {
                    collect_service_with_parents(verified_module, *service_id, &mut ceiling);
                }
            }
            sort_dedup_unstable(&mut ceiling);
            assumptions.push(OutgoingOperationAssumption {
                subject: Arc::clone(&boundary_identity),
                detail: AssumptionDetail::ReplaceableProvider(&plan.provider_type)
                    .to_string()
                    .into(),
            });
            for assumption in verified.assumptions() {
                assumptions.push(OutgoingOperationAssumption {
                    subject: Arc::clone(&boundary_identity),
                    detail: AssumptionDetail::VerifiedComponent(assumption)
                        .to_string()
                        .into(),
                });
            }
            (
                OutgoingOperationBinding::Replaceable {
                    provider: Some(Arc::from(plan.provider_type.as_ref())),
                    replacement_ceiling: ceiling.clone(),
                },
                ceiling,
            )
        } else if let Some((provider, machine, _)) = local_adapters.get(boundary_id) {
            let mut services = Vec::new();
            for service_id in &boundary.fixed_service_reach {
                collect_service_with_parents(module, *service_id, &mut services);
            }
            if let Some(owning) = boundary.owning_service {
                collect_service_with_parents(module, owning, &mut services);
            }
            sort_dedup_unstable(&mut services);
            (
                OutgoingOperationBinding::SelectedLocal {
                    provider: Arc::clone(provider),
                    machine: Arc::clone(machine),
                },
                services,
            )
        } else if let Some((_, row)) = plan_rows_by_boundary.get(boundary_id) {
            match &row.binding {
                ProviderBinding::CompilerIntrinsic { machine } => {
                    let services = collect_declared_boundary_services(module, boundary);
                    (
                        OutgoingOperationBinding::CompilerIntrinsic {
                            machine: Arc::from(machine.as_ref()),
                        },
                        services,
                    )
                }
                ProviderBinding::CheckedAdapter { .. } => {
                    let services = collect_declared_boundary_services(module, boundary);
                    gaps.push(CoverageGap {
                        caller: caller_label(),
                        target: Arc::clone(&boundary_identity),
                        reason:
                            "selected checked adapter body was not resolved in the checked module"
                                .into(),
                    });
                    (OutgoingOperationBinding::Unresolved, services)
                }
                opaque @ ProviderBinding::FunctionField { .. }
                | opaque @ ProviderBinding::Import { .. }
                | opaque @ ProviderBinding::Syscall { .. } => {
                    let (kind, detail) = describe_opaque_binding(opaque);
                    let services = collect_declared_boundary_services(module, boundary);
                    assumptions.push(OutgoingOperationAssumption {
                        subject: Arc::clone(&boundary_identity),
                        detail: AssumptionDetail::OpaqueContract {
                            kind: &kind,
                            detail: &detail,
                        }
                        .to_string()
                        .into(),
                    });
                    gaps.push(CoverageGap {
                        caller: caller_label(),
                        target: Arc::clone(&boundary_identity),
                        reason: GapReason::OpaqueContract {
                            kind: &kind,
                            detail: &detail,
                        }
                        .to_string()
                        .into(),
                    });
                    (
                        OutgoingOperationBinding::OpaqueExternal { kind, detail },
                        services,
                    )
                }
            }
        } else if let Some(provider_identity) = replaceable_selections.get(boundary_id) {
            let ceiling = collect_replacement_ceiling(module, boundary, &boundary_identity);
            assumptions.push(OutgoingOperationAssumption {
                subject: Arc::clone(&boundary_identity),
                detail: AssumptionDetail::ReplaceableProvider(provider_identity)
                    .to_string()
                    .into(),
            });
            (
                OutgoingOperationBinding::Replaceable {
                    provider: Some(Arc::clone(provider_identity)),
                    replacement_ceiling: ceiling.clone(),
                },
                ceiling,
            )
        } else if let Some(native_binding) = native_bindings_by_boundary.get(boundary_id) {
            let (kind, detail) = describe_evaluated_native_binding(native_binding);
            let services = collect_declared_boundary_services(module, boundary);
            assumptions.push(OutgoingOperationAssumption {
                subject: Arc::clone(&boundary_identity),
                detail: AssumptionDetail::OpaqueContract {
                    kind: &kind,
                    detail: &detail,
                }
                .to_string()
                .into(),
            });
            gaps.push(CoverageGap {
                caller: caller_label(),
                target: Arc::clone(&boundary_identity),
                reason: GapReason::OpaqueContract {
                    kind: &kind,
                    detail: &detail,
                }
                .to_string()
                .into(),
            });
            (
                OutgoingOperationBinding::OpaqueExternal { kind, detail },
                services,
            )
        } else if boundary.service_reach_is_installation_bound {
            let ceiling = collect_replacement_ceiling(module, boundary, &boundary_identity);
            assumptions.push(OutgoingOperationAssumption {
                subject: Arc::clone(&boundary_identity),
                detail:
                    "installation-bound replaceable requirement bounded by its published service ceiling"
                        .into(),
            });
            (
                OutgoingOperationBinding::Replaceable {
                    provider: None,
                    replacement_ceiling: ceiling.clone(),
                },
                ceiling,
            )
        } else {
            let services = collect_declared_boundary_services(module, boundary);
            gaps.push(CoverageGap {
                caller: caller_label(),
                target: Arc::clone(&boundary_identity),
                reason: "boundary operation has no selected provider in this checked deployment"
                    .into(),
            });
            (OutgoingOperationBinding::Unresolved, services)
        };

        all_services.extend(op_services.iter().cloned());
        operations.insert_if_absent(
            boundary_id,
            OutgoingBoundaryOperation {
                boundary_id,
                boundary_identity,
                binding,
                services: op_services,
            },
        );
    };

    for boundary_id in scalar_boundaries {
        classify_boundary(None, boundary_id);
    }
    for invocation in &reached.invocations {
        if let Some(boundary_id) = invocation.invocation.boundary {
            classify_boundary(Some(invocation.caller), boundary_id);
        }
    }
    drop(classify_boundary);

    for invocation in &reached.invocations {
        match &invocation.target {
            ReachedCallableTarget::Declaration(_) => {}
            ReachedCallableTarget::Opaque => {
                if invocation.invocation.boundary.is_none() {
                    gaps.push(CoverageGap {
                        caller: machine_label(module, invocation.caller),
                        target: Label::Debug(&invocation.invocation.site).to_string().into(),
                        reason: "opaque invocation without an admitted boundary contract".into(),
                    });
                }
            }
            ReachedCallableTarget::Callable(possibilities) => {
                if possibilities.inputs.is_empty() && possibilities.unresolved_ceilings.is_empty() {
                    continue;
                }
                let caller = machine_label(module, invocation.caller);
                for input in &possibilities.inputs {
                    gaps.push(CoverageGap {
                        caller: Arc::clone(&caller),
                        target: Label::CallableInput(&input.parameter).to_string().into(),
                        reason: "callable value arrives from an unresolved formal parameter".into(),
                    });
                }
                for ceiling in &possibilities.unresolved_ceilings {
                    gaps.push(CoverageGap {
                        caller: Arc::clone(&caller),
                        target: Label::CallableContract(ceiling.get()).to_string().into(),
                        reason: "callable value is bounded only by an unresolved contract ceiling"
                            .into(),
                    });
                }
            }
        }
    }

    let mut port_writes: Vec<(Arc<str>, u16, u8)> = Vec::new();
    let mut register_accesses: Vec<(Arc<str>, Arc<str>)> = Vec::new();
    for &machine_id in &reached.reached_machines {
        let Some(machine) = module.machine(machine_id) else {
            continue;
        };
        for block in &machine.blocks {
            for operation in &block.operations {
                match &operation.kind {
                    OperationKind::PortWrite {
                        service,
                        port,
                        value,
                    } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        let service_name = service_direct_name(module, *service);
                        port_writes.push((service_name, *port, *value));
                    }
                    OperationKind::ActivateTaskRegister { service, .. } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.push((
                            service_direct_name(module, *service),
                            "TaskRegisterActivate".into(),
                        ));
                    }
                    OperationKind::ReloadSegmentDescriptors { service, kind, .. } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.push((
                            service_direct_name(module, *service),
                            Label::WrappedDebug("SegmentReload", kind)
                                .to_string()
                                .into(),
                        ));
                    }
                    OperationKind::ReadSegmentSelector { service, register } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.push((
                            service_direct_name(module, *service),
                            Label::WrappedDebug("SegmentRead", register)
                                .to_string()
                                .into(),
                        ));
                    }
                    OperationKind::ReadTaskRegister { service } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.push((
                            service_direct_name(module, *service),
                            "TaskRegisterRead".into(),
                        ));
                    }
                    OperationKind::GlobalDescriptorTable {
                        service, operation, ..
                    } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.push((
                            service_direct_name(module, *service),
                            Label::WrappedDebug("GlobalDescriptorTable", operation)
                                .to_string()
                                .into(),
                        ));
                    }
                    OperationKind::RegisterAccess {
                        service: Some(service),
                        event,
                    } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.push((
                            service_direct_name(module, *service),
                            Label::Debug(&event.operation()).to_string().into(),
                        ));
                    }
                    OperationKind::CpuSupports { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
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
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::BoundaryCall { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IntegerConstant { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::BooleanStructuralField { .. }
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
                    | OperationKind::AtomicFence { .. } => {}
                }
                if let Ok(Some((_, atoms))) =
                    terminal_semantics::storage::native_borrows::required_authority(
                        module, operation,
                    )
                {
                    for atom in atoms {
                        all_services.push(atom.name().into());
                    }
                }
            }
            if let terminal_psi::Terminator::PrivilegeExit {
                machine_control,
                interrupt_control,
                kind,
                ..
            } = block.terminator
            {
                for service in [machine_control, interrupt_control] {
                    collect_service_with_parents(module, service, &mut all_services);
                    register_accesses.push((
                        service_direct_name(module, service),
                        Label::WrappedDebug("PrivilegeExit", &kind)
                            .to_string()
                            .into(),
                    ));
                }
            }
        }
    }

    let mut reached_machines: Vec<Arc<str>> = reached
        .reached_machines
        .iter()
        .map(|&id| machine_label(module, id))
        .collect();
    sort_dedup_unstable(&mut reached_machines);
    sort_dedup_unstable(&mut all_services);
    sort_dedup_unstable(&mut port_writes);
    sort_dedup_unstable(&mut register_accesses);
    sort_dedup_unstable(&mut assumptions);
    sort_dedup_unstable(&mut gaps);

    let coverage = if gaps.is_empty() {
        OutgoingCoverage::Complete
    } else {
        OutgoingCoverage::Incomplete(gaps)
    };

    Ok(CheckedEntryOutgoingOperations {
        target,
        entry_machine_id,
        entry_identity,
        reached_machines,
        operations: operations.into_values(),
        services: all_services,
        port_writes,
        register_accesses,
        assumptions,
        coverage,
    })
}

fn resolve_entry_machine(
    module: &TerminalModule,
    program: &compiler::NativeProgram,
    entry: CheckedEntry,
) -> Result<MachineId, Vec<Diagnostic>> {
    match entry {
        CheckedEntry::ProductRoot => {
            let id = program
                .native_realization_proposal()
                .scope_source()
                .root()
                .semantic_entry();
            if module.machine(id).is_some() {
                Ok(id)
            } else {
                Err(vec![
                    Diagnostic::error(
                        "the checked Product's root entry machine is absent from its Psi module",
                    )
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ])
            }
        }
        CheckedEntry::Machine(id) => {
            if module.machine(id).is_some() {
                Ok(id)
            } else {
                Err(OutgoingAnalysisError::MissingMachineId(id).into_diagnostics())
            }
        }
        CheckedEntry::Callable(identity) => {
            let mut machines = module.machines.iter().filter(|machine| {
                machine
                    .contract
                    .declaration
                    .as_ref()
                    .is_some_and(|declaration| declaration.callable == identity)
            });
            match (
                module.identities.text(identity),
                machines.next(),
                machines.next(),
            ) {
                (Some(_), Some(machine), None) => Ok(machine.id),
                _ => Err(OutgoingAnalysisError::InvalidCallableEntry(identity).into_diagnostics()),
            }
        }
    }
}

fn machine_callable_name<'a>(
    module: &'a TerminalModule,
    machine: &TerminalMachine,
) -> Option<&'a str> {
    let declaration = machine.contract.declaration.as_ref()?;
    module
        .identities
        .text(declaration.callable)
        .or_else(|| module.identities.text(declaration.semantic_declaration))
}

/// Extract the inner declaration path from canonical identities such as
/// `nominal(package-owner(...),path(main.omg::pure_health))` or
/// `named-callable(path(nominal\(...,path\(main.omg::pure_health\)\)),...)`.
fn machine_label(module: &TerminalModule, id: MachineId) -> Arc<str> {
    module
        .machine(id)
        .and_then(|machine| machine_callable_name(module, machine))
        .map(Arc::from)
        .unwrap_or_else(|| Label::Machine(id).to_string().into())
}

fn lookup_sorted_by<T>(
    slice: &[T],
    mut compare: impl FnMut(&T) -> std::cmp::Ordering,
) -> Option<usize> {
    let first = slice.first()?;
    match compare(first) {
        std::cmp::Ordering::Equal => return Some(0),
        std::cmp::Ordering::Greater => return None,
        std::cmp::Ordering::Less => {}
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return None;
    }
    match compare(&slice[last_index]) {
        std::cmp::Ordering::Equal => return Some(last_index),
        std::cmp::Ordering::Less => return None,
        std::cmp::Ordering::Greater => {}
    }
    if last_index == 1 {
        return None;
    }
    slice[1..last_index]
        .binary_search_by(compare)
        .ok()
        .map(|offset| offset + 1)
}

fn first_sorted_index_by<T>(slice: &[T], mut is_less: impl FnMut(&T) -> bool) -> usize {
    let Some(first) = slice.first() else {
        return 0;
    };
    if !is_less(first) {
        return 0;
    }
    let last_index = slice.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_less(&slice[last_index]) {
        return slice.len();
    }
    if last_index == 1 || is_less(&slice[last_index - 1]) {
        return last_index;
    }
    1 + slice[1..last_index].partition_point(is_less)
}

fn resolve_adapter_machine(
    module: &TerminalModule,
    candidates_by_boundary: &[(BoundaryMachineId, usize)],
    boundary_id: BoundaryMachineId,
    provider_identity: &str,
    machine_identity: &str,
) -> Option<MachineId> {
    let start = first_sorted_index_by(candidates_by_boundary, |&(boundary, _)| {
        boundary < boundary_id
    });
    for &(_, candidate_index) in candidates_by_boundary[start..]
        .iter()
        .take_while(|&&(boundary, _)| boundary == boundary_id)
    {
        let row = &module.interfaces.provider_candidates[candidate_index];
        if module.identities.text(row.provider_identity) == Some(provider_identity)
            && (module.identities.text(row.candidate_identity) == Some(machine_identity)
                || module.identities.text(row.source_candidate_identity) == Some(machine_identity))
        {
            return Some(row.candidate);
        }
    }
    None
}

fn collect_declared_boundary_services(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Vec<Arc<str>> {
    let mut services = Vec::new();
    for service_id in &boundary.fixed_service_reach {
        collect_service_with_parents(module, *service_id, &mut services);
    }
    for service_id in &boundary.published_service_ceiling {
        collect_service_with_parents(module, *service_id, &mut services);
    }
    if let Some(owning) = boundary.owning_service {
        collect_service_with_parents(module, owning, &mut services);
    }
    sort_dedup_unstable(&mut services);
    services
}

fn collect_replacement_ceiling(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    boundary_identity: &str,
) -> Vec<Arc<str>> {
    let mut ceiling = collect_declared_boundary_services(module, boundary);
    for dependency in &module
        .interfaces
        .root_service_reach
        .installation_dependencies
    {
        if module.identities.text(dependency.requirement_identity) == Some(boundary_identity) {
            for service_id in &dependency.upper_bound {
                collect_service_with_parents(module, *service_id, &mut ceiling);
            }
        }
    }
    sort_dedup_unstable(&mut ceiling);
    ceiling
}

#[inline]
fn sort_dedup_unstable<T: Ord>(items: &mut Vec<T>) {
    if items.len() > 1 {
        if !items.is_sorted() {
            items.sort_unstable();
        }
        items.dedup();
    }
}

fn service_direct_name(module: &TerminalModule, id: ServiceId) -> Arc<str> {
    module
        .service(id)
        .and_then(|decl| module.identities.text(decl.identity))
        .map(Arc::from)
        .unwrap_or_else(|| Label::Service(id).to_string().into())
}

fn collect_service_with_parents(module: &TerminalModule, id: ServiceId, out: &mut Vec<Arc<str>>) {
    let Some(root_decl) = module.service(id) else {
        return;
    };
    if let Some(name) = module.identities.text(root_decl.identity) {
        out.push(Arc::from(name));
    }
    if root_decl.parents.is_empty() {
        return;
    }
    // Fast path for the common 1-hop parent chain so we avoid allocating `stack` and `visited`.
    if let [parent] = root_decl.parents.as_slice() {
        if *parent == id {
            return;
        }
        if let Some(parent_decl) = module.service(*parent)
            && parent_decl.parents.is_empty()
        {
            if let Some(name) = module.identities.text(parent_decl.identity) {
                out.push(Arc::from(name));
            }
            return;
        }
    }
    let mut stack: Vec<ServiceId> = root_decl.parents.clone();
    let mut visited: Vec<ServiceId> = vec![id];
    while let Some(current) = stack.pop() {
        if visited.contains(&current) {
            continue;
        }
        visited.push(current);
        if let Some(decl) = module.service(current) {
            if let Some(name) = module.identities.text(decl.identity) {
                out.push(Arc::from(name));
            }
            for &parent in &decl.parents {
                stack.push(parent);
            }
        }
    }
}

fn describe_evaluated_native_binding(binding: &EvaluatedNativeBinding) -> (Arc<str>, Arc<str>) {
    match binding {
        EvaluatedNativeBinding::Import(evaluated) => (
            "foreign import".into(),
            Label::Debug(evaluated.locator()).to_string().into(),
        ),
        EvaluatedNativeBinding::Syscall(evaluated) => (
            "syscall".into(),
            OpaqueDetail::SyscallNumber(evaluated.number())
                .to_string()
                .into(),
        ),
        EvaluatedNativeBinding::FunctionField(evaluated) => (
            "function field".into(),
            Label::Debug(evaluated.selector()).to_string().into(),
        ),
    }
}

fn describe_opaque_binding(binding: &ProviderBinding) -> (Arc<str>, Arc<str>) {
    match binding {
        ProviderBinding::Import { evaluated } => (
            "foreign import".into(),
            Label::Debug(evaluated.locator()).to_string().into(),
        ),
        ProviderBinding::Syscall { number } => (
            "syscall".into(),
            OpaqueDetail::SyscallNumber(*number).to_string().into(),
        ),
        ProviderBinding::FunctionField { evaluated } => (
            "function field".into(),
            Label::Debug(evaluated.selector()).to_string().into(),
        ),
        ProviderBinding::CompilerIntrinsic { machine } => {
            ("compiler intrinsic".into(), Arc::from(machine.as_ref()))
        }
        ProviderBinding::CheckedAdapter { .. } => ("checked adapter".into(), "unresolved".into()),
    }
}

enum OutgoingAnalysisError<'a> {
    AnalyzeOutgoing {
        entry: &'a str,
        err: &'a dyn fmt::Display,
    },
    BuildCallGraph {
        entry: &'a str,
        err: &'a dyn fmt::Display,
    },
    ScalarRoots {
        entry: &'a str,
        err: &'a dyn fmt::Display,
    },
    ResolveCallableValues {
        entry: &'a str,
        err: &'a dyn fmt::Display,
    },
    ReachableInvocations {
        entry: &'a str,
        err: &'a dyn fmt::Display,
    },
    MissingMachineId(MachineId),
    InvalidCallableEntry(terminal_psi::TerminalIdentityIndex),
}

impl OutgoingAnalysisError<'_> {
    fn into_diagnostics(self) -> Vec<Diagnostic> {
        vec![
            Diagnostic::error(self.to_string())
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
        ]
    }
}

impl fmt::Display for OutgoingAnalysisError<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AnalyzeOutgoing { entry, err: error } => {
                write!(
                    formatter,
                    "cannot analyze outgoing operations for `{entry}`: {error}"
                )
            }
            Self::BuildCallGraph { entry, err: error } => {
                write!(formatter, "cannot build call graph for `{entry}`: {error}")
            }
            Self::ScalarRoots { entry, err: error } => {
                write!(
                    formatter,
                    "cannot determine scalar evaluation roots for `{entry}`: {error}"
                )
            }
            Self::ResolveCallableValues { entry, err: error } => {
                write!(
                    formatter,
                    "cannot resolve callable values for `{entry}`: {error}"
                )
            }
            Self::ReachableInvocations { entry, err: error } => {
                write!(
                    formatter,
                    "cannot compute reachable invocations for `{entry}`: {error}"
                )
            }
            Self::MissingMachineId(id) => {
                write!(
                    formatter,
                    "checked Product has no machine with ID {}",
                    id.get()
                )
            }
            Self::InvalidCallableEntry(identity) => write!(
                formatter,
                "checked product has no unique machine for callable {identity:?}"
            ),
        }
    }
}

enum AssumptionDetail<'a> {
    ReplaceableProvider(&'a str),
    VerifiedComponent(&'a [u8; 32]),
    OpaqueContract { kind: &'a str, detail: &'a str },
}

impl fmt::Display for AssumptionDetail<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ReplaceableProvider(provider) => write!(
                formatter,
                "replaceable provider `{provider}` bounded by replacement contract"
            ),
            Self::VerifiedComponent(digest) => {
                formatter.write_str("verified component assumption ")?;
                for byte in *digest {
                    write!(formatter, "{byte:02x}")?;
                }
                Ok(())
            }
            Self::OpaqueContract { kind, detail } => write!(
                formatter,
                "relies on admitted boundary contract for opaque {kind} ({detail})"
            ),
        }
    }
}

enum GapReason<'a> {
    OpaqueContract { kind: &'a str, detail: &'a str },
}

impl fmt::Display for GapReason<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OpaqueContract { kind, detail } => write!(
                formatter,
                "opaque {kind} ({detail}) cannot be verified beyond its admitted boundary contract"
            ),
        }
    }
}

enum Label<'a> {
    Boundary(BoundaryMachineId),
    Machine(MachineId),
    Service(ServiceId),
    CallableInput(&'a dyn fmt::Debug),
    CallableContract(u64),
    Debug(&'a dyn fmt::Debug),
    WrappedDebug(&'static str, &'a dyn fmt::Debug),
}

impl fmt::Display for Label<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Boundary(id) => write!(formatter, "boundary:{}", id.get()),
            Self::Machine(id) => write!(formatter, "machine:{}", id.get()),
            Self::Service(id) => write!(formatter, "service:{}", id.get()),
            Self::CallableInput(parameter) => write!(formatter, "callable-input:{parameter:?}"),
            Self::CallableContract(ceiling) => write!(formatter, "callable-contract:{ceiling}"),
            Self::Debug(value) => write!(formatter, "{value:?}"),
            Self::WrappedDebug(name, value) => write!(formatter, "{name}({value:?})"),
        }
    }
}

enum OpaqueDetail {
    SyscallNumber(i64),
}

impl fmt::Display for OpaqueDetail {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SyscallNumber(number) => write!(formatter, "number {number}"),
        }
    }
}
