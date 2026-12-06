//! Read-only, in-memory query for outgoing boundary operations and authority
//! reachable from one entry of a checked Product.
//!
//! The query runs directly on the checked Terminal Psi module and settled
//! native realization proposal without re-running Build or emitting on-disk
//! reports. It starts from the single requested entry, follows checked calls
//! through helpers, callbacks, cleanup and fixed local providers, accounts for
//! replacement contracts on replaceable providers, and records assumptions and
//! coverage gaps for opaque or unresolved calls.

use build_providers::plans::{
    EvaluatedNativeBinding, ProviderBinding, ProviderPlan, ProviderPlanDigest, ProviderPlanRow,
};
use diagnostics::Diagnostic;
use semantic_vocabulary::source_selections::CompositionMode;
use semantic_vocabulary::{BoundaryMachineId, MachineId, ServiceId};
use std::collections::{BTreeMap, BTreeSet};
use target::TargetProfile;
use terminal_psi::{OperationKind, TerminalMachine, TerminalModule};
use terminal_semantics::callable_values::{
    CallableBoundaryImplementation, ReachedCallableTarget, reachable_callable_invocations,
};

/// Identifies one entry belonging to a checked Product.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckedEntry<'a> {
    /// The checked deployment's bound program entry (for example `main`).
    ProductRoot,
    /// An explicit checked machine ID in the deployment's Terminal Psi module.
    Machine(MachineId),
    /// A machine in the deployment's Terminal Psi module matched by its full
    /// callable identity or unique `::name` suffix.
    Named(&'a str),
}

/// How an outgoing boundary operation is bound in the checked deployment.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum OutgoingOperationBinding {
    /// Fixed local checked Omega implementation selected for this deployment.
    SelectedLocal { provider: String, machine: String },
    /// Replaceable provider (independent component import or installation-bound
    /// requirement). Authority accounts for every implementation allowed by the
    /// replacement contract, not only one currently installed body.
    Replaceable {
        provider: Option<String>,
        replacement_ceiling: Vec<String>,
    },
    /// Compiler intrinsic with a closed target realization.
    CompilerIntrinsic { machine: String },
    /// Opaque external or foreign binding (import, syscall, function field,
    /// vtable slot/field, or table function). Uses the admitted boundary
    /// contract and records the assumption on which the bound depends.
    OpaqueExternal { kind: String, detail: String },
    /// Boundary requirement with no selected provider binding in this checked
    /// deployment.
    Unresolved,
}

/// One boundary operation reachable from the queried entry.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct OutgoingBoundaryOperation {
    pub boundary_id: BoundaryMachineId,
    pub boundary_identity: String,
    pub binding: OutgoingOperationBinding,
    /// Service authorities attributed to this operation, closed under
    /// boundary-parent relationships.
    pub services: Vec<String>,
}

/// An assumption on which the reported upper bound depends.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct OutgoingOperationAssumption {
    pub subject: String,
    pub detail: String,
}

/// A site where the analysis loses a complete upper bound.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CoverageGap {
    pub caller: String,
    pub target: String,
    pub reason: String,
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
    pub entry_identity: String,
    pub reached_machines: Vec<String>,
    pub operations: Vec<OutgoingBoundaryOperation>,
    /// Union of service authorities reachable from this entry, closed under
    /// boundary-parent relationships (including intrinsic native-borrow
    /// authority).
    pub services: Vec<String>,
    /// Direct hardware port writes `(service, port, value)` reached from this entry.
    pub port_writes: Vec<(String, u16, u8)>,
    /// Direct control, segment, or descriptor register accesses `(service, operation)`.
    pub register_accesses: Vec<(String, String)>,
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
    slots: Vec<Option<T>>,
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
        if !self.contains(id) {
            self.insert(id, value);
        }
    }

    fn into_values(self) -> Vec<T> {
        self.slots.into_iter().flatten().collect()
    }
}

pub(super) fn query_checked_entry(
    program: &compiler::NativeProgram,
    target: TargetProfile,
    entry: CheckedEntry<'_>,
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

    let boundary_by_identity: BTreeMap<&str, BoundaryMachineId> = module
        .interfaces
        .boundary_machines
        .iter()
        .filter_map(|decl| Some((module.identities.text(decl.identity)?, decl.id)))
        .collect();

    let imported_plan_digests: BTreeSet<ProviderPlanDigest> = proposal
        .component_imports()
        .iter()
        .map(|import| import.plan())
        .collect();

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
                if let Some(&boundary_id) = boundary_by_identity.get(alias) {
                    plan_rows_by_boundary.insert_if_absent(boundary_id, (plan, row));
                }
            }
            if let Some(&boundary_id) = boundary_by_identity.get(requirement) {
                plan_rows_by_boundary.insert_if_absent(boundary_id, (plan, row));
            }
        }
    }
    for leaf in &proposal.providers().direct_boundary_leaves {
        for row in &leaf.plan.rows {
            let requirement = leaf.plan.identities.text(row.requirement_identity);
            if let Some(&boundary_id) = boundary_by_identity.get(requirement) {
                plan_rows_by_boundary.insert_if_absent(boundary_id, (&leaf.plan, row));
            }
        }
    }

    let mut native_bindings_by_boundary: BoundaryTable<&EvaluatedNativeBinding> =
        BoundaryTable::new(boundary_capacity);
    for row in &proposal.providers().native_bindings.rows {
        native_bindings_by_boundary.insert_if_absent(row.boundary, &row.binding);
    }

    let mut local_adapters: BoundaryTable<(String, String, MachineId)> =
        BoundaryTable::new(boundary_capacity);
    let mut replaceable_selections: BoundaryTable<String> = BoundaryTable::new(boundary_capacity);
    let mut implementations: Vec<CallableBoundaryImplementation> = Vec::new();
    for adapter in proposal.providers().checked_adapters.rows() {
        if imported_plan_digests.contains(&adapter.provider_plan_digest) {
            continue;
        }
        let Some(&boundary_id) = boundary_by_identity.get(adapter.requirement_identity.as_str())
        else {
            continue;
        };
        if let Some(machine_id) = resolve_adapter_machine(
            module,
            boundary_id,
            &adapter.provider_identity,
            &adapter.machine_identity,
        ) {
            local_adapters.insert(
                boundary_id,
                (
                    adapter.provider_identity.clone(),
                    adapter.machine_identity.clone(),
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
    for selection in &module.interfaces.provider_selections {
        if selection.target != target.target_name() {
            continue;
        }
        let Some(provider_identity) = module.identities.text(selection.provider_identity) else {
            continue;
        };
        for candidate in &module.interfaces.provider_candidates {
            if candidate.provider_identity != selection.provider_identity {
                continue;
            }
            if selection.composition_mode == CompositionMode::Independent {
                replaceable_selections
                    .insert_if_absent(candidate.boundary, provider_identity.to_owned());
            } else if !local_adapters.contains(candidate.boundary) {
                let machine_identity = module
                    .identities
                    .text(candidate.candidate_identity)
                    .unwrap_or_default()
                    .to_owned();
                local_adapters.insert(
                    candidate.boundary,
                    (
                        provider_identity.to_owned(),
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
    implementations.sort_unstable_by_key(|row| (row.boundary, row.machine));
    implementations.dedup_by_key(|row| (row.boundary, row.machine));

    let analyses = terminal_semantics::synchronous_calls::call_analyses(module).map_err(|err| {
        vec![
            Diagnostic::error(format!(
                "cannot analyze outgoing operations for `{entry_identity}`: {err}"
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
        ]
    })?;
    let graph = analyses
        .calls()
        .with_boundary_calls(
            implementations
                .iter()
                .map(|row| (row.boundary, row.machine)),
        )
        .map_err(|err| {
            vec![
                Diagnostic::error(format!(
                    "cannot build call graph for `{entry_identity}`: {err}"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;
    let scalar_roots = graph
        .scalar_evaluation_roots(&[entry_machine_id], Some(target.target_name()))
        .map_err(|err| {
            vec![
                Diagnostic::error(format!(
                    "cannot determine scalar evaluation roots for `{entry_identity}`: {err}"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;

    let mut roots = vec![entry_machine_id];
    let mut scalar_boundaries: Vec<BoundaryMachineId> = Vec::new();
    for root in scalar_roots {
        match root {
            semantic_vocabulary::TargetMachineCallable::Machine(machine) => roots.push(machine),
            semantic_vocabulary::TargetMachineCallable::Boundary(boundary) => {
                scalar_boundaries.push(boundary);
                if let Some(row) = implementations.iter().find(|row| row.boundary == boundary) {
                    roots.push(row.machine);
                }
            }
        }
    }
    roots.sort_unstable();
    roots.dedup();

    let values = analyses
        .bound_callable_values(&implementations)
        .map_err(|err| {
            vec![
                Diagnostic::error(format!(
                    "cannot resolve callable values for `{entry_identity}`: {err}"
                ))
                .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
            ]
        })?;
    let reached = reachable_callable_invocations(&values, roots).map_err(|err| {
        vec![
            Diagnostic::error(format!(
                "cannot compute reachable invocations for `{entry_identity}`: {err}"
            ))
            .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
        ]
    })?;

    let mut operations: BoundaryTable<OutgoingBoundaryOperation> =
        BoundaryTable::new(boundary_capacity);
    let mut all_services: BTreeSet<String> = BTreeSet::new();
    let mut assumptions: BTreeSet<OutgoingOperationAssumption> = BTreeSet::new();
    let mut gaps: BTreeSet<CoverageGap> = BTreeSet::new();

    let mut classify_boundary = |caller: &str, boundary_id: BoundaryMachineId| {
        let Some(boundary) = module.boundary_machine(boundary_id) else {
            gaps.insert(CoverageGap {
                caller: caller.to_owned(),
                target: format!("boundary:{}", boundary_id.get()),
                reason: "reached boundary invocation has no declaration in Terminal Psi".to_owned(),
            });
            return;
        };
        let boundary_identity = module
            .identities
            .text(boundary.identity)
            .unwrap_or_default()
            .to_owned();

        let imported = plan_rows_by_boundary
            .get(boundary_id)
            .and_then(|(plan, _)| {
                let digest = plan.identity_digest();
                proposal
                    .component_imports()
                    .iter()
                    .find(|import| import.plan() == digest)
                    .map(|import| (plan, import))
            });

        let (binding, op_services) = if let Some((plan, import)) = imported {
            let mut ceiling = collect_replacement_ceiling(module, boundary, &boundary_identity);
            let verified = import.component();
            let verified_module = verified.module();
            for service_id in &verified_module.interfaces.root_service_reach.concrete {
                if let Some(names) = service_name_with_parents(verified_module, *service_id) {
                    ceiling.extend(names);
                }
            }
            for dependency in &verified_module
                .interfaces
                .root_service_reach
                .installation_dependencies
            {
                for service_id in &dependency.upper_bound {
                    if let Some(names) = service_name_with_parents(verified_module, *service_id) {
                        ceiling.extend(names);
                    }
                }
            }
            let ceiling_vec: Vec<String> = ceiling.iter().cloned().collect();
            assumptions.insert(OutgoingOperationAssumption {
                subject: boundary_identity.clone(),
                detail: format!(
                    "replaceable provider `{}` bounded by replacement contract",
                    plan.provider_type
                ),
            });
            for assumption in verified.assumptions() {
                let mut hex = String::with_capacity(64);
                for byte in assumption {
                    use std::fmt::Write as _;
                    let _ = write!(hex, "{byte:02x}");
                }
                assumptions.insert(OutgoingOperationAssumption {
                    subject: boundary_identity.clone(),
                    detail: format!("verified component assumption {hex}"),
                });
            }
            (
                OutgoingOperationBinding::Replaceable {
                    provider: Some(plan.provider_type.clone()),
                    replacement_ceiling: ceiling_vec.clone(),
                },
                ceiling,
            )
        } else if let Some((provider, machine, _)) = local_adapters.get(boundary_id) {
            let mut services = BTreeSet::new();
            for service_id in &boundary.fixed_service_reach {
                collect_service_with_parents(module, *service_id, &mut services);
            }
            if let Some(owning) = boundary.owning_service {
                collect_service_with_parents(module, owning, &mut services);
            }
            (
                OutgoingOperationBinding::SelectedLocal {
                    provider: provider.clone(),
                    machine: machine.clone(),
                },
                services,
            )
        } else if let Some((_, row)) = plan_rows_by_boundary.get(boundary_id) {
            match &row.binding {
                ProviderBinding::CompilerIntrinsic { machine } => {
                    let services = collect_declared_boundary_services(module, boundary);
                    (
                        OutgoingOperationBinding::CompilerIntrinsic {
                            machine: machine.clone(),
                        },
                        services,
                    )
                }
                ProviderBinding::CheckedAdapter { .. } => {
                    let services = collect_declared_boundary_services(module, boundary);
                    gaps.insert(CoverageGap {
                        caller: caller.to_owned(),
                        target: boundary_identity.clone(),
                        reason:
                            "selected checked adapter body was not resolved in the checked module"
                                .to_owned(),
                    });
                    (OutgoingOperationBinding::Unresolved, services)
                }
                opaque => {
                    let (kind, detail) = describe_opaque_binding(opaque);
                    let services = collect_declared_boundary_services(module, boundary);
                    assumptions.insert(OutgoingOperationAssumption {
                        subject: boundary_identity.clone(),
                        detail: format!(
                            "relies on admitted boundary contract for opaque {kind} ({detail})"
                        ),
                    });
                    gaps.insert(CoverageGap {
                        caller: caller.to_owned(),
                        target: boundary_identity.clone(),
                        reason: format!(
                            "opaque {kind} ({detail}) cannot be verified beyond its admitted boundary contract"
                        ),
                    });
                    (
                        OutgoingOperationBinding::OpaqueExternal { kind, detail },
                        services,
                    )
                }
            }
        } else if let Some(provider_identity) = replaceable_selections.get(boundary_id) {
            let ceiling = collect_replacement_ceiling(module, boundary, &boundary_identity);
            let ceiling_vec: Vec<String> = ceiling.iter().cloned().collect();
            assumptions.insert(OutgoingOperationAssumption {
                subject: boundary_identity.clone(),
                detail: format!(
                    "replaceable provider `{provider_identity}` bounded by replacement contract"
                ),
            });
            (
                OutgoingOperationBinding::Replaceable {
                    provider: Some(provider_identity.clone()),
                    replacement_ceiling: ceiling_vec,
                },
                ceiling,
            )
        } else if let Some(native_binding) = native_bindings_by_boundary.get(boundary_id) {
            let (kind, detail) = describe_evaluated_native_binding(native_binding);
            let services = collect_declared_boundary_services(module, boundary);
            assumptions.insert(OutgoingOperationAssumption {
                subject: boundary_identity.clone(),
                detail: format!(
                    "relies on admitted boundary contract for opaque {kind} ({detail})"
                ),
            });
            gaps.insert(CoverageGap {
                caller: caller.to_owned(),
                target: boundary_identity.clone(),
                reason: format!(
                    "opaque {kind} ({detail}) cannot be verified beyond its admitted boundary contract"
                ),
            });
            (
                OutgoingOperationBinding::OpaqueExternal { kind, detail },
                services,
            )
        } else if boundary.service_reach_is_installation_bound {
            let ceiling = collect_replacement_ceiling(module, boundary, &boundary_identity);
            let ceiling_vec: Vec<String> = ceiling.iter().cloned().collect();
            assumptions.insert(OutgoingOperationAssumption {
                subject: boundary_identity.clone(),
                detail: "installation-bound replaceable requirement bounded by its published service ceiling"
                    .to_owned(),
            });
            (
                OutgoingOperationBinding::Replaceable {
                    provider: None,
                    replacement_ceiling: ceiling_vec,
                },
                ceiling,
            )
        } else {
            let services = collect_declared_boundary_services(module, boundary);
            gaps.insert(CoverageGap {
                caller: caller.to_owned(),
                target: boundary_identity.clone(),
                reason: "boundary operation has no selected provider in this checked deployment"
                    .to_owned(),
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
                services: op_services.into_iter().collect(),
            },
        );
    };

    for boundary_id in scalar_boundaries {
        classify_boundary(&entry_identity, boundary_id);
    }
    for invocation in &reached.invocations {
        if let Some(boundary_id) = invocation.invocation.boundary {
            let caller = machine_label(module, invocation.caller);
            classify_boundary(&caller, boundary_id);
        }
    }
    drop(classify_boundary);

    for invocation in &reached.invocations {
        let caller = machine_label(module, invocation.caller);
        match &invocation.target {
            ReachedCallableTarget::Declaration(_) => {}
            ReachedCallableTarget::Opaque => {
                if invocation.invocation.boundary.is_none() {
                    gaps.insert(CoverageGap {
                        caller,
                        target: format!("{:?}", invocation.invocation.site),
                        reason: "opaque invocation without an admitted boundary contract"
                            .to_owned(),
                    });
                }
            }
            ReachedCallableTarget::Callable(possibilities) => {
                for input in &possibilities.inputs {
                    gaps.insert(CoverageGap {
                        caller: caller.clone(),
                        target: format!("callable-input:{:?}", input.parameter),
                        reason: "callable value arrives from an unresolved formal parameter"
                            .to_owned(),
                    });
                }
                for ceiling in &possibilities.unresolved_ceilings {
                    gaps.insert(CoverageGap {
                        caller: caller.clone(),
                        target: format!("callable-contract:{}", ceiling.get()),
                        reason: "callable value is bounded only by an unresolved contract ceiling"
                            .to_owned(),
                    });
                }
            }
        }
    }

    let mut port_writes: BTreeSet<(String, u16, u8)> = BTreeSet::new();
    let mut register_accesses: BTreeSet<(String, String)> = BTreeSet::new();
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
                        port_writes.insert((service_name, *port, *value));
                    }
                    OperationKind::ActivateTaskRegister { service, .. } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.insert((
                            service_direct_name(module, *service),
                            "TaskRegisterActivate".to_owned(),
                        ));
                    }
                    OperationKind::ReloadSegmentDescriptors { service, kind, .. } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.insert((
                            service_direct_name(module, *service),
                            format!("SegmentReload({kind:?})"),
                        ));
                    }
                    OperationKind::ReadSegmentSelector { service, register } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.insert((
                            service_direct_name(module, *service),
                            format!("SegmentRead({register:?})"),
                        ));
                    }
                    OperationKind::ReadTaskRegister { service } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.insert((
                            service_direct_name(module, *service),
                            "TaskRegisterRead".to_owned(),
                        ));
                    }
                    OperationKind::GlobalDescriptorTable {
                        service, operation, ..
                    } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.insert((
                            service_direct_name(module, *service),
                            format!("GlobalDescriptorTable({operation:?})"),
                        ));
                    }
                    OperationKind::RegisterAccess {
                        service: Some(service),
                        event,
                    } => {
                        collect_service_with_parents(module, *service, &mut all_services);
                        register_accesses.insert((
                            service_direct_name(module, *service),
                            format!("{:?}", event.operation()),
                        ));
                    }
                    _ => {}
                }
                if let Ok(Some((_, atoms))) =
                    terminal_semantics::storage::native_borrows::required_authority(
                        module, operation,
                    )
                {
                    for atom in atoms {
                        all_services.insert(atom.name().to_owned());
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
                    register_accesses.insert((
                        service_direct_name(module, service),
                        format!("PrivilegeExit({kind:?})"),
                    ));
                }
            }
        }
    }

    let mut reached_machines: Vec<String> = reached
        .reached_machines
        .iter()
        .map(|&id| machine_label(module, id))
        .collect();
    reached_machines.sort();
    reached_machines.dedup();

    let coverage = if gaps.is_empty() {
        OutgoingCoverage::Complete
    } else {
        OutgoingCoverage::Incomplete(gaps.into_iter().collect())
    };

    Ok(CheckedEntryOutgoingOperations {
        target,
        entry_machine_id,
        entry_identity,
        reached_machines,
        operations: operations.into_values(),
        services: all_services.into_iter().collect(),
        port_writes: port_writes.into_iter().collect(),
        register_accesses: register_accesses.into_iter().collect(),
        assumptions: assumptions.into_iter().collect(),
        coverage,
    })
}

fn resolve_entry_machine(
    module: &TerminalModule,
    program: &compiler::NativeProgram,
    entry: CheckedEntry<'_>,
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
                Err(vec![Diagnostic::error(
                    "the checked Product's root entry machine is absent from its Terminal Psi module",
                ).with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid)])
            }
        }
        CheckedEntry::Machine(id) => {
            if module.machine(id).is_some() {
                Ok(id)
            } else {
                Err(vec![
                    Diagnostic::error(format!(
                        "checked Product has no machine with ID {}",
                        id.get()
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ])
            }
        }
        CheckedEntry::Named(name) => {
            let exact: Vec<MachineId> = module
                .machines
                .iter()
                .filter(|machine| machine_name_matches_exact(module, machine, name))
                .map(|machine| machine.id)
                .collect();
            if exact.len() == 1 {
                return Ok(exact[0]);
            }
            if exact.len() > 1 {
                return Err(vec![
                    Diagnostic::error(format!(
                        "entry name `{name}` matches multiple checked machines"
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]);
            }
            let suffix = format!("::{name}");
            let matched: Vec<MachineId> = module
                .machines
                .iter()
                .filter(|machine| machine_name_matches_suffix(module, machine, &suffix))
                .map(|machine| machine.id)
                .collect();
            match matched.as_slice() {
                [only] => Ok(*only),
                [] => Err(vec![
                    Diagnostic::error(format!("checked Product has no entry named `{name}`"))
                        .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]),
                _ => Err(vec![
                    Diagnostic::error(format!(
                        "entry name `{name}` is ambiguous across multiple checked machines"
                    ))
                    .with_refusal_kind(diagnostics::BuildRefusalKind::ProductPlanningInvalid),
                ]),
            }
        }
    }
}

fn machine_callable_name<'a>(
    module: &'a TerminalModule,
    machine: &TerminalMachine,
) -> Option<&'a str> {
    let decl = machine.contract.declaration.as_ref()?;
    module
        .identities
        .text(decl.callable)
        .or_else(|| module.identities.text(decl.semantic_declaration))
}

/// Extract the inner declaration path from canonical identities such as
/// `nominal(package-owner(...),path(main.omg::pure_health))` or
/// `named-callable(path(nominal\(...,path\(main.omg::pure_health\)\)),...)`.
fn extract_nominal_path(text: &str) -> Option<&str> {
    let trimmed = text.trim_matches('"');
    // Look for the last `,path(` or `,path\(` marker before its matching close paren.
    if let Some((_, rest)) = trimmed.rsplit_once(",path\\(") {
        return rest.split("\\)").next();
    }
    if let Some((_, rest)) = trimmed.rsplit_once(",path(") {
        return rest.split(')').next();
    }
    Some(trimmed)
}

fn machine_name_matches_exact(
    module: &TerminalModule,
    machine: &TerminalMachine,
    name: &str,
) -> bool {
    let Some(decl) = machine.contract.declaration.as_ref() else {
        return false;
    };
    let is_entry_state = module
        .identities
        .text(decl.state.identity())
        .and_then(extract_nominal_path)
        .is_some_and(|state| state == "entry" || state.ends_with("::entry"));
    let matches = |index| {
        module.identities.text(index).is_some_and(|text| {
            text == name
                || text.trim_matches('"') == name
                || extract_nominal_path(text) == Some(name)
        })
    };
    matches(decl.callable)
        || matches(decl.semantic_declaration)
        || (is_entry_state && matches(decl.machine.identity()))
}

fn machine_name_matches_suffix(
    module: &TerminalModule,
    machine: &TerminalMachine,
    suffix: &str,
) -> bool {
    let Some(decl) = machine.contract.declaration.as_ref() else {
        return false;
    };
    let is_entry_state = module
        .identities
        .text(decl.state.identity())
        .and_then(extract_nominal_path)
        .is_some_and(|state| state == "entry" || state.ends_with("::entry"));
    let entry_suffix = format!("{suffix}::entry");
    let matches_text = |text: &str| {
        let candidate = extract_nominal_path(text).unwrap_or(text.trim_matches('"'));
        candidate == &suffix[2..]
            || candidate.ends_with(suffix)
            || candidate.ends_with(&entry_suffix)
    };
    module
        .identities
        .text(decl.callable)
        .is_some_and(matches_text)
        || module
            .identities
            .text(decl.semantic_declaration)
            .is_some_and(matches_text)
        || (is_entry_state
            && module
                .identities
                .text(decl.machine.identity())
                .is_some_and(matches_text))
}

fn machine_label(module: &TerminalModule, id: MachineId) -> String {
    module
        .machine(id)
        .and_then(|machine| machine_callable_name(module, machine))
        .map(str::to_owned)
        .unwrap_or_else(|| format!("machine:{}", id.get()))
}

fn resolve_adapter_machine(
    module: &TerminalModule,
    boundary_id: BoundaryMachineId,
    provider_identity: &str,
    machine_identity: &str,
) -> Option<MachineId> {
    if let Some(candidate) = module.interfaces.provider_candidates.iter().find(|row| {
        row.boundary == boundary_id
            && module.identities.text(row.provider_identity) == Some(provider_identity)
            && (module.identities.text(row.candidate_identity) == Some(machine_identity)
                || module.identities.text(row.source_candidate_identity) == Some(machine_identity))
    }) {
        return Some(candidate.candidate);
    }
    module
        .machines
        .iter()
        .find(|machine| machine_name_matches_exact(module, machine, machine_identity))
        .map(|machine| machine.id)
}

fn collect_declared_boundary_services(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> BTreeSet<String> {
    let mut services = BTreeSet::new();
    for service_id in &boundary.fixed_service_reach {
        collect_service_with_parents(module, *service_id, &mut services);
    }
    for service_id in &boundary.published_service_ceiling {
        collect_service_with_parents(module, *service_id, &mut services);
    }
    if let Some(owning) = boundary.owning_service {
        collect_service_with_parents(module, owning, &mut services);
    }
    services
}

fn collect_replacement_ceiling(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    boundary_identity: &str,
) -> BTreeSet<String> {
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
    ceiling
}

fn service_direct_name(module: &TerminalModule, id: ServiceId) -> String {
    module
        .service(id)
        .and_then(|decl| module.identities.text(decl.identity))
        .map(str::to_owned)
        .unwrap_or_else(|| format!("service:{}", id.get()))
}

fn service_name_with_parents(module: &TerminalModule, id: ServiceId) -> Option<BTreeSet<String>> {
    let mut names = BTreeSet::new();
    collect_service_with_parents(module, id, &mut names);
    (!names.is_empty()).then_some(names)
}

fn collect_service_with_parents(
    module: &TerminalModule,
    id: ServiceId,
    out: &mut BTreeSet<String>,
) {
    let mut stack = vec![id];
    let mut visited = BTreeSet::new();
    while let Some(current) = stack.pop() {
        if !visited.insert(current) {
            continue;
        }
        if let Some(decl) = module.service(current) {
            if let Some(name) = module.identities.text(decl.identity) {
                out.insert(name.to_owned());
            }
            for &parent in &decl.parents {
                stack.push(parent);
            }
        }
    }
}

fn describe_evaluated_native_binding(binding: &EvaluatedNativeBinding) -> (String, String) {
    match binding {
        EvaluatedNativeBinding::Import(evaluated) => (
            "foreign import".to_owned(),
            format!("{:?}", evaluated.locator()),
        ),
        EvaluatedNativeBinding::Syscall(evaluated) => (
            "syscall".to_owned(),
            format!("number {}", evaluated.number()),
        ),
        EvaluatedNativeBinding::FunctionField(evaluated) => (
            "function field".to_owned(),
            format!("{:?}", evaluated.selector()),
        ),
    }
}

fn describe_opaque_binding(binding: &ProviderBinding) -> (String, String) {
    match binding {
        ProviderBinding::Import { evaluated } => (
            "foreign import".to_owned(),
            format!("{:?}", evaluated.locator()),
        ),
        ProviderBinding::Syscall { number } => ("syscall".to_owned(), format!("number {number}")),
        ProviderBinding::FunctionField { evaluated } => (
            "function field".to_owned(),
            format!("{:?}", evaluated.selector()),
        ),
        ProviderBinding::VtableSlot { index } => {
            ("vtable slot".to_owned(), format!("slot {index}"))
        }
        ProviderBinding::VtableField { table, field, .. } => {
            ("vtable field".to_owned(), format!("{table}::{field}"))
        }
        ProviderBinding::TableFunction { table, field, .. } => {
            ("table function".to_owned(), format!("{table}::{field}"))
        }
        ProviderBinding::CompilerIntrinsic { machine } => {
            ("compiler intrinsic".to_owned(), machine.clone())
        }
        ProviderBinding::CheckedAdapter { .. } => {
            ("checked adapter".to_owned(), "unresolved".to_owned())
        }
    }
}
