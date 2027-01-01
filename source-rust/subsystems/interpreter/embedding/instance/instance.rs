// Host-facing execution handle for one guest activation of a `TerminalProgram`.
//
// `TerminalInstance` owns the full lifecycle of a single guest invocation:
// `TerminalProgram::instantiate` creates it with its resolved entry machine,
// required import closure, and a fresh `SimulatedProcessDomain` `Arc`; the host
// binds import adapters (`bind_import`), an optional provider storage resolver
// (`bind_storage_resolver`), component providers (`bind_component`), and
// external-completion admissions (`bind_external_completion`); `invoke` and
// `recheck_suspension` step the underlying `TerminalExecution` through
// `CertifiedStep` and `ImportDispatch` across work quanta and readiness parks;
// post-return callers inspect results and borrowed storage via
// `storage_observation`; and `close` or `discard` tears down the instance once
// every outstanding provider operation has settled.
//
// We store per-instance import and component bindings in `BoundarySlots`, a
// compact sorted `Vec<(BoundaryMachineId, T)>` that avoids per-entry BTree node
// allocations while keeping deterministic iteration and dense-offset + binary
// search lookup. Every binding mutation clears `checked_progress` so the next
// `invoke` re-verifies synchronization progress before running guest code.
//
// This module owns instance-level binding, progress gating, suspension
// matching, and teardown. Instruction execution and structural storage live in
// `crate::engine::execution::TerminalExecution`; host-side process, filesystem,
// and native-provider orchestration live in `host/host.rs`.
//
// Unit tests live in `exit_admission_tests.rs`, `storage_observation/tests.rs`,
// and the inline `boundary_slots_tests` module below.

pub(crate) mod component_binding;
pub(crate) mod component_return;

pub(crate) use component_binding::ComponentBindings;
pub use component_binding::TerminalComponentBinding;
pub(crate) use component_return::ComponentOwnedReturn;

mod certified;
pub use certified::CertifiedPsi;
pub(crate) use certified::CertifiedStep;

mod errors;
pub use errors::{TerminalBindingRejection, TerminalInstanceCloseError, TerminalInstanceError};
pub(crate) mod discard;
pub use discard::{TerminalDiscardStatus, TerminalOutstandingCustody};
#[path = "storage_observation/storage_observation.rs"]
pub(crate) mod storage_observation;
pub use storage_observation::{
    TerminalObservationRoot, TerminalStorageCursor, TerminalStorageObservationError,
    TerminalStorageObservationValue, TerminalStorageWalker,
};

use semantic_vocabulary::BoundaryMachineId;
use terminal_work::ExecutionMeter;

use crate::boundary::effects::results::TerminalEffectResult;
use crate::boundary::effects::{TerminalEffect, TerminalEffectHandler, TerminalEffectRejection};
use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::results::TerminalExecutionStatus;
use crate::boundary::values::TerminalScalarValue;
use crate::embedding::adapters::TerminalImportAdapter;
use crate::embedding::program::TerminalProgram;
use crate::engine::execution::TerminalExecution;

pub(crate) struct SimulatedProcessDomain;

pub struct TerminalProcessExitAdmission {
    program: terminal_psi::TerminalPsiIdentity,
    domain: std::sync::Arc<SimulatedProcessDomain>, // Pointer-compared via `Arc::ptr_eq` so grants cannot cross instances.
    demand: crate::engine::capabilities::TerminalExternalCompletionDemand,
}

impl TerminalProcessExitAdmission {
    pub fn admit_isolated_simulated_domain(
        instance: &TerminalInstance<'_, '_>,
        boundary: BoundaryMachineId,
    ) -> Result<Self, TerminalBindingRejection> {
        if instance.closed {
            return Err(TerminalBindingRejection::InstanceClosed);
        }
        let execution = instance
            .execution
            .as_ref()
            .ok_or(TerminalBindingRejection::InstanceClosed)?;
        if !execution.access_view_occurrences.is_empty()
            || execution
                .call_stack
                .values()
                .any(|frame| !frame.access_view_occurrences.is_empty())
        {
            return Err(TerminalBindingRejection::DomainDeathCrossingAdmissionMissing { boundary });
        }
        let demand = lookup_external_demand(&execution.external_demands, boundary)
            .ok_or(TerminalBindingRejection::NotRequiredImport { boundary })?;
        match demand.kind {
            semantic_vocabulary::ExternalCompletionKind::ProcessExit => {}
        }
        Ok(Self {
            program: instance.program.terminal_psi(),
            domain: std::sync::Arc::clone(&instance.process_domain),
            demand,
        })
    }

    pub(crate) fn answers(
        &self,
        program: terminal_psi::TerminalPsiIdentity,
        domain: Option<&std::sync::Arc<SimulatedProcessDomain>>,
        demand: crate::engine::capabilities::TerminalExternalCompletionDemand,
    ) -> bool {
        self.program == program
            && self.demand == demand
            && domain.is_some_and(|domain| std::sync::Arc::ptr_eq(domain, &self.domain))
    }
}

struct TerminalImportBinding<'host> {
    adapter: Box<dyn TerminalImportAdapter + 'host>,
}

pub struct TerminalInstance<'host, 'artifact> {
    // Program and entry identity
    program: TerminalProgram<'artifact>,
    entry: semantic_vocabulary::MachineId,
    process_domain: std::sync::Arc<SimulatedProcessDomain>, // Unique per instance; authenticates `ProcessExit` grants.

    // Active execution and host bindings
    execution: Option<TerminalExecution<'artifact>>, // `None` once closed or discarded.
    required_imports: Vec<BoundaryMachineId>,        // Sorted import slots demanded by `entry`.
    bindings: BoundarySlots<TerminalImportBinding<'host>>,
    storage_resolver: Option<std::rc::Rc<dyn crate::TerminalProviderStorageResolver + 'host>>,
    runtime_callable_dispatcher:
        Option<std::rc::Rc<dyn crate::TerminalRuntimeCallableDispatcher + 'host>>,
    components: ComponentBindings<'host, 'artifact>,

    // Lifecycle and progress bookkeeping
    checked_progress: Option<certified::CheckedProgress>, // Invalidated on every binding or storage-resolver change.
    invoked: bool, // True after the first `invoke` enters `CertifiedStep`.
    closed: bool,
    discard: Option<discard::DiscardCustody>, // Present while waiting for abandoned provider calls to settle.
}

struct SynchronizationRowContext<'a, B, E, C> {
    program: &'a TerminalProgram<'a>,
    entry_machine: semantic_vocabulary::MachineId,
    required_imports: &'a [BoundaryMachineId],
    required_external_completions:
        &'a [crate::engine::capabilities::TerminalExternalCompletionDemand],
    bindings: &'a BoundarySlots<TerminalImportBinding<'a>>,
    components: &'a component_binding::ComponentBindings<'a, 'a>,
    boundary_supply: B,
    external_bindings_contains: E,
    admits_external_completion: C,
}

#[derive(Clone, Copy)]
struct AdapterBoundarySets<'a> {
    descriptors: &'a [BoundaryMachineId],
    numeric: &'a [BoundaryMachineId],
    timers: &'a [BoundaryMachineId],
    synchronous: &'a [BoundaryMachineId],
}

fn classify_synchronization_rows<B, E, C>(
    context: SynchronizationRowContext<'_, B, E, C>,
    adapters: AdapterBoundarySets<'_>,
    mut record: impl FnMut(
        Option<&terminal_psi::TerminalMachine>,
        terminal_codec::SynchronizationRow,
        u8,
        Option<semantic_vocabulary::MachineId>,
    ),
) where
    B: Fn(BoundaryMachineId) -> Option<crate::boundary::effects::AdmittedBoundarySupply>,
    E: Fn(BoundaryMachineId) -> bool,
    C: Fn(crate::engine::capabilities::TerminalExternalCompletionDemand) -> bool,
{
    use crate::boundary::effects::AdmittedBoundarySupply as Supply;
    use terminal_codec::SynchronizationRow as Row;
    let SynchronizationRowContext {
        program,
        entry_machine,
        required_imports,
        required_external_completions,
        bindings,
        components,
        boundary_supply,
        external_bindings_contains,
        admits_external_completion,
    } = context;
    let AdapterBoundarySets {
        descriptors,
        numeric,
        timers,
        synchronous,
    } = adapters;

    let module = program.module();
    let entry = Some(terminal_psi::TargetMachineCallable::Machine(entry_machine));
    let caller = std::cell::LazyCell::new(|| module.caller_owned_transfers(entry_machine));
    terminal_codec::visit_synchronization_rows_at(module, entry, |owner, row| {
        let mut provider = None;
        let fact = match row {
            Row::Other(0) => 0,
            Row::Other(_) => 255,
            Row::AddressBorrow => 17,
            Row::MutabilityUpgrade => 16,
            Row::MayBlock => 1,
            Row::CallerTransfer => 14,
            Row::Atomic(_) => 9,
            Row::Fence(_) => 15,
            Row::CatalogCall => 10,
            Row::BoundaryCall(id) | Row::ProcessExit(id) => {
                let exit = matches!(row, Row::ProcessExit(_));
                let declaration = module.boundary_machine(id);
                let supply = boundary_supply(id);
                if !declaration.is_some_and(|decl| decl.published_synchronous_entries.is_empty()) {
                    if !exit
                        && let Some(Supply::CheckedProvider(machine)) = supply
                        && terminal_codec::checked_synchronous_providers(module, id)
                            .is_some_and(|bodies| bodies.contains(&machine))
                    {
                        provider = Some(machine);
                        2
                    } else {
                        254
                    }
                } else if module.activation_operation(id).is_some() {
                    if !exit
                        && supply.is_none()
                        && !bindings.contains_key(&id)
                        && !external_bindings_contains(id)
                        && !contains_sorted_boundary_id(required_imports, id)
                        && *caller
                    {
                        13
                    } else {
                        252
                    }
                } else if let Some(Supply::CheckedProvider(machine)) = supply {
                    provider = Some(machine);
                    if exit { 3 } else { 2 }
                } else if exit {
                    // The sealed primitive and the public requirement
                    // can have different IDs. Follow the terminator's
                    // own resolution and isolated-domain admission.
                    let callee = crate::engine::calls::boundary_calls::completion_callee(
                        &program.program,
                        supply,
                        id,
                    );
                    if matches!(callee, Ok(None))
                        && let Some(boundary) = row.exit_requirement(module)
                    {
                        let demand =
                            crate::engine::capabilities::TerminalExternalCompletionDemand {
                                boundary,
                                kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                            };
                        if admits_external_completion(demand) {
                            5
                        } else if matches!(supply, None | Some(Supply::ExternalCompletion))
                            && !external_bindings_contains(boundary)
                            && lookup_external_demand(required_external_completions, boundary)
                                .is_none()
                        {
                            // Unbound external completions remain legal only in dormant bodies.
                            253
                        } else {
                            252
                        }
                    } else {
                        252
                    }
                } else if supply == Some(Supply::HostImport) && bindings.contains_key(&id) {
                    match (
                        descriptors.contains(&id),
                        numeric.contains(&id),
                        timers.contains(&id),
                        synchronous.contains(&id),
                    ) {
                        (true, false, false, false) => 4,
                        (false, true, false, false) => 6,
                        (false, false, true, false) => 8,
                        (false, false, false, true) => 11,
                        _ => 252,
                    }
                } else if let Some(expected @ Supply::ComponentProvider { .. }) = supply
                    && !descriptors.contains(&id)
                    && !numeric.contains(&id)
                    && !timers.contains(&id)
                    && !synchronous.contains(&id)
                    && !bindings.contains_key(&id)
                    && !external_bindings_contains(id)
                    && components.get(&id).is_some_and(|component| {
                        component.is_synchronization_verified()
                            && component.require_ready().is_ok()
                            && component.selected().receiving_boundary() == id
                            && component.selected().receiver() == program.execution_identity()
                            && component.supply() == expected
                    })
                {
                    18
                } else if matches!(supply, None | Some(Supply::HostImport))
                    && !bindings.contains_key(&id)
                    && !components.contains_key(&id)
                    && !contains_sorted_boundary_id(required_imports, id)
                    && !descriptors.contains(&id)
                    && !numeric.contains(&id)
                    && !timers.contains(&id)
                    && !synchronous.contains(&id)
                    && !external_bindings_contains(id)
                {
                    // Placement calls are dispatched directly by the interpreter
                    // before provider resolution. Require the same selected plan.
                    let placement = declaration
                        .and_then(|boundary| boundary.declaration.as_ref())
                        .and_then(|callable| callable.execution.placement_operation());
                    let accessor = declaration
                        .is_some_and(|boundary| boundary.declaration.is_none())
                        && !program.program.has_provider(&id)
                        && terminal_semantics::static_reach::is_generated_accessor_boundary(
                            module, id,
                        );
                    if supply.is_none()
                        && (accessor
                            || placement.is_some_and(|operation| {
                                program
                                    .program
                                    .access_lifecycle_plans()
                                    .iter()
                                    .find(|plan| plan.boundary == id)
                                    .is_some_and(|plan| plan.operation == operation)
                            }))
                    {
                        12
                    } else {
                        // Unbound imports remain legal only in dormant bodies.
                        253
                    }
                } else {
                    // Keep conflicting origins and non-host supplies
                    // distinct from a bound but unreviewed host adapter.
                    match supply {
                        None => 247,
                        Some(Supply::HostImport) => 248,
                        Some(Supply::ExternalCompletion) => 249,
                        Some(Supply::ComponentProvider { .. } | Supply::DeferredComponent) => 250,
                        Some(Supply::CheckedProvider(_)) => 251,
                    }
                }
            }
        };
        record(owner, row, fact, provider);
    });
}

impl<'host, 'artifact> TerminalInstance<'host, 'artifact> {
    pub(crate) fn new(
        program: TerminalProgram<'artifact>,
        mut execution: TerminalExecution<'artifact>,
        required_imports: Vec<BoundaryMachineId>,
    ) -> Self {
        let process_domain = std::sync::Arc::new(SimulatedProcessDomain);
        execution.process_domain = Some(std::sync::Arc::clone(&process_domain));
        Self {
            program,
            entry: execution.current_machine,
            process_domain,
            execution: Some(execution),
            required_imports,
            bindings: BoundarySlots::new(),
            storage_resolver: None,
            runtime_callable_dispatcher: None,
            components: BoundarySlots::new(),
            checked_progress: None,
            invoked: false,
            closed: false,
            discard: None,
        }
    }

    pub fn selected_entry_machine(&self) -> semantic_vocabulary::MachineId {
        self.entry
    }

    pub fn program(&self) -> &TerminalProgram<'artifact> {
        &self.program
    }

    /// Preserve the exact boundary ID and whether this is a call or a completion.
    pub fn visit_synchronization_bindings(
        &self,
        cohort: Option<semantic_vocabulary::MachineId>,
        descriptors: &[BoundaryMachineId],
        numeric: &[BoundaryMachineId],
        timers: &[BoundaryMachineId],
        synchronous: &[BoundaryMachineId],
        record: impl FnMut(
            Option<&terminal_psi::TerminalMachine>,
            terminal_codec::SynchronizationRow,
            u8,
            Option<semantic_vocabulary::MachineId>,
        ),
    ) -> Option<semantic_vocabulary::MachineId> {
        let module = self.program.module();
        let execution = self.execution.as_ref()?;
        let entry = cohort
            .map(terminal_psi::TargetMachineCallable::Machine)
            .or(module.entry);
        if self.closed
            || self.invoked
            || entry != Some(terminal_psi::TargetMachineCallable::Machine(self.entry))
            || self.unbound_imports().next().is_some()
            || self.unbound_external_completions().next().is_some()
        {
            return None;
        }
        classify_synchronization_rows(
            SynchronizationRowContext {
                program: &self.program,
                entry_machine: self.entry,
                required_imports: &self.required_imports,
                required_external_completions: &execution.external_demands,
                bindings: &self.bindings,
                components: &self.components,
                boundary_supply: |boundary| execution.boundary_supplies.get(&boundary).copied(),
                external_bindings_contains: |boundary| {
                    execution.external_bindings.contains_key(&boundary)
                },
                admits_external_completion: |demand| execution.admits_external_completion(demand),
            },
            AdapterBoundarySets {
                descriptors,
                numeric,
                timers,
                synchronous,
            },
            record,
        );
        Some(self.entry)
    }

    pub(super) fn install_compiler_observations(
        &mut self,
        issued: Option<Box<crate::layout_target::IssuedLayoutTarget>>,
        calls: &[crate::TerminalCallObservation],
    ) -> Result<(), TerminalInterpretError> {
        if !calls.is_empty() && !self.required_imports.is_empty() {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "compiler call observation requires an invocation without host imports",
            ));
        }
        let execution =
            self.execution
                .as_mut()
                .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                    "compiler observations require an unopened invocation",
                ))?;
        execution.select_call_observations(calls)?;
        execution.issued_layout_target = issued;
        Ok(())
    }

    pub fn take_call_observations(&mut self) -> Vec<crate::ObservedTerminalCall> {
        self.execution
            .as_mut()
            .and_then(|execution| execution.call_observations.as_mut())
            .filter(|observations| observations.complete)
            .map(|observations| std::mem::take(&mut observations.records))
            .unwrap_or_default()
    }

    /// These operations execute before provider lookup. Check the same
    /// sealed declarations and contracts used by the interpreter. A name or
    /// a result shaped like a run is insufficient. The host must separately
    /// establish that this instance owns the storage resolver.
    pub fn is_sealed_storage_run(
        _module: &terminal_psi::TerminalModule,
        boundary: &terminal_psi::BoundaryMachineDeclaration,
    ) -> bool {
        use terminal_psi::CheckedBoundaryExecution;

        matches!(
            boundary
                .declaration
                .as_ref()
                .map(|callable| callable.execution),
            Some(
                CheckedBoundaryExecution::CoreResident(_)
                    | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                    | CheckedBoundaryExecution::CoreEach(_),
            )
        )
    }

    /// A sealed storage call must use this instance's actual resolver. No
    /// provider or competing supply may stand in for local interpreter work.
    pub fn uses_local_storage(
        &self,
        boundary: BoundaryMachineId,
        resolver: &(impl crate::TerminalProviderStorageResolver + ?Sized),
    ) -> bool {
        self.storage_resolver
            .as_deref()
            .is_some_and(|installed| std::ptr::addr_eq(installed, resolver))
            && self.execution.as_ref().is_some_and(|execution| {
                !execution.boundary_supplies.contains_key(&boundary)
                    && !execution.external_bindings.contains_key(&boundary)
            })
            && !self.program.program.has_provider(&boundary)
    }

    pub fn bind_storage_resolver(
        &mut self,
        resolver: std::rc::Rc<impl crate::TerminalProviderStorageResolver + 'host>,
    ) -> Result<(), String> {
        if self.invoked || self.closed || self.storage_resolver.is_some() {
            return Err("provider storage resolver is already frozen or instance is closed".into());
        }
        self.checked_progress = None;
        self.storage_resolver = Some(resolver);
        Ok(())
    }

    pub fn bind_runtime_callable_dispatcher(
        &mut self,
        dispatcher: std::rc::Rc<impl crate::TerminalRuntimeCallableDispatcher + 'host>,
    ) -> Result<(), String> {
        if self.invoked || self.closed || self.runtime_callable_dispatcher.is_some() {
            return Err(
                "runtime callable dispatcher is already frozen or instance is closed".into(),
            );
        }
        self.checked_progress = None;
        self.runtime_callable_dispatcher = Some(dispatcher);
        Ok(())
    }

    pub fn import(
        &self,
        slot: BoundaryMachineId,
    ) -> Option<&terminal_psi::BoundaryMachineDeclaration> {
        if self.closed || !contains_sorted_boundary_id(&self.required_imports, slot) {
            return None;
        }
        self.program.program.boundary_machines().get(&slot)
    }

    pub fn bind_import(
        &mut self,
        slot: BoundaryMachineId,
        adapter: impl TerminalImportAdapter + 'host,
    ) -> Result<(), TerminalBindingRejection> {
        if self.closed || self.discard.is_some() {
            return Err(TerminalBindingRejection::InstanceClosed);
        }
        if self
            .program
            .program
            .boundary_machines()
            .get(&slot)
            .is_some_and(|declaration| {
                matches!(
                    declaration.completion,
                    terminal_psi::BoundaryCompletion::External(_)
                )
            })
        {
            return Err(
                TerminalBindingRejection::ExternalCompletionRequiresDomainAdmission {
                    boundary: slot,
                },
            );
        }
        if self.execution.as_ref().is_some_and(|execution| {
            matches!(
                execution.boundary_supplies.get(&slot),
                Some(
                    crate::boundary::effects::AdmittedBoundarySupply::ComponentProvider { .. }
                        | crate::boundary::effects::AdmittedBoundarySupply::DeferredComponent
                )
            )
        }) {
            return Err(TerminalBindingRejection::ProviderRealized { boundary: slot });
        }
        let Some(declaration) = self.import(slot) else {
            return if self.execution.as_ref().is_some_and(|execution| {
            matches!(
                execution.boundary_supplies.get(&slot),
                Some(
                    crate::boundary::effects::AdmittedBoundarySupply::CheckedProvider(_)
                        | crate::boundary::effects::AdmittedBoundarySupply::ComponentProvider { .. }
                )
            )
        }) {
            Err(TerminalBindingRejection::ProviderRealized { boundary: slot })
        } else if self.program.program.boundary_machines().contains_key(&slot) {
            Err(TerminalBindingRejection::NotRequiredImport { boundary: slot })
        } else {
            Err(TerminalBindingRejection::UnknownImport { boundary: slot })
        };
        };
        if self.bindings.contains_key(&slot) {
            return Err(TerminalBindingRejection::DuplicateBinding { boundary: slot });
        }
        let signature = crate::embedding::adapters::TerminalImportSignature::from(declaration);
        if adapter.implemented_signature() != signature {
            return Err(TerminalBindingRejection::SignatureMismatch { boundary: slot });
        }
        if !adapter.serves_contained_execution() && self.program.is_contained() {
            return Err(TerminalBindingRejection::UncontainedAdapter { boundary: slot });
        }
        self.checked_progress = None;
        self.bindings.insert(
            slot,
            TerminalImportBinding {
                adapter: Box::new(adapter),
            },
        );
        Ok(())
    }

    pub fn bind_component(
        &mut self,
        binding: TerminalComponentBinding<'host, 'artifact>,
    ) -> Result<(), String> {
        let selected = binding.selected();
        let boundary = selected.receiving_boundary();
        if self.program.is_contained() {
            return Err("an untrusted guest cannot accept component bindings".into());
        }
        if self.closed
            || selected.receiver() != self.program.execution_identity()
            || !contains_sorted_boundary_id(&self.required_imports, boundary)
            || self.bindings.contains_key(&boundary)
            || self.components.contains_key(&boundary)
        {
            return Err(
                "component binding names another, inactive or already bound receiver slot".into(),
            );
        }
        let expected = crate::boundary::effects::AdmittedBoundarySupply::ComponentProvider {
            provider: selected.provider(),
            provider_boundary: selected.provider_boundary(),
            candidate: selected.candidate(),
        };
        let execution = self
            .execution
            .as_mut()
            .ok_or("component receiver is closed")?;
        let deferred = execution.boundary_supplies.get(&boundary)
            == Some(&crate::boundary::effects::AdmittedBoundarySupply::DeferredComponent);
        if self.invoked
            && (!deferred
                || !execution
                    .awaiting_effect
                    .as_ref()
                    .is_some_and(|pending| pending.park.is_some())
                || execution.failure.is_some())
        {
            return Err(
                "component installation requires its reserved slot and a checked readiness pause"
                    .into(),
            );
        }
        if !deferred && execution.boundary_supplies.get(&boundary) != Some(&expected) {
            return Err("component binding does not match the receiver's expected input".into());
        }
        binding.require_ready()?;
        execution.boundary_supplies.insert(boundary, expected);
        self.components.insert(boundary, binding);
        self.checked_progress = None;
        Ok(())
    }

    pub fn bind_external_completion(
        &mut self,
        boundary: BoundaryMachineId,
        admission: TerminalProcessExitAdmission,
    ) -> Result<(), TerminalBindingRejection> {
        if self.closed {
            return Err(TerminalBindingRejection::InstanceClosed);
        }
        let execution = self
            .execution
            .as_mut()
            .ok_or(TerminalBindingRejection::InstanceClosed)?;
        let demand = lookup_external_demand(&execution.external_demands, boundary)
            .ok_or(TerminalBindingRejection::NotRequiredImport { boundary })?;
        if !admission.answers(
            self.program.terminal_psi(),
            Some(&self.process_domain),
            demand,
        ) {
            return Err(TerminalBindingRejection::ExternalCompletionDomainMismatch { boundary });
        }
        if execution.external_bindings.contains_key(&boundary) {
            return Err(TerminalBindingRejection::DuplicateBinding { boundary });
        }
        self.checked_progress = None;
        execution.external_bindings.insert(boundary, admission);
        Ok(())
    }

    pub fn unbound_external_completions(
        &self,
    ) -> impl Iterator<Item = crate::engine::capabilities::TerminalExternalCompletionDemand> + '_
    {
        self.execution.iter().flat_map(|execution| {
            execution
                .external_demands
                .iter()
                .copied()
                .filter(|demand| !execution.admits_external_completion(*demand))
        })
    }

    pub fn external_completion(
        &self,
    ) -> Option<&crate::boundary::results::TerminalExternalCompletion> {
        self.execution
            .as_ref()
            .and_then(|execution| execution.external_completion.as_ref())
    }

    pub fn established_erased_fields(
        &self,
    ) -> &[crate::boundary::structural_inputs::TerminalEstablishedErasedField] {
        self.execution.as_ref().map_or(&[], |execution| {
            execution.established_erased_fields.as_slice()
        })
    }

    pub fn unbound_imports(&self) -> impl Iterator<Item = BoundaryMachineId> + '_ {
        let closed = self.closed;
        self.required_imports.iter().copied().filter(move |slot| {
            !closed && !self.bindings.contains_key(slot) && !self.components.contains_key(slot)
        })
    }

    /// Active calls, from the immediate caller out to the entry. A no-return
    /// call keeps its edge; cleanup has no authored call operation.
    pub fn caller_sites(
        &self,
    ) -> impl Iterator<Item = (semantic_vocabulary::MachineId, terminal_psi::CallSite)> + '_ {
        use crate::engine::execution::SuspendedCallResult;
        use terminal_psi::CallSite;

        self.execution.iter().flat_map(|frame| {
            frame.call_stack.callers().filter_map(|caller| {
                let site = match caller.result {
                    SuspendedCallResult::NoNormal { edge, .. }
                    | SuspendedCallResult::ExternalCompletion { edge, .. } => CallSite::Edge(edge),
                    SuspendedCallResult::OwnedCleanups { .. } => return None,
                    SuspendedCallResult::Scalar(_)
                    | SuspendedCallResult::Unit
                    | SuspendedCallResult::Structural { .. } => {
                        let index = caller.next_operation.checked_sub(1)?;
                        let operation = self
                            .program
                            .program
                            .machine_body(caller.current_machine)?
                            .operation_at_block_id(caller.current, index)?;
                        operation.declared_invocation()?;
                        CallSite::Operation(operation.id)
                    }
                };
                Some((caller.current_machine, site))
            })
        })
    }

    pub fn invoke(
        &mut self,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminalExecutionStatus, TerminalInstanceError> {
        self.invoke_in_scope(meter, psi_provider_selections::ProgressScope::Executable)
    }

    /// Poll the admitted provider only if this exact visit is still parked.
    /// A stale notification leaves both the instance and the meter alone.
    /// A matching notification does not itself mean the provider is ready.
    pub fn recheck_suspension(
        &mut self,
        suspension: &crate::TerminalSuspension,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<Option<TerminalExecutionStatus>, TerminalInstanceError> {
        if self.is_parked_at(suspension) {
            self.invoke(meter).map(Some)
        } else {
            Ok(None)
        }
    }

    fn is_parked_at(&self, suspension: &crate::TerminalSuspension) -> bool {
        // A component call forwards the child's wait. Follow only the
        // instruction actually stopped on; unrelated bindings cannot answer it.
        let mut current = self;
        loop {
            let Some(execution) = current.execution.as_ref() else {
                return false;
            };
            if current.closed || current.discard.is_some() || execution.failure.is_some() {
                return false;
            }
            if let Some(call) = execution.awaiting_effect.as_ref() {
                return call.park == Some(suspension.occurrence)
                    && call.site().is_ok_and(|site| *site == suspension.site);
            }
            let operation = execution
                .program
                .machine_body(execution.current_machine)
                .and_then(|body| {
                    body.operation_at_block_id(execution.current, execution.next_operation)
                });
            let Some(operation) = operation else {
                return false;
            };
            let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = &operation.kind else {
                return false;
            };
            let Some(child) = current
                .components
                .get(boundary)
                .and_then(|binding| binding.active_instance(operation.id))
            else {
                return false;
            };
            current = child;
        }
    }

    pub fn observe_private_entry_ram(&self) -> Result<Vec<(u32, Vec<u8>)>, TerminalInstanceError> {
        self.execution
            .as_ref()
            .ok_or(TerminalInstanceError::Closed)?
            .observe_private_entry_ram()
            .map_err(TerminalInstanceError::Execution)
    }

    pub fn bind_provider_storage(
        &mut self,
        input: crate::TerminalProviderStorageInput,
    ) -> Result<(), crate::TerminalProviderStorageRejection> {
        match self.execution.as_mut() {
            Some(execution) => {
                execution.bind_provider_storage(input)?;
                self.checked_progress = None;
                Ok(())
            }
            None => Err(crate::TerminalProviderStorageRejection {
                input,
                reason: "provider storage cannot bind a closed instance".into(),
            }),
        }
    }

    pub fn take_returned_provider_storage(
        &mut self,
        path: &[terminal_psi::StructuralPathSegment],
    ) -> Result<crate::TerminalReturnedProviderStorage, String> {
        self.execution
            .as_mut()
            .ok_or("provider storage cannot return from a closed instance")?
            .take_returned_provider_storage(path)
    }

    pub fn active_component_invocation_count(&self) -> usize {
        self.components
            .values()
            .filter(|binding| binding.has_pending_invocation())
            .count()
    }

    /// Stop collecting subsequent effect history on this instance. Already
    /// recorded events remain visible. Handler dispatch is unaffected.
    pub fn stop_recording_effects(&mut self) {
        if let Some(execution) = &mut self.execution {
            execution.effects.stop();
        }
    }

    pub fn effects(&self) -> &[TerminalEffect] {
        self.execution
            .as_ref()
            .map(|execution| execution.effects())
            .unwrap_or(&[])
    }

    pub fn result(&self) -> Option<&crate::boundary::results::TerminalExecutionResult> {
        self.execution
            .as_ref()
            .and_then(|execution| execution.result())
    }

    pub fn processor_state(&self) -> Option<&crate::TerminalProcessorStateEnvironment> {
        self.execution
            .as_ref()
            .and_then(|execution| execution.processor_state())
    }

    pub fn x86_flags(&self) -> Option<crate::TerminalX86FlagsEnvironment> {
        self.execution
            .as_ref()
            .and_then(|execution| execution.x86_flags())
    }

    pub fn observed_entry_result(
        &self,
        machine: semantic_vocabulary::MachineId,
        result: semantic_vocabulary::ValueId,
    ) -> Result<crate::TerminalScalarValue, TerminalInstanceError> {
        self.execution
            .as_ref()
            .ok_or(TerminalInstanceError::Closed)?
            .observed_entry_result(machine, result)
            .map_err(TerminalInstanceError::Execution)
    }

    pub fn is_finished(&self) -> bool {
        !self
            .execution
            .as_ref()
            .is_some_and(|execution| !execution.is_finished())
    }

    pub fn is_closed(&self) -> bool {
        self.closed
    }

    /// Close a settled instance. A discarded instance closes once every
    /// outstanding provider operation has settled; until then it is `Busy`
    /// and keeps custody of the operation and the storage it holds.
    pub fn close(&mut self) -> Result<(), TerminalInstanceCloseError> {
        if self.closed {
            return Ok(());
        }
        if self.discard.is_some() {
            if self.discard() != TerminalDiscardStatus::Settled {
                return Err(TerminalInstanceCloseError::Busy);
            }
            self.discard = None;
        } else if self.invoked
            && self
                .execution
                .as_ref()
                .is_some_and(|execution| !execution.is_finished())
        {
            return Err(TerminalInstanceCloseError::Busy);
        }
        self.execution = None;
        self.bindings.clear();
        self.components.clear();
        self.closed = true;
        Ok(())
    }
}

struct ImportDispatch<'a, 'host> {
    bindings: &'a mut BoundarySlots<TerminalImportBinding<'host>>,
    storage_resolver: Option<&'a (dyn crate::TerminalProviderStorageResolver + 'host)>,
    runtime_callable_dispatcher: Option<&'a (dyn crate::TerminalRuntimeCallableDispatcher + 'host)>,
}

impl<'a, 'host> ImportDispatch<'a, 'host> {
    fn adapter_at(
        &mut self,
        boundary: BoundaryMachineId,
    ) -> Result<&mut (dyn TerminalImportAdapter + 'host), TerminalEffectRejection> {
        Ok(&mut *self
            .bindings
            .get_mut(&boundary)
            .ok_or_else(|| {
                TerminalEffectRejection::new("boundary call reached an unbound import slot")
            })?
            .adapter)
    }

    fn adapter_for(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<&mut (dyn TerminalImportAdapter + 'host), TerminalEffectRejection> {
        match effect {
            TerminalEffect::BoundaryCall { site, .. } => self.adapter_at(site.boundary),
            TerminalEffect::ComponentCall { .. } => Err(TerminalEffectRejection::new(
                "a component completion receipt is not a host effect request",
            )),
            TerminalEffect::MemoryFence { .. } => Err(TerminalEffectRejection::new(
                "completed ordering observations are not host effect requests",
            )),
            TerminalEffect::PortWrite { .. } => Err(TerminalEffectRejection::new(
                "port output requires an admitted target-environment provider",
            )),
        }
    }
}

impl TerminalEffectHandler for ImportDispatch<'_, '_> {
    fn resolve_provider_storage(
        &mut self,
        request: &crate::TerminalProviderStorageRequest,
    ) -> Result<Option<crate::TerminalProviderStorageSupply>, TerminalEffectRejection> {
        if let Some(resolver) = self.storage_resolver {
            resolver.resolve(request)
        } else {
            Ok(None)
        }
    }

    fn admits_runtime_callable(
        &self,
        contract: semantic_vocabulary::CallableContractId,
        descriptor: semantic_vocabulary::MachineDescriptorId,
    ) -> bool {
        self.runtime_callable_dispatcher
            .is_some_and(|dispatcher| dispatcher.admits_runtime_callable(contract, descriptor))
    }

    fn invoke_runtime_callable(
        &mut self,
        contract: semantic_vocabulary::CallableContractId,
        descriptor: semantic_vocabulary::MachineDescriptorId,
        arguments: &[TerminalScalarValue],
        byte_slices: &mut [crate::RuntimeCallableByteSliceArgument],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let Some(dispatcher) = self.runtime_callable_dispatcher else {
            return Err(TerminalEffectRejection::new(
                "no runtime provider callable dispatcher is bound",
            ));
        };
        dispatcher.invoke_runtime_callable(contract, descriptor, arguments, byte_slices)
    }
    fn poll_host_computation(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<bool, TerminalEffectRejection> {
        self.adapter_for(effect)?.poll_host_computation(effect)
    }

    fn poll_effect_readiness(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<bool, TerminalEffectRejection> {
        self.adapter_for(effect)?.poll_effect_readiness(effect)
    }

    fn request_effect_cancellation(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<crate::TerminalAbandonedEffect, TerminalEffectRejection> {
        self.adapter_for(effect)?
            .request_effect_cancellation(effect)
    }

    fn settle_abandoned_effect(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<crate::TerminalAbandonedEffect, TerminalEffectRejection> {
        self.adapter_for(effect)?.settle_abandoned_effect(effect)
    }

    fn accepts_reference_results(&self, boundary: BoundaryMachineId) -> bool {
        self.bindings
            .get(&boundary)
            .is_some_and(|binding| binding.adapter.accepts_reference_results(boundary))
    }

    fn storage_requirements(
        &self,
        boundary: BoundaryMachineId,
        scalar_arguments: &[TerminalScalarValue],
    ) -> crate::TerminalCallStorageRequirements<'_> {
        self.bindings.get(&boundary).map_or_else(
            crate::TerminalCallStorageRequirements::default,
            |binding| {
                binding
                    .adapter
                    .storage_requirements(boundary, scalar_arguments)
            },
        )
    }

    fn prepare_original_storage(
        &mut self,
        boundary: BoundaryMachineId,
        requests: &[crate::boundary::effects::original_storage::TerminalOriginalStorageRequest],
    ) -> Result<
        crate::boundary::effects::original_storage::TerminalOriginalScalarBackings,
        TerminalEffectRejection,
    > {
        self.bindings
            .get_mut(&boundary)
            .ok_or_else(|| TerminalEffectRejection::new("original storage names no bound import"))?
            .adapter
            .prepare_original_storage(boundary, requests)
    }
    fn uses_wasm_guest_memory(&self, boundary: BoundaryMachineId) -> bool {
        self.bindings
            .get(&boundary)
            .is_some_and(|binding| binding.adapter.uses_wasm_guest_memory(boundary))
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: crate::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        self.adapter_for(effect)?.handle_effect(effect, memory)
    }
}

// Bounds-check endpoints and try a dense offset probe before binary search.
fn contains_sorted_boundary_id(ids: &[BoundaryMachineId], target: BoundaryMachineId) -> bool {
    let Some(&first) = ids.first() else {
        return false;
    };
    if target < first {
        return false;
    }
    if target == first {
        return true;
    }
    let last_index = ids.len() - 1;
    if last_index == 0 {
        return false;
    }
    let last = ids[last_index];
    if target > last {
        return false;
    }
    if target == last {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    if let Ok(offset) = usize::try_from(target.get() - first.get())
        && ids.get(offset) == Some(&target)
    {
        return true;
    }
    ids[1..last_index].binary_search(&target).is_ok()
}

fn lookup_external_demand(
    demands: &[crate::engine::capabilities::TerminalExternalCompletionDemand],
    boundary: BoundaryMachineId,
) -> Option<crate::engine::capabilities::TerminalExternalCompletionDemand> {
    let first = demands.first()?;
    if boundary < first.boundary {
        return None;
    }
    if boundary == first.boundary {
        return Some(*first);
    }
    let last_index = demands.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &demands[last_index];
    if boundary > last.boundary {
        return None;
    }
    if boundary == last.boundary {
        return Some(*last);
    }
    if last_index <= 1 {
        return None;
    }
    if let Ok(offset) = usize::try_from(boundary.get() - first.boundary.get())
        && let Some(candidate) = demands.get(offset)
        && candidate.boundary == boundary
    {
        return Some(*candidate);
    }
    demands[1..last_index]
        .binary_search_by_key(&boundary, |demand| demand.boundary)
        .ok()
        .map(|offset| demands[offset + 1])
}

/// Compact sorted slot table keyed by `BoundaryMachineId`.
///
/// An instance binds only the boundary imports required by its module, so a
/// small sorted vector avoids per-entry BTree node allocations while
/// preserving exact slot lookup and deterministic iteration.
pub(crate) struct BoundarySlots<T>(Vec<(BoundaryMachineId, T)>);

impl<T> Default for BoundarySlots<T> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<T> BoundarySlots<T> {
    pub(crate) const fn new() -> Self {
        Self(Vec::new())
    }

    fn position(&self, key: &BoundaryMachineId) -> Option<usize> {
        let first = self.0.first()?;
        if *key < first.0 {
            return None;
        }
        if *key == first.0 {
            return Some(0);
        }
        let last_index = self.0.len() - 1;
        if last_index == 0 {
            return None;
        }
        let last = &self.0[last_index];
        if *key > last.0 {
            return None;
        }
        if *key == last.0 {
            return Some(last_index);
        }
        if last_index <= 1 {
            return None;
        }
        if let Ok(offset) = usize::try_from(key.get() - first.0.get())
            && let Some((candidate, _)) = self.0.get(offset)
            && candidate == key
        {
            return Some(offset);
        }
        self.0[1..last_index]
            .binary_search_by_key(key, |(id, _)| *id)
            .ok()
            .map(|offset| offset + 1)
    }

    pub(crate) fn contains_key(&self, key: &BoundaryMachineId) -> bool {
        self.position(key).is_some()
    }

    pub(crate) fn get(&self, key: &BoundaryMachineId) -> Option<&T> {
        self.position(key).map(|index| &self.0[index].1)
    }

    pub(crate) fn get_mut(&mut self, key: &BoundaryMachineId) -> Option<&mut T> {
        self.position(key).map(|index| &mut self.0[index].1)
    }

    pub(crate) fn insert(&mut self, key: BoundaryMachineId, value: T) -> Option<T> {
        if let Some((last_key, last_value)) = self.0.last_mut() {
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => {
                    self.0.push((key, value));
                    return None;
                }
                std::cmp::Ordering::Equal => {
                    return Some(std::mem::replace(last_value, value));
                }
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.0.push((key, value));
            return None;
        }
        let last_index = self.0.len() - 1;
        if last_index == 0 {
            self.0.push((key, value));
            self.0.rotate_right(1);
            return None;
        }
        match self.0[0].0.cmp(&key) {
            std::cmp::Ordering::Equal => {
                return Some(std::mem::replace(&mut self.0[0].1, value));
            }
            std::cmp::Ordering::Greater => {
                self.0.push((key, value));
                self.0.rotate_right(1);
                return None;
            }
            std::cmp::Ordering::Less => {}
        }
        if last_index <= 1 {
            self.0.push((key, value));
            self.0[1..].rotate_right(1);
            return None;
        }
        match self.0[1..last_index].binary_search_by_key(&key, |(id, _)| *id) {
            Ok(offset) => Some(std::mem::replace(&mut self.0[offset + 1].1, value)),
            Err(offset) => {
                let insert_at = offset + 1;
                self.0.push((key, value));
                self.0[insert_at..].rotate_right(1);
                None
            }
        }
    }

    pub(crate) fn values(&self) -> impl Iterator<Item = &T> {
        self.0.iter().map(|(_, value)| value)
    }

    pub(crate) fn values_mut(&mut self) -> impl Iterator<Item = &mut T> {
        self.0.iter_mut().map(|(_, value)| value)
    }

    pub(crate) fn clear(&mut self) {
        self.0.clear();
    }
}

#[cfg(test)]
mod exit_admission_tests;

#[cfg(test)]
mod boundary_slots_tests {
    use super::*;

    fn boundary(id: u64) -> BoundaryMachineId {
        BoundaryMachineId::new(id).unwrap()
    }

    #[test]
    fn storage_admission_requires_the_installed_resolver() {
        use crate::engine::calls::frames::tests::{empty_program, publish_fixture};

        struct Resolver;
        impl crate::TerminalProviderStorageResolver for Resolver {
            fn resolve(
                &self,
                _: &crate::TerminalProviderStorageRequest,
            ) -> Result<Option<crate::TerminalProviderStorageSupply>, TerminalEffectRejection>
            {
                panic!("admission must not call a storage resolver")
            }
        }

        let mut fixture = empty_program();
        let program = publish_fixture(std::sync::Arc::get_mut(&mut fixture).unwrap());
        let mut instance = program
            .instantiate(crate::TerminalInstantiation {
                float_evaluation: Default::default(),
                scalar_arguments: &[],
                structural_inputs: Default::default(),
                installation: None,
                account: None,
                entry_results: None,
                scalar_application: None,
                scalar_admission: None,
            })
            .unwrap();
        let installed = std::rc::Rc::new(Resolver);
        let other = std::rc::Rc::new(Resolver);
        assert!(!instance.uses_local_storage(boundary(1), installed.as_ref()));
        instance.bind_storage_resolver(installed.clone()).unwrap();
        assert!(instance.uses_local_storage(boundary(1), installed.as_ref()));
        assert!(!instance.uses_local_storage(boundary(1), other.as_ref()));
        assert!(instance.bind_storage_resolver(other).is_err());
    }

    #[test]
    fn boundary_slots_lookup_handles_empty_dense_sparse_and_bounds() {
        let mut slots = BoundarySlots::new();
        assert!(!slots.contains_key(&boundary(1)));
        assert_eq!(slots.get(&boundary(1)), None);

        assert_eq!(slots.insert(boundary(2), "two"), None);
        assert_eq!(slots.insert(boundary(3), "three"), None);
        assert_eq!(slots.insert(boundary(4), "four"), None);
        assert_eq!(slots.insert(boundary(9), "nine"), None);
        assert_eq!(slots.insert(boundary(3), "three-updated"), Some("three"));

        assert_eq!(slots.get(&boundary(1)), None);
        assert_eq!(slots.get(&boundary(2)), Some(&"two"));
        assert_eq!(slots.get(&boundary(3)), Some(&"three-updated"));
        assert_eq!(slots.get(&boundary(4)), Some(&"four"));
        assert_eq!(slots.get(&boundary(6)), None);
        assert_eq!(slots.get(&boundary(9)), Some(&"nine"));
        assert_eq!(slots.get(&boundary(10)), None);

        *slots.get_mut(&boundary(4)).unwrap() = "four-mut";
        assert_eq!(slots.get(&boundary(4)), Some(&"four-mut"));

        let ids = [boundary(2), boundary(3), boundary(4), boundary(9)];
        assert!(!contains_sorted_boundary_id(&[], boundary(2)));
        assert!(!contains_sorted_boundary_id(&ids, boundary(1)));
        assert!(contains_sorted_boundary_id(&ids, boundary(2)));
        assert!(contains_sorted_boundary_id(&ids, boundary(3)));
        assert!(!contains_sorted_boundary_id(&ids, boundary(7)));
        assert!(contains_sorted_boundary_id(&ids, boundary(9)));
        assert!(!contains_sorted_boundary_id(&ids, boundary(10)));
    }
}
