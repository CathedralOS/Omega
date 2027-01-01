// Component-provider binding, nested invocation staging, and return acknowledgement for `TerminalInstance`.

use super::BoundarySlots;
use build_model::accounting::EvaluationInvocationAccount;

use psi_provider_selections::AdmittedComponentProvider;
use psi_scalar_applications::AdmittedScalarApplications;
use semantic_vocabulary::{BoundaryMachineId, OperationId};
use terminal_work::ExecutionMeter;

use super::{ComponentOwnedReturn, TerminalImportBinding, TerminalInstance};
use crate::boundary::results::TerminalExecutionStatus;
use crate::embedding::program::TerminalProgram;
use crate::engine::calls::{ComponentCallScope, ComponentInputCustody};
use crate::{
    TerminalEffectRejection, TerminalImportAdapter, TerminalRuntimeSupplies, TerminalScalarValue,
    TerminalStructuralInputs,
};
use terminal_psi::BoundaryMachineDeclaration;

pub struct TerminalComponentBinding<'host, 'artifact> {
    selected: AdmittedComponentProvider,
    program: TerminalProgram<'artifact>,
    supplies: TerminalRuntimeSupplies,
    scalar_admission: Option<std::borrow::Cow<'artifact, AdmittedScalarApplications>>,
    required_imports: Vec<BoundaryMachineId>, // Sorted import closure demanded by `selected.candidate()`.
    bindings: BoundarySlots<TerminalImportBinding<'host>>, // Moved into the child instance while `pending` is active.
    storage_resolver: Option<std::rc::Rc<dyn crate::TerminalProviderStorageResolver + 'host>>,
    runtime_callable_dispatcher:
        Option<std::rc::Rc<dyn crate::TerminalRuntimeCallableDispatcher + 'host>>,
    components: ComponentBindings<'host, 'artifact>, // Nested component bindings; moved with `bindings` during a call.
    pending: Option<PendingComponent<'host, 'artifact>>, // At most one active invocation per component binding.
    synchronization_verified: bool, // Cleared whenever bindings or nested components change.
}

struct PendingComponent<'host, 'artifact> {
    caller: ComponentCallScope,
    operation: OperationId,
    arguments: Vec<TerminalScalarValue>,
    structural_operands: Vec<terminal_psi::StructuralArgument>,
    inputs: ComponentInputCustody,
    instance: Option<Box<TerminalInstance<'host, 'artifact>>>, // Taken when completed and moved into `completed`.
    completed: Option<ComponentOwnedReturn<'host, 'artifact>>,
}

pub(crate) type ComponentBindings<'host, 'artifact> =
    BoundarySlots<TerminalComponentBinding<'host, 'artifact>>;

impl<'host, 'artifact> TerminalComponentBinding<'host, 'artifact> {
    pub fn new(
        selected: AdmittedComponentProvider,
        program: TerminalProgram<'artifact>,
        supplies: TerminalRuntimeSupplies,
        scalar_admission: Option<std::borrow::Cow<'artifact, AdmittedScalarApplications>>,
    ) -> Result<Self, String> {
        let provider_identity =
            terminal_codec::TerminalExecutionIdentity::portable(selected.provider());
        if program.execution_identity() != &provider_identity
            || supplies.code_identity != provider_identity
            || program
                .program
                .resolve_entry(Some(&supplies))
                .map_err(|error| format!("component entry admission: {error:?}"))?
                != selected.candidate()
        {
            return Err("component binding names another artifact or callable entry".into());
        }
        // Refuse unsupported component code before the receiver can
        // perform guest work, including for a deferred installation.
        program
            .check_synchronization_rows(selected.candidate())
            .map_err(|error| format!("component synchronization admission: {error:?}"))?;
        let requirements = program
            .execution_requirements(crate::TerminalExecutionRequirementsRequest::installed(
                &supplies,
            ))
            .map_err(|error| format!("component closure admission: {error:?}"))?;
        if let Some(admission) = scalar_admission.as_deref() {
            program
                .admitted_scalar_inputs(admission, Some(&supplies))
                .map_err(|error| format!("component scalar admission: {error:?}"))?;
        }
        if !requirements.missing_providers.is_empty()
            || !requirements.external_completions.is_empty()
        {
            return Err(
                "component closure needs provider or per-instance external-completion authority"
                    .into(),
            );
        }
        Ok(Self {
            selected,
            program,
            supplies,
            scalar_admission,
            required_imports: requirements.imports,
            bindings: BoundarySlots::new(),
            storage_resolver: None,
            runtime_callable_dispatcher: None,
            components: BoundarySlots::new(),
            pending: None,
            synchronization_verified: false,
        })
    }

    pub fn program(&self) -> &TerminalProgram<'artifact> {
        &self.program
    }

    pub fn is_synchronization_verified(&self) -> bool {
        self.synchronization_verified
    }

    pub fn mark_synchronization_verified(&mut self) {
        self.synchronization_verified = true;
    }

    pub fn uses_local_storage(
        &self,
        boundary: BoundaryMachineId,
        resolver: &(impl crate::TerminalProviderStorageResolver + ?Sized),
    ) -> bool {
        self.storage_resolver
            .as_deref()
            .is_some_and(|installed| std::ptr::addr_eq(installed, resolver))
            && !self.supplies.supplies.contains_key(&boundary)
    }

    pub fn visit_synchronization_bindings(
        &self,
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
        if self.pending.is_some() || self.unbound_imports().next().is_some() {
            return None;
        }
        let entry = self.selected.candidate();
        super::classify_synchronization_rows(
            super::SynchronizationRowContext {
                program: &self.program,
                entry_machine: entry,
                required_imports: &self.required_imports,
                required_external_completions: &[],
                bindings: &self.bindings,
                components: &self.components,
                boundary_supply: |boundary| self.supplies.supplies.get(&boundary).copied(),
                external_bindings_contains: |_| false,
                admits_external_completion: |_| false,
            },
            super::AdapterBoundarySets {
                descriptors,
                numeric,
                timers,
                synchronous,
            },
            record,
        );
        Some(entry)
    }

    pub fn unbound_imports(&self) -> impl Iterator<Item = BoundaryMachineId> + '_ {
        self.required_imports.iter().copied().filter(|boundary| {
            !self.bindings.contains_key(boundary) && !self.components.contains_key(boundary)
        })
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

    pub fn bind_storage_resolver(
        &mut self,
        resolver: std::rc::Rc<impl crate::TerminalProviderStorageResolver + 'host>,
    ) -> Result<(), String> {
        if self.pending.is_some() || self.storage_resolver.is_some() {
            return Err("component provider storage resolver is active or already bound".into());
        }
        self.storage_resolver = Some(resolver);
        self.synchronization_verified = false;
        Ok(())
    }

    pub fn bind_runtime_callable_dispatcher(
        &mut self,
        dispatcher: std::rc::Rc<impl crate::TerminalRuntimeCallableDispatcher + 'host>,
    ) -> Result<(), String> {
        if self.pending.is_some() || self.runtime_callable_dispatcher.is_some() {
            return Err("component runtime callable dispatcher is active or already bound".into());
        }
        self.runtime_callable_dispatcher = Some(dispatcher);
        self.synchronization_verified = false;
        Ok(())
    }

    pub fn import(&self, boundary: BoundaryMachineId) -> Option<&BoundaryMachineDeclaration> {
        if !Self::contains_sorted_boundary_id(&self.required_imports, boundary) {
            return None;
        }
        self.program.program.boundary_machines().get(&boundary)
    }

    pub fn bind_import(
        &mut self,
        boundary: BoundaryMachineId,
        adapter: impl TerminalImportAdapter + 'host,
    ) -> Result<(), String> {
        let declaration = self
            .import(boundary)
            .ok_or("component slot is not demanded by this entry")?;
        if self.pending.is_some()
            || self.bindings.contains_key(&boundary)
            || self.components.contains_key(&boundary)
        {
            return Err("component import is active or already bound".into());
        }
        if !matches!(
            self.supplies.supplies.get(&boundary),
            None | Some(crate::boundary::effects::AdmittedBoundarySupply::HostImport)
        ) {
            return Err("a host adapter cannot replace a checked component provider".into());
        }
        let signature = crate::TerminalImportSignature::from(declaration);
        if adapter.implemented_signature() != signature {
            return Err("component adapter differs from the exact demanded signature".into());
        }
        self.bindings.insert(
            boundary,
            TerminalImportBinding {
                adapter: Box::new(adapter),
            },
        );
        self.synchronization_verified = false;
        Ok(())
    }

    pub fn bind_component(
        &mut self,
        binding: TerminalComponentBinding<'host, 'artifact>,
    ) -> Result<(), String> {
        let boundary = binding.selected.receiving_boundary();
        if self.pending.is_some()
            || !Self::contains_sorted_boundary_id(&self.required_imports, boundary)
            || self.bindings.contains_key(&boundary)
            || self.components.contains_key(&boundary)
            || binding.selected.receiver() != self.program.execution_identity()
            || self.supplies.supplies.get(&boundary) != Some(&binding.supply())
        {
            return Err("nested component differs from the exact unused receiving slot".into());
        }
        binding.require_ready()?;
        self.components.insert(boundary, binding);
        self.synchronization_verified = false;
        Ok(())
    }

    pub(crate) fn require_ready(&self) -> Result<(), String> {
        if self.pending.is_some() || self.unbound_imports().next().is_some() {
            let missing = self.unbound_imports().collect::<Vec<_>>();
            return Err(format!(
                "component is already active or has unbound imports: {missing:?}"
            ));
        }
        for component in self.components.values() {
            component.require_ready()?;
        }
        Ok(())
    }

    pub(crate) fn supply(&self) -> crate::boundary::effects::AdmittedBoundarySupply {
        crate::boundary::effects::AdmittedBoundarySupply::ComponentProvider {
            provider: self.selected.provider(),
            provider_boundary: self.selected.provider_boundary(),
            candidate: self.selected.candidate(),
        }
    }
    pub(crate) fn selected(&self) -> &AdmittedComponentProvider {
        &self.selected
    }
    pub(crate) fn provider_program(&self) -> &TerminalProgram<'artifact> {
        &self.program
    }
    pub(crate) const fn has_pending_invocation(&self) -> bool {
        self.pending.is_some()
    }

    pub(crate) fn pending_at(&self, operation: OperationId) -> bool {
        self.pending
            .as_ref()
            .is_some_and(|pending| pending.operation == operation)
    }

    pub(super) fn active_instance(
        &self,
        operation: OperationId,
    ) -> Option<&TerminalInstance<'host, 'artifact>> {
        self.pending
            .as_ref()
            .filter(|pending| pending.operation == operation)?
            .instance
            .as_deref()
    }

    pub(crate) fn prepare(
        &mut self,
        caller: ComponentCallScope,
        operation: OperationId,
        arguments: &[TerminalScalarValue],
        structural_operands: &[terminal_psi::StructuralArgument],
        inputs: ComponentInputCustody,
        account: Option<&EvaluationInvocationAccount>,
    ) -> Result<(), String> {
        self.require_ready()?;
        if caller.namespace.is_none()
            && structural_operands
                .iter()
                .any(|argument| argument.access != terminal_psi::StructuralAccess::Owned)
        {
            return Err("component lending requires its live caller activation".into());
        }
        let mut instance = self
            .program
            .instantiate(crate::TerminalInstantiation {
                float_evaluation: caller.float_evaluation,
                scalar_arguments: arguments,
                structural_inputs: TerminalStructuralInputs {
                    arguments: &inputs.values,
                    contents: &inputs.contents,
                    ..TerminalStructuralInputs::default()
                },
                installation: Some(&self.supplies),
                account,
                entry_results: None,
                scalar_application: None,
                scalar_admission: self.scalar_admission.as_deref(),
            })
            .map_err(|error| format!("component instance admission: {error:?}"))?;
        if instance.required_imports != self.required_imports {
            return Err("component invocation changed its preflighted import closure".into());
        }
        let execution = instance
            .execution
            .as_mut()
            .ok_or("new component lost its execution")?;
        // A selected guest returns to this live call. Public host entries have no caller loans.
        execution.entry_reference_backings = Some(Default::default());
        inputs
            .establish_lent_inputs(execution)
            .map_err(|error| format!("component lent input custody: {error:?}"))?;
        // Move bindings and nested components into the child instance for the
        // duration of this call; `acknowledge` moves them back when it finishes.
        instance.bindings = std::mem::take(&mut self.bindings);
        instance.storage_resolver = self.storage_resolver.clone();
        instance.runtime_callable_dispatcher = self.runtime_callable_dispatcher.clone();
        instance.components = std::mem::take(&mut self.components);
        self.pending = Some(PendingComponent {
            caller,
            operation,
            arguments: arguments.to_vec(),
            structural_operands: structural_operands.to_vec(),
            inputs,
            instance: Some(Box::new(instance)),
            completed: None,
        });
        Ok(())
    }

    pub(crate) fn invoke(
        &mut self,
        caller: ComponentCallScope,
        operation: OperationId,
        arguments: &[TerminalScalarValue],
        structural_operands: &[terminal_psi::StructuralArgument],
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<Option<TerminalExecutionStatus>, TerminalEffectRejection> {
        let pending = self
            .pending
            .as_mut()
            .ok_or_else(|| TerminalEffectRejection::new("component invocation was not prepared"))?;
        if pending.caller != caller
            || pending.operation != operation
            || pending.arguments != arguments
            || pending.structural_operands != structural_operands
            || pending.inputs.values.len() != structural_operands.len()
            || pending
                .inputs
                .source
                .as_ref()
                .is_some_and(|source| source.values.len() != structural_operands.len())
        {
            return Err(TerminalEffectRejection::new(
                "pending component invocation has another operation or input snapshot",
            ));
        }
        if pending.completed.is_some() {
            return Ok(None);
        }
        let instance = pending.instance.as_mut().ok_or_else(|| {
            TerminalEffectRejection::new("component invocation lost its live instance")
        })?;
        match instance
            .invoke_in_scope(meter, self.selected.invocation_scope())
            .map_err(|error| match error.sponsor_exhaustion() {
                Some(reason) => TerminalEffectRejection::sponsor_exhausted(format!(
                    "component invocation: {reason}"
                )),
                None => TerminalEffectRejection::new(format!("component invocation: {error:?}")),
            })? {
            TerminalExecutionStatus::Complete(_) => {
                let instance = *pending.instance.take().expect("borrowed above");
                match instance.into_component_return(&self.selected) {
                    Ok(completed) => pending.completed = Some(completed),
                    Err((instance, error)) => {
                        pending.instance = Some(Box::new(instance));
                        return Err(TerminalEffectRejection::new(format!(
                            "component return custody: {error:?}"
                        )));
                    }
                }
                Ok(None)
            }
            status @ TerminalExecutionStatus::SponsorExhausted(_)
            | status @ TerminalExecutionStatus::AwaitingEffect(_)
            | status @ TerminalExecutionStatus::HostComputationPending(_)
            | status @ TerminalExecutionStatus::Crashed(_)
            | status @ TerminalExecutionStatus::ExternalCompletion(_) => Ok(Some(status)),
        }
    }

    /// Discard the provider instance of a pending invocation, or on a
    /// later call consume its late completions. `None` when no
    /// provider instance is live.
    pub(crate) fn discard_pending(&mut self) -> Option<super::TerminalDiscardStatus> {
        let instance = self.pending.as_mut()?.instance.as_mut()?;
        Some(instance.discard())
    }

    pub(crate) fn completed(&self) -> Option<&ComponentOwnedReturn<'host, 'artifact>> {
        self.pending.as_ref()?.completed.as_ref()
    }

    pub(crate) fn acknowledge(&mut self) -> Vec<crate::TerminalEffect> {
        let pending = self
            .pending
            .take()
            .expect("completed invocation was authenticated");
        let completed = pending
            .completed
            .expect("completed return was authenticated");
        let (value, mut owner) = completed.acknowledge();
        drop(value);
        let effects = owner
            .execution
            .as_mut()
            .map_or_else(Vec::new, |execution| execution.effects.take());
        self.bindings = std::mem::take(&mut owner.bindings);
        self.components = std::mem::take(&mut owner.components);
        effects
    }
}
