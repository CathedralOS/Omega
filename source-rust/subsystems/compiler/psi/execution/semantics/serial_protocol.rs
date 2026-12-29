// Verifies closed, single-participant protocol properties (caller-owned
// activation transfers and provably immediate waits) directly from a checked
// `TerminalModule`.
use crate::{
    CheckedBoundaryExecution, Operation, OperationKind, OperationResult, StructuralAccess,
    TargetMachineCallable, TerminalActivationOrigin, TerminalModule, TerminalSuspensionCallTarget,
};
use language_core::sealed_intrinsics::ActivationOperation;
use semantic_vocabulary::{BoundaryMachineId, IntegerValue, MachineId, PlaceId, ValueId};

impl TerminalModule {
    pub fn activation_operation(&self, boundary: BoundaryMachineId) -> Option<ActivationOperation> {
        let declaration = self.boundary_machine(boundary)?;
        if !declaration.published_synchronous_entries.is_empty() {
            return None;
        }
        if let CheckedBoundaryExecution::OwnedActivation(action) =
            declaration.declaration.as_ref()?.execution
        {
            Some(action)
        } else {
            None
        }
    }

    fn selected_local_provider_body(&self, boundary: BoundaryMachineId) -> Option<MachineId> {
        let declaration = self.boundary_machine(boundary)?;
        if !declaration.published_synchronous_entries.is_empty()
            || self.interfaces.provider_selections.is_empty()
            || !declaration
                .declaration
                .as_ref()
                .is_some_and(|checked| checked.execution == CheckedBoundaryExecution::Provider)
            || self
                .interfaces
                .external_providers
                .iter()
                .any(|external| external.requirement_identity == declaration.identity)
        {
            return None;
        }
        let service_id = declaration.owning_service?;
        let service_identity = self
            .interfaces
            .services
            .iter()
            .find(|service| service.id == service_id)?
            .identity;
        let service_text = self.identities.text(service_identity)?;
        let mut chosen = None;
        for choice in &self.interfaces.provider_selections {
            let Ok(schema) =
                self.service_schema(choice.schema_declaration, choice.schema_application)
            else {
                continue;
            };
            let covers_service = self.identities.text(choice.schema_application)
                == Some(service_text)
                || schema.surface.receiver_applications.iter().any(|app| {
                    schema.surface.identity_text(app.application) == service_text
                        || schema.surface.identity_text(app.trait_name) == service_text
                });
            if !covers_service {
                continue;
            }
            let key = (choice.provider_identity, choice.provider_declaration);
            match chosen {
                Some(previous) if previous != key => return None,
                _ => chosen = Some(key),
            }
        }
        let (provider_identity, provider_declaration) = chosen?;
        let mut candidates = self
            .interfaces
            .provider_candidates
            .iter()
            .filter(|row| {
                row.boundary == declaration.id
                    && row.provider_identity == provider_identity
                    && row.provider_declaration.identity() == provider_declaration
            })
            .map(|row| row.candidate);
        let candidate = candidates.next()?;
        if candidates.any(|other| other != candidate) {
            return None;
        }
        self.machine(candidate).map(|body| body.id)
    }

    /// Stepping an owned frame is a synchronous call. Its park returns to
    /// that step, never to a scheduler. Only closed worker-reachable graphs
    /// (or closed locally-selected provider graphs driving non-suspending
    /// `Fixed` activations) are covered. The ordinary loan and backing checks
    /// still apply.
    pub fn caller_owned_transfers(&self, root: MachineId) -> bool {
        let execution = &self.execution;
        let demands = &execution.task_activation_demands;
        if demands.is_empty()
            || !self.interfaces.callback_applications.is_empty()
            || !self.interfaces.installed_interrupt_registrations.is_empty()
            || self.interfaces.provider_candidates.iter().any(|candidate| {
                self.machine(candidate.candidate).is_none()
                    || self.boundary_machine(candidate.boundary).is_none()
            })
            || !execution.callables.descriptors.is_empty()
        {
            return false;
        }
        let has_non_exit_providers = self.interfaces.provider_candidates.iter().any(|candidate| {
            !self
                .boundary_machine(candidate.boundary)
                .is_some_and(|boundary| {
                    boundary.completion
                        == semantic_vocabulary::BoundaryCompletion::External(
                            semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                        )
                })
        });
        let mut owners = Vec::with_capacity(demands.len());
        for demand in demands {
            let TerminalActivationOrigin::Caller(entry) = demand.origin else {
                return false;
            };
            if entry.entry_machine == root
                || entry.selected_body(self).is_none()
                || demand.cancellation_required
                || (demand.may_suspend == demand.crossings.is_empty())
                || (has_non_exit_providers
                    && (entry.storage != crate::TerminalActivationStorage::Fixed
                        || demand.may_suspend))
                || demand
                    .frames
                    .iter()
                    .any(|frame| !frame.unresolved_calls.is_empty())
                || !demand.frames.iter().any(|frame| {
                    frame.identity == demand.root_frame && frame.may_suspend == demand.may_suspend
                })
            {
                return false;
            }
            owners.push((entry.entry_machine, demand.crossings.len()));
        }
        let plans = &execution.suspension_call_plans;
        if plans.len() != execution.suspension_call_plan_count as usize
            || plans.len() != execution.suspension_call_sites.len()
        {
            return false;
        }
        // Compute the closed set of machines reachable from any caller-owned
        // worker entry. When no non-exit providers are present, only
        // worker-reachable machines may suspend or call `Park*`. When local
        // checked providers are present, workers cannot suspend and every
        // non-activation boundary call must bind uniquely to a local checked
        // provider body. Every suspension crossing in the module must be
        // accounted for 1:1 in `suspension_call_plans` and
        // `suspension_call_sites`.
        let mut worker_reachable = Vec::with_capacity(owners.len());
        for &(owner, _) in &owners {
            if !worker_reachable.contains(&owner) {
                worker_reachable.push(owner);
            }
        }
        let mut cursor = 0;
        while cursor < worker_reachable.len() {
            let current = worker_reachable[cursor];
            cursor += 1;
            let Some(body) = self.machine(current) else {
                return false;
            };
            for call in body.module_invocations() {
                let callee = call.inputs.callee;
                if !worker_reachable.contains(&callee) {
                    worker_reachable.push(callee);
                }
            }
        }
        if worker_reachable.contains(&root) {
            return false;
        }
        let mut covered = vec![false; plans.len()];
        for machine in &self.machines {
            let in_worker = worker_reachable.contains(&machine.id);
            if (!has_non_exit_providers && !in_worker && machine.published_may_suspend)
                || machine.declared_must_block
                || machine.declared_must_suspend
                || (!in_worker
                    && machine
                        .module_invocations()
                        .any(|call| owners.iter().any(|&(owner, _)| call.inputs.callee == owner)))
            {
                return false;
            }
            if machine.blocks.iter().any(|block| {
                matches!(
                    block.terminator,
                    crate::Terminator::ExternalCompletion { kind, .. }
                        if kind != semantic_vocabulary::ExternalCompletionKind::ProcessExit
                )
            }) {
                return false;
            }
            for operation in machine.operations() {
                let target = if let OperationKind::BoundaryCall { boundary, .. } = operation.kind {
                    use ActivationOperation::*;
                    if let Some(action) = self.activation_operation(boundary) {
                        let park = match action {
                            Park | ParkShared | ParkMutable => true,
                            Prepare | StepFixed | StepFixedProgress | StepSplit
                            | StepSplitProgress | Resume | OpenLease | LeaseGet
                            | LeaseGetMutable | ResumeLease => false,
                        };
                        if park
                            && (has_non_exit_providers
                                || !in_worker
                                || !machine.published_may_suspend)
                        {
                            return false;
                        }
                        park.then_some(TerminalSuspensionCallTarget::Boundary(boundary))
                    } else if has_non_exit_providers {
                        let Some(provider_id) = self.selected_local_provider_body(boundary) else {
                            return false;
                        };
                        let Some(provider_body) = self.machine(provider_id) else {
                            return false;
                        };
                        let declaration_may_suspend = self
                            .boundary_machine(boundary)
                            .and_then(|decl| decl.declaration.as_ref())
                            .is_some_and(|checked| checked.source.published_may_suspend);
                        let suspends =
                            declaration_may_suspend || provider_body.published_may_suspend;
                        if suspends && !machine.published_may_suspend {
                            return false;
                        }
                        suspends.then_some(TerminalSuspensionCallTarget::Boundary(boundary))
                    } else {
                        return false;
                    }
                } else if matches!(operation.kind, OperationKind::CallMachine { .. }) {
                    return false;
                } else if let Some(callee) = operation.kind.direct_callee() {
                    let Some(callee_body) = self.machine(callee) else {
                        return false;
                    };
                    if callee_body.published_may_suspend
                        && ((!has_non_exit_providers && !in_worker)
                            || !machine.published_may_suspend)
                    {
                        return false;
                    }
                    callee_body
                        .published_may_suspend
                        .then_some(TerminalSuspensionCallTarget::Machine(callee))
                } else {
                    None
                };
                match (target, operation.suspension_crossing) {
                    (Some(target), Some(crossing)) => {
                        let Some(index) = plans.iter().position(|plan| plan.crossing == crossing)
                        else {
                            return false;
                        };
                        let plan = &plans[index];
                        if covered[index]
                            || plan.target != target
                            || plan.operation != operation.id
                            || !execution.suspension_call_sites.iter().any(|site| {
                                site.crossing == crossing
                                    && site.operation == operation.id
                                    && site.target == target
                            })
                        {
                            return false;
                        }
                        covered[index] = true;
                    }
                    (None, None) => {}
                    _ => return false,
                }
            }
        }
        covered.into_iter().all(|present| present)
    }

    /// A raw wait is immediate only if every way to reach it supplies
    /// unequal words. A provider may forward an unchanged shared argument
    /// and expected scalar. Reject alternate entry paths or unknown callers.
    pub fn wait_is_immediate(&self, root: MachineId, slot: BoundaryMachineId, bits: u32) -> bool {
        if !matches!(bits, 32 | 64)
            || !self.execution.task_activation_demands.is_empty()
            || !self.interfaces.callback_applications.is_empty()
            || !self.interfaces.installed_interrupt_registrations.is_empty()
            || !self.execution.callables.descriptors.is_empty()
            || !self.machines.iter().any(|machine| machine.id == root)
            || self.machines.iter().any(|machine| {
                machine.blocks.iter().any(|block| {
                    matches!(
                        block.terminator,
                        crate::Terminator::ExternalCompletion { .. }
                    )
                })
            })
        {
            return false;
        }
        let mut seen = false;
        let mut visited = Vec::new();
        let mut context = WaitForwardingContext {
            root,
            bits,
            visited: &mut visited,
        };
        for (machine, block, prefix, arguments, borrowed) in self.serial_call_sites(slot) {
            seen = true;
            let ([expected, _], [word]) = (arguments, borrowed) else {
                return false;
            };
            if !self.call_site_wait_is_immediate(
                machine,
                block,
                prefix,
                *expected,
                word,
                &mut context,
            ) {
                return false;
            }
        }
        seen
    }

    fn call_site_wait_is_immediate(
        &self,
        machine: &crate::TerminalMachine,
        block: &crate::Block,
        prefix: &[Operation],
        expected: ValueId,
        word: &crate::StructuralArgument,
        context: &mut WaitForwardingContext<'_>,
    ) -> bool {
        if word.access != StructuralAccess::SharedBorrow || !word.path.is_empty() {
            return false;
        }
        if different_words(prefix, word.place, expected, context.bits) {
            return true;
        }
        let ([scalar], [parameter]) = (
            machine.parameters.as_slice(),
            machine.structural_parameters.as_slice(),
        ) else {
            return false;
        };
        if machine.id == context.root
            || self.entry == Some(TargetMachineCallable::Machine(machine.id))
            || machine.entry != block.id
            || machine.blocks.iter().any(|other| {
                other
                    .terminator
                    .successor_target_iter()
                    .any(|target| target == block.id)
            })
            || scalar.id != expected
            || parameter.place != word.place
            || parameter.access != StructuralAccess::SharedBorrow
            || prefix
                .iter()
                .any(|item| !matches!(item.kind, OperationKind::IntegerConstant { .. }))
            || context.visited.contains(&machine.id)
        {
            return false;
        }
        context.visited.push(machine.id);
        let immediate = self.forwarded_wait_is_immediate(machine.id, context);
        context.visited.pop();
        immediate
    }

    fn forwarded_wait_is_immediate(
        &self,
        callee: MachineId,
        context: &mut WaitForwardingContext<'_>,
    ) -> bool {
        let mut called = false;
        for body in &self.machines {
            for block in &body.blocks {
                for (index, operation) in block.operations.iter().enumerate() {
                    let Some(inputs) = operation.module_invocation() else {
                        continue;
                    };
                    if inputs.callee != callee {
                        continue;
                    }
                    let ([value], [borrow]) = (inputs.arguments, inputs.structural_arguments)
                    else {
                        return false;
                    };
                    if !self.call_site_wait_is_immediate(
                        body,
                        block,
                        &block.operations[..index],
                        *value,
                        borrow,
                        context,
                    ) {
                        return false;
                    }
                    called = true;
                }
                if let Some(inputs) = block.terminator.module_invocation()
                    && inputs.callee == callee
                {
                    let ([value], [borrow]) = (inputs.arguments, inputs.structural_arguments)
                    else {
                        return false;
                    };
                    if !self.call_site_wait_is_immediate(
                        body,
                        block,
                        &block.operations,
                        *value,
                        borrow,
                        context,
                    ) {
                        return false;
                    }
                    called = true;
                }
                if block.terminator.cleanup_rosters().any(|(_, actions)| {
                    actions.iter().any(|action| {
                        matches!(
                            action,
                            crate::TerminalAffineCleanupAction::InvokeOwned(cleanup)
                                if cleanup.cleanup_machine == callee
                        )
                    })
                }) {
                    return false;
                }
            }
        }
        for offer in self
            .interfaces
            .provider_candidates
            .iter()
            .filter(|offer| offer.candidate == callee)
        {
            for (body, block, prefix, arguments, borrowed) in self.serial_call_sites(offer.boundary)
            {
                let ([value], [borrow]) = (arguments, borrowed) else {
                    return false;
                };
                if !self.call_site_wait_is_immediate(body, block, prefix, *value, borrow, context) {
                    return false;
                }
                called = true;
            }
        }
        called
    }

    fn serial_call_sites(&self, slot: BoundaryMachineId) -> impl Iterator<Item = CallSite<'_>> {
        self.machines.iter().flat_map(move |machine| {
            machine.blocks.iter().flat_map(move |block| {
                block
                    .operations
                    .iter()
                    .enumerate()
                    .filter_map(move |(index, operation)| {
                        let OperationKind::BoundaryCall {
                            boundary,
                            arguments,
                            structural_arguments,
                            ..
                        } = &operation.kind
                        else {
                            return None;
                        };
                        (*boundary == slot).then_some((
                            machine,
                            block,
                            &block.operations[..index],
                            arguments.as_slice(),
                            structural_arguments.as_slice(),
                        ))
                    })
            })
        })
    }
}

struct WaitForwardingContext<'a> {
    root: MachineId,
    bits: u32,
    visited: &'a mut Vec<MachineId>,
}

type CallSite<'module> = (
    &'module crate::TerminalMachine,
    &'module crate::Block,
    &'module [Operation],
    &'module [ValueId],
    &'module [crate::StructuralArgument],
);

// Walk only the straight-line constant suffix. No intervening operation
// can publish an alias, write the word, call another body or suspend.
fn different_words(prefix: &[Operation], word: PlaceId, expected: ValueId, bits: u32) -> bool {
    // Walk only the straight-line constant suffix preceding the wait; stop at
    // the first other operation so no intervening write, alias, or call can
    // invalidate the constant comparison.
    let mut initial = None;
    let mut stored = None;
    let mut compared = None;
    for operation in prefix.iter().rev() {
        match (&operation.kind, &operation.result) {
            (
                OperationKind::EstablishPrimitiveLocal { value, .. },
                OperationResult::Structural(place),
            ) if place.place == word && initial.is_none() => initial = Some(*value),
            (
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(value),
                },
                OperationResult::Scalar(scalar),
            ) => {
                if Some(scalar.id) == initial {
                    stored = Some(*value);
                }
                if scalar.id == expected {
                    compared = Some(*value);
                }
            }
            _ => break,
        }
    }
    matches!((stored, compared), (Some(left), Some(right)) if left != right && left < (1u128 << bits) && right < (1u128 << bits))
}
