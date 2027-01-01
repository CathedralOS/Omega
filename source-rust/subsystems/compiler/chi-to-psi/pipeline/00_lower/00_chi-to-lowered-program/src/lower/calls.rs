// Lowers machine, boundary, and selected-callable invocations into invocation
// rows, `CallRequirement`/`Loan`/`CrashCoverage` obligations, call operations or
// no-normal terminators, and post-lowering write-frame commitments.

use language_core::ReferenceAccess;
use semantic_vocabulary::{
    CallableContractId, InvocationSite, MachineId, ObligationId, OperationId, PlaceId, ScalarTerm,
    ValueId,
};
use terminal_check_tables::edges::{Actual, Callee, InvocationRow};
use terminal_check_tables::obligations::{CrashSite, ExecutionSite, Lender, ObligationKind};
use terminal_check_tables::{
    Checked, Construct, ExactPlaceId, ProgramPoint, Refusal, RefusalReason,
};
use terminal_psi::{OperationKind, StructuralAccess, StructuralArgument, Terminator};

use super::{Evaluation, Lowering, Reached, Value};
use crate::Outcome;
use crate::body::{CallTarget, CrashCeiling, Expression, ExpressionKind, Signature, ValueType};
use crate::canonical;
use crate::{SourceOrigin, Unserved, refuse};

#[derive(Clone, Copy)]
pub(crate) struct WriteFrameDirty<'a> {
    pub local_only: &'a [usize],
    pub summary_changed: &'a [usize],
    pub cleanup_only_local: bool,
    pub finished_slots: &'a [bool],
    pub spliced_contract_updates:
        &'a [((terminal_psi::TerminalIdentityIndex, [u8; 32]), [u8; 32])],
}

/// A call need not replace every field it borrows. Once every body has its
/// canonical operations, publish each machine's inferred write frame on its
/// contract and commit it into interface identity. The checker derives each
/// call's writes from these frames and the call's own operands; it never reads
/// lowering's write log.
pub(crate) fn publish_write_frames(
    module: &mut terminal_psi::TerminalModule,
    tables: &terminal_check_tables::CheckTables,
    static_reach_parameters: &[terminal_psi::static_reach::StaticReachParameter],
    generic_callable_declarations: &mut [terminal_check_tables::contracts::GenericCallableDeclaration],
    carried: Option<terminal_semantics::ReusableModuleAnalyses>,
    dirty: WriteFrameDirty<'_>,
) -> Checked<Option<terminal_semantics::ReusableModuleAnalyses>> {
    let WriteFrameDirty {
        local_only: local_only_dirty,
        summary_changed: summary_changed_dirty,
        cleanup_only_local: cleanup_only_local_dirty,
        finished_slots,
        spliced_contract_updates,
    } = dirty;
    use terminal_semantics::borrowed_storage::{
        DirectWriteFrameRequest, direct_write_frame_dependencies, inferred_published_write_frames,
        inferred_published_write_frames_for_in, portable_write_frame,
        portable_write_frame_dependency,
    };
    let selected = tables.machines.iter().flat_map(|(_, machine)| {
        machine
            .applied_operations
            .iter()
            .map(|operation| operation.callee)
    });
    let has_finished = finished_slots.len() == module.machines.len()
        && finished_slots.iter().any(|&done| done)
        && module
            .machines
            .iter()
            .enumerate()
            .all(|(slot, machine)| usize::try_from(machine.id.get() - 1).ok() == Some(slot));
    let (frames, retained_analyses) = match carried.and_then(|reusable| {
        if cleanup_only_local_dirty && summary_changed_dirty.is_empty() {
            terminal_semantics::ModuleAnalyses::from_reusable_cleanup_only(
                module,
                reusable,
                local_only_dirty,
            )
            .ok()
        } else {
            terminal_semantics::ModuleAnalyses::from_reusable_split(
                module,
                reusable,
                local_only_dirty,
                summary_changed_dirty,
            )
            .ok()
        }
    }) {
        Some(mut analyses) => {
            let has_wave_bodies = !module.wave_bodies.is_empty();
            let machine_has_body = |machine: &terminal_psi::TerminalMachine| -> bool {
                if has_wave_bodies {
                    usize::try_from(machine.id.get() - 1)
                        .ok()
                        .is_some_and(|slot| module.machine_has_body(slot))
                } else {
                    !machine.blocks.is_empty()
                }
            };
            let inferred = if has_finished {
                inferred_published_write_frames_for_in(&mut analyses, selected, &|machine| {
                    let slot = (machine.id.get() - 1) as usize;
                    machine_has_body(machine) && !finished_slots[slot]
                })
            } else {
                inferred_published_write_frames_for_in(&mut analyses, selected, &machine_has_body)
            };
            (inferred, Some(analyses.into_reusable()))
        }
        None if !module.wave_bodies.is_empty() => {
            match terminal_semantics::ModuleAnalyses::new(module) {
                Ok(mut analyses) => {
                    let machine_has_body = |machine: &terminal_psi::TerminalMachine| -> bool {
                        usize::try_from(machine.id.get() - 1)
                            .ok()
                            .is_some_and(|slot| module.machine_has_body(slot))
                    };
                    let inferred = if has_finished {
                        inferred_published_write_frames_for_in(
                            &mut analyses,
                            selected,
                            &|machine| {
                                let slot = (machine.id.get() - 1) as usize;
                                machine_has_body(machine) && !finished_slots[slot]
                            },
                        )
                    } else {
                        inferred_published_write_frames_for_in(
                            &mut analyses,
                            selected,
                            &machine_has_body,
                        )
                    };
                    (inferred, None)
                }
                Err(_) => (inferred_published_write_frames(module, selected), None),
            }
        }
        None => (inferred_published_write_frames(module, selected), None),
    };
    let mut frames = frames.map_err(|error| {
        Refusal::at(
            RefusalReason::ForeignIdentity,
            error
                .machine
                .map_or(terminal_check_tables::RefusalSite::Program, Into::into),
            error.detail,
        )
    })?;
    // A concrete body may confine a call to local storage. A static binder
    // additionally depends on the selected public frame (Invoked), whose
    // opaque ceiling absorbs the term even without an escaping argument.
    // Propagate that ceiling through selections before committing any header.
    let mut static_edges: Vec<(MachineId, MachineId)> = Vec::new();
    let mut opaque = Vec::new();
    for (slot, machine) in module.machines.iter().enumerate() {
        if retained_analyses
            .as_ref()
            .and_then(|bundle| bundle.tiles().get(slot))
            .is_some_and(|row| !row.has_static_reach_binding())
        {
            continue;
        }
        if let Some((slab, span)) = module.machine_body(slot) {
            for block in slab.blocks(span) {
                for row in slab.block_ops(block) {
                    if row.header(slab).static_reach_binding.is_some() {
                        let operation = row.decode_operation(slab);
                        if let Some(inputs) = operation.module_invocation() {
                            let callee = inputs.callee;
                            static_edges.push((callee, machine.id));
                            if frames.get(callee).is_some_and(Option::is_none) {
                                opaque.push(callee);
                            }
                        }
                    }
                }
                let term = slab.terminator(block);
                if term.term_tag()
                    == Some(terminal_psi::machines::body_slab::TermTag::InvokeNoNormal)
                    && let terminal_psi::Terminator::InvokeNoNormal {
                        static_reach_binding: Some(_),
                        callee,
                        ..
                    } = term.decode_terminator(slab)
                {
                    static_edges.push((callee, machine.id));
                    if frames.get(callee).is_some_and(Option::is_none) {
                        opaque.push(callee);
                    }
                }
            }
        } else {
            for block in &machine.blocks {
                for operation in &block.operations {
                    if operation.static_reach_binding.is_some()
                        && let Some(inputs) = operation.module_invocation()
                    {
                        let callee = inputs.callee;
                        static_edges.push((callee, machine.id));
                        if frames.get(callee).is_some_and(Option::is_none) {
                            opaque.push(callee);
                        }
                    }
                }
                if let terminal_psi::Terminator::InvokeNoNormal {
                    static_reach_binding: Some(_),
                    callee,
                    ..
                } = &block.terminator
                {
                    static_edges.push((*callee, machine.id));
                    if frames.get(*callee).is_some_and(Option::is_none) {
                        opaque.push(*callee);
                    }
                }
            }
        }
    }
    if !opaque.is_empty() && !static_edges.is_empty() {
        static_edges.sort_unstable();
        static_edges.dedup();
        while let Some(callee) = opaque.pop() {
            let start = static_edges.partition_point(|&(edge_callee, _)| edge_callee < callee);
            for &(edge_callee, owner) in &static_edges[start..] {
                if edge_callee != callee {
                    break;
                }
                if frames.get_mut(owner).and_then(Option::take).is_some() {
                    opaque.push(owner);
                }
            }
        }
    }
    // Frame inference verifies dense, unique machine slots before returning.
    for (slot, machine) in module.machines.iter_mut().enumerate() {
        if finished_slots.get(slot).copied().unwrap_or(false) {
            continue;
        }
        machine.contract.published_writes = frames
            .get_mut(machine.id)
            .ok_or_else(|| Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(machine.id, Construct::Machine),
                source_span: None,
                detail: Box::from("write frame has no owner"),
                obligation: None,
            })?
            .take();
    }
    // Commit each checked body's published write frame into its public contract
    // commitment so widening the write frame changes interface identity even
    // when the authored header is unchanged.
    let commit =
        |(slot, machine): (usize, &terminal_psi::TerminalMachine)| -> Checked<Option<[u8; 32]>> {
            if finished_slots.get(slot).copied().unwrap_or(false) || machine.blocks.is_empty() {
                return Ok(None);
            }
            let Some(declaration) = &machine.declaration else {
                return Ok(None);
            };
            let portable = portable_write_frame(module, &machine.contract).map_err(|detail| {
                Refusal::at(
                    RefusalReason::ForeignIdentity,
                    terminal_check_tables::RefusalSite::Machine(machine.id, Construct::Machine),
                    detail,
                )
            })?;
            let committed = terminal_psi::commit_published_write_frame(
                declaration.contract,
                portable.as_deref(),
            );
            Ok(Some(committed))
        };
    // Hash independent contracts in parallel, then report the first failure in
    // machine order before editing any declaration or closed call.
    use worker_budget::prelude::*;
    let commitments: Vec<_> = module.machines.par_iter().enumerate().map(commit).collect();
    let commitments = commitments.into_iter().collect::<Checked<Vec<_>>>()?;
    let mut contract_updates = spliced_contract_updates.to_vec();
    for (machine, committed) in module.machines.iter_mut().zip(commitments) {
        if let (Some(declaration), Some(committed)) = (&mut machine.declaration, committed)
            && committed != declaration.contract
        {
            contract_updates.push((
                (declaration.semantic_declaration, declaration.contract),
                committed,
            ));
            declaration.contract = committed;
        }
    }
    if !contract_updates.is_empty() {
        // Stable sort + dedup preserves the first matching contract update for
        // any duplicate `(semantic_declaration, old_contract)` key.
        if contract_updates.len() > 1 {
            if !contract_updates.is_sorted_by_key(|(key, _)| *key) {
                contract_updates.sort_by_key(|(key, _)| *key);
            }
            contract_updates.dedup_by_key(|(key, _)| *key);
        }
        let lookup = |identity: terminal_psi::TerminalIdentityIndex, old: [u8; 32]| {
            contract_updates
                .binary_search_by_key(&(identity, old), |(key, _)| *key)
                .ok()
                .map(|index| contract_updates[index].1)
        };
        // Keep closed-reach machine arguments (such as OwnedActivation::Prepare's
        // selected worker, static-callback arguments, and closed conformances)
        // aligned with the machine's updated contract commitment.
        let update_args = |args: &mut [terminal_psi::ClosedReachArgument]| -> bool {
            let mut changed = false;
            for argument in args {
                if let terminal_psi::ClosedReachArgument::Machine {
                    identity,
                    contract_commitment,
                } = argument
                    && let Some(committed) = lookup(*identity, *contract_commitment)
                {
                    *contract_commitment = committed;
                    changed = true;
                }
            }
            changed
        };
        for boundary in &mut module.interfaces.boundary_machines {
            if let Some(declaration) = &mut boundary.declaration {
                update_args(&mut declaration.method_arguments);
            }
        }
        for callback in module.interfaces.callback_applications.iter_mut().chain(
            module
                .interfaces
                .installed_interrupt_registrations
                .iter_mut()
                .flat_map(|registration| &mut registration.callbacks),
        ) {
            if let Some(committed) =
                lookup(callback.body.semantic_declaration, callback.body.contract)
            {
                // Keep the original header in published_contract. A receiver
                // binds the inferred frame to that header exactly once.
                callback.body.contract = committed;
            }
        }
        for machine in &mut module.machines {
            if let Some(app) = machine.contract.closed_reach_application.as_mut() {
                for param in app
                    .capture
                    .iter_mut()
                    .flat_map(|capture| &mut capture.telescope)
                    .chain(&mut app.telescope)
                {
                    if let terminal_psi::ClosedReachParameter::Machine(binding) = param
                        && let Some(committed) = lookup(
                            binding.selected_identity,
                            binding.selected_contract_commitment,
                        )
                    {
                        binding.selected_contract_commitment = committed;
                    }
                }
                for call in &mut app.calls {
                    if let Some(call_app) = &mut call.application {
                        update_args(&mut call_app.arguments);
                    }
                }
            }
        }
        for conformance in &mut module.proofs.closed_conformance_applications {
            let mut changed = false;
            for applied in &mut conformance.static_applications {
                if update_args(&mut applied.method_arguments) {
                    changed = true;
                }
            }
            if changed {
                conformance.commitment = terminal_psi::closed_conformance_application_commitment(
                    &module.identities,
                    conformance,
                );
            }
        }
    }
    if !generic_callable_declarations.is_empty() {
        let mut callback_spans: Vec<(usize, usize)> =
            Vec::with_capacity(generic_callable_declarations.len());
        let mut flat_callbacks: Vec<(InvocationSite, u32, MachineId)> = Vec::new();
        for generic_declaration in generic_callable_declarations.iter() {
            let machine = module.machine(generic_declaration.machine).ok_or_else(|| {
                Refusal::at(
                    RefusalReason::ForeignIdentity,
                    terminal_check_tables::RefusalSite::Machine(
                        generic_declaration.machine,
                        Construct::Machine,
                    ),
                    "generic declaration has no exact body for write-frame dependency",
                )
            })?;
            let span_start = flat_callbacks.len();
            if !static_reach_parameters.is_empty() {
                flat_callbacks.extend(machine.module_invocations().filter_map(|invocation| {
                    let param = static_reach_parameters.iter().find(|row| {
                        row.owner == generic_declaration.machine
                            && row.requirement == invocation.inputs.callee
                    })?;
                    Some((invocation.site, param.parameter, invocation.inputs.callee))
                }));
            }
            callback_spans.push((span_start, flat_callbacks.len()));
        }
        let requests: Vec<_> = generic_callable_declarations
            .iter()
            .zip(&callback_spans)
            .map(
                |(generic_declaration, &(span_start, span_end))| DirectWriteFrameRequest {
                    owner: generic_declaration.machine,
                    static_callbacks: &flat_callbacks[span_start..span_end],
                    forwarded_calls: &[],
                },
            )
            .collect();
        let derived = direct_write_frame_dependencies(module, &requests).map_err(|error| {
            Refusal::at(
                RefusalReason::ForeignIdentity,
                error
                    .machine
                    .map_or(terminal_check_tables::RefusalSite::Program, Into::into),
                error.detail,
            )
        })?;
        for (generic_declaration, direct) in generic_callable_declarations.iter_mut().zip(derived) {
            let machine = module.machine(generic_declaration.machine).ok_or_else(|| {
                Refusal::at(
                    RefusalReason::ForeignIdentity,
                    terminal_check_tables::RefusalSite::Machine(
                        generic_declaration.machine,
                        Construct::Machine,
                    ),
                    "generic declaration body disappeared",
                )
            })?;
            generic_declaration.write_frame = direct.term;
            let portable = portable_write_frame_dependency(
                module,
                &machine.contract,
                &generic_declaration.write_frame,
            )
            .map_err(|detail| {
                Refusal::at(
                    RefusalReason::ForeignIdentity,
                    terminal_check_tables::RefusalSite::Machine(
                        generic_declaration.machine,
                        Construct::Machine,
                    ),
                    detail,
                )
            })?;
            let projections = generic_declaration
                .projections
                .iter()
                .map(|projection| {
                    module
                        .identities
                        .text(projection.member)
                        .filter(|identity| !identity.is_empty())
                        .map(|identity| (projection.parameter, identity))
                        .ok_or_else(|| {
                            Refusal::at(
                                RefusalReason::ForeignIdentity,
                                terminal_check_tables::RefusalSite::Machine(
                                    generic_declaration.machine,
                                    Construct::Machine,
                                ),
                                "generic reach member has no portable identity",
                            )
                        })
                })
                .collect::<Checked<Vec<_>>>()?;
            generic_declaration.declaration.contract =
                terminal_semantics::static_reach::template_commitment(
                    generic_declaration.base_contract,
                    &generic_declaration.reach.concrete,
                    projections,
                    &generic_declaration.envelope.invocations,
                    &generic_declaration.suspension,
                    &generic_declaration.blocking,
                    &generic_declaration.crashes,
                    &generic_declaration.termination,
                    &portable,
                    |service| {
                        let services = &module.interfaces.services;
                        let row = usize::try_from(service.get() - 1)
                            .ok()
                            .and_then(|service_index| services.get(service_index))
                            .filter(|row| row.id == service)
                            .or_else(|| {
                                services
                                    .binary_search_by_key(&service, |row| row.id)
                                    .ok()
                                    .map(|service_index| &services[service_index])
                            })?;
                        module.identities.text(row.identity)
                    },
                )
                .map_err(|detail| {
                    Refusal::at(
                        RefusalReason::ForeignIdentity,
                        terminal_check_tables::RefusalSite::Machine(
                            generic_declaration.machine,
                            Construct::Machine,
                        ),
                        detail,
                    )
                })?;
        }
    }
    Ok(retained_analyses)
}

// One loan a call forms: `formation` is the access written by the caller (recorded
// on the `Loan` obligation), while `lent` is the callee formal's access (`ReferenceAccess::forms`).
pub(super) struct CallLoan {
    place: ExactPlaceId,
    formation: ReferenceAccess, // Caller-side access checked at formation time.
    lent: ReferenceAccess,      // Callee-side access; exclusive loans invalidate `place` on return.
    lender: Lender,
    source: SourceOrigin,
}

/// A call's evaluated arguments.
pub(super) struct Arguments {
    /// In authored formal order, as the invocation row holds them.
    pub(super) actuals: Vec<Actual>,
    /// The scalar lane: the values a callee clause's formals stand for.
    pub(super) scalars: Vec<ValueId>,
    /// The structural lane in formal order: each record argument's root,
    /// whole and owned, and each loan's place with the loan's access.
    pub(super) structural: Vec<(PlaceId, Vec<super::places::Step>, StructuralAccess)>,
    /// Homes staged for owned values or captured borrowed descriptors. A
    /// normal continuation retires them only after its call loans end.
    homes: Vec<PlaceId>,
    /// One per loan, in formal order, retaining formation and callee access.
    pub(super) loans: Vec<CallLoan>,
    /// The erased lane: the term each `[erased]` formal stands for, in
    /// position order. Nothing was evaluated for it, and it is not among
    /// `actuals`: an invocation row's actual is a value or a place, and the
    /// checker reads these terms from the call itself.
    pub(super) erased: Vec<ScalarTerm>,
    pub(super) proofs: Vec<semantic_vocabulary::ProofTerm>,
}

#[derive(Debug, Clone, Copy)]
pub(super) enum EvaluatedCallTarget {
    Machine(MachineId),
    Selected {
        callable: ValueId,
        contract: CallableContractId,
    },
    Boundary {
        boundary: semantic_vocabulary::BoundaryMachineId,
    },
}

impl<'a> Lowering<'a> {
    fn target_signature(
        &self,
        target: &CallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
    ) -> Checked<std::borrow::Cow<'a, Signature>> {
        if let Some(required) = required_contract {
            let target = match target {
                CallTarget::Machine(machine) => (*machine).into(),
                CallTarget::Boundary { boundary, .. } => {
                    semantic_vocabulary::TargetMachineCallable::Boundary(*boundary)
                }
                CallTarget::Selected { .. } => {
                    return Err(
                        self.internal("selected callable also names a declared public contract")
                    );
                }
            };
            return self
                .signatures
                .invocation(target, Some(required), self.id)
                .map(std::borrow::Cow::Borrowed);
        }
        match target {
            CallTarget::Machine(machine) => terminal_check_tables::row(
                self.signatures.machines,
                *machine,
                self.id,
                Construct::Machine,
            )
            .map(std::borrow::Cow::Borrowed),
            CallTarget::Selected { contract, .. } => self
                .callables
                .contracts
                .get(*contract)
                .map(|contract| std::borrow::Cow::Borrowed(&contract.signature))
                .ok_or_else(|| self.internal("selected call has no retained public contract")),
            CallTarget::Boundary { boundary, .. } => self
                .boundary_signature(*boundary)
                .map(std::borrow::Cow::Owned),
        }
    }

    fn evaluated_target(&mut self, target: &CallTarget) -> Evaluation<EvaluatedCallTarget> {
        match target {
            CallTarget::Machine(machine) => {
                Ok(Reached::Value(EvaluatedCallTarget::Machine(*machine)))
            }
            CallTarget::Boundary { boundary, .. } => {
                Ok(Reached::Value(EvaluatedCallTarget::Boundary {
                    boundary: *boundary,
                }))
            }
            CallTarget::Selected { callable, contract } => {
                if !matches!(callable.result,
                    Some(ValueType::Scalar(semantic_vocabulary::ScalarType::Callable(found), _))
                        if found == *contract
                ) {
                    return Err(self.internal(
                        "selected call's evaluated operand changes its public contract",
                    ));
                }
                let callable = continuing!(self.scalar(callable));
                Ok(Reached::Value(EvaluatedCallTarget::Selected {
                    callable,
                    contract: *contract,
                }))
            }
        }
    }

    fn target_outcome(
        &self,
        target: &CallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
        signature: &Signature,
    ) -> Checked<std::borrow::Cow<'a, Outcome>> {
        if required_contract.is_none()
            && signature.declared_crash_routes().is_none()
            && let CallTarget::Machine(machine) = target
        {
            return terminal_check_tables::row(
                self.outcomes,
                *machine,
                self.id,
                Construct::Machine,
            )
            .map(std::borrow::Cow::Borrowed);
        }
        let mut outcome = match target {
            CallTarget::Machine(machine) => self.outcome(*machine).cloned(),
            CallTarget::Boundary { boundary, .. } => self.boundary_outcome(*boundary),
            CallTarget::Selected { contract, .. } => {
                let row = self.callables.contracts.get(*contract).ok_or_else(|| {
                    self.internal("selected call has no retained public contract")
                })?;
                let crash_routes = match &signature.crashes {
                    CrashCeiling::Authored(routes) => routes.clone(),
                    CrashCeiling::DeclaredNone => Vec::new(),
                    CrashCeiling::Inferred => {
                        return Err(self.internal("selected call has an open crash ceiling"));
                    }
                };
                // An unknown callable may return. A selected body cannot narrow
                // this public continuation or contribute private guarantees.
                Ok(Outcome {
                    operational: [row.envelope.suspends, row.envelope.blocks],
                    completes_normally: true,
                    crash_routes,
                    service_reach: match &signature.reaches {
                        crate::Ceiling::Authored(row) => row.clone(),
                        crate::Ceiling::Inferred => {
                            return Err(
                                self.internal("selected callable has no published service ceiling")
                            );
                        }
                    },
                    synchronous_entries: match &signature.invokes {
                        crate::Ceiling::Authored(row) => row.clone(),
                        crate::Ceiling::Inferred => {
                            return Err(
                                self.internal("selected callable has no published entry ceiling")
                            );
                        }
                    },
                })
            }
        }?;
        // Every invocation keeps the header's authored crash ceiling, except
        // that a direct call to a closed callback specialization uses its
        // binder-relaxed published causes. A private body outcome supplies
        // routes only when that ceiling is open, independently of whether this
        // call has a routed public requirement.
        if let Some(routes) = signature.declared_crash_routes() {
            outcome.crash_routes = match (required_contract, target) {
                (None, CallTarget::Machine(machine)) => {
                    self.signatures
                        .relax_crash_routes(*machine, routes, |cause| {
                            outcome
                                .crash_routes
                                .iter()
                                .any(|bucket| bucket.cause == cause)
                        })
                }
                _ => routes.to_vec(),
            };
        }
        if required_contract.is_some() {
            // A routed public requirement keeps its own continuation and
            // written bounds; only omitted clauses use the completed source.
            outcome.completes_normally = true;
            outcome.operational = signature.operational.published(outcome.operational);
            if let crate::Ceiling::Authored(row) = &signature.reaches {
                outcome.service_reach = row.clone();
            }
            if let crate::Ceiling::Authored(row) = &signature.invokes {
                outcome.synchronous_entries = row.clone();
            }
        }
        Ok(std::borrow::Cow::Owned(outcome))
    }

    fn aggregate_proof(
        &mut self,
        expression: &Expression,
        expected: ValueType,
    ) -> Checked<semantic_vocabulary::ProofTerm> {
        use semantic_vocabulary::{ProofTerm, ProofTermField};
        let owner = self.id;
        let unsupported = || {
            refuse(
                owner,
                Construct::Machine,
                Unserved::Expression(
                    "erased aggregate requires a pure constructor of its exact type",
                ),
            )
        };
        if expression.result != Some(expected)
            || expected.qualification() != crate::body::Qualification::NONE
        {
            return Err(unsupported());
        }
        if expected.scalar().is_some() {
            return match expression.kind {
                ExpressionKind::Integer(_) | ExpressionKind::Boolean(_) => Ok(ProofTerm::Scalar(
                    self.witness(expression)?.term(&self.erased_applications),
                )),
                _ => Err(unsupported()),
            };
        }
        let ValueType::Record(record, _, _) = expected else {
            return Err(unsupported());
        };
        let declaration = self.record_type(record)?;
        if let ExpressionKind::Slot(position) = expression.kind {
            return match self.slots.get(position) {
                Some(Some(super::places::Bound::ErasedFormal(position))) => {
                    Ok(ProofTerm::InvocationFormal {
                        position: *position,
                    })
                }
                _ => Err(unsupported()),
            };
        }
        if !declaration.requires.is_empty()
            || !declaration.erased.is_empty()
            || declaration.cleanup.is_some()
        {
            return Err(unsupported());
        }
        let type_identity = std::sync::Arc::clone(&declaration.identity);
        match (&expression.kind, &declaration.shape) {
            (
                ExpressionKind::Array { elements },
                crate::StorageShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                    qualification: crate::body::Qualification::NONE,
                },
            ) if *length as usize == elements.len() => {
                let value_type = self
                    .records
                    .primitive_value_type(*element)
                    .unwrap_or_else(|| ValueType::record(*element));
                let elements = elements
                    .iter()
                    .map(|item| self.aggregate_proof(item, value_type))
                    .collect::<Checked<_>>()?;
                Ok(ProofTerm::Array {
                    type_identity,
                    elements,
                })
            }
            (
                ExpressionKind::Record {
                    fields,
                    erased,
                    mutable_omission: None,
                    package_witnesses,
                },
                crate::StorageShape::Record(declared),
            ) if declared.len() == fields.len()
                && erased.is_empty()
                && package_witnesses.is_empty() =>
            {
                let mut supplied = Vec::with_capacity(fields.len());
                if fields
                    .iter()
                    .enumerate()
                    .all(|(index, (position, _))| *position == index)
                {
                    for (position, operand) in fields.iter() {
                        let field = declared.get(*position).ok_or_else(unsupported)?;
                        supplied.push(ProofTermField {
                            field_identity: std::sync::Arc::clone(&field.identity),
                            term: self.aggregate_proof(operand, field.value_type)?,
                        });
                    }
                } else {
                    let mut ordered: Vec<_> = fields.iter().collect();
                    ordered.sort_unstable_by_key(|(position, _)| *position);
                    for (index, (position, operand)) in ordered.into_iter().enumerate() {
                        if *position != index {
                            return Err(unsupported());
                        }
                        let field = declared.get(*position).ok_or_else(unsupported)?;
                        supplied.push(ProofTermField {
                            field_identity: std::sync::Arc::clone(&field.identity),
                            term: self.aggregate_proof(operand, field.value_type)?,
                        });
                    }
                }
                Ok(ProofTerm::Construction {
                    type_identity,
                    case_identity: None,
                    fields: supplied,
                })
            }
            _ => Err(unsupported()),
        }
    }

    /// Evaluates a call's arguments left to right.
    fn arguments(
        &mut self,
        signature: &Signature,
        extra_clauses: &[semantic_vocabulary::Proposition],
        arguments: &[Expression],
    ) -> Evaluation<Arguments> {
        let mut evaluated = Arguments {
            actuals: Vec::with_capacity(arguments.len()),
            scalars: Vec::new(),
            structural: Vec::new(),
            homes: Vec::new(),
            loans: Vec::new(),
            erased: Vec::new(),
            proofs: Vec::new(),
        };
        let observes_storage =
            signature.observing_clauses().next().is_some() || !extra_clauses.is_empty();
        let last_runtime_argument =
            (0..arguments.len()).rfind(|&position| !signature.is_erased(position));
        let mut argument_types = Vec::new();
        for (position, argument) in arguments.iter().enumerate() {
            // contracts.md, "Explicit erased bindings": "Construction
            // supplies the erased term". The argument at an erased position
            // is that term; it is named, not run.
            if signature.is_erased(position) {
                if let Some(reference) = signature.borrowed(position) {
                    for &(field, scalar) in reference.proof_fields.iter() {
                        evaluated
                            .erased
                            .push(self.erased_referent(argument, field, scalar)?);
                    }
                } else if let ValueType::Record(..) = signature.parameters[position] {
                    evaluated
                        .proofs
                        .push(self.aggregate_proof(argument, signature.parameters[position])?);
                } else {
                    evaluated
                        .erased
                        .push(self.witness(argument)?.term(&self.erased_applications));
                }
                continue;
            }
            if observes_storage {
                let storage_type = match &argument.kind {
                    ExpressionKind::Borrow { place, .. } => Some(place.result),
                    _ if matches!(argument.result, Some(ValueType::Record(..))) => {
                        Some(argument.result)
                    }
                    _ => None,
                };
                if let Some(storage_type) = storage_type {
                    let types = match (signature.parameters.get(position), storage_type) {
                        (
                            Some(ValueType::Record(formal, ..)),
                            Some(ValueType::Record(actual, ..)),
                        ) => Some((*formal, actual)),
                        _ => None,
                    };
                    argument_types.push(types);
                }
            }
            if let ExpressionKind::Borrow { access, place, .. } = &argument.kind {
                let Some(formal) = signature.borrowed(position) else {
                    return Err(crate::reject(
                        self.id,
                        argument.source,
                        "this parameter takes a value, but the argument supplies a loan",
                    ));
                };
                if formal.access != *access {
                    let detail = match formal.access {
                        language_core::ReferenceAccess::Shared => {
                            "the declared parameter grants shared access only"
                        }
                        language_core::ReferenceAccess::Mutable => {
                            "the declared parameter requires mutable access"
                        }
                        language_core::ReferenceAccess::WriteOnly => {
                            "the declared parameter requires write-only access"
                        }
                    };
                    return Err(crate::reject(self.id, argument.source, detail));
                }
                if let (
                    Some(ValueType::Record(formal_id, ..)),
                    Some(ValueType::Record(actual_id, ..)),
                ) = (signature.parameters.get(position), place.result)
                    && *formal_id != actual_id
                    && let (
                        Some(crate::StorageShape::AtomicCell(_, formal_qual)),
                        Some(crate::StorageShape::AtomicCell(_, actual_qual)),
                    ) = (
                        self.records
                            .types
                            .get(*formal_id)
                            .map(|record| &record.shape),
                        self.records
                            .types
                            .get(actual_id)
                            .map(|record| &record.shape),
                    )
                    && formal_qual != actual_qual
                {
                    return Err(crate::reject(
                        self.id,
                        argument.source,
                        "atomic borrow resident domain does not match the formal parameter's atomic resident domain",
                    ));
                }
                let has_later_argument = Some(position) != last_runtime_argument;
                let lent = continuing!(self.lend(place, *access, has_later_argument));
                let lent_root = lent.argument.0;
                evaluated.actuals.push(Actual::Place(lent.place));
                evaluated.structural.push(lent.argument);
                evaluated.loans.push(CallLoan {
                    place: lent.place,
                    formation: *access,
                    lent: *access,
                    lender: lent.lender,
                    source: argument.source,
                });
                evaluated.homes.extend(lent.temporary);
                if lent.temporary.is_none()
                    && matches!(place.kind, ExpressionKind::OwnedTemporary { .. })
                    && matches!(signature.result, None | Some(ValueType::Scalar(..)))
                {
                    evaluated.homes.push(lent_root);
                }
                continue;
            }
            match argument.result {
                Some(ValueType::Record(_, _, _)) => {
                    let root = continuing!(self.record(argument));
                    evaluated
                        .actuals
                        .push(Actual::Place(self.exact_root(root)?));
                    evaluated
                        .structural
                        .push((root, Vec::new(), StructuralAccess::Owned));
                    evaluated.homes.push(root);
                }
                Some(ValueType::Scalar(..)) | None => {
                    let value = continuing!(self.scalar(argument));
                    evaluated.actuals.push(Actual::Value(value));
                    evaluated.scalars.push(value);
                }
            }
        }
        if !observes_storage {
            return Ok(Reached::Value(evaluated));
        }
        // Contracts observe the exact actual subtree, even when no body
        // operation reads that leaf. Naming a leaf supplies no premise; a
        // guarantee will use its independently checked after-call identity.
        let mut bindings = Vec::with_capacity(evaluated.structural.len());
        for (lane, actual) in evaluated
            .actuals
            .iter()
            .filter_map(|actual| match actual {
                Actual::Place(place) => Some(*place),
                Actual::Value(_) => None,
            })
            .enumerate()
        {
            let formal = PlaceId::new(lane as u64 + 1)
                .ok_or_else(|| self.internal("structural formal identity overflow"))?;
            bindings.push((formal, actual));
        }
        let result = signature.structural_result_place();
        // A clause that indexes a formal's array by a scalar formal, such as
        // `row.cells[index]`, observes one fixed element where this call
        // passes a literal. Name that element like one the clause wrote out.
        let literal_scalars: Vec<_> = if evaluated.scalars.is_empty() {
            Vec::new()
        } else {
            let operations = &self.draft()?.operations;
            evaluated
                .scalars
                .iter()
                .enumerate()
                .filter_map(|(lane, actual)| {
                    let literal = operations.iter().rev().find_map(|operation| {
                        terminal_semantics::scalar_operation_literal(operation, *actual)
                    });
                    match literal {
                        Some((semantic_vocabulary::ScalarType::Integer(_), literal)) => {
                            Some((ValueId::new(lane as u64 + 1)?, literal))
                        }
                        _ => None,
                    }
                })
                .collect()
        };
        for clause in signature.observing_clauses().chain(extra_clauses.iter()) {
            self.name_call_clause_contents(
                clause,
                &bindings,
                result,
                &argument_types,
                &literal_scalars,
            )?;
        }
        Ok(Reached::Value(evaluated))
    }

    /// A terminal call within this component becomes a block transfer.
    /// Capture both argument lanes with the ordinary call evaluation order;
    /// the edge checks their access and retires staging homes after capture.
    pub(super) fn tail_arguments(
        &mut self,
        callee: MachineId,
        arguments: &[Expression],
        source: SourceOrigin,
    ) -> Evaluation<(
        Vec<ValueId>,
        Vec<semantic_vocabulary::ScalarTerm>,
        Vec<StructuralArgument>,
        Vec<terminal_psi::TerminalAffineCleanupAction>,
    )> {
        let signature = self.member_signature(callee)?;
        let captured = continuing!(self.arguments(&signature, &[], arguments));
        let structural = self.structural_arguments(
            captured.structural,
            ExecutionSite::Block(self.current()?),
            source,
        )?;
        let cleanup = captured
            .homes
            .into_iter()
            .map(terminal_psi::TerminalAffineCleanupAction::RetireHome)
            .collect();
        Ok(Reached::Value((
            captured.scalars,
            captured.erased,
            structural,
            cleanup,
        )))
    }

    pub(super) fn structural_arguments(
        &mut self,
        captured: Vec<(PlaceId, Vec<super::places::Step>, StructuralAccess)>,
        site: ExecutionSite,
        source: SourceOrigin,
    ) -> Checked<Vec<StructuralArgument>> {
        captured
            .into_iter()
            .map(|(place, steps, access)| {
                Ok(StructuralArgument {
                    place,
                    path: self.storage_path(&steps, site, source)?.into(),
                    access,
                })
            })
            .collect()
    }

    /// A call's crash continuations restated over the storage each
    /// structural actual stands for here: `items[index]` over a formal lent
    /// `@pair.items` becomes `pair.items[index]`, and over `@rows[row]` it
    /// becomes `rows[row][index]`. The checker restates the
    /// retained row by the same wire rule, from the same place types.
    fn crash_continuations(
        &self,
        routes: &[terminal_psi::CrashRouteBucket],
        scalars: &[ValueId],
        structural: &[StructuralArgument],
    ) -> Checked<Vec<terminal_psi::CrashRouteBucket>> {
        if routes.is_empty() {
            return Ok(Vec::new());
        }
        let places = terminal_codec::contract_forms::call_storage(
            self.structural_types,
            |place| self.roots.get(place).map(|(_, root_type)| *root_type),
            |value| self.tables.values.get(value).map(|row| row.scalar_type),
            structural,
        );
        canonical::substituted_routes(routes, scalars, &places, self.id)
    }

    /// Mints one `Loan` per loan of a call, at the point before it, in
    /// formal order. loans.md: "Loan resource | Exact occurrence, owner
    /// lineage, captured place, access, parent lifetime, and restoration
    /// obligation." The occurrence is the call: each loan is formed for it
    /// and ends when it returns. A call that never returns carries its
    /// loans on its terminal edge instead. Formation uses the access written
    /// by the caller, even when the callee receives weaker access.
    pub(super) fn loans(
        &mut self,
        loans: &[CallLoan],
        before: ProgramPoint,
        source: SourceOrigin,
    ) -> Vec<ObligationId> {
        loans
            .iter()
            .map(|loan| {
                let loan_source = if loan.source.span().is_some() {
                    loan.source
                } else {
                    source
                };
                self.obligation(
                    ObligationKind::Loan {
                        captured: loan.place,
                        access: loan.formation,
                        lender: loan.lender,
                    },
                    before,
                    loan_source,
                )
            })
            .collect()
    }

    pub(super) fn terminal_loan_dispositions(
        loans: &[ObligationId],
        fate: terminal_check_tables::edges::Fate,
    ) -> Vec<terminal_check_tables::edges::Disposition> {
        loans
            .iter()
            .map(|loan| terminal_check_tables::edges::Disposition {
                obligation: *loan,
                fate,
            })
            .collect()
    }

    /// What an exclusive loan's callee may have stored: anything beneath the
    /// lent place, from the call's normal continuation on. Nothing else the
    /// caller holds changes, so siblings keep what they held.
    fn returned_loans(&mut self, loans: &[CallLoan], operation: OperationId) -> Checked<()> {
        for loan in loans {
            if loan.lent.is_exclusive() {
                self.unknown_contents(loan.place, operation)?;
                if matches!(loan.lender, Lender::Owner) {
                    self.owner_changes
                        .push(super::places::OwnerChange::Returned(loan.place));
                }
            }
        }
        Ok(())
    }

    fn outcome(&self, callee: MachineId) -> Checked<&'_ Outcome> {
        terminal_check_tables::row(self.outcomes, callee, self.id, Construct::Machine)
    }

    /// A call loses its normal continuation only through its visible contract
    /// or a boundary admission that excludes normal return.
    fn completes_normally(
        &mut self,
        callable: &CallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
        signature: &Signature,
        arguments: &Arguments,
    ) -> Checked<bool> {
        if signature.operational.must_crash
            || crate::body::inhabitation::excludes_result(
                &self.records.inhabitation,
                signature.result,
            )
        {
            return Ok(false);
        }
        if self.published_postcondition_is_false(signature, arguments)? {
            return Ok(false);
        }
        // Requirement routing does not publish the chosen body's outcome.
        // Keep the continuation governed by that declared contract.
        if required_contract.is_some() {
            return Ok(true);
        }
        Ok(match callable {
            CallTarget::Selected { .. } | CallTarget::Machine(_) => true,
            CallTarget::Boundary { boundary, .. } => {
                self.signatures.completion(*boundary, self.id)?
                    == semantic_vocabulary::BoundaryCompletion::NormalReturn
            }
        })
    }

    /// Bind genuine scalar formals once, with their exact declared carriers.
    /// A callee result ID cannot acquire a caller constant with the same number.
    fn published_postcondition_is_false(
        &mut self,
        signature: &crate::body::Signature,
        arguments: &Arguments,
    ) -> Checked<bool> {
        if signature.ensures.is_empty() {
            return Ok(false);
        }
        let ids = signature.formal_values();
        let mut relevant = arguments.actuals.iter();
        let mut erased = arguments.erased.iter();
        let mut bindings = Vec::with_capacity(signature.parameters.len());
        for (position, value_type) in signature.parameters.iter().enumerate() {
            if signature.is_erased(position) {
                let width = signature
                    .borrowed(position)
                    .map_or(usize::from(value_type.scalar().is_some()), |formal| {
                        formal.proof_fields.len()
                    });
                for offset in 0..width {
                    let supplied = erased
                        .next()
                        .ok_or_else(|| self.internal("missing erased call actual"))?;
                    let id = ids[position]
                        .and_then(|first| {
                            semantic_vocabulary::ValueId::new(first.get() + offset as u64)
                        })
                        .ok_or_else(|| self.internal("erased call input has no scalar identity"))?;
                    let known =
                        terminal_semantics::inhabitation::known_scalar_value_with(supplied, |id| {
                            self.known_scalar(id)
                        });
                    bindings.push((id, known));
                }
                continue;
            }
            let actual = relevant
                .next()
                .ok_or_else(|| self.internal("missing call actual"))?;
            let known = match actual {
                Actual::Value(value) => self.known_scalar(*value),
                Actual::Place(_) => None,
            };
            if let ValueType::Scalar(expected, _) = value_type
                && signature.borrowed(position).is_none()
                && let Some(id) = ids[position]
            {
                bindings.push((id, known.filter(|(actual, _)| actual == expected)));
            }
        }
        if relevant.next().is_some() || erased.next().is_some() {
            return Err(self.internal("extra call actuals in postcondition substitution"));
        }
        if bindings.len() > 1 && !bindings.is_sorted_by_key(|(id, _)| *id) {
            bindings.sort_unstable_by_key(|(id, _)| *id);
        }
        Ok(terminal_semantics::inhabitation::predicates_are_false_with(
            &signature.ensures,
            |formal| {
                bindings
                    .binary_search_by_key(&formal, |(id, _)| *id)
                    .ok()
                    .and_then(|index| bindings[index].1)
            },
        ))
    }

    fn known_scalar(
        &mut self,
        value: ValueId,
    ) -> Option<(
        semantic_vocabulary::ScalarType,
        semantic_vocabulary::IntegerValue,
    )> {
        let values = &self.tables.values;
        let operation_locations = &self.operation_locations;
        let blocks = &self.blocks;
        let types = DraftScalarValues { values };
        let constants = &mut self.scalar_constants;
        while constants.registered_count() < values.len() {
            let id = ValueId::new(
                u64::try_from(constants.registered_count())
                    .ok()?
                    .checked_add(1)?,
            )?;
            values.get(id)?;
            if !constants.register(id) {
                return None;
            }
        }
        constants.value(value, |value| {
            let row = values.get(value)?;
            if row.rigid.is_some() {
                return None;
            }
            // A draft join can still gain arrivals. Only already-emitted
            // operation definitions are stable enough to memoize here.
            let terminal_check_tables::values::ValueOrigin::Operation(operation) = row.origin
            else {
                return None;
            };
            let (block, ordinal) = operation_locations.get(operation)?.as_ref()?;
            let operation = blocks.get(*block)?.operations.get(*ordinal)?;
            terminal_semantics::scalar_operation_origin(operation, value, &types)
        })
    }

    /// A call with no normal completion, wherever it is written: the
    /// arguments, then the invocation as the block's terminator, with the
    /// callee's routes substituted as its crash continuations and one
    /// `CrashCoverage` obligation per surviving cause at this site. One
    /// path serves both declaration classes, as `call` does for calls that
    /// return: a machine no path of which returns is `InvokeNoNormal`, and a
    /// boundary requirement that completes externally is
    /// `ExternalCompletion` (calls_and_outcomes.md, "External process exit":
    /// "a terminal transfer retaining the exact requirement and ordered
    /// arguments, with no normal successor, return postconditions, or
    /// implicit cleanup").
    ///
    /// Nothing of this machine runs after the transfer, so nothing is
    /// retired, restored or cleaned up on its edge (terminal-psi
    /// ownership.md: process exit "creates no return value, consumption
    /// receipt, cleanup successor, or post-exit frontier").
    fn invoke_no_normal(
        &mut self,
        target: EvaluatedCallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
        signature: &Signature,
        arguments: Arguments,
        outcome: &Outcome,
        acknowledgement: terminal_psi::CallAcknowledgement,
        source: SourceOrigin,
        static_reach_binding: Option<u32>,
        static_reach_arguments: &[terminal_psi::static_reach::StaticReachArgument],
        forwarded_binders: &[(u32, u32)],
    ) -> Checked<()> {
        if let EvaluatedCallTarget::Boundary { boundary } = target {
            return self.invoke_boundary_no_normal(boundary, arguments, acknowledgement, source);
        }
        let EvaluatedCallTarget::Machine(machine) = target else {
            return Err(
                self.internal("runtime callable has no no-normal public completion contract")
            );
        };
        // This invocation retains the caller activation and the lent storage.
        // It has no normal continuation at which a loan could be restored or
        // its contents observed, but formation still owes the ordinary access
        // and overlap judgments at the exact call site.
        let site = self.current()?;
        let before = self.here()?;
        let loans = self.loans(&arguments.loans, before, source);
        let edge = self.no_successor_edge(
            Self::terminal_loan_dispositions(&loans, terminal_check_tables::edges::Fate::Consumed),
            source,
        )?;
        let requirements = self.invocation(
            InvocationSite::InvokeNoNormal(edge),
            target,
            required_contract,
            signature.requires.len(),
            &arguments.actuals,
            before,
            source,
            acknowledgement,
        )?;
        for bucket in &outcome.crash_routes {
            self.obligation(
                ObligationKind::CrashCoverage {
                    site: CrashSite::Block(site),
                    cause: bucket.cause,
                },
                before,
                source,
            );
        }
        let structural_arguments =
            self.structural_arguments(arguments.structural, ExecutionSite::Block(site), source)?;
        let crash_continuations = self.crash_continuations(
            &outcome.crash_routes,
            &arguments.scalars,
            &structural_arguments,
        )?;
        if !static_reach_arguments.is_empty() {
            self.outputs.static_reach_applications.push(
                terminal_psi::static_reach::StaticReachApplication {
                    caller: self.id,
                    site: InvocationSite::InvokeNoNormal(edge),
                    callee: machine,
                    arguments: static_reach_arguments.to_vec(),
                },
            );
        }
        let _ = forwarded_binders;
        self.terminate(Terminator::InvokeNoNormal {
            edge,
            static_reach_binding,
            required_contract: self
                .signatures
                .canonical_contract(required_contract, self.id)?,
            callee: machine,
            structural_arguments: structural_arguments.into(),
            arguments: (arguments.scalars).into(),
            erased_arguments: (arguments.erased).into(),
            erased_proof_arguments: (arguments.proofs).into(),
            claim_transfers: terminal_psi::ThinList::new(),
            requirement_obligations: (requirements).into(),
            crash_continuations: crash_continuations.into(),
        })
    }

    /// The invocation row of one call and its `CallRequirement` obligations,
    /// one per callee `requires` clause, created at the point before it.
    pub(super) fn invocation(
        &mut self,
        site: InvocationSite,
        target: EvaluatedCallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
        clauses: usize,
        actuals: &[Actual],
        before: ProgramPoint,
        source: SourceOrigin,
        acknowledgement: terminal_psi::CallAcknowledgement,
    ) -> Checked<Vec<ObligationId>> {
        self.call_formations.push(terminal_psi::CallFormation {
            site: match site {
                InvocationSite::Operation(operation) => {
                    terminal_psi::CallSite::Operation(operation)
                }
                InvocationSite::InvokeNoNormal(edge) | InvocationSite::ExternalCompletion(edge) => {
                    terminal_psi::CallSite::Edge(edge)
                }
                InvocationSite::Cleanup { .. } => {
                    return Err(self.internal(
                        "an owned cleanup invocation cannot use an ordinary source-call formation",
                    ));
                }
            },
            acknowledgement,
            tail_callee: None,
        });
        {}
        let invocation = self.tables.invocations.push(InvocationRow {
            required_contract: self
                .signatures
                .canonical_contract(required_contract, self.id)?,
            site,
            callee: match target {
                EvaluatedCallTarget::Machine(machine) => {
                    Callee::Declared(semantic_vocabulary::TargetMachineCallable::Machine(machine))
                }
                EvaluatedCallTarget::Selected { callable, .. } => Callee::Selected { callable },
                EvaluatedCallTarget::Boundary { boundary, .. } => Callee::Declared(
                    semantic_vocabulary::TargetMachineCallable::Boundary(boundary),
                ),
            },
            actuals: actuals.to_vec().into(),
            requirements: Default::default(),
        });
        if clauses == 0 {
            return Ok(Vec::new());
        }
        let mut requirements = Vec::with_capacity(clauses);
        for clause in 0..clauses {
            let clause = self.position(clause)?;
            requirements.push(self.obligation(
                ObligationKind::CallRequirement { invocation, clause },
                before,
                source,
            ));
        }
        let id = self.id;
        self.tables
            .invocations
            .get_mut(invocation)
            .ok_or(Refusal {
                reason: RefusalReason::ForeignIdentity,
                site: terminal_check_tables::RefusalSite::Machine(
                    id,
                    Construct::Invocation(invocation),
                ),
                source_span: None,
                detail: Box::from("invocation is past the end of this machine"),
                obligation: None,
            })?
            .requirements = requirements.clone().into();
        Ok(requirements)
    }

    pub(super) fn call(
        &mut self,
        callee: &CallTarget,
        required_contract: Option<semantic_vocabulary::ContractId>,
        arguments: &[Expression],
        designated: Option<crate::body::DesignatedOperands>,
        result: Option<ValueType>,
        (
            source,
            static_reach_binding,
            static_reach_arguments,
            forwarded_binders,
            proof_arguments,
        ): (
            SourceOrigin,
            Option<u32>,
            &[terminal_psi::static_reach::StaticReachArgument],
            &[(u32, u32)],
            &[crate::body::ProofSupply],
        ),
        acknowledgement: terminal_psi::CallAcknowledgement,
    ) -> Evaluation<Value> {
        if designated.is_some() && !matches!(callee, CallTarget::Boundary { .. }) {
            return Err(self.internal("designated operands on a call that is no boundary call"));
        }
        let signature = self.target_signature(callee, required_contract)?;
        let outcome = self.target_outcome(callee, required_contract, &signature)?;
        if matches!(callee, CallTarget::Boundary { .. })
            && self.signature.termination != crate::Termination::Silent
            && signature.termination == crate::Termination::Silent
        {
            return Err(refuse(
                self.id,
                Construct::Machine,
                Unserved::Call(
                    "termination promise invokes a callable without a termination guarantee at the boundary",
                ),
            ));
        }
        // Capture the code value before any argument can write its backing.
        // Both returning and terminal calls consume this same evaluated plan.
        let target = continuing!(self.evaluated_target(callee));
        let realized_clauses: Vec<semantic_vocabulary::Proposition> =
            if let EvaluatedCallTarget::Machine(callee_id) = target
                && !self.tables.realized_guarantees.is_empty()
            {
                self.tables
                    .realized_guarantees
                    .iter()
                    .filter(|realized| realized.callee == callee_id)
                    .map(|realized| realized.statement.clone())
                    .collect()
            } else {
                Vec::new()
            };
        let mut arguments = continuing!(self.arguments(&signature, &realized_clauses, arguments));
        // A boundary requirement (other than canonical external completion) or a
        // runtime callable whose declared result is proved uninhabited keeps its
        // exact call operation, then eliminates the impossible result place so
        // no normal continuation or cleanup edge follows.
        let empty_operation_result = crate::body::inhabitation::excludes_result(
            &self.records.inhabitation,
            signature.result,
        ) && match target {
            EvaluatedCallTarget::Selected { .. } => true,
            EvaluatedCallTarget::Boundary { boundary } => {
                self.boundaries.completion(boundary)
                    == Some(semantic_vocabulary::BoundaryCompletion::NormalReturn)
            }
            EvaluatedCallTarget::Machine(_) => false,
        };
        if !empty_operation_result
            && !self.completes_normally(callee, required_contract, &signature, &arguments)?
        {
            if !proof_arguments.is_empty() {
                return Err(refuse(
                    self.id,
                    Construct::Machine,
                    Unserved::Call(
                        "logical arguments on a nonreturning invocation need their exact proof site",
                    ),
                ));
            }
            if designated.is_some() {
                return Err(self.internal("designated operands on a call that never returns"));
            }
            self.invoke_no_normal(
                target,
                required_contract,
                &signature,
                arguments,
                &outcome,
                acknowledgement,
                source,
                static_reach_binding,
                static_reach_arguments,
                forwarded_binders,
            )?;
            return Ok(Reached::Ended(source));
        }
        if let EvaluatedCallTarget::Machine(callee_id) = target
            && self.non_tail_component.binary_search(&callee_id).is_ok()
        {
            let rank_structural = if arguments.structural.is_empty() {
                Vec::new()
            } else {
                self.structural_arguments(
                    arguments.structural.clone(),
                    ExecutionSite::Block(self.current()?),
                    source,
                )?
            };
            self.check_non_tail_rank(callee_id, &arguments.scalars, &rank_structural, source)?;
        }
        let before = self.here()?;
        let operation = self.operation_identity(source);
        let theorem_count = match callee {
            CallTarget::Machine(callee) => {
                if self.signatures.theorems.is_empty() {
                    0
                } else {
                    self.signatures
                        .theorems
                        .iter()
                        .filter(|parameter| parameter.machine == *callee)
                        .count()
                }
            }
            _ if proof_arguments.is_empty() => 0,
            _ => return Err(self.internal("logical arguments require their exact declared callee")),
        };
        if theorem_count != proof_arguments.len() {
            return Err(self.internal("call lost its complete ordered theorem supplies"));
        }
        for (position, proof) in proof_arguments.iter().enumerate() {
            self.outputs
                .theorem_citations
                .push(terminal_psi::TheoremCitation {
                    machine: self.id,
                    site: InvocationSite::Operation(operation),
                    proof_position: self.position(position)?,
                    source: proof.source,
                    derivations: Vec::new(),
                    instantiation: proof
                        .instantiation
                        .iter()
                        .map(|source| terminal_psi::TheoremInstantiation {
                            source: *source,
                            derivations: Vec::new(),
                        })
                        .collect(),
                });
        }

        if let Some(designated) = designated {
            self.outputs.designated.push((operation, designated));
        }
        if let CallTarget::Boundary {
            installed_interrupt: Some(site),
            ..
        } = callee
        {
            self.outputs.installed_interrupts.push((operation, *site));
        }
        let requirements = self.invocation(
            InvocationSite::Operation(operation),
            target,
            required_contract,
            signature.requires.len(),
            &arguments.actuals,
            before,
            source,
            acknowledgement,
        )?;
        for loan in &arguments.loans {
            let loan_source = if loan.source.span().is_some() {
                loan.source
            } else {
                source
            };
            self.obligation(
                ObligationKind::Loan {
                    captured: loan.place,
                    access: loan.formation,
                    lender: loan.lender,
                },
                before,
                loan_source,
            );
        }
        for bucket in &outcome.crash_routes {
            self.obligation(
                ObligationKind::CrashCoverage {
                    site: CrashSite::Operation(operation),
                    cause: bucket.cause,
                },
                before,
                source,
            );
        }
        let structural_arguments = self.structural_arguments(
            std::mem::take(&mut arguments.structural),
            ExecutionSite::Operation(operation),
            source,
        )?;
        let crash_continuations = self.crash_continuations(
            &outcome.crash_routes,
            &arguments.scalars,
            &structural_arguments,
        )?;
        let erased_arguments = std::mem::take(&mut arguments.erased);
        let erased_proof_arguments = std::mem::take(&mut arguments.proofs);
        let scalars = std::mem::take(&mut arguments.scalars);
        if let EvaluatedCallTarget::Selected { callable, .. } = target {
            self.package_invocation_site(callable, operation);
        }
        let kind = match target {
            EvaluatedCallTarget::Selected { callable, contract } => OperationKind::CallMachine {
                callee: callable,
                contract,
                arguments: (scalars).into(),
                erased_arguments: erased_arguments.into(),
                erased_proof_arguments: erased_proof_arguments.into(),
                structural_arguments: structural_arguments.into(),
                claim_transfers: terminal_psi::ThinList::new(),
                requirement_obligations: (requirements).into(),
                crash_continuations: crash_continuations.into(),
            },
            EvaluatedCallTarget::Boundary { boundary } => {
                if !erased_arguments.is_empty() || !erased_proof_arguments.is_empty() {
                    return Err(self.internal("boundary call cannot discard erased actuals"));
                }
                OperationKind::BoundaryCall {
                    boundary,
                    arguments: (scalars).into(),
                    structural_arguments: structural_arguments.into(),
                    completion_receipts: terminal_psi::ThinList::new(),
                    requirement_obligations: (requirements).into(),
                }
            }
            EvaluatedCallTarget::Machine(callee) => match result {
                Some(ValueType::Scalar(..)) if structural_arguments.is_empty() => {
                    OperationKind::Call {
                        callee,
                        arguments: (scalars).into(),
                        erased_arguments: erased_arguments.into(),
                        erased_proof_arguments: erased_proof_arguments.into(),
                        requirement_obligations: (requirements).into(),
                        crash_continuations: crash_continuations.into(),
                    }
                }
                Some(ValueType::Scalar(..)) => OperationKind::CallStructuralScalar {
                    callee,
                    arguments: (scalars).into(),
                    erased_arguments: erased_arguments.into(),
                    erased_proof_arguments: erased_proof_arguments.into(),
                    structural_arguments: structural_arguments.into(),
                    claim_transfers: terminal_psi::ThinList::new(),
                    requirement_obligations: (requirements).into(),
                    crash_continuations: crash_continuations.into(),
                },
                None => OperationKind::CallUnit {
                    callee,
                    arguments: (scalars).into(),
                    erased_arguments: erased_arguments.into(),
                    erased_proof_arguments: erased_proof_arguments.into(),
                    structural_arguments: structural_arguments.into(),
                    claim_transfers: terminal_psi::ThinList::new(),
                    requirement_obligations: (requirements).into(),
                    crash_continuations: crash_continuations.into(),
                },
                Some(ValueType::Record(..)) => OperationKind::CallStructuralWithScalarArguments {
                    callee,
                    arguments: (scalars).into(),
                    erased_arguments: erased_arguments.into(),
                    erased_proof_arguments: erased_proof_arguments.into(),
                    structural_arguments: structural_arguments.into(),
                    claim_transfers: terminal_psi::ThinList::new(),
                    requirement_obligations: (requirements).into(),
                    crash_continuations: crash_continuations.into(),
                    selected_evidence: terminal_psi::ThinList::new(),
                },
            },
        };
        let result = if empty_operation_result {
            signature.result
        } else {
            result
        };
        let value = match result {
            Some(ValueType::Scalar(scalar_type, _)) => {
                self.emit(operation, Some(scalar_type), kind)?
            }
            Some(value_type @ ValueType::Record(..)) => {
                let (root, exact) = self.produce(operation, value_type, kind)?;
                self.unknown_contents(exact, operation)?;
                self.name_contents(exact, value_type)?;
                if let Some(result_place) = signature.structural_result_place() {
                    let result_types = match (signature.result, value_type) {
                        (Some(ValueType::Record(formal, ..)), ValueType::Record(actual, ..)) => {
                            Some((formal, actual))
                        }
                        _ => None,
                    };
                    for clause in signature.observing_clauses().chain(realized_clauses.iter()) {
                        self.name_result_clause_contents(
                            clause,
                            result_place,
                            exact,
                            result_types,
                        )?;
                    }
                }
                Value::Record(root)
            }
            None => self.emit(operation, None, kind)?,
        };
        let canonical_contract = self
            .signatures
            .canonical_contract(required_contract, self.id)?;
        let Some(emitted) = self.draft()?.operations.last_mut() else {
            return Err(self.internal("a call emitted no operation"));
        };
        if emitted.id != operation {
            return Err(self.internal("a selected contract lost its exact call operation"));
        }
        emitted.required_contract = canonical_contract;
        emitted.static_reach_binding = static_reach_binding;
        if !static_reach_arguments.is_empty() {
            let EvaluatedCallTarget::Machine(callee) = target else {
                return Err(
                    self.internal("a static callback application has no exact machine call")
                );
            };
            self.outputs.static_reach_applications.push(
                terminal_psi::static_reach::StaticReachApplication {
                    caller: self.id,
                    site: InvocationSite::Operation(operation),
                    callee,
                    arguments: static_reach_arguments.to_vec(),
                },
            );
        }
        if !forwarded_binders.is_empty() && !matches!(target, EvaluatedCallTarget::Machine(_)) {
            return Err(self.internal("a forwarded callback call has no exact machine callee"));
        }
        self.returned_loans(&arguments.loans, operation)?;
        if empty_operation_result {
            let Value::Record(root) = value else {
                return Err(self.internal("an empty-result call produced no structural place"));
            };
            let edge = self.edge(terminal_check_tables::edges::Destination::NoNormal, source)?;
            self.terminate(Terminator::EliminateEmpty {
                edge,
                source: root,
                path: Vec::new(),
            })?;
            return Ok(Reached::Ended(source));
        }
        if !arguments.homes.is_empty() {
            self.retire_homes(&arguments.homes, source)?;
        }
        Ok(Reached::Value(value))
    }
}

/// Immutable scalar declarations borrowed separately from the mutable cache.
struct DraftScalarValues<'a> {
    values: &'a terminal_check_tables::MachineValues,
}

impl terminal_semantics::ValueTypes for DraftScalarValues<'_> {
    fn value_type(&self, value: ValueId) -> Option<semantic_vocabulary::ScalarType> {
        let row = self.values.get(value)?;
        row.rigid.is_none().then_some(row.scalar_type)
    }
}
