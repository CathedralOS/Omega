// We drive prepare, step, park, answer, lease, and completion transitions
// between a caller and its owned child activation frames.

use super::{StepControl, publication_slot, results::RetainedBacking};
use crate::TerminalInterpretError;
use crate::boundary::errors::malformed;
use crate::engine::execution::{
    CompletedReturn, OperationFlow, SuspendedCallResult, TerminalExecution, TerminatorFlow,
};
use crate::frame_store::ParkedFrames;
use crate::storage::runtime_rows::RuntimeRows;
use crate::storage::structural_storage::StorageLoans;
use terminal_psi::{
    BoundaryMachineDeclaration, ClaimTransfer, Operation, OperationKind,
    TerminalPreparedActivationEntry,
};
use terminal_semantics::calls::owned_activation::{self, StepShape};

type ResultBackings = crate::storage::reference::ReferenceBackingRows;

struct Parked {
    selected: TerminalPreparedActivationEntry,
    backing: RetainedBacking,
    result_backings: ResultBackings,
    frames: ParkedFrames,
    // Bind each byte-backed return address to its original checked block site
    // so corrupted backing bytes cannot redirect resume to another operation.
    resume_sites: Vec<Option<semantic_vocabulary::OperationId>>,
    spills: super::spills::ScalarSpills,
    control: StepControl,
}

struct Running {
    shape: StepShape,
    operation: Operation, // Caller's `step` operation, used to publish parked/returned outcomes.
    root: usize,          // Call-stack arena index of the worker's entry frame.
    backing: RetainedBacking,
    /// Borrowed execution backing for a running `Split` segment; held across
    /// interpreter budget pauses and released only when the step parks or
    /// returns.
    execution_backing: Option<RetainedBacking>,
    result_backings: ResultBackings,
    caller_control: Option<StepControl>, // Saved enclosing `owned_step` for nested caller-owned activations.
}

pub(crate) struct OwnedActivations {
    parked: RuntimeRows<u64, Parked>, // Keyed by monotonic owner token stored in `HostStructuralPayload::Activation`.
    running: Vec<Running>, // Stack of currently stepped child activations (innermost last).
    next_token: u64,       // Monotonic token counter; never reused.
}

impl OwnedActivations {
    #[inline]
    pub(crate) fn new_local(account: Option<&crate::storage::runtime_rows::LocalAccount>) -> Self {
        Self {
            parked: RuntimeRows::new_local(account),
            running: Vec::new(),
            next_token: 0,
        }
    }

    fn insert(&mut self, parked: Parked) -> Result<u64, TerminalInterpretError> {
        self.next_token = self.next_token.checked_add(1).ok_or(malformed())?;
        self.parked.insert_vacant(self.next_token, parked)?;
        Ok(self.next_token)
    }

    pub(crate) fn result_backings(&self, home: usize) -> Option<&ResultBackings> {
        let running = self.running.last()?;
        (running.root == home).then_some(&running.result_backings)
    }

    pub(crate) fn holds_byte_loan(
        &self,
        matches: impl Fn(&crate::storage::byte_sequences::binding::ByteSequenceBinding) -> bool,
    ) -> bool {
        let backings = self
            .parked
            .values()
            .map(|parked| &parked.backing)
            .chain(self.running.iter().map(|running| &running.backing))
            .chain(
                self.running
                    .iter()
                    .filter_map(|running| running.execution_backing.as_ref()),
            );
        backings.into_iter().any(|backing| {
            matches!(backing.binding(), super::results::RetainedDescriptor::Bytes(binding) if matches(binding))
        }) || self.parked.values().any(|parked| {
            matches!(&parked.control, StepControl::Answered(answer)
                if answer.1.completed.byte_sequence.as_ref().is_some_and(&matches))
        })
    }

    pub(crate) fn retain_storage(&self, kept: &mut StorageLoans) {
        for parked in self.parked.values() {
            parked.backing.retain_storage(kept);
            for source in parked.result_backings.all_items() {
                source.retain_storage(kept);
            }
            parked.control.retain_storage(kept);
        }
        for running in &self.running {
            running.backing.retain_storage(kept);
            if let Some(execution) = &running.execution_backing {
                execution.retain_storage(kept);
            }
            for source in running.result_backings.all_items() {
                source.retain_storage(kept);
            }
            if let Some(control) = &running.caller_control {
                control.retain_storage(kept);
            }
        }
    }
}

impl StepControl {
    pub(crate) fn retain_storage(&self, kept: &mut StorageLoans) {
        match self {
            Self::Running => {}
            Self::Waiting(parked) | Self::Leased(parked) => {
                if let Some(referent) = parked
                    .lease
                    .as_ref()
                    .and_then(|lease| lease.referent.as_ref())
                {
                    kept.reference(referent);
                }
            }
            Self::Answered(answer) => {
                let reply = &answer.1.completed;
                if let crate::TerminalExecutionResult::Structural(value) = &reply.value {
                    kept.value(&value.value);
                }
                if let Some(binding) = &reply.byte_sequence {
                    kept.byte_binding(binding);
                }
                if let Some(view) = &reply.element_view {
                    view.retain_storage(kept);
                }
            }
        }
    }
}

impl TerminalExecution<'_> {
    fn save_activation_frames(
        &mut self,
        root: usize,
        backing: &RetainedBacking,
    ) -> Result<(ParkedFrames, Vec<Option<semantic_vocabulary::OperationId>>), TerminalInterpretError>
    {
        let worker = self.take_frame(SuspendedCallResult::Unit, Vec::new())?;
        let (caller, frames) = self.call_stack.park(root, worker).ok_or(malformed())?;
        self.restore_return_caller(caller);
        let homes: Vec<_> = self.call_stack.parked_homes(&frames).collect();
        let mut sites = Vec::with_capacity(homes.len());
        for (index, home) in homes.into_iter().enumerate() {
            let saved = self.call_stack.get_mut(home).ok_or(malformed())?;
            let position = std::mem::take(&mut saved.next_operation);
            let body = self
                .program
                .machine_body(saved.current_machine)
                .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
            let block_slot = body
                .block_slot(saved.current)
                .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
            if position > body.block_operation_count(block_slot) {
                return Err(malformed());
            }
            sites.push(
                body.operation_header_at(block_slot, position)
                    .map(|header| header.id),
            );
            backing.put_position(self, index, position)?;
        }
        Ok((frames, sites))
    }

    fn restore_activation_positions(
        &mut self,
        parked: &Parked,
    ) -> Result<(), TerminalInterpretError> {
        let homes: Vec<_> = self.call_stack.parked_homes(&parked.frames).collect();
        if homes.len() != parked.resume_sites.len() {
            return Err(malformed());
        }
        for (index, (home, site)) in homes.into_iter().zip(&parked.resume_sites).enumerate() {
            let position = parked.backing.position(self, index)?;
            let saved = self.call_stack.get_mut(home).ok_or(malformed())?;
            let body = self
                .program
                .machine_body(saved.current_machine)
                .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
            let block_slot = body
                .block_slot(saved.current)
                .ok_or(TerminalInterpretError::VerifiedBlockMissing)?;
            if position > body.block_operation_count(block_slot)
                || body
                    .operation_header_at(block_slot, position)
                    .map(|header| header.id)
                    != *site
            {
                return Err(malformed());
            }
            saved.next_operation = position;
        }
        Ok(())
    }

    pub(super) fn prepare_activation(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::BoundaryCall {
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        let program = std::sync::Arc::clone(&self.program);
        let shape = owned_activation::prepare_shape(&program.catalogs, boundary)
            .map_err(|_| malformed())?;
        let (retained, inputs) = structural_arguments.split_last().ok_or(malformed())?;
        let formal = boundary.structural_parameters.last().ok_or(malformed())?;
        let backing = RetainedBacking::capture(self, retained, formal, shape.retained_carrier)?;
        if !super::funding::supports(self, shape.selected, &backing)? {
            self.return_preparation_inputs(operation, &shape, &backing)?;
            return Ok(OperationFlow::Advance);
        }
        let worker = shape.selected.entry_machine;
        let callee = program.verified_machine(worker)?;
        let result_backings = self.with_scalar_arguments(arguments, |execution, scalars| {
            let scalars = scalars?;
            let prepared = execution.prepare_structural_call_arguments(worker, inputs)?;
            let result_backings = match callee.result.structural() {
                Some(result) if !result.reference_sources.is_empty() => {
                    let views =
                        execution.bind_call_access_views(worker, inputs, &prepared.values)?;
                    execution.bind_reference_return_backings(
                        &callee.structural_parameters,
                        result,
                        &prepared.values,
                        &prepared.aggregate_backings,
                        &prepared.primitive_loans,
                        &prepared.element_views,
                        &prepared.byte_sequences,
                        &views,
                    )?
                }
                Some(_) | None => ResultBackings::default(),
            };

            // Both declarations use the same first source argument. Receipts for
            // the retained descriptor are settled in the caller, not given to Entry.
            let transfers: Vec<_> = completion_receipts
                .iter()
                .filter(|receipt| (receipt.argument_index as usize) < inputs.len())
                .map(|receipt| ClaimTransfer {
                    claim: receipt.claim,
                    argument_index: receipt.argument_index,
                    path: receipt.path.clone(),
                })
                .collect();
            execution.enter_call(
                worker,
                callee,
                scalars,
                inputs,
                prepared,
                &transfers,
                SuspendedCallResult::Unit,
            )?;
            Ok(result_backings)
        })?;
        let root = self.call_stack.current();
        // enter_call advanced the caller's prepare site but did not execute Entry.
        let (frames, resume_sites) = self.save_activation_frames(root, &backing)?;
        let spills = super::spills::ScalarSpills::save(self, &backing, &frames, true)?;
        self.consume_activation_input(operation, retained)?;
        let token = self.owned_activations.insert(Parked {
            control: StepControl::Running,
            selected: shape.selected,
            result_backings,
            backing,
            frames,
            resume_sites,
            spills,
        })?;
        self.issue_activation_owner(operation, shape.ready, shape.owner, token)?;
        Ok(OperationFlow::Redispatch)
    }

    pub(super) fn step_activation(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::BoundaryCall {
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        let (owner, execution_argument) = match structural_arguments.as_slice() {
            [owner] => (owner, None),
            [owner, execution] => (owner, Some(execution)),
            _ => return Err(malformed()),
        };
        let token = self.activation_token(owner)?;
        let parked_selected = {
            let parked = self
                .owned_activations
                .parked
                .get(&token)
                .ok_or(malformed())?;
            if matches!(
                parked.control,
                StepControl::Waiting(_) | StepControl::Leased(_)
            ) {
                return Err(malformed());
            }
            parked.selected
        };
        let shape = owned_activation::step_shape(
            &self.program.catalogs,
            boundary,
            parked_selected.preparation,
        )
        .map_err(|_| malformed())?;
        let execution_backing = if let Some(execution) = execution_argument {
            let (rejected_case, rejected_owner) = shape.rejected.ok_or(malformed())?;
            let carrier = shape.execution_carrier.ok_or(malformed())?;
            let formal = boundary.structural_parameters.get(1).ok_or(malformed())?;
            let backing = RetainedBacking::capture(self, execution, formal, carrier)?;
            if !super::funding::supports_execution(self, parked_selected, &backing)? {
                self.consume_activation_input(operation, owner)?;
                self.issue_activation_owner(operation, rejected_case, rejected_owner, token)?;
                return Ok(OperationFlow::Advance);
            }
            Some(backing)
        } else {
            if shape.rejected.is_some() {
                return Err(malformed());
            }
            None
        };
        self.consume_activation_input(operation, owner)?;
        let parked = self
            .owned_activations
            .parked
            .remove(&token)
            .ok_or(malformed())?;
        self.restore_activation_positions(&parked)?;
        parked.spills.restore(self, &parked.backing)?;
        let caller = self.take_frame(SuspendedCallResult::Unit, Vec::new())?;
        let root = parked.frames.root();
        let worker = self
            .call_stack
            .enter_parked(caller, parked.frames)
            .ok_or(malformed())?;
        self.restore_return_caller(worker);
        let position = self.next_operation;
        match &parked.control {
            StepControl::Running if position == 0 => {}
            StepControl::Answered(answer)
                if self
                    .program
                    .machine_body(self.current_machine)
                    .ok_or(TerminalInterpretError::VerifiedBlockMissing)?
                    .operation_header_at_block_id(self.current, position)
                    .is_some_and(|header| header.id == answer.0.site.operation) => {}
            StepControl::Running
            | StepControl::Waiting(_)
            | StepControl::Leased(_)
            | StepControl::Answered(_) => return Err(malformed()),
        }
        let caller_control = self.owned_step.replace(parked.control);
        self.owned_activations.running.push(Running {
            root,
            shape,
            backing: parked.backing,
            execution_backing,
            result_backings: parked.result_backings,
            operation: operation.clone(),
            caller_control,
        });
        Ok(OperationFlow::Redispatch)
    }

    pub(super) fn publish_parked_activation(
        &mut self,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let running = self.owned_activations.running.pop().ok_or(malformed())?;
        let control =
            std::mem::replace(&mut self.owned_step, running.caller_control).ok_or(malformed())?;
        let (frames, resume_sites) = self.save_activation_frames(running.root, &running.backing)?;
        let spills = super::spills::ScalarSpills::save(self, &running.backing, &frames, false)?;
        let token = self.owned_activations.insert(Parked {
            selected: running.shape.selected,
            backing: running.backing,
            result_backings: running.result_backings,
            frames,
            resume_sites,
            spills,
            control,
        })?;
        self.issue_activation_owner(
            &running.operation,
            running.shape.parked,
            running.shape.owner,
            token,
        )?;
        self.next_operation += 1;
        Ok(OperationFlow::Redispatch)
    }

    pub(crate) fn returning_owned_activation(&self) -> bool {
        self.owned_activations
            .running
            .last()
            .is_some_and(|running| running.root == self.call_stack.current())
    }

    pub(crate) fn finish_owned_activation(
        &mut self,
        completed: CompletedReturn,
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        let running = self.owned_activations.running.pop().ok_or(malformed())?;
        self.owned_step = running.caller_control;
        let caller = self.call_stack.pop().ok_or(malformed())?;
        self.restore_return_caller(caller);
        self.complete_activation_output(
            &running.operation,
            &running.shape,
            running.backing,
            completed,
        )?;
        self.next_operation += 1;
        Ok(TerminatorFlow::Continue)
    }

    pub(super) fn answer_activation(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::BoundaryCall {
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        let [owner, permit, ..] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let token = self.activation_token(owner)?;
        let parked = self
            .owned_activations
            .parked
            .get(&token)
            .ok_or(malformed())?;
        let StepControl::Waiting(waiting) = &parked.control else {
            return Err(malformed());
        };
        let occurrence = waiting.suspension.clone();
        let program = std::sync::Arc::clone(&self.program);
        let shape = owned_activation::resume_shape(
            &program.catalogs,
            boundary,
            parked.selected.preparation,
        )
        .map_err(|_| malformed())?;
        let slot = publication_slot(self, permit, shape.permit.anchor_identity)?;
        let reply = program
            .catalogs
            .identities
            .text(shape.permit.reply)
            .ok_or(malformed())?;
        let mut parked = self
            .owned_activations
            .parked
            .remove(&token)
            .ok_or(malformed())?;
        if parked
            .control
            .answer_from(&occurrence, &slot, reply, self, |sender| {
                sender.take_activation_answer(operation, permit, &shape.permit)
            })?
        {
            self.consume_activation_input(operation, owner)?;
            let token = self.owned_activations.insert(parked)?;
            self.issue_activation_owner(operation, shape.ready, shape.ready_field, token)?;
        } else {
            self.owned_activations.parked.insert_vacant(token, parked)?;
            self.return_mismatched_reply(operation, &shape)?;
        }
        Ok(OperationFlow::Advance)
    }

    pub(super) fn park_activation_lease(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        use terminal_psi::{StructuralAccess, StructuralTypeShape};
        let OperationKind::BoundaryCall {
            boundary: boundary_id,
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        let owner =
            self.owned_step
                .as_mut()
                .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                    "park requires a caller stepping this activation",
                ))?;
        let [request, payload] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        if !arguments.is_empty() || request.access != StructuralAccess::Owned {
            return Err(malformed());
        }
        match owner {
            StepControl::Running => {}
            StepControl::Waiting(_) | StepControl::Leased(_) => return Err(malformed()),
            StepControl::Answered(_) => {
                let StepControl::Answered(answer) = std::mem::take(owner) else {
                    unreachable!()
                };
                return self.finish_owned_park(operation, request, completion_receipts, answer.1);
            }
        }
        let shape = owned_activation::lease_park_shape(&self.program.catalogs, boundary)
            .map_err(|_| malformed())?;
        let expected_access = match shape.mode {
            owned_activation::LeaseMode::Shared => StructuralAccess::SharedBorrow,
            owned_activation::LeaseMode::Mutable => StructuralAccess::MutableBorrow,
        };
        if payload.access != expected_access {
            return Err(malformed());
        }
        let slot = publication_slot(self, request, shape.anchor_identity)?;
        let reply: std::sync::Arc<str> = self
            .program
            .catalogs
            .identities
            .text(shape.reply)
            .ok_or(malformed())?
            .into();
        let payload_type: std::sync::Arc<str> = self
            .program
            .catalogs
            .identities
            .text(shape.payload)
            .ok_or(malformed())?
            .into();
        let mut ref_type = None;
        for value_type in &self.program.catalogs.types.structural_types {
            if let StructuralTypeShape::Reference { referent, access } = value_type.shape
                && referent == shape.payload_type
            {
                if access == expected_access {
                    ref_type = Some(value_type.id);
                    break;
                }
                if expected_access == StructuralAccess::MutableBorrow
                    && access == StructuralAccess::SharedBorrow
                    && ref_type.is_none()
                {
                    ref_type = Some(value_type.id);
                }
            }
        }
        let referent = if let Some(ref_type) = ref_type {
            let mut cursor = self.local_structural_identities.cursor();
            let prepared = self.capture_reference(payload, ref_type, &[], None, &mut cursor)?;
            self.local_structural_identities.commit_cursor(cursor);
            Some(prepared.referent)
        } else {
            None
        };
        let site = crate::TerminalEffectWait {
            program: self.program.identity.clone(),
            machine: self.current_machine,
            block: self.current,
            operation: operation.id,
            boundary: *boundary_id,
        };
        let occurrence = crate::suspension::ParkOccurrence::fresh(
            self.local_structural_identities.exposure_namespace,
            &mut self.last_park,
        )?;
        self.owned_step
            .as_mut()
            .ok_or(malformed())?
            .park_with_lease(
                crate::TerminalSuspension { site, occurrence },
                slot,
                reply,
                super::ParkedLease {
                    mode: shape.mode,
                    payload_type,
                    referent,
                },
            )?;
        self.publish_parked_activation()
    }

    pub(super) fn open_activation_lease(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::BoundaryCall {
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        let [owner, permit] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let token = self.activation_token(owner)?;
        let parked = self
            .owned_activations
            .parked
            .get(&token)
            .ok_or(malformed())?;
        let StepControl::Waiting(waiting) = &parked.control else {
            return Err(malformed());
        };
        let occurrence = waiting.suspension.clone();
        let program = std::sync::Arc::clone(&self.program);
        let shape = owned_activation::open_lease_shape(
            &program.catalogs,
            boundary,
            parked.selected.preparation,
        )
        .map_err(|_| malformed())?;
        let slot = publication_slot(self, permit, shape.anchor_identity)?;
        let payload_type = program
            .catalogs
            .identities
            .text(shape.payload)
            .ok_or(malformed())?;
        let reply_type = program
            .catalogs
            .identities
            .text(shape.reply)
            .ok_or(malformed())?;
        let mut parked = self
            .owned_activations
            .parked
            .remove(&token)
            .ok_or(malformed())?;
        if parked
            .control
            .open_lease(&occurrence, &slot, shape.mode, payload_type, reply_type)
        {
            self.consume_activation_inputs(operation, &[owner, permit])?;
            let token = self.owned_activations.insert(parked)?;
            self.issue_activation_owner(operation, shape.leased, shape.leased_field, token)?;
        } else {
            self.owned_activations.parked.insert_vacant(token, parked)?;
            self.return_mismatched_lease(operation, &shape)?;
        }
        Ok(OperationFlow::Advance)
    }

    pub(super) fn lease_get_activation(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::BoundaryCall {
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        let [lease] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let token = self.activation_token_borrowed(lease)?;
        let parked = self
            .owned_activations
            .parked
            .get(&token)
            .ok_or(malformed())?;
        let shape = owned_activation::lease_get_shape(
            &self.program.catalogs,
            boundary,
            parked.selected.preparation,
        )
        .map_err(|_| malformed())?;
        let StepControl::Leased(leased) = &parked.control else {
            return Err(malformed());
        };
        let parked_lease = leased.lease.as_ref().ok_or(malformed())?;
        if parked_lease.mode != shape.mode
            || (shape.mutable_access && parked_lease.mode != owned_activation::LeaseMode::Mutable)
        {
            return Err(malformed());
        }
        let destination = operation.result.as_structural().ok_or(malformed())?;
        if destination.structural_type != shape.result_reference
            || self.structural_values.contains_key(&destination.place)
        {
            return Err(malformed());
        }
        let referent = parked_lease.referent.clone().ok_or(malformed())?;
        let loans = self.loan_completions_for_operation(operation.id)?;
        let carrier = crate::boundary::values::TerminalStructuralValue::minted(
            self.local_structural_identities.allocate()?,
            destination.structural_type,
            destination.qualifications.to_vec(),
        );
        self.reference_referents.insert(
            crate::boundary::values::StructuralRuntimePlace::from(&carrier),
            referent,
        )?;
        self.structural_values.insert(destination.place, carrier)?;
        self.track_affine_result(destination);
        self.complete_loan_custody(&loans)?;
        Ok(OperationFlow::Advance)
    }

    pub(super) fn resume_activation_lease(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::BoundaryCall {
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        let [lease, ..] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        let token = self.activation_token(lease)?;
        let parked = self
            .owned_activations
            .parked
            .get(&token)
            .ok_or(malformed())?;
        let program = std::sync::Arc::clone(&self.program);
        let shape = owned_activation::resume_lease_shape(
            &program.catalogs,
            boundary,
            parked.selected.preparation,
        )
        .map_err(|_| malformed())?;
        let payload_type = program
            .catalogs
            .identities
            .text(shape.payload)
            .ok_or(malformed())?;
        let reply_type = program
            .catalogs
            .identities
            .text(shape.reply)
            .ok_or(malformed())?;
        let mut parked = self
            .owned_activations
            .parked
            .remove(&token)
            .ok_or(malformed())?;
        if !parked
            .control
            .answer_lease(shape.mode, payload_type, reply_type, self, |sender| {
                sender.take_lease_answer(operation)
            })?
        {
            self.owned_activations.parked.insert_vacant(token, parked)?;
            return Err(malformed());
        }
        self.consume_activation_input(operation, lease)?;
        let token = self.owned_activations.insert(parked)?;
        self.issue_direct_activation_owner(operation, token)?;
        Ok(OperationFlow::Advance)
    }
}
