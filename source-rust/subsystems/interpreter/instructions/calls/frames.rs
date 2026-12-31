// Suspends caller frames, transfers claims and affine frontiers, and enters internal, cleanup, external, and structural-result calls.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
use crate::engine::calls::arguments::StructuralCallArguments;
use crate::engine::custody::bind_arguments_with_slab;
use crate::engine::custody::transfer_claims;
use crate::engine::execution::SuspendedCall;
use crate::engine::execution::SuspendedCallResult;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::runtime_rows::DensePlaceRows;
use semantic_vocabulary::{EdgeId, MachineId, PlaceId};
use terminal_psi::{
    ClaimTransfer, StructuralAccess, StructuralArgument, StructuralMultiplicity,
    StructuralOperationResult, StructuralParameterDeclaration, StructuralTypeShape,
    TerminalMachineResult,
};

fn is_direct_borrowed_rebinding(
    parameter: &StructuralParameterDeclaration,
    argument: &StructuralArgument,
    resolved: &TerminalStructuralValue,
    declarations: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
) -> bool {
    parameter.structural_type == resolved.structural_type
        && terminal_semantics::view_descriptor_parameter(parameter, *declarations)
        && parameter.access == argument.access
        && matches!(
            parameter.access,
            terminal_psi::reading_borrow_pair_pattern!()
        )
        && parameter.qualifications.is_empty()
        && parameter.projected_qualifications.iter().all(|row| {
            row.is_element_membership() && resolved.projected_qualifications.contains(row)
        })
        && resolved.qualifications.is_empty()
}

pub(crate) fn transferred_call_sources(
    arguments: &[StructuralArgument],
    parameters: &[StructuralParameterDeclaration],
    values: &DensePlaceRows<TerminalStructuralValue>,
) -> Result<Vec<PlaceId>, TerminalInterpretError> {
    let mut sources = Vec::new();
    for (argument, parameter) in arguments.iter().zip(parameters) {
        if argument.access == StructuralAccess::Owned
            && parameter.multiplicity != StructuralMultiplicity::Unrestricted
            && argument.path.is_empty()
        {
            sources.push(argument.place);
        }
    }
    if sources.len() > 1 {
        if !sources.is_sorted() {
            sources.sort_unstable();
        }
        sources.dedup();
    }
    for place in &sources {
        if !values.contains_key(place) {
            return Err(TerminalInterpretError::VerifiedStructuralPlaceMissing(
                *place,
            ));
        }
    }
    Ok(sources)
}

fn retire_transferred_call_sources(
    arguments: &[StructuralArgument],
    parameters: &[StructuralParameterDeclaration],
    values: &mut DensePlaceRows<TerminalStructuralValue>,
) -> Result<(), TerminalInterpretError> {
    if arguments.is_empty() {
        return Ok(());
    }
    // Fast path for the common 0- or 1-source call avoids allocating and sorting a `Vec`.
    let mut single_source: Option<PlaceId> = None;
    let mut multiple_sources = false;
    for (argument, parameter) in arguments.iter().zip(parameters) {
        if argument.access == StructuralAccess::Owned
            && parameter.multiplicity != StructuralMultiplicity::Unrestricted
            && argument.path.is_empty()
        {
            match single_source {
                None => single_source = Some(argument.place),
                Some(first) if first == argument.place => {}
                Some(_) => {
                    multiple_sources = true;
                    break;
                }
            }
        }
    }
    if !multiple_sources {
        if let Some(place) = single_source
            && values.remove(&place).is_none()
        {
            return Err(TerminalInterpretError::VerifiedStructuralPlaceMissing(
                place,
            ));
        }
        return Ok(());
    }
    for place in transferred_call_sources(arguments, parameters, values)? {
        values.remove(&place);
    }
    Ok(())
}

impl SuspendedCallResult {
    fn resumes_after_operation(&self) -> bool {
        match self {
            Self::Unit | Self::Scalar(_) | Self::Structural { .. } => true,
            Self::ExternalCompletion { .. }
            | Self::NoNormal { .. }
            | Self::OwnedCleanups { .. } => false,
        }
    }
}

impl TerminalExecution<'_> {
    // Both specialized and generic calls save their return address here.
    // Parking a worker uses take_frame directly and keeps the current site.
    fn push_call(
        &mut self,
        mut caller: SuspendedCall,
    ) -> Result<&mut SuspendedCall, TerminalInterpretError> {
        if caller.result.resumes_after_operation() {
            caller.next_operation = caller.next_operation.checked_add(1).ok_or_else(malformed)?;
        }
        self.call_stack.push(caller);
        self.call_stack.last_mut().ok_or_else(malformed)
    }

    #[cfg(test)]
    pub(crate) fn suspend_with(
        &mut self,
        result: SuspendedCallResult,
        loan_completions: Vec<terminal_psi::LoanCompletion>,
    ) -> Result<&mut SuspendedCall, TerminalInterpretError> {
        let caller = self.take_frame(result, loan_completions)?;
        self.push_call(caller)
    }

    #[inline]
    pub(crate) fn suspend_with_funded(
        &mut self,
        result: SuspendedCallResult,
        loan_completions: Vec<terminal_psi::LoanCompletion>,
        budget: &mut Option<build_model::accounting::EvaluationStorageLease>,
    ) -> Result<&mut SuspendedCall, TerminalInterpretError> {
        self.suspend_with_funded_inner(result, loan_completions, budget, true)
    }

    #[inline]
    pub(crate) fn suspend_with_funded_unchanged(
        &mut self,
        result: SuspendedCallResult,
        loan_completions: Vec<terminal_psi::LoanCompletion>,
        budget: &mut Option<build_model::accounting::EvaluationStorageLease>,
    ) -> Result<&mut SuspendedCall, TerminalInterpretError> {
        self.suspend_with_funded_inner(result, loan_completions, budget, false)
    }

    #[inline]
    fn suspend_with_funded_inner(
        &mut self,
        result: SuspendedCallResult,
        loan_completions: Vec<terminal_psi::LoanCompletion>,
        budget: &mut Option<build_model::accounting::EvaluationStorageLease>,
        mark_caller_changed: bool,
    ) -> Result<&mut SuspendedCall, TerminalInterpretError> {
        if result.resumes_after_operation() && self.next_operation.checked_add(1).is_none() {
            return Err(malformed());
        }
        let frame_storage = match budget.as_mut() {
            Some(budget) => Some(
                budget
                    .split_cells(1)
                    .map_err(TerminalInterpretError::Storage)?,
            ),
            None => match self
                .account
                .as_ref()
                .map(|account| account.reserve_storage(1, 0))
                .transpose()
            {
                Ok(storage) => storage,
                Err(error) => {
                    self.failed_call_result = Some(result);
                    return Err(TerminalInterpretError::Storage(error));
                }
            },
        };
        let next_values = crate::storage::scalar_slots::ScalarSlots::acquire(
            &mut self.free_scalar_slabs,
            self.local_account.as_ref(),
        );
        let caller_values = std::mem::replace(&mut self.values, next_values);
        let mut caller = SuspendedCall {
            recycle_bindings: false,
            retired_structural_homes: std::mem::take(&mut self.retired_structural_homes),
            access_view_occurrences: std::mem::take(&mut self.access_view_occurrences),
            loan_completions,
            values: caller_values,
            structural_values: self.structural_values.take(),
            linear_homes: self.linear_homes.take(),
            aggregate_argument_backings: self.aggregate_argument_backings.take(),
            byte_sequence_values: self.byte_sequence_values.take(),
            primitive_loan_values: self.primitive_loan_values.take(),
            scalar_array_values: self.scalar_array_values.take(),
            element_view_values: self.element_view_values.take(),
            live_affine_frontier: std::mem::take(&mut self.live_affine_frontier),
            live_claims: std::mem::take(&mut self.live_claims),
            current_machine: self.current_machine,
            current: self.current,
            next_operation: self.next_operation,
            result,
            _frame_storage: frame_storage,
        };
        if caller.result.resumes_after_operation() {
            caller.next_operation = caller.next_operation.checked_add(1).ok_or_else(malformed)?;
        }
        if mark_caller_changed {
            self.call_stack.push(caller);
        } else {
            self.call_stack.push_unchanged(caller);
        }
        self.call_stack.last_mut().ok_or_else(malformed)
    }

    pub(crate) fn suspend_with_values(
        &mut self,
        result: SuspendedCallResult,
        loan_completions: Vec<terminal_psi::LoanCompletion>,
        callee_values: crate::storage::scalar_slots::ScalarSlots,
    ) -> Result<&mut SuspendedCall, TerminalInterpretError> {
        let caller = self.take_frame_with_values(result, loan_completions, callee_values)?;
        self.push_call(caller)
    }

    pub(crate) fn take_frame(
        &mut self,
        result: SuspendedCallResult,
        loan_completions: Vec<terminal_psi::LoanCompletion>,
    ) -> Result<SuspendedCall, TerminalInterpretError> {
        let next_values = crate::storage::scalar_slots::ScalarSlots::acquire(
            &mut self.free_scalar_slabs,
            self.local_account.as_ref(),
        );
        self.take_frame_with_values(result, loan_completions, next_values)
    }

    fn take_frame_with_values(
        &mut self,
        result: SuspendedCallResult,
        loan_completions: Vec<terminal_psi::LoanCompletion>,
        callee_values: crate::storage::scalar_slots::ScalarSlots,
    ) -> Result<SuspendedCall, TerminalInterpretError> {
        // If the sponsor's storage budget rejects the new frame, stash `result`
        // on the execution so an outgoing cleanup continuation's owned backing
        // and claims remain alive and accounted for until drop.
        let frame_storage = match self
            .account
            .as_ref()
            .map(|account| account.reserve_storage(1, 0))
            .transpose()
        {
            Ok(storage) => storage,
            Err(error) => {
                self.failed_call_result = Some(result);
                return Err(TerminalInterpretError::Storage(error));
            }
        };
        let caller_values = std::mem::replace(&mut self.values, callee_values);
        Ok(SuspendedCall {
            recycle_bindings: false,
            retired_structural_homes: std::mem::take(&mut self.retired_structural_homes),
            access_view_occurrences: std::mem::take(&mut self.access_view_occurrences),
            loan_completions,
            values: caller_values,
            structural_values: self.structural_values.take(),
            linear_homes: self.linear_homes.take(),
            aggregate_argument_backings: self.aggregate_argument_backings.take(),
            byte_sequence_values: self.byte_sequence_values.take(),
            primitive_loan_values: self.primitive_loan_values.take(),
            scalar_array_values: self.scalar_array_values.take(),
            element_view_values: self.element_view_values.take(),
            live_affine_frontier: std::mem::take(&mut self.live_affine_frontier),
            live_claims: std::mem::take(&mut self.live_claims),
            current_machine: self.current_machine,
            current: self.current,
            next_operation: self.next_operation,
            result,
            _frame_storage: frame_storage,
        })
    }

    pub(crate) fn consume_affine_call_argument(
        &self,
        frontier: &mut crate::SortedIdSet<terminal_psi::StructuralAffineDiscard>,
        argument: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        if !self.stage_constructor_operand(argument, frontier, &mut Vec::new())? {
            return Err(TerminalInterpretError::AffineFrontierMismatch);
        }
        Ok(())
    }

    pub(crate) fn bind_byte_sequence_argument(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        resolved: &TerminalStructuralValue,
        arrival: Option<EdgeId>,
    ) -> Result<Option<ByteSequenceBinding>, TerminalInterpretError> {
        let types = self.structural_types();
        let declaration = types.declaration(&parameter.structural_type)?;
        let StructuralTypeShape::ByteSequence(carrier) = &declaration.shape else {
            return Ok(None);
        };
        if terminal_semantics::borrowed_storage_parameter(parameter, types)
            && terminal_semantics::stored_reference_access(&declaration.shape).is_some()
            && terminal_semantics::borrowed_storage_reference_ceiling(parameter, types).is_none()
        {
            return Ok(None);
        }
        if let Some((value, binding)) =
            self.prepare_owned_byte_descriptor_argument(parameter, argument, resolved, arrival)?
        {
            if value != *resolved {
                return Err(malformed());
            }
            return Ok(Some(binding));
        }
        if let Some((value, binding)) =
            self.prepare_byte_descriptor_argument(parameter, argument)?
        {
            if value != *resolved {
                return Err(malformed());
            }
            return Ok(Some(binding));
        }
        if let terminal_psi::ByteSequenceCarrier::BoundedOwned { capacity } = carrier
            && parameter.access == StructuralAccess::Owned
            && argument.access == StructuralAccess::Owned
            && parameter.multiplicity == StructuralMultiplicity::Unrestricted
            && parameter.structural_type == resolved.structural_type
            && parameter.projected_qualifications.is_empty()
            && argument.path.is_empty()
        {
            let bytes = crate::engine::custody::verified_structural_place(
                &self.byte_sequence_values,
                argument.place,
            )?;
            let ByteSequenceBinding::Immutable(snapshot) = self.reborrow_byte_sequence_binding(
                bytes,
                resolved,
                StructuralAccess::SharedBorrow,
            )?
            else {
                return Err(malformed());
            };
            if u64::try_from(snapshot.len()).map_or(true, |length| length > *capacity)
                || !terminal_semantics::byte_literal_qualifications_hold_in(
                    self.program.catalogs.types.structural_domains.iter(),
                    parameter.structural_type,
                    &parameter.qualifications,
                    snapshot.bytes(),
                )
            {
                return Err(malformed());
            }
            return Ok(Some(ByteSequenceBinding::Immutable(
                snapshot
                    .owned_snapshot()
                    .with_descriptor_home(resolved.clone()),
            )));
        }
        Err(malformed())
    }

    pub(crate) fn bind_byte_sequence_arguments(
        &self,
        parameters: &[StructuralParameterDeclaration],
        arguments: &[StructuralArgument],
        resolved_arguments: &[TerminalStructuralValue],
        arrival: Option<EdgeId>,
    ) -> Result<DensePlaceRows<ByteSequenceBinding>, TerminalInterpretError> {
        if parameters.len() != arguments.len() || parameters.len() != resolved_arguments.len() {
            return Err(malformed());
        }
        let mut values = DensePlaceRows::new_local(self.local_account.as_ref());
        for ((parameter, argument), resolved) in
            parameters.iter().zip(arguments).zip(resolved_arguments)
        {
            if let Some(binding) =
                self.bind_byte_sequence_argument(parameter, argument, resolved, arrival)?
                && values.insert(parameter.place, binding)?.is_some()
            {
                return Err(malformed());
            }
        }
        Ok(values)
    }

    pub(crate) fn bind_element_view_argument(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        resolved: &TerminalStructuralValue,
    ) -> Result<Option<crate::storage::element_views::ElementView>, TerminalInterpretError> {
        let types = self.structural_types();
        let declaration = types.declaration(&parameter.structural_type)?;
        if !matches!(declaration.shape, StructuralTypeShape::ElementView { .. }) {
            return Ok(None);
        }
        let is_borrowed_storage = terminal_semantics::borrowed_storage_parameter(parameter, types);
        let borrowed_ceiling = if is_borrowed_storage {
            let ceiling = terminal_semantics::borrowed_storage_reference_ceiling(parameter, types);
            if ceiling.is_none() {
                return Ok(None);
            }
            ceiling
        } else {
            None
        };
        let stored =
            self.resolve_live_projection(argument.place, &argument.path, argument.access)?;
        if stored.opaque_identity != resolved.opaque_identity
            || stored.path != resolved.path
            || !terminal_semantics::borrowed_referent_matches(
                types,
                stored.structural_type,
                resolved.structural_type,
            )
        {
            return Err(malformed());
        }
        let view = self.element_view_argument(argument, &stored)?;
        let access = if parameter.access == StructuralAccess::Owned {
            if argument.access != StructuralAccess::Owned
                || parameter.structural_type != resolved.structural_type
                || view.owned_multiplicity(declaration) != Some(parameter.multiplicity)
            {
                return Err(malformed());
            }
            view.access()
        } else if is_borrowed_storage {
            if argument.access != parameter.access {
                return Err(malformed());
            }
            self.validate_descriptor_borrow(argument, parameter.access)?;
            borrowed_ceiling.ok_or(malformed())?
        } else {
            if !is_direct_borrowed_rebinding(parameter, argument, resolved, &types) {
                let (caller_machine, caller_body) = self
                    .program
                    .verified_machine_with_body(self.current_machine)?;
                return Err(TerminalInterpretError::StructuralArgumentPreparation {
                    stage: "rebind borrowed element view",
                    detail: format!(
                        "formal={parameter:?}, source={resolved:?}, access={:?}, producer={:?}",
                        view.access(),
                        caller_body.producing_operation(caller_machine, argument.place)
                    )
                    .into(),
                });
            }
            parameter.access
        };
        let presented = view.subslice(0, view.len(), access).ok_or(malformed())?;
        Ok(Some(presented.with_descriptor_home(resolved.clone())))
    }

    pub(crate) fn bind_element_view_arguments(
        &self,
        parameters: &[StructuralParameterDeclaration],
        arguments: &[StructuralArgument],
        resolved_arguments: &[TerminalStructuralValue],
    ) -> Result<DensePlaceRows<crate::storage::element_views::ElementView>, TerminalInterpretError>
    {
        if parameters.len() != arguments.len() || parameters.len() != resolved_arguments.len() {
            return Err(malformed());
        }
        let mut values = DensePlaceRows::new_local(self.local_account.as_ref());
        for ((parameter, argument), resolved) in
            parameters.iter().zip(arguments).zip(resolved_arguments)
        {
            if let Some(presented) =
                self.bind_element_view_argument(parameter, argument, resolved)?
                && values.insert(parameter.place, presented)?.is_some()
            {
                return Err(malformed());
            }
        }
        Ok(values)
    }

    pub(crate) fn enter_call(
        &mut self,
        callee_id: MachineId,
        callee: &terminal_psi::TerminalMachine,
        scalar_arguments: &[TerminalScalarValue],
        structural_arguments: &[StructuralArgument],
        prepared_arguments: StructuralCallArguments,
        claim_transfers: &[ClaimTransfer],
        mut result: SuspendedCallResult,
    ) -> Result<(), TerminalInterpretError> {
        let recycled_slab = crate::storage::scalar_slots::ScalarSlots::acquire(
            &mut self.free_scalar_slabs,
            self.local_account.as_ref(),
        );
        let values = bind_arguments_with_slab(&callee.parameters, scalar_arguments, recycled_slab)
            .map_err(|error| error.in_argument_preparation("bind scalar call parameters"))?;
        prepared_arguments
            .validate_carrier_partition(&callee.structural_parameters)
            .map_err(|error| error.in_argument_preparation("join callee carrier partition"))?;
        let access_view_occurrences = self
            .bind_call_access_views(callee_id, structural_arguments, &prepared_arguments.values)
            .map_err(|error| error.in_argument_preparation("bind placed argument views"))?;
        let mut structural_values = prepared_arguments.values;
        let mut identity_cursor = prepared_arguments.local_identity_cursor;
        if let SuspendedCallResult::Structural {
            expected_reference_backings,
            ..
        } = &mut result
        {
            *expected_reference_backings = self
                .bind_reference_return_backings(
                    &callee.structural_parameters,
                    callee.result.structural().ok_or(malformed())?,
                    &structural_values,
                    &prepared_arguments.aggregate_backings,
                    &prepared_arguments.primitive_loans,
                    &prepared_arguments.element_views,
                    &prepared_arguments.byte_sequences,
                    &access_view_occurrences,
                )
                .map_err(|error| {
                    error.in_argument_preparation("capture reference result backings")
                })?;
        }
        let descriptor_parameters = prepared_arguments
            .descriptor_parameters
            .as_deref()
            .unwrap_or(&callee.structural_parameters);
        let aggregate_payload = self
            .stage_owned_value_arguments(
                descriptor_parameters,
                &mut structural_values,
                &mut identity_cursor,
            )
            .map_err(|error| error.in_argument_preparation("stage owned call payloads"))?;
        let byte_sequence_values = prepared_arguments.byte_sequences;
        let mut callee_affine_frontier = crate::engine::custody::bind_affine_frontier(
            &callee.structural_parameters,
            &structural_values,
            &self.structural_types(),
        )
        .map_err(|error| error.in_argument_preparation("bind callee affine frontier"))?;
        let types = self.structural_types();
        let cases = self.array_initialization.cases(&self.structural_cases);
        let (remaining_claims, live_claims) = transfer_claims(
            &types,
            &cases,
            &self.live_claims,
            structural_arguments,
            claim_transfers,
            &callee.structural_parameters,
            &callee.entry_claims,
            &callee.content_entry_claims,
            &structural_values,
        )
        .map_err(|error| error.in_argument_preparation("transfer argument claims"))?;
        if !callee_affine_frontier.is_empty() && !live_claims.is_empty() {
            crate::engine::custody::exclude_linear_regions(
                &types,
                &mut callee_affine_frontier,
                live_claims
                    .values()
                    .filter_map(|claim| claim.place.map(|place| (place, claim.path.as_slice()))),
                &|current| {
                    crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
                        &types,
                        structural_values.get(&current.place)?,
                        &cases,
                        &current.path,
                    )
                },
            )
            .map_err(|error| error.in_argument_preparation("exclude transferred linear regions"))?;
        }
        let caller_affine_frontier = if structural_arguments
            .iter()
            .zip(&callee.structural_parameters)
            .any(|(argument, parameter)| {
                parameter.multiplicity == StructuralMultiplicity::Affine
                    && argument.access == StructuralAccess::Owned
            }) {
            let mut frontier = self.live_affine_frontier.clone();
            for (argument, parameter) in structural_arguments
                .iter()
                .zip(&callee.structural_parameters)
            {
                if parameter.multiplicity == StructuralMultiplicity::Affine
                    && argument.access == StructuralAccess::Owned
                {
                    self.consume_affine_call_argument(&mut frontier, argument)?;
                }
            }
            Some(frontier)
        } else {
            None
        };
        let loan_completions = if result.resumes_after_operation() {
            let caller_body = self
                .program
                .machine_body(self.current_machine)
                .ok_or(malformed())?;
            let operation = caller_body
                .operation_header_at_block_id(self.current, self.next_operation)
                .ok_or(malformed())?
                .id;
            self.loan_completions_for_operation(operation)
                .map_err(|error| error.in_argument_preparation("retain call loan completions"))?
        } else {
            Vec::new()
        };
        // Every fallible preparation step above must finish before we suspend
        // the caller frame; once `suspend_with_values` succeeds, we commit the
        // callee's state and cursor in place.
        let caller = self.suspend_with_values(result, loan_completions, values)?;
        retire_transferred_call_sources(
            structural_arguments,
            &callee.structural_parameters,
            &mut caller.structural_values,
        )?;
        if let Some(frontier) = caller_affine_frontier {
            caller.live_affine_frontier = frontier;
        }
        caller.live_claims = remaining_claims;
        self.access_view_occurrences = access_view_occurrences;
        self.structural_values = structural_values;
        self.aggregate_argument_backings = prepared_arguments.aggregate_backings;
        self.byte_sequence_values = byte_sequence_values;
        self.primitive_loan_values = prepared_arguments.primitive_loans;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        aggregate_payload.publish(self)?;
        self.scalar_array_values = prepared_arguments.scalar_arrays;
        self.mark_retired_storage_dirty_if_needed();
        self.element_view_values = prepared_arguments.element_views;
        self.live_affine_frontier = callee_affine_frontier;
        self.live_claims = live_claims;
        self.current_machine = callee_id;
        self.current = callee.entry;
        self.next_operation = 0;
        Ok(())
    }

    pub(crate) fn begin_unit_call(
        &mut self,
        callee_id: MachineId,
        scalar_arguments: &[TerminalScalarValue],
        structural_arguments: &[StructuralArgument],
        prepared_arguments: StructuralCallArguments,
        claim_transfers: &[ClaimTransfer],
    ) -> Result<(), TerminalInterpretError> {
        let program = std::sync::Arc::clone(&self.program);
        let callee = program.verified_machine(callee_id)?;
        if callee.result != TerminalMachineResult::Unit {
            return Err(malformed());
        }
        self.enter_call(
            callee_id,
            callee,
            scalar_arguments,
            structural_arguments,
            prepared_arguments,
            claim_transfers,
            SuspendedCallResult::Unit,
        )
    }

    pub(crate) fn begin_owned_cleanup_call(
        &mut self,
        cleanup: &terminal_psi::OwnedCleanupInvocation,
        remaining: std::vec::IntoIter<terminal_psi::TerminalAffineCleanupAction>,
        continuation: crate::engine::execution::CleanupContinuation,
    ) -> Result<(), TerminalInterpretError> {
        let program = std::sync::Arc::clone(&self.program);
        let declaration = program.structural_declaration(cleanup.structural_type)?;
        let callee = program.verified_machine(cleanup.cleanup_machine)?;
        terminal_semantics::nominal_cleanup::validate_owned_cleanup_target(
            declaration,
            callee,
            cleanup,
        )
        .map_err(|_| malformed())?;
        let arguments = std::slice::from_ref(&cleanup.subject);
        let prepared =
            self.prepare_structural_call_arguments(cleanup.cleanup_machine, arguments)?;
        self.enter_call(
            cleanup.cleanup_machine,
            callee,
            &[],
            arguments,
            prepared,
            &cleanup.claim_transfers,
            SuspendedCallResult::OwnedCleanups {
                remaining,
                continuation,
            },
        )
    }

    pub(crate) fn begin_external_completion_call(
        &mut self,
        callee_id: MachineId,
        boundary: semantic_vocabulary::BoundaryMachineId,
        edge: semantic_vocabulary::EdgeId,
        scalar_arguments: &[TerminalScalarValue],
        structural_arguments: &[StructuralArgument],
    ) -> Result<(), TerminalInterpretError> {
        let program = std::sync::Arc::clone(&self.program);
        let callee = program.verified_machine(callee_id)?;
        // The checked provider keeps its declared result, including an
        // empty carrier. This transfer has no receiving value; the saved
        // external-completion continuation rejects any normal return.
        let prepared = self.prepare_structural_call_arguments(callee_id, structural_arguments)?;
        self.enter_call(
            callee_id,
            callee,
            scalar_arguments,
            structural_arguments,
            prepared,
            &[],
            SuspendedCallResult::ExternalCompletion { boundary, edge },
        )
    }

    pub(crate) fn begin_no_normal_call(
        &mut self,
        callee_id: MachineId,
        edge: semantic_vocabulary::EdgeId,
        scalar_arguments: &[TerminalScalarValue],
        structural_arguments: &[StructuralArgument],
        claim_transfers: &[ClaimTransfer],
    ) -> Result<(), TerminalInterpretError> {
        let program = std::sync::Arc::clone(&self.program);
        let callee = program.verified_machine(callee_id)?;
        let prepared = self.prepare_structural_call_arguments(callee_id, structural_arguments)?;
        self.enter_call(
            callee_id,
            callee,
            scalar_arguments,
            structural_arguments,
            prepared,
            claim_transfers,
            SuspendedCallResult::NoNormal {
                callee: callee_id,
                edge,
            },
        )
    }

    pub(crate) fn begin_structural_scalar_call(
        &mut self,
        callee_id: MachineId,
        result: terminal_psi::ValueDeclaration,
        scalar_arguments: &[TerminalScalarValue],
        structural_arguments: &[StructuralArgument],
        prepared_arguments: StructuralCallArguments,
        claim_transfers: &[ClaimTransfer],
    ) -> Result<(), TerminalInterpretError> {
        let program = std::sync::Arc::clone(&self.program);
        let callee = program.verified_machine(callee_id)?;
        if callee.result.scalar().map(|result| result.scalar_type) != Some(result.scalar_type) {
            return Err(malformed());
        }
        self.enter_call(
            callee_id,
            callee,
            scalar_arguments,
            structural_arguments,
            prepared_arguments,
            claim_transfers,
            SuspendedCallResult::Scalar(result.id),
        )
    }

    pub(crate) fn begin_structural_result_call(
        &mut self,
        callee_id: MachineId,
        result: StructuralOperationResult,
        scalar_arguments: &[TerminalScalarValue],
        structural_arguments: &[StructuralArgument],
        prepared_arguments: StructuralCallArguments,
        claim_transfers: &[ClaimTransfer],
        claim_origin: crate::engine::execution::ResultClaimOrigin,
        opened_contract: Option<&terminal_psi::TerminalCallableContract>,
    ) -> Result<(), TerminalInterpretError> {
        let program = std::sync::Arc::clone(&self.program);
        let callee = program.verified_machine(callee_id)?;
        let mut result = result;
        let mut opened_owner = None;
        if let Some(contract) = opened_contract
            && let Some(public) = contract.proof_result.structural()
            && let Some(concrete) = callee.result.structural()
            && public.structural_type != concrete.structural_type
        {
            let declaration = self.structural_declaration(public.structural_type)?;
            if result.structural_type != public.structural_type
                || result.multiplicity != public.multiplicity
                || result.qualifications != public.qualifications
                || result.projected_qualifications != public.projected_qualifications
                || !result.qualification_establishments.is_empty()
                || declaration.declaration_identity.is_absent()
                || declaration.declaration_identity
                    != self
                        .structural_declaration(concrete.structural_type)?
                        .declaration_identity
                || !matches!(declaration.shape, StructuralTypeShape::Record { .. })
            {
                return Err(malformed());
            }
            // The callee validates its concrete result and transfers its actual
            // claims before the caller can see the owner's opened type again.
            opened_owner = Some(contract.id);
            result.structural_type = concrete.structural_type;
            result.qualifications.clone_from(&concrete.qualifications);
            result
                .projected_qualifications
                .clone_from(&concrete.projected_qualifications);
        }
        let invalid_result = |reason| TerminalInterpretError::StructuralCallResultContract {
            callee: callee_id,
            place: result.place,
            actual: result.structural_type,
            expected: callee
                .result
                .structural()
                .map(|value| value.structural_type),
            reason,
        };
        let Some(callee_result) = callee.result.structural() else {
            return Err(invalid_result("callee has no structural result"));
        };
        let mut preserved_projected_qualifications = Vec::new();
        if claim_origin == crate::engine::execution::ResultClaimOrigin::CalleeReturn
            && result
                .projected_qualifications
                .iter()
                .any(|row| !callee_result.projected_qualifications.contains(row))
        {
            let (caller, caller_body) = program.verified_machine_with_body(self.current_machine)?;
            let mut matched_operation: Option<std::borrow::Cow<'_, terminal_psi::Operation>> = None;
            for block_index in 0..caller_body.block_count() {
                let op_count = caller_body.block_operation_count(block_index);
                for operation_index in 0..op_count {
                    let header = caller_body
                        .operation_header_at(block_index, operation_index)
                        .ok_or(malformed())?;
                    if let terminal_psi::machines::body_slab::ResultFields::Structural(value) =
                        header.result
                        && value.place == result.place
                    {
                        if matched_operation.is_some() || value.as_ref() != &result {
                            return Err(invalid_result(
                                "result has multiple or inconsistent defining operations",
                            ));
                        }
                        matched_operation = caller_body.operation_at(block_index, operation_index);
                    }
                }
            }
            let operation = matched_operation
                .ok_or_else(|| invalid_result("result has no defining call operation"))?;
            let performed_arguments = structural_arguments;
            let same_call = match &operation.kind {
                terminal_psi::call_structural_pair_pattern!(callee, structural_arguments, ..) => {
                    *callee == callee_id && structural_arguments.as_slice() == performed_arguments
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
                | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore { .. }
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
                | terminal_psi::OperationKind::SelectMachine { .. }
                | terminal_psi::OperationKind::CallMachine { .. }
                | terminal_psi::OperationKind::Call { .. }
                | terminal_psi::OperationKind::CallUnit { .. }
                | terminal_psi::OperationKind::CallStructuralScalar { .. }
                | terminal_psi::OperationKind::BoundaryCall { .. }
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
                | terminal_psi::OperationKind::AtomicFence { .. } => false,
            };
            if !same_call {
                return Err(invalid_result(
                    "defining call has different callee or structural arguments",
                ));
            }
            let preserved = terminal_semantics::ReferenceResultMemberships::new(&program.catalogs)
                .for_operation(caller, &operation)
                .map_err(TerminalInterpretError::UnsupportedSemanticVariant)?;
            for row in &result.projected_qualifications {
                if !callee_result.projected_qualifications.contains(row) {
                    if !preserved.contains(row) {
                        return Err(invalid_result(
                            "projected result qualification has no preserved input source",
                        ));
                    }
                    preserved_projected_qualifications.push(row.clone());
                }
            }
        }
        let refusal = if result.structural_type != callee_result.structural_type {
            Some("result carrier differs from the callee declaration")
        } else if result.multiplicity != callee_result.multiplicity {
            Some("result multiplicity differs from the callee declaration")
        } else if !claim_origin.result_qualifications_match(&result, &callee_result.qualifications)
        {
            Some("result qualifications differ from the callee declaration")
        } else if !claim_origin.result_projected_qualifications_match(
            &result,
            &callee_result.projected_qualifications,
            &preserved_projected_qualifications,
        ) {
            Some("projected result qualifications have no complete callee or input source")
        } else if self.structural_values.contains_key(&result.place) {
            Some("result destination already has a structural value")
        } else if self.scalar_array_values.contains_key(&result.place) {
            Some("result destination already has a scalar array")
        } else {
            None
        };
        if let Some(reason) = refusal {
            return Err(invalid_result(reason));
        }
        self.enter_call(
            callee_id,
            callee,
            scalar_arguments,
            structural_arguments,
            prepared_arguments,
            claim_transfers,
            SuspendedCallResult::Structural {
                result,
                claim_origin,
                expected_reference_backings:
                    crate::storage::reference::ReferenceBackingRows::default(),
                preserved_projected_qualifications,
                opened_owner,
                profile_completion: None,
            },
        )
        .map_err(|error| error.in_argument_preparation("enter structural-result callee"))
    }
}

#[cfg(test)]
pub(crate) mod tests;
