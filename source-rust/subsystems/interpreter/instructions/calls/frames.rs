use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
use crate::engine::calls::arguments::StructuralCallArguments;
use crate::engine::custody::bind_arguments;
use crate::engine::custody::transfer_claims;
use crate::engine::execution::SuspendedCall;
use crate::engine::execution::SuspendedCallResult;
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::runtime_rows::RuntimeRows;
use semantic_vocabulary::{EdgeId, MachineId, PlaceId};
use std::collections::BTreeSet;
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
        && terminal_semantics::view_descriptor_parameter(parameter, declarations.values())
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
    values: &RuntimeRows<PlaceId, TerminalStructuralValue>,
) -> Result<Vec<PlaceId>, TerminalInterpretError> {
    let sources = arguments
        .iter()
        .zip(parameters)
        .filter(|(argument, parameter)| {
            argument.access == StructuralAccess::Owned
                && parameter.multiplicity != StructuralMultiplicity::Unrestricted
                && argument.path.is_empty()
        })
        .map(|(argument, _)| argument.place)
        .collect::<BTreeSet<_>>();
    for place in &sources {
        if !values.contains_key(place) {
            return Err(TerminalInterpretError::VerifiedStructuralPlaceMissing(
                *place,
            ));
        }
    }
    Ok(sources.into_iter().collect())
}

fn retire_transferred_call_sources(
    arguments: &[StructuralArgument],
    parameters: &[StructuralParameterDeclaration],
    values: &mut RuntimeRows<PlaceId, TerminalStructuralValue>,
) -> Result<(), TerminalInterpretError> {
    for place in transferred_call_sources(arguments, parameters, values)? {
        values.remove(&place);
    }
    Ok(())
}

impl TerminalExecution<'_> {
    pub(crate) fn suspend_with(
        &mut self,
        result: SuspendedCallResult,
        loan_completions: Vec<terminal_psi::LoanCompletion>,
    ) -> Result<&mut SuspendedCall, TerminalInterpretError> {
        let caller = self.take_frame(result, loan_completions)?;
        self.call_stack.push(caller);
        self.call_stack.last_mut().ok_or(malformed())
    }

    pub(crate) fn take_frame(
        &mut self,
        result: SuspendedCallResult,
        loan_completions: Vec<terminal_psi::LoanCompletion>,
    ) -> Result<SuspendedCall, TerminalInterpretError> {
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
        Ok(SuspendedCall {
            retired_structural_homes: std::mem::take(&mut self.retired_structural_homes),
            access_view_occurrences: std::mem::take(&mut self.access_view_occurrences),
            loan_completions,
            values: self.values.take(),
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
        frontier: &mut BTreeSet<terminal_psi::StructuralAffineDiscard>,
        argument: &StructuralArgument,
    ) -> Result<(), TerminalInterpretError> {
        if !self.stage_constructor_operand(argument, frontier, &mut Vec::new())? {
            return Err(TerminalInterpretError::AffineFrontierMismatch);
        }
        Ok(())
    }

    pub(crate) fn bind_byte_sequence_arguments(
        &self,
        parameters: &[StructuralParameterDeclaration],
        arguments: &[StructuralArgument],
        resolved_arguments: &[TerminalStructuralValue],
        arrival: Option<EdgeId>,
    ) -> Result<RuntimeRows<PlaceId, ByteSequenceBinding>, TerminalInterpretError> {
        if parameters.len() != arguments.len() || parameters.len() != resolved_arguments.len() {
            return Err(malformed());
        }
        let mut values = RuntimeRows::new(self.account.as_ref());
        for ((parameter, argument), resolved) in
            parameters.iter().zip(arguments).zip(resolved_arguments)
        {
            let declaration = self.structural_declaration(parameter.structural_type)?;
            let StructuralTypeShape::ByteSequence(carrier) = &declaration.shape else {
                continue;
            };
            if terminal_semantics::borrowed_storage_parameter(
                parameter,
                self.structural_types().values(),
            ) && terminal_semantics::stored_reference_access(&declaration.shape).is_some()
                && terminal_semantics::borrowed_storage_reference_ceiling(
                    parameter,
                    self.structural_types().values(),
                )
                .is_none()
            {
                continue;
            }
            if let Some((value, binding)) =
                self.prepare_owned_byte_descriptor_argument(parameter, argument, resolved, arrival)?
            {
                if value != *resolved || values.insert(parameter.place, binding)?.is_some() {
                    return Err(malformed());
                }
                continue;
            }
            if let Some((value, binding)) =
                self.prepare_byte_descriptor_argument(parameter, argument)?
            {
                if value != *resolved || values.insert(parameter.place, binding)?.is_some() {
                    return Err(malformed());
                }
                continue;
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
                let ByteSequenceBinding::Immutable(snapshot) = self
                    .reborrow_byte_sequence_binding(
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
                    || values
                        .insert(
                            parameter.place,
                            ByteSequenceBinding::Immutable(snapshot.owned_snapshot()),
                        )?
                        .is_some()
                {
                    return Err(malformed());
                }
                continue;
            }
            return Err(malformed());
        }
        Ok(values)
    }

    pub(crate) fn bind_element_view_arguments(
        &self,
        parameters: &[StructuralParameterDeclaration],
        arguments: &[StructuralArgument],
        resolved_arguments: &[TerminalStructuralValue],
    ) -> Result<
        RuntimeRows<PlaceId, crate::storage::element_views::ElementView>,
        TerminalInterpretError,
    > {
        if parameters.len() != arguments.len() || parameters.len() != resolved_arguments.len() {
            return Err(malformed());
        }
        let mut values = RuntimeRows::new(self.account.as_ref());
        for ((parameter, argument), resolved) in
            parameters.iter().zip(arguments).zip(resolved_arguments)
        {
            let declaration = self.structural_declaration(parameter.structural_type)?;
            if !matches!(declaration.shape, StructuralTypeShape::ElementView { .. }) {
                continue;
            }
            if terminal_semantics::borrowed_storage_parameter(
                parameter,
                self.structural_types().values(),
            ) && terminal_semantics::borrowed_storage_reference_ceiling(
                parameter,
                self.structural_types().values(),
            )
            .is_none()
            {
                continue;
            }
            let stored =
                self.resolve_live_projection(argument.place, &argument.path, argument.access)?;
            if stored.opaque_identity != resolved.opaque_identity
                || stored.path != resolved.path
                || !terminal_semantics::borrowed_referent_matches(
                    self.structural_types().values(),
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
            } else if terminal_semantics::borrowed_storage_parameter(
                parameter,
                self.structural_types().values(),
            ) {
                if argument.access != parameter.access {
                    return Err(malformed());
                }
                self.validate_descriptor_borrow(argument, parameter.access)?;
                terminal_semantics::borrowed_storage_reference_ceiling(
                    parameter,
                    self.structural_types().values(),
                )
                .ok_or(malformed())?
            } else {
                if !is_direct_borrowed_rebinding(
                    parameter,
                    argument,
                    resolved,
                    &self.structural_types(),
                ) {
                    return Err(TerminalInterpretError::StructuralArgumentPreparation {
                        stage: "rebind borrowed element view",
                        detail: format!(
                            "formal={parameter:?}, source={resolved:?}, access={:?}, producer={:?}",
                            view.access(),
                            self.program
                                .verified_machine(self.current_machine)?
                                .producing_operation(argument.place)
                        ),
                    });
                }
                parameter.access
            };
            let presented = view.subslice(0, view.len(), access).ok_or(malformed())?;
            let presented = presented.with_descriptor_home(resolved.clone());
            if values.insert(parameter.place, presented)?.is_some() {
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
        result: SuspendedCallResult,
    ) -> Result<(), TerminalInterpretError> {
        self.enter_call_without_split_tracking(
            callee_id,
            callee,
            scalar_arguments,
            structural_arguments,
            prepared_arguments,
            claim_transfers,
            result,
        )?;
        let may_suspend = callee
            .declaration
            .as_ref()
            .is_some_and(|d| d.published_may_suspend);
        self.owned_activations
            .record_split_frame_entry(self.call_stack.current(), may_suspend)
    }

    pub(crate) fn enter_call_without_split_tracking(
        &mut self,
        callee_id: MachineId,
        callee: &terminal_psi::TerminalMachine,
        scalar_arguments: &[TerminalScalarValue],
        structural_arguments: &[StructuralArgument],
        prepared_arguments: StructuralCallArguments,
        claim_transfers: &[ClaimTransfer],
        mut result: SuspendedCallResult,
    ) -> Result<(), TerminalInterpretError> {
        let values = bind_arguments(&callee.parameters, scalar_arguments, self.account.as_ref())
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
        let aggregate_payload = self
            .stage_owned_value_arguments(
                &prepared_arguments.descriptor_parameters,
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
        let (remaining_claims, live_claims) = transfer_claims(
            &self.structural_types(),
            &self.array_initialization.cases(&self.structural_cases),
            &self.live_claims,
            structural_arguments,
            claim_transfers,
            &callee.structural_parameters,
            &callee.entry_claims,
            &callee.content_entry_claims,
            &structural_values,
        )
        .map_err(|error| error.in_argument_preparation("transfer argument claims"))?;
        crate::engine::custody::exclude_linear_regions(
            &self.structural_types(),
            &mut callee_affine_frontier,
            live_claims
                .values()
                .filter_map(|claim| claim.place.map(|place| (place, claim.path.as_slice()))),
            &|current| {
                crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
                    &self.structural_types(),
                    structural_values.get(&current.place)?,
                    &self.array_initialization.cases(&self.structural_cases),
                    &current.path,
                )
            },
        )
        .map_err(|error| error.in_argument_preparation("exclude transferred linear regions"))?;
        let mut caller_affine_frontier = self.live_affine_frontier.clone();
        for (argument, parameter) in structural_arguments
            .iter()
            .zip(&callee.structural_parameters)
        {
            if parameter.multiplicity == StructuralMultiplicity::Affine
                && argument.access == StructuralAccess::Owned
            {
                self.consume_affine_call_argument(&mut caller_affine_frontier, argument)?;
            }
        }
        let (loan_completions, resume_operation) = if matches!(
            result,
            SuspendedCallResult::ExternalCompletion { .. }
                | SuspendedCallResult::NoNormal { .. }
                | SuspendedCallResult::OwnedCleanups { .. }
        ) {
            (Vec::new(), self.next_operation)
        } else {
            let caller = self.program.verified_machine(self.current_machine)?;
            let operation = caller
                .block(&self.current)
                .and_then(|block| block.operations.get(self.next_operation))
                .ok_or(malformed())?
                .id;
            let completions = self
                .loan_completions_for_operation(operation)
                .map_err(|error| error.in_argument_preparation("retain call loan completions"))?;
            (completions, self.next_operation + 1)
        };
        let caller = self.suspend_with(result, loan_completions)?;
        caller.next_operation = resume_operation;
        retire_transferred_call_sources(
            structural_arguments,
            &callee.structural_parameters,
            &mut caller.structural_values,
        )?;
        caller.live_affine_frontier = caller_affine_frontier;
        caller.live_claims = remaining_claims;
        self.access_view_occurrences = access_view_occurrences;
        self.values = values;
        self.structural_values = structural_values;
        self.aggregate_argument_backings = prepared_arguments.aggregate_backings;
        self.byte_sequence_values = byte_sequence_values;
        self.primitive_loan_values = prepared_arguments.primitive_loans;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        aggregate_payload.publish(self)?;
        self.scalar_array_values = prepared_arguments.scalar_arrays;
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
        let callee = terminal_semantics::nominal_cleanup::owned_target(
            program.structural_types().values(),
            program.machines().values(),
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
            let caller = program.verified_machine(self.current_machine)?;
            let mut operations = caller
                .blocks
                .iter()
                .flat_map(|block| &block.operations)
                .filter(|operation| {
                    operation
                        .result
                        .structural()
                        .is_some_and(|value| value.place == result.place)
                });
            let operation = operations
                .next()
                .ok_or_else(|| invalid_result("result has no defining call operation"))?;
            if operations.next().is_some() || operation.result.structural() != Some(&result) {
                return Err(invalid_result(
                    "result has multiple or inconsistent defining operations",
                ));
            }
            let performed_arguments = structural_arguments;
            let same_call = match &operation.kind {
                terminal_psi::call_structural_pair_pattern!(callee, structural_arguments, ..) => {
                    *callee == callee_id && structural_arguments.as_slice() == performed_arguments
                }
                _ => false,
            };
            if !same_call {
                return Err(invalid_result(
                    "defining call has different callee or structural arguments",
                ));
            }
            let preserved = terminal_semantics::ReferenceResultMemberships::new(&program.catalogs)
                .for_operation(caller, operation)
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
                expected_reference_backings: Vec::new(),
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
