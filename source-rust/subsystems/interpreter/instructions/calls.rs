/*
    Machine and component call preparation, argument staging, saved caller
    frames, and checked-provider boundary calls for the Terminal Psi engine.

    We prepare scalar, structural, and component arguments, reserve and capture
    suspended caller frames, and restore caller state upon callee completion.
*/

pub(crate) mod arguments {
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::TerminalStructuralValue;
    use crate::engine::custody::StructuralArgumentSources;
    use crate::engine::execution::TerminalExecution;
    use crate::storage::byte_sequences::binding::ByteSequenceBinding;
    use crate::storage::runtime_rows::RuntimeRows;
    use crate::storage::scalar_array::ScalarArrayBindings;
    use semantic_vocabulary::{MachineId, PlaceId};
    use terminal_psi::{StructuralAccess, StructuralArgument, StructuralParameterDeclaration};
    use terminal_semantics::scalar_array_leaf_shape;

    pub(crate) struct StructuralCallArguments {
        pub(crate) local_identity_cursor: Option<u64>,
        pub(crate) descriptor_parameters: Vec<StructuralParameterDeclaration>,
        pub(crate) values: RuntimeRows<PlaceId, TerminalStructuralValue>,
        pub(crate) aggregate_backings:
            RuntimeRows<PlaceId, crate::storage::reference::AggregateBacking>,
        pub(crate) byte_sequences: RuntimeRows<PlaceId, ByteSequenceBinding>,
        pub(crate) primitive_loans:
            RuntimeRows<PlaceId, crate::storage::primitive_storage::PrimitiveLoan>,
        pub(crate) scalar_arrays: ScalarArrayBindings,
        pub(crate) element_views: RuntimeRows<PlaceId, crate::storage::element_views::ElementView>,
    }

    impl StructuralCallArguments {
        pub(crate) fn validate_carrier_partition(
            &self,
            parameters: &[StructuralParameterDeclaration],
        ) -> Result<(), TerminalInterpretError> {
            if self.values.len() + self.scalar_arrays.len() != parameters.len()
                || self.descriptor_parameters.len() != self.values.len()
            {
                return Err(malformed());
            }
            let mut descriptors = self.descriptor_parameters.iter();
            for parameter in parameters {
                let opaque = self.values.contains_key(&parameter.place);
                let arrays = self.scalar_arrays.contains_key(&parameter.place);
                if usize::from(opaque) + usize::from(arrays) != 1
                    || (opaque && descriptors.next() != Some(parameter))
                {
                    return Err(malformed());
                }
            }
            if descriptors.next().is_some() {
                return Err(malformed());
            }
            Ok(())
        }
    }

    impl TerminalExecution<'_> {
        pub(crate) fn prepare_structural_call_arguments(
            &self,
            callee: MachineId,
            arguments: &[StructuralArgument],
        ) -> Result<StructuralCallArguments, TerminalInterpretError> {
            self.prepare_structural_call_at(callee, arguments, None)
        }

        pub(crate) fn prepare_structural_call_at(
            &self,
            callee: MachineId,
            arguments: &[StructuralArgument],
            opened: Option<(
                &terminal_psi::Operation,
                &terminal_psi::TerminalCallableContract,
            )>,
        ) -> Result<StructuralCallArguments, TerminalInterpretError> {
            let machine = self.program.verified_machine(callee)?;
            if machine.structural_parameters.len() != arguments.len() {
                return Err(TerminalInterpretError::StructuralArgumentCount {
                    expected: machine.structural_parameters.len(),
                    actual: arguments.len(),
                });
            }
            let mut scalar_arrays = ScalarArrayBindings::new(self.account.as_ref());
            let mut opaque_parameters = Vec::new();
            let mut opaque_arguments = Vec::new();
            let mut opened_owners = Vec::new();
            for (index, (parameter, argument)) in machine
                .structural_parameters
                .iter()
                .zip(arguments)
                .enumerate()
            {
                if scalar_array_leaf_shape(
                    self.structural_types().values(),
                    parameter.structural_type,
                )
                .is_some()
                    && parameter.access == StructuralAccess::Owned
                    && parameter.projected_qualifications.is_empty()
                {
                    let value = self.prepare_scalar_array_argument(machine, parameter, argument)?;
                    scalar_arrays.publish(parameter.place, value)?;
                } else {
                    if let Some((operation, contract)) = opened
                        && parameter.access == StructuralAccess::Owned
                        && let Some(public_type) = self
                            .program
                            .package_sites()?
                            .invocation_argument(self.current_machine, operation.id, index)
                    {
                        let public = contract
                            .structural_parameters
                            .get(index)
                            .ok_or_else(malformed)?;
                        if public.structural_type != public_type
                            || public.access != argument.access
                            || argument.access != StructuralAccess::Owned
                            || !argument.path.is_empty()
                        {
                            return Err(malformed());
                        }
                        opened_owners.push((opaque_parameters.len(), public));
                    }
                    opaque_parameters.push(parameter.clone());
                    opaque_arguments.push(argument.clone());
                }
            }
            let provenance = self.structural_argument_provenance(&opaque_arguments)?;
            let mut boundary = self
                .prepare_boundary_arguments(&opaque_parameters, &opaque_arguments)
                .map_err(|error| error.in_argument_preparation("resolve argument carriers"))?;
            // The dispatch already proved that the stored descriptor instantiates
            // this exact opening. Change only the public names on the owned value.
            for (index, public) in opened_owners {
                let value = boundary.values.get_mut(index).ok_or_else(malformed)?;
                let concrete = &opaque_parameters[index];
                if value.structural_type != public.structural_type
                    || value.qualifications != public.qualifications
                    || value.projected_qualifications != public.projected_qualifications
                {
                    return Err(malformed());
                }
                value.structural_type = concrete.structural_type;
                value.qualifications.clone_from(&concrete.qualifications);
                value
                    .projected_qualifications
                    .clone_from(&concrete.projected_qualifications);
            }
            let mut prepared = boundary
                .into_call_arguments(
                    &opaque_parameters,
                    &self.structural_types(),
                    &self.array_initialization.cases(&self.structural_cases),
                    Some(StructuralArgumentSources {
                        arguments: &opaque_arguments,
                        provenance: &provenance,
                    }),
                    self.account.as_ref(),
                )
                .map_err(|error| error.in_argument_preparation("admit argument carriers"))?;
            prepared.scalar_arrays = scalar_arrays;
            Ok(prepared)
        }
    }
}
pub(crate) mod frames {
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
                if let Some((value, binding)) = self.prepare_owned_byte_descriptor_argument(
                    parameter, argument, resolved, arrival,
                )? {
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
            mut result: SuspendedCallResult,
        ) -> Result<(), TerminalInterpretError> {
            let values =
                bind_arguments(&callee.parameters, scalar_arguments, self.account.as_ref())
                    .map_err(|error| {
                        error.in_argument_preparation("bind scalar call parameters")
                    })?;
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
                let completions =
                    self.loan_completions_for_operation(operation)
                        .map_err(|error| {
                            error.in_argument_preparation("retain call loan completions")
                        })?;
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
            let prepared =
                self.prepare_structural_call_arguments(callee_id, structural_arguments)?;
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
            let prepared =
                self.prepare_structural_call_arguments(callee_id, structural_arguments)?;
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
                    terminal_psi::call_structural_pair_pattern!(
                        callee,
                        structural_arguments,
                        ..
                    ) => {
                        *callee == callee_id
                            && structural_arguments.as_slice() == performed_arguments
                    }
                    _ => false,
                };
                if !same_call {
                    return Err(invalid_result(
                        "defining call has different callee or structural arguments",
                    ));
                }
                let preserved =
                    terminal_semantics::ReferenceResultMemberships::new(&program.catalogs)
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
            } else if !claim_origin
                .result_qualifications_match(&result, &callee_result.qualifications)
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
    pub(crate) mod tests {
        use super::*;
        use crate::boundary::results::{TerminalExecutionResult, TerminalStructuralResult};
        use crate::embedding::program::AdmittedTerminalProgram;
        use crate::engine::execution::{CleanupContinuation, CompletedReturn};
        use crate::storage::byte_sequences::{
            ByteSequenceView, binding::ByteSequenceBinding, storage::ByteSequenceStorage,
        };
        use build_model::accounting::BuildEvaluationSponsor;
        use build_model::contracts::{
            BuildEvaluationSponsorLimits, EvaluationAccountingError, EvaluationMeasurementIdentity,
            EvaluationResource, TerminalStorageScheduleIdentity,
        };
        use semantic_vocabulary::{BlockId, ClaimId, ContractId, EdgeId, StructuralTypeId};
        use std::sync::Arc;
        use terminal_psi::{
            Block, MachineContract, RegisterTargetApplicability, StructuralResultClaimBinding,
            TerminalMachine, TerminalModule, Terminator,
        };

        pub(crate) fn publish_fixture(
            program: &AdmittedTerminalProgram<'_>,
        ) -> crate::TerminalProgram<'static> {
            let module = (**program.catalogs).clone();
            let optimization =
                terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
            let artifact =
                terminal_codec::CanonicalTerminalArtifact::from_parts(module, optimization, None)
                    .unwrap();
            crate::TerminalProgram::retain(artifact.retain_code()).unwrap()
        }

        pub(crate) fn empty_program() -> Arc<AdmittedTerminalProgram<'static>> {
            let machine = MachineId::new(1).unwrap();
            let entry = BlockId::new(1).unwrap();
            let mut module = TerminalModule::for_entry(machine);
            module.machines.push(TerminalMachine {
                assembly_target_requirement: RegisterTargetApplicability::Any,
                id: machine,
                attachment: None,
                structural_places: Vec::new(),
                call_formations: Vec::new(),
                block_entry_claims: Vec::new(),
                loan_completions: Vec::new(),
                entry,
                blocks: vec![Block {
                    assembly_exit: None,
                    id: entry,
                    parameters: Vec::new(),
                    erased_scalar_formals: Vec::new(),
                    erased_proof_formals: Vec::new(),
                    structural_parameters: Vec::new(),
                    operations: Vec::new(),
                    terminator: Terminator::ReturnUnit {
                        edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new(),
                    },
                }],
                ranked_scc: None,
                content_identity_reshuffles: Vec::new(),
                content_partition_compositions: Vec::new(),
                contract: terminal_psi::MachineContract {
                    selected_application: None,
                    declaration: None,
                    parameters: Vec::new(),
                    parameter_order: Vec::new(),
                    structural_parameters: Vec::new(),
                    entry_claims: Vec::new(),
                    content_entry_claims: Vec::new(),
                    result: TerminalMachineResult::Unit,
                    declared_service_reach: None,
                    closed_reach_application: None,
                    published_synchronous_entries: Vec::new(),
                    published_service_ceiling: Vec::new(),
                    ..MachineContract::empty(ContractId::new(1).unwrap())
                },
            });
            Arc::new(AdmittedTerminalProgram::new(
                terminal_codec::TerminalExecutionIdentity::portable(
                    terminal_codec::terminal_psi_identity(&module).unwrap(),
                ),
                Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
                None,
                None,
            ))
        }

        #[test]
        fn repeated_literals_keep_their_home_but_nested_calls_get_distinct_storage() {
            use semantic_vocabulary::{OperationId, StructuralPlaceKind};
            use terminal_psi::{
                Operation, OperationKind, OperationResult, StructuralPlaceDeclaration,
            };

            let mut program = empty_program();
            let machine = &mut Arc::get_mut(&mut program)
                .unwrap()
                .fixture_module_mut()
                .machines[0];
            let literal = PlaceId::new(3).unwrap();
            let local = PlaceId::new(4).unwrap();
            let ty = StructuralTypeId::new(1).unwrap();
            machine.structural_places = vec![
                StructuralPlaceDeclaration {
                    id: literal,
                    kind: StructuralPlaceKind::ByteSequenceLiteral {
                        declaration_ordinal: 0,
                        structural_type: ty,
                    },
                },
                StructuralPlaceDeclaration {
                    id: local,
                    kind: StructuralPlaceKind::TrivialAffineLocal {
                        declaration_ordinal: 1,
                        structural_type: ty,
                        construction: None,
                    },
                },
            ];
            let bytes = Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::EstablishByteSequenceLiteral {
                    destination: literal,
                    bytes: vec![72],
                    qualifications: Vec::new(),
                },
            );
            let trivial = Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Unit,
                OperationKind::EstablishTrivialAffineLocal { destination: local },
            );
            let mut execution = TerminalExecution::start_with_program(
                program,
                &[],
                crate::TerminalStructuralInputs::default(),
                None,
                None,
            )
            .unwrap();
            let establish = |execution: &mut TerminalExecution<'_>| {
                execution
                    .execute_establish_byte_sequence_literal(&bytes)
                    .unwrap();
                execution
                    .execute_establish_trivial_affine_local(&trivial)
                    .unwrap();
                let ids = [literal, local].map(|place| {
                    execution
                        .structural_values
                        .get(&place)
                        .unwrap()
                        .opaque_identity
                });
                execution
                    .execute_establish_byte_sequence_literal(&bytes)
                    .unwrap();
                assert_eq!(
                    execution
                        .structural_values
                        .get(&literal)
                        .unwrap()
                        .opaque_identity,
                    ids[0]
                );
                ids
            };
            let outer = establish(&mut execution);
            execution
                .suspend_with(SuspendedCallResult::Unit, Vec::new())
                .unwrap();
            let inner = establish(&mut execution);
            assert_ne!(outer[0], outer[1]);
            assert_ne!(inner[0], inner[1]);
            assert!(inner.iter().all(|id| !outer.contains(id)));
            for (place, id) in [literal, local].into_iter().zip(outer) {
                assert_eq!(
                    execution
                        .call_stack
                        .get(0)
                        .unwrap()
                        .structural_values
                        .get(&place)
                        .unwrap()
                        .opaque_identity,
                    id
                );
            }
        }

        #[test]
        fn retired_producers_belong_to_the_call_that_created_them() {
            let mut execution = TerminalExecution::start_with_program(
                empty_program(),
                &[],
                crate::TerminalStructuralInputs::default(),
                None,
                None,
            )
            .unwrap();
            let place = PlaceId::new(1).unwrap();
            let ty = StructuralTypeId::new(1).unwrap();
            let outer = TerminalStructuralValue::minted(50, ty, Vec::new());
            let inner = TerminalStructuralValue::minted(51, ty, Vec::new());
            execution
                .retired_structural_homes
                .push((place, outer.clone(), None));
            execution
                .suspend_with(SuspendedCallResult::Unit, Vec::new())
                .unwrap();
            assert!(execution.retired_structural_homes.is_empty());
            execution
                .retired_structural_homes
                .push((place, inner, None));
            execution
                .finish_return(CompletedReturn::plain(TerminalExecutionResult::Unit))
                .unwrap();
            assert_eq!(execution.retired_structural_homes.len(), 1);
            assert_eq!(execution.retired_structural_homes[0].1, outer);
        }

        #[test]
        fn refused_cleanup_frame_retains_outgoing_backing_and_claims() {
            let sponsor = BuildEvaluationSponsor::new_with_measurement(
                BuildEvaluationSponsorLimits::new(100, 8, 2, 2, 1, 100, 100, 100).unwrap(),
                EvaluationMeasurementIdentity::TerminalPsi {
                    work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
                    storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
                },
            )
            .unwrap();
            let account = sponsor
                .begin_invocation(sponsor.measurement(), 100)
                .unwrap();
            let mut execution = TerminalExecution::start_with_program(
                empty_program(),
                &[],
                crate::TerminalStructuralInputs::default(),
                None,
                Some(account.clone()),
            )
            .unwrap();
            let structural_type = StructuralTypeId::new(1).unwrap();
            let value = TerminalStructuralValue::minted(42, structural_type, Vec::new());
            let claim = ClaimId::new(1).unwrap();
            let mut outgoing = CompletedReturn::plain(TerminalExecutionResult::Structural(
                TerminalStructuralResult {
                    value: value.clone(),
                    claims: vec![claim],
                    observation_home: None,
                },
            ));
            outgoing.returned_claims = vec![StructuralResultClaimBinding {
                claim,
                path: Vec::new(),
            }];
            outgoing.byte_sequence = Some(ByteSequenceBinding::Immutable(ByteSequenceView::new(
                ByteSequenceStorage::copy(b"retained", Some(&account)).unwrap(),
            )));
            assert_eq!(sponsor.live_payload_bytes(), 8);
            assert!(matches!(
                execution.suspend_with(
                    SuspendedCallResult::OwnedCleanups {
                        remaining: Vec::new().into_iter(),
                        continuation: CleanupContinuation::Return(outgoing),
                    },
                    Vec::new(),
                ),
                Err(TerminalInterpretError::Storage(
                    EvaluationAccountingError::BudgetExhausted(EvaluationResource::LiveStorage)
                ))
            ));
            assert_eq!(
                sponsor.live_payload_bytes(),
                8,
                "failed activation retains outgoing storage"
            );
            assert_eq!(sponsor.live_storage_cells(), 1);
            assert!(execution.call_stack.is_empty());
            assert_eq!(execution.next_operation, 0);
            let Some(SuspendedCallResult::OwnedCleanups {
                continuation: CleanupContinuation::Return(retained),
                ..
            }) = &execution.failed_call_result
            else {
                panic!("refused capture must retain the exact cleanup continuation");
            };
            assert_eq!(
                retained.returned_claims,
                [StructuralResultClaimBinding {
                    claim,
                    path: Vec::new()
                }]
            );
            let TerminalExecutionResult::Structural(result) = &retained.value else {
                panic!("outgoing structural result was lost");
            };
            assert_eq!(result.claims, [claim]);
            assert_eq!(result.value.opaque_identity, 42);
            let Some(ByteSequenceBinding::Immutable(bytes)) = &retained.byte_sequence else {
                panic!("outgoing bytes were lost");
            };
            assert_eq!(bytes.bytes(), b"retained");
            drop(execution);
            assert_eq!(sponsor.live_payload_bytes(), 0);
            assert_eq!(sponsor.live_storage_cells(), 0);
        }
    }
}
pub(crate) mod boundary_calls {
    use crate::boundary::errors::TerminalInterpretError;
    use crate::embedding::program::AdmittedTerminalProgram;
    use semantic_vocabulary::{BoundaryMachineId, MachineId};

    pub(crate) fn completion_callee(
        program: &AdmittedTerminalProgram<'_>,
        supply: Option<crate::boundary::effects::AdmittedBoundarySupply>,
        boundary: BoundaryMachineId,
    ) -> Result<Option<MachineId>, TerminalInterpretError> {
        use crate::boundary::effects::AdmittedBoundarySupply;
        match supply {
            Some(AdmittedBoundarySupply::CheckedProvider(callee)) => Ok(Some(callee)),
            Some(AdmittedBoundarySupply::ExternalCompletion) => Ok(None),
            None if program.has_provider(&boundary) => Err(
                TerminalInterpretError::ProviderInstallationMissing(boundary),
            ),
            None => Ok(None),
            Some(_) => Err(crate::boundary::errors::malformed()),
        }
    }
}

pub(crate) mod component_arguments {
    use crate::engine::custody::validate_boundary_requirements;
    use std::collections::{BTreeMap, BTreeSet};

    use semantic_vocabulary::{BlockId, ClaimId, MachineId, PlaceId};
    use terminal_psi::{
        BoundaryMachineDeclaration, CompletionReceipt, StructuralAccess, StructuralAffineDiscard,
        StructuralArgument, StructuralMultiplicity,
    };

    use super::component_empty_arguments::{SharedEmptyArgument, empty_record};
    use super::component_scalar_arguments::LentScalarArgument;
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
    use crate::embedding::program::TerminalProgram;
    use crate::engine::execution::TerminalExecution;
    use crate::storage::byte_sequences::{ByteSequenceView, binding::ByteSequenceBinding};

    pub(crate) struct PreparedComponentArguments {
        pub(crate) custody: ComponentInputCustody,
        pub(crate) remaining_affine: BTreeSet<StructuralAffineDiscard>,
        pub(crate) remaining_claims: BTreeMap<ClaimId, crate::engine::execution::LiveClaim>,
        pub(crate) retired_sources: Vec<PlaceId>,
        pub(crate) borrowed_mutations: Vec<StructuralRuntimePlace>,
    }

    pub(crate) struct ComponentInputCustody {
        pub(crate) source: Option<crate::boundary::effects::byte_buffers::BoundaryArguments>,
        pub(crate) values: Vec<TerminalStructuralValue>,
        pub(crate) contents: Vec<crate::TerminalStructuralContents>,
        byte_arguments: BTreeMap<usize, ComponentByteInput>,
        opaque_arguments: Vec<usize>,
        scalar_arguments: Vec<LentScalarArgument>,
        empty_arguments: Vec<SharedEmptyArgument>,
        _scalar_scope: Option<crate::storage::scalar_storage::ScalarLoanScope>,
    }

    enum ComponentByteInput {
        Shared(ByteSequenceView),
        Mutable(crate::component_byte_loans::ComponentByteArray),
    }

    impl ComponentByteInput {
        fn range(
            &self,
        ) -> Result<
            Option<crate::storage::storage_addresses::ByteAddressRange<'_>>,
            TerminalInterpretError,
        > {
            let (first, offset, length) = match self {
                Self::Shared(view) => {
                    let Some((first, offset)) = view.component_array_address(0) else {
                        return Ok(None);
                    };
                    (first, offset, view.len())
                }
                Self::Mutable(array) => {
                    let Some(first) = &array.first else {
                        return Ok(None);
                    };
                    (first, 0, array.cells.cells().len())
                }
            };
            first.byte_range(offset, length).map(Some)
        }
    }

    impl ComponentInputCustody {
        pub(crate) fn establish_lent_inputs(
            &self,
            child: &mut TerminalExecution<'_>,
        ) -> Result<(), TerminalInterpretError> {
            if self.source.is_none() && self.byte_arguments.is_empty() {
                return Ok(());
            }
            let program = child.program.clone();
            let entry = program.verified_machine(child.current_machine)?;
            if entry.structural_parameters.len() != self.values.len() {
                return Err(malformed());
            }
            for (&index, view) in &self.byte_arguments {
                let parameter = entry.structural_parameters.get(index).ok_or(malformed())?;
                let home = child.structural_value(parameter.place)?.clone();
                let binding = match view {
                    ComponentByteInput::Shared(bytes) => {
                        ByteSequenceBinding::Immutable(bytes.clone().with_descriptor_home(home))
                    }
                    ComponentByteInput::Mutable(lender) => lender.bind(child, home)?,
                };
                if child
                    .byte_sequence_values
                    .insert(parameter.place, binding)?
                    .is_some()
                {
                    return Err(malformed());
                }
            }
            for &index in &self.opaque_arguments {
                let parameter = entry.structural_parameters.get(index).ok_or(malformed())?;
                let value = self.values.get(index).ok_or(malformed())?;
                if !matches!(
                    parameter.access,
                    terminal_psi::reading_borrow_pair_pattern!()
                ) {
                    return Err(malformed());
                }
                let home = StructuralRuntimePlace::from(child.structural_value(parameter.place)?);
                child.component_lent_host_atoms.insert(home.clone(), ())?;
                child.structural_host_atoms.insert(
                    home,
                    crate::storage::structural_storage::HostStructuralPayload::Opaque(
                        value.opaque_identity,
                    ),
                )?;
            }
            for argument in &self.empty_arguments {
                argument.establish(child)?;
            }
            for argument in &self.scalar_arguments {
                argument.establish(child)?;
            }
            Ok(())
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    pub(crate) struct ComponentCallScope {
        pub(crate) float_evaluation: crate::float_result_policy::FloatEvaluation,
        pub(crate) namespace: Option<u64>,
        machine: MachineId,
        block: BlockId,
        depth: usize,
    }

    impl<'artifact> TerminalExecution<'artifact> {
        pub(crate) fn component_borrows_scalar_cells(
            &self,
            value: &crate::boundary::values::TerminalStructuralValue,
        ) -> Result<bool, TerminalInterpretError> {
            use crate::storage::structural_storage::cells;
            let home = StructuralRuntimePlace::from(value);
            Ok(cells(&self.structural_primitive_storage, &home)
                .next()
                .is_some()
                || cells(&self.structural_scalar_fields, &home)
                    .next()
                    .is_some()
                || (self.array_initialization.has_zeroed_elements(&home)
                    && !empty_record(self, value)?))
        }

        pub(crate) fn component_call_scope(&self) -> ComponentCallScope {
            ComponentCallScope {
                float_evaluation: self.float_evaluation,
                namespace: self.local_structural_identities.exposure_namespace,
                machine: self.current_machine,
                block: self.current,
                depth: self.call_stack.current(),
            }
        }

        pub(crate) fn prepare_component_arguments(
            &mut self,
            arguments: &[StructuralArgument],
            completion_receipts: &[CompletionReceipt],
            receiver: &BoundaryMachineDeclaration,
            provider: &TerminalProgram<'artifact>,
            selected: &psi_provider_selections::AdmittedComponentProvider,
        ) -> Result<PreparedComponentArguments, TerminalInterpretError> {
            let reject = |reason| TerminalInterpretError::UnsupportedSemanticVariant(reason);
            let supplied = provider
                .program
                .verified_boundary_machine(&selected.provider_boundary())?;
            let entry = provider.program.verified_machine(selected.candidate())?;
            if receiver.structural_parameters.len() != supplied.structural_parameters.len()
                || arguments.len() != receiver.structural_parameters.len()
                || entry.structural_parameters.len() != arguments.len()
                || !entry.content_entry_claims.is_empty()
                || entry.entry_claims.len()
                    != supplied
                        .structural_parameters
                        .iter()
                        .filter(|parameter| {
                            parameter.multiplicity == StructuralMultiplicity::Linear
                        })
                        .count()
            {
                return Err(malformed());
            }
            let mut prepared =
                self.prepare_boundary_arguments(&receiver.structural_parameters, arguments)?;
            crate::engine::custody::bind_active_structural_arguments(
                &receiver.structural_parameters,
                &prepared.values,
                &self.structural_types(),
                &self.array_initialization.cases(&self.structural_cases),
                self.account.as_ref(),
            )?;
            validate_boundary_requirements(receiver, |index| prepared.values.get(index))?;
            let byte_arguments =
                prepared.take_component_byte_views(self.local_structural_identities.cursor())?;
            let lending = arguments
                .iter()
                .any(|argument| argument.access != StructuralAccess::Owned);
            let mut values = if lending {
                prepared.values.clone()
            } else {
                std::mem::take(&mut prepared.values)
            };
            let mut contents = Vec::new();
            let mut opaque_arguments = Vec::new();
            let mut scalar_arguments = Vec::new();
            let mut empty_arguments = Vec::new();
            let mut remaining_affine = self.live_affine_frontier.clone();
            let receiver_types = self.structural_types();
            let provider_types = provider.program.structural_types();
            for (argument_index, (((argument, required), supplied), value)) in arguments
                .iter()
                .zip(&receiver.structural_parameters)
                .zip(&supplied.structural_parameters)
                .zip(&mut values)
                .enumerate()
            {
                let linear = required.multiplicity == StructuralMultiplicity::Linear;
                let receiver_type = receiver_types
                    .get(&required.structural_type)
                    .ok_or(malformed())?;
                let provider_type = provider_types
                    .get(&supplied.structural_type)
                    .ok_or(malformed())?;
                let owned = argument.access == StructuralAccess::Owned;
                let lent = matches!(
                    argument.access,
                    terminal_psi::reading_borrow_pair_pattern!()
                );
                let error =
                    |detail: String| TerminalInterpretError::StructuralArgumentPreparation {
                        stage: "component input",
                        detail: format!("argument {argument_index}: {detail}"),
                    };
                if argument.access != required.access
                    || required.access != supplied.access
                    || (!owned && !lent)
                {
                    return Err(error(format!(
                        "caller access {:?}, receiving access {:?}, provider access {:?}",
                        argument.access, required.access, supplied.access
                    )));
                }
                if required.multiplicity != supplied.multiplicity
                    || receiver_type.owns_linear_claim != linear
                    || provider_type.owns_linear_claim != linear
                {
                    return Err(error(format!(
                        "multiplicity or linear custody differs: receiver {:?}, provider {:?}",
                        required.multiplicity, supplied.multiplicity
                    )));
                }
                if !required.projected_qualifications.is_empty()
                    || !supplied.projected_qualifications.is_empty()
                    || !value.projected_qualifications.is_empty()
                {
                    return Err(error(
                        "component input has unsupported projected qualifications".into(),
                    ));
                }
                let byte_view = byte_arguments.contains_key(&argument_index);
                if let Some(binding) = byte_arguments.get(&argument_index) {
                    let admits = |shape: &terminal_psi::StructuralTypeShape| match shape {
                        terminal_psi::StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { access },
                        ) => access.is_none_or(|access| access == required.access),
                        _ => false,
                    };
                    if binding.access() != required.access
                        || !admits(&receiver_type.shape)
                        || !admits(&provider_type.shape)
                    {
                        return Err(error(format!(
                            "byte loan has incompatible access or shape: receiving {:?} {:?}, provider {:?} {:?}",
                            required.access,
                            receiver_type.shape,
                            supplied.access,
                            provider_type.shape
                        )));
                    }
                }
                // A shared descriptor only lends its checked view and never
                // transfers ownership of the array. Owned and generic carriers
                // still need their ordinary no-code cleanup or linear claim.
                if !linear
                    && !byte_view
                    && (!receiver_type.no_code_affine_cleanup
                        || !provider_type.no_code_affine_cleanup)
                {
                    return Err(error(
                        "component transfer lacks checked no-code cleanup".into(),
                    ));
                }
                let receiving_identity = self
                    .program
                    .catalogs
                    .identities
                    .text(receiver_type.identity);
                let supplying_identity = provider
                    .program
                    .catalogs
                    .identities
                    .text(provider_type.identity);
                // Provider admission matched the callable contract and result lifetimes.
                // Each artifact names the shared input region locally. The scoped
                // view above establishes the same byte element and access in both.
                if !byte_view
                    && !receiving_identity
                        .zip(supplying_identity)
                        .is_some_and(|(left, right)| !left.is_empty() && left == right)
                {
                    return Err(error(format!(
                        "closed structural types differ: receiver {receiving_identity:?}, provider {supplying_identity:?}"
                    )));
                }
                if owned
                    && crate::engine::custody::has_live_loan(
                        self.reference_referents.as_map(),
                        value,
                    )
                {
                    return Err(error(
                        "an owned component input still has a live loan".into(),
                    ));
                }
                if lent {
                    self.validate_descriptor_borrow(argument, required.access)?;
                }
                let formal = &entry.structural_parameters[argument_index];
                if formal.structural_type != supplied.structural_type
                    || formal.multiplicity != supplied.multiplicity
                    || formal.access != supplied.access
                {
                    return Err(reject(
                        "component entry differs from its admitted structural contract",
                    ));
                }
                let mut entry_claims = entry
                    .entry_claims
                    .iter()
                    .filter(|claim| claim.input == formal.place);
                let receipt_index = u32::try_from(argument_index).map_err(|_| malformed())?;
                let mut receipts = completion_receipts
                    .iter()
                    .filter(|receipt| receipt.argument_index == receipt_index);
                let carried_claim = if linear {
                    let claim = entry_claims.next().ok_or_else(|| {
                        reject("linear component input lacks its whole entry claim")
                    })?;
                    let receipt = receipts.next().ok_or_else(|| {
                        reject("linear component input lacks its actual caller claim")
                    })?;
                    let live = self
                        .live_claims
                        .get(&receipt.claim)
                        .ok_or_else(|| reject("linear component input claim is not live"))?;
                    if !claim.path.is_empty()
                        || !receipt.path.is_empty()
                        || entry_claims.next().is_some()
                        || receipts.next().is_some()
                        || live.place != Some(argument.place)
                        || live.path != argument.path
                        || live.multiplicity != Some(StructuralMultiplicity::Linear)
                    {
                        return Err(reject(
                            "linear component input lacks exactly one whole owned claim",
                        ));
                    }
                    Some(receipt.claim)
                } else if entry_claims.next().is_some() || receipts.next().is_some() {
                    return Err(reject(
                        "nonlinear component input carries unexpected claims",
                    ));
                } else {
                    None
                };
                if self.live_claims.iter().any(|(identity, claim)| {
                    claim.place == Some(argument.place)
                        && terminal_semantics::structural_paths_may_overlap(
                            &claim.path,
                            &argument.path,
                        )
                        && Some(*identity) != carried_claim
                }) {
                    return Err(reject(
                        "component input overlaps another live ownership claim",
                    ));
                }
                let home = StructuralRuntimePlace::from(&*value);
                let within_value = |stored: &StructuralRuntimePlace| {
                    stored.opaque_identity == home.opaque_identity
                        && stored.path.starts_with(&home.path)
                };
                if lent
                    && (self.structural_cases.keys().any(within_value)
                        || self.structural_byte_storage.keys().any(within_value)
                        || self.array_initialization.has_empty_array(&home))
                {
                    return Err(reject(
                        "component borrowed input needs its original materialized storage carrier",
                    ));
                }
                if self.reference_referents.keys().any(within_value)
                    || self.structural_element_view_fields.keys().any(within_value)
                    || self.original_storage_roots.keys().any(within_value)
                    || self.provider_storage.descriptors.keys().any(within_value)
                    || self
                        .provider_storage
                        .completed_profiles
                        .keys()
                        .any(within_value)
                    || self
                        .activation_storage
                        .claim_descriptors
                        .keys()
                        .any(within_value)
                    || self.structural_byte_descriptors.keys().any(within_value)
                    || self
                        .structural_byte_sequence_fields
                        .keys()
                        .any(|field| within_value(&field.parent))
                {
                    return Err(reject(
                        "component input requires a loan or resource storage transfer carrier",
                    ));
                }
                if byte_view {
                    // Its shared backing is installed alongside the child parameter.
                } else if lent && self.component_borrows_scalar_cells(value)? {
                    scalar_arguments.push(self.prepare_component_scalar_argument(
                        value,
                        argument_index,
                        required.access,
                        provider,
                        supplied.structural_type,
                    )?);
                } else if self.forward_host_atom(value).is_none() {
                    if required.access == StructuralAccess::SharedBorrow
                        && let Some(original) =
                            self.prepare_shared_empty_argument(value, argument_index)?
                    {
                        empty_arguments.push(original);
                    } else if !owned {
                        return Err(reject(
                            "component input requires actual unchanged opaque host storage",
                        ));
                    } else {
                        contents.push(self.capture_component_contents(
                            argument,
                            value,
                            argument_index,
                            provider,
                            supplied.structural_type,
                        )?);
                    }
                } else if lent {
                    opaque_arguments.push(argument_index);
                }
                value.qualifications =
                    value
                        .qualifications
                        .iter()
                        .map(|domain| {
                            selected
                        .input_membership(argument_index, *domain)
                        .ok_or_else(|| {
                            reject("component input membership has no admitted destination theory")
                        })
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                value.qualifications.sort();
                value.structural_type = supplied.structural_type;
                if owned && required.multiplicity == StructuralMultiplicity::Affine {
                    self.consume_affine_call_argument(&mut remaining_affine, argument)?;
                }
            }
            let retired_sources = super::frames::transferred_call_sources(
                arguments,
                &receiver.structural_parameters,
                &self.structural_values,
            )?;
            let remaining_claims = crate::engine::custody::complete_claims(
                &self.live_claims,
                arguments,
                completion_receipts,
            )?;
            let mut borrowed_mutations: Vec<_> = scalar_arguments
                .iter()
                .filter_map(|argument| argument.mutated_home().cloned())
                .collect();
            let scalar_scope = (!scalar_arguments.is_empty()
                || byte_arguments
                    .values()
                    .any(|binding| binding.access() == StructuralAccess::MutableBorrow))
            .then(crate::storage::scalar_storage::ScalarLoanScope::new);
            let mut scalar_views = BTreeMap::new();
            let scalar_arguments = scalar_arguments
                .into_iter()
                .map(|argument| {
                    argument.lend(
                        self,
                        scalar_scope.as_ref().ok_or(malformed())?,
                        &mut scalar_views,
                    )
                })
                .collect::<Result<_, _>>()?;
            let byte_arguments = byte_arguments
                .into_iter()
                .map(|(index, binding)| {
                    let input = match binding {
                        ByteSequenceBinding::Immutable(mut view) => {
                            view.lend_array_to_component(self)?;
                            ComponentByteInput::Shared(view)
                        }
                        ByteSequenceBinding::MutableArray {
                            array,
                            array_type,
                            offset,
                            length,
                            ..
                        } => {
                            borrowed_mutations.push(array.referent.clone());
                            let window = crate::storage::byte_sequences::OriginalByteArrayWindow {
                                array,
                                array_type,
                                offset: usize::try_from(offset).map_err(|_| malformed())?,
                                length: usize::try_from(length).map_err(|_| malformed())?,
                            };
                            ComponentByteInput::Mutable(self.lend_component_byte_array(
                                &window,
                                scalar_scope.as_ref().ok_or(malformed())?,
                            )?)
                        }
                        _ => return Err(malformed()),
                    };
                    Ok((index, input))
                })
                .collect::<Result<BTreeMap<_, _>, _>>()?;
            let mut ranges = Vec::new();
            for input in byte_arguments.values() {
                if let Some(range) = input.range()? {
                    let mutable = matches!(input, ComponentByteInput::Mutable(_));
                    if ranges
                        .iter()
                        .any(|(prior, exclusive)| (mutable || *exclusive) && range.overlaps(prior))
                    {
                        return Err(reject("component byte inputs overlap an exclusive window"));
                    }
                    ranges.push((range, mutable));
                }
            }
            Ok(PreparedComponentArguments {
                custody: ComponentInputCustody {
                    source: lending.then_some(prepared),
                    values,
                    contents,
                    byte_arguments,
                    opaque_arguments,
                    scalar_arguments,
                    empty_arguments,
                    _scalar_scope: scalar_scope,
                },
                remaining_affine,
                remaining_claims,
                retired_sources,
                borrowed_mutations,
            })
        }
    }
}
pub(crate) mod component_calls {
    use semantic_vocabulary::StructuralDomainId;
    use terminal_psi::{BoundaryMachineResult, OperationKind, OperationResult};
    use terminal_work::ExecutionMeter;

    use crate::boundary::effects::results::TerminalEffectResult;
    use crate::boundary::effects::{
        AdmittedBoundarySupply, TerminalEffect, TerminalEffectRejection,
    };
    use crate::boundary::errors::TerminalInterpretError;
    use crate::boundary::results::{TerminalExecutionResult, TerminalExecutionStatus};
    use crate::boundary::values::TerminalScalarValue;
    use crate::embedding::instance::ComponentBindings;
    use crate::engine::execution::{OperationFlow, TerminalExecution};

    impl<'artifact> TerminalExecution<'artifact> {
        pub(crate) fn execute_component_call(
            &mut self,
            operation: &terminal_psi::Operation,
            arguments: &[TerminalScalarValue],
            meter: &mut dyn ExecutionMeter,
            components: &mut ComponentBindings<'_, 'artifact>,
        ) -> Result<OperationFlow, TerminalInterpretError> {
            let reject = |reason| TerminalInterpretError::EffectRejected {
                operation: operation.id,
                rejection: TerminalEffectRejection::new(reason),
            };
            let OperationKind::BoundaryCall {
                boundary,
                structural_arguments,
                completion_receipts,
                ..
            } = &operation.kind
            else {
                return Err(reject(
                    "component dispatch reached another operation".to_owned(),
                ));
            };
            let binding = components.get_mut(boundary).ok_or_else(|| {
                reject(
                    "component invocation has no established producing instance binding".to_owned(),
                )
            })?;
            let caller = self.component_call_scope();
            let selected = binding.selected();
            let expected_supply = AdmittedBoundarySupply::ComponentProvider {
                provider: selected.provider(),
                provider_boundary: selected.provider_boundary(),
                candidate: selected.candidate(),
            };
            if selected.receiver() != &self.program.identity
                || selected.receiving_boundary() != *boundary
                || self.boundary_supplies.get(boundary) != Some(&expected_supply)
            {
                return Err(reject(
                    "component invocation differs from the exact receiving installation".to_owned(),
                ));
            }
            if !binding.pending_at(operation.id) {
                let declarations = self.program.clone();
                let receiver = declarations.verified_boundary_machine(boundary)?;
                let prepared = self.prepare_component_arguments(
                    structural_arguments,
                    completion_receipts,
                    receiver,
                    binding.provider_program(),
                    selected,
                )?;
                binding
                    .prepare(
                        caller,
                        operation.id,
                        arguments,
                        structural_arguments,
                        prepared.custody,
                        self.account.as_ref(),
                    )
                    .map_err(&reject)?;
                self.live_affine_frontier = prepared.remaining_affine;
                self.live_claims = prepared.remaining_claims;
                for home in prepared.borrowed_mutations {
                    self.invalidate_stored_provenance(&home);
                }
                for place in prepared.retired_sources {
                    self.structural_values
                        .remove(&place)
                        .expect("owned source was staged without parent mutation");
                }
            }
            match binding
                .invoke(caller, operation.id, arguments, structural_arguments, meter)
                .map_err(|rejection| TerminalInterpretError::EffectRejected {
                    operation: operation.id,
                    rejection,
                })? {
                Some(
                    status @ (TerminalExecutionStatus::SponsorExhausted(_)
                    | TerminalExecutionStatus::HostComputationPending(_)),
                ) => {
                    return Ok(OperationFlow::Yield(status));
                }
                Some(status @ TerminalExecutionStatus::AwaitingEffect(_)) => {
                    if operation.suspension_crossing.is_none() {
                        return Err(reject(
                            "component readiness requires the caller's checked suspension crossing"
                                .to_owned(),
                        ));
                    }
                    return Ok(OperationFlow::Yield(status));
                }
                Some(_) => {
                    return Err(reject(
                        "component invocation did not return normally".to_owned(),
                    ));
                }
                None => {}
            }
            let completed = binding.completed().ok_or_else(|| {
                reject("component invocation lost its owned completion".to_owned())
            })?;
            let selected = binding.selected();
            if completed.provider() != selected.provider()
                || completed.candidate() != selected.candidate()
                || Some(completed.instance_namespace())
                    == self.local_structural_identities.exposure_namespace
            {
                return Err(reject(
                    "component completion has another provider, entry or instance namespace"
                        .to_owned(),
                ));
            }
            let receiver = self
                .program
                .verified_boundary_machine(boundary)?
                .result
                .clone();
            let provider = binding.provider_program();
            let supplied = &provider
                .program
                .verified_boundary_machine(&selected.provider_boundary())?
                .result;
            let mut result_claims = self.live_claims.clone();
            let returned = match (&receiver, supplied, completed.value()) {
                (
                    BoundaryMachineResult::Unit,
                    BoundaryMachineResult::Unit,
                    TerminalExecutionResult::Unit,
                ) => TerminalEffectResult::Unit,
                (
                    BoundaryMachineResult::Scalar(left),
                    BoundaryMachineResult::Scalar(right),
                    TerminalExecutionResult::Scalar(value),
                ) if left == right && value.scalar_type() == left.scalar_type => {
                    TerminalEffectResult::Scalar(value.clone())
                }
                (
                    BoundaryMachineResult::Structural(left),
                    BoundaryMachineResult::Structural(right),
                    TerminalExecutionResult::ScalarCase(case),
                ) if left.multiplicity == right.multiplicity
                    && left.multiplicity != terminal_psi::StructuralMultiplicity::Linear
                    && left.qualifications.is_empty()
                    && right.qualifications.is_empty()
                    && left.projected_qualifications.is_empty()
                    && right.projected_qualifications.is_empty()
                    && case.value().structural_type == right.structural_type
                    && matches!(&operation.result, OperationResult::Structural(result) if result.claims.is_empty())
                    && completed.returned_claims().is_some_and(<[_]>::is_empty) =>
                {
                    TerminalEffectResult::Aggregate(self.receive_component_case(
                        provider,
                        case.value(),
                        left.structural_type,
                    )?)
                }
                (
                    BoundaryMachineResult::Structural(left),
                    BoundaryMachineResult::Structural(right),
                    TerminalExecutionResult::Structural(returned),
                ) => {
                    let types = self.structural_types();
                    let receiver_type = types.get(&left.structural_type).ok_or_else(|| {
                        reject("component receiver lost its result type".to_owned())
                    })?;
                    let provider_types = provider.program.structural_types();
                    let provider_type =
                        provider_types.get(&right.structural_type).ok_or_else(|| {
                            reject("component producer lost its result type".to_owned())
                        })?;
                    if returned.value.structural_type != right.structural_type
                        || left.multiplicity != right.multiplicity
                        || !left.projected_qualifications.is_empty()
                        || !right.projected_qualifications.is_empty()
                        || receiver_type.owns_linear_claim
                            != (left.multiplicity == terminal_psi::StructuralMultiplicity::Linear)
                        || provider_type.owns_linear_claim != receiver_type.owns_linear_claim
                        || (!receiver_type.owns_linear_claim
                            && (!receiver_type.no_code_affine_cleanup
                                || !provider_type.no_code_affine_cleanup))
                        || !self
                            .program
                            .catalogs
                            .identities
                            .text(receiver_type.identity)
                            .zip(
                                provider
                                    .program
                                    .catalogs
                                    .identities
                                    .text(provider_type.identity),
                            )
                            .is_some_and(|(left, right)| !left.is_empty() && left == right)
                    {
                        return Err(reject(
                        "component result lacks exact closed type or transferable Inert custody"
                            .to_owned(),
                    ));
                    }
                    let mut value = returned.value.clone();
                    value.structural_type = left.structural_type;
                    value.qualifications = value
                        .qualifications
                        .iter()
                        .map(|domain| {
                            selected.result_membership(*domain).ok_or_else(|| {
                                reject("component returned an unmapped membership".to_owned())
                            })
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    value.qualifications.sort();
                    let domains = &self.program.catalogs.types.structural_domains;
                    let entails =
                        |actual: &[StructuralDomainId], required: &[StructuralDomainId]| {
                            required.iter().all(|identity| {
                                domains
                                    .iter()
                                    .find(|domain| domain.id == *identity)
                                    .is_some_and(|domain| {
                                        domain.carrier == left.structural_type
                                            && domain
                                                .missing_membership_requirements(domains, actual)
                                                .is_some_and(|missing| missing.is_empty())
                                    })
                            })
                        };
                    if !entails(&value.qualifications, &left.qualifications)
                        || !entails(&left.qualifications, &value.qualifications)
                    {
                        return Err(reject(format!(
                            "component result membership closures differ: returned={:?}, receiving={:?}",
                            value.qualifications, left.qualifications,
                        )));
                    }
                    value.qualifications.clone_from(&left.qualifications);
                    let claims = completed.returned_claims().ok_or_else(|| {
                        reject("component return lost its owned claim bindings".to_owned())
                    })?;
                    if let OperationResult::Structural(result) = &operation.result {
                        if self.structural_values.contains_key(&result.place)
                            || crate::engine::custody::place_is_claimed(
                                &self.live_claims,
                                result.place,
                            )
                            || self
                                .live_affine_frontier
                                .iter()
                                .any(|value| value.place == result.place)
                        {
                            return Err(reject(
                                "component receiving result place still owns custody".to_owned(),
                            ));
                        }
                        if receiver_type.owns_linear_claim {
                            if claims.len() != 1
                                || !claims[0].path.is_empty()
                                || returned.claims != [claims[0].claim]
                                || result.claims.len() != 1
                                || !result.claims[0].path.is_empty()
                            {
                                return Err(reject(
                                "linear component result lacks exactly one whole returned claim"
                                    .to_owned(),
                            ));
                            }
                        } else if !claims.is_empty()
                            || !returned.claims.is_empty()
                            || !result.claims.is_empty()
                        {
                            return Err(reject(
                                "nonlinear component result carries unexpected claims".to_owned(),
                            ));
                        }
                        for claim in &result.claims {
                            crate::engine::custody::bind_result_claim(
                                &mut result_claims,
                                claim,
                                result,
                            )?;
                        }
                    } else {
                        return Err(reject(
                            "component structural result has no receiving home".to_owned(),
                        ));
                    }
                    self.local_structural_identities.reserve_host_at_cursor(
                        &value,
                        self.local_structural_identities.cursor(),
                    )?;
                    TerminalEffectResult::Structural(value)
                }
                _ => {
                    return Err(reject(
                        "component completion disagrees with the checked receiving result"
                            .to_owned(),
                    ));
                }
            };
            let provider = completed.provider();
            let candidate = completed.candidate();
            let instance_namespace = completed.instance_namespace();
            self.commit_boundary_result(&operation.result, &receiver, returned)?;
            self.live_claims = result_claims;
            self.effects.push(TerminalEffect::ComponentCall {
                site: crate::TerminalEffectWait {
                    program: self.program.identity.clone(),
                    machine: self.current_machine,
                    block: self.current,
                    operation: operation.id,
                    boundary: *boundary,
                },
                provider,
                candidate,
                instance_namespace,
                effects: binding.acknowledge(),
            });
            Ok(OperationFlow::Advance)
        }
    }
}
pub(crate) mod component_contents {
    use semantic_vocabulary::{CanonicalStructuralPathSegment as Path, StructuralTypeId};
    use terminal_psi::{StructuralArgument, StructuralTypeDeclaration, TerminalIdentityTable};

    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::embedding::program::{ProgramDeclarations, TerminalProgram};
    use crate::engine::execution::TerminalExecution;
    use crate::storage::structural_storage::contents::{self, StorageLeafKind};
    use crate::{
        TerminalBoundaryStorageValue, TerminalStorageContents, TerminalStructuralContents,
        TerminalStructuralValue,
    };

    impl TerminalExecution<'_> {
        pub(crate) fn component_storage_path(
            &self,
            source_type: StructuralTypeId,
            destination_type: StructuralTypeId,
            provider: &TerminalProgram<'_>,
            path: &[Path],
        ) -> Result<Vec<Path>, TerminalInterpretError> {
            self.component_contents_mapping(provider)
                .rehome_path(source_type, destination_type, path)
                .map(|(path, _, _)| path)
        }

        fn component_contents_mapping<'source, 'destination>(
            &'source self,
            provider: &'destination TerminalProgram<'_>,
        ) -> ComponentContentsMapping<'source, 'destination> {
            ComponentContentsMapping {
                source_types: self.structural_types(),
                source_identities: &self.program.catalogs.identities,
                destination_types: provider.program.structural_types(),
                destination_identities: &provider.program.catalogs.identities,
            }
        }

        pub(crate) fn receive_component_case(
            &self,
            provider: &TerminalProgram<'_>,
            result: &crate::TerminalAggregateValue,
            destination: StructuralTypeId,
        ) -> Result<crate::TerminalAggregateValue, TerminalInterpretError> {
            let mapping = ComponentContentsMapping {
                source_types: provider.program.structural_types(),
                source_identities: &provider.program.catalogs.identities,
                destination_types: self.structural_types(),
                destination_identities: &self.program.catalogs.identities,
            };
            let source = result.structural_type;
            let case = result.result_case.ok_or(malformed())?;
            let root = mapping.rehome(
                source,
                destination,
                TerminalBoundaryStorageValue {
                    path: Vec::new(),
                    contents: TerminalStorageContents::Case(case),
                },
            )?;
            let TerminalStorageContents::Case(received_case) = root.contents else {
                return Err(malformed());
            };
            let mut fields = Vec::with_capacity(result.fields.len());
            for field in &result.fields {
                let mut rooted = field.clone();
                rooted.path.insert(0, Path::Case(case));
                let mut received = mapping.rehome(source, destination, rooted)?;
                if received.path.first() != Some(&Path::Case(received_case)) {
                    return Err(malformed());
                }
                received.path.remove(0);
                fields.push(received);
            }
            Ok(crate::TerminalAggregateValue {
                structural_type: destination,
                result_case: Some(received_case),
                fields,
            })
        }

        pub(crate) fn capture_component_contents(
            &self,
            argument: &StructuralArgument,
            value: &TerminalStructuralValue,
            argument_index: usize,
            provider: &TerminalProgram<'_>,
            destination_type: StructuralTypeId,
        ) -> Result<TerminalStructuralContents, TerminalInterpretError> {
            let description = contents::describe(self, value, argument.access, None)?;
            if description.requires_erased_establishment
                || description.leaves.iter().any(|leaf| {
                    matches!(
                        leaf.kind,
                        StorageLeafKind::Opaque { .. } | StorageLeafKind::ByteField { .. }
                    )
                })
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "component contents cannot manufacture opaque backing or erased custody",
                ));
            }
            let (values, _) = contents::capture(
                self,
                argument.place,
                value,
                None,
                None,
                argument.access,
                &description.leaves,
                &[],
                None,
            )?;
            let mapping = self.component_contents_mapping(provider);
            let mut values = values
                .into_iter()
                .map(|contents| mapping.rehome(value.structural_type, destination_type, contents))
                .collect::<Result<Vec<_>, _>>()?;
            values.sort_by(|left, right| left.path.cmp(&right.path));
            Ok(TerminalStructuralContents {
                argument_index: u32::try_from(argument_index).map_err(|_| malformed())?,
                values,
            })
        }
    }

    struct ComponentContentsMapping<'source, 'destination> {
        source_types: ProgramDeclarations<'source, StructuralTypeDeclaration>,
        source_identities: &'source TerminalIdentityTable,
        destination_types: ProgramDeclarations<'destination, StructuralTypeDeclaration>,
        destination_identities: &'destination TerminalIdentityTable,
    }

    impl ComponentContentsMapping<'_, '_> {
        fn rehome(
            &self,
            source_type: StructuralTypeId,
            destination_type: StructuralTypeId,
            contents: TerminalBoundaryStorageValue,
        ) -> Result<TerminalBoundaryStorageValue, TerminalInterpretError> {
            let (path, source_type, destination_type) =
                self.rehome_path(source_type, destination_type, &contents.path)?;
            let contents = match contents.contents {
                value @ (TerminalStorageContents::Scalar { .. }
                | TerminalStorageContents::Bytes(_)) => value,
                TerminalStorageContents::Elements { .. } => {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "component contents cannot manufacture immutable sequence backing",
                    ));
                }
                TerminalStorageContents::Case(case) => {
                    let source = self.source_types.declaration(&source_type)?;
                    let source = terminal_psi::find_structural_case(
                        source.shape.sum_cases().ok_or(malformed())?,
                        case,
                    )
                    .ok_or(malformed())?;
                    let destination = self.destination_types.declaration(&destination_type)?;
                    let destination = terminal_psi::structural_case_by_identity(
                        destination.shape.sum_cases().ok_or(malformed())?,
                        self.map_identity(source.identity)?,
                    )
                    .ok_or(malformed())?;
                    self.check_owner(
                        source.declaration_identity,
                        destination.declaration_identity,
                    )?;
                    TerminalStorageContents::Case(destination.id)
                }
            };
            Ok(TerminalBoundaryStorageValue { path, contents })
        }

        fn rehome_path(
            &self,
            mut source_type: StructuralTypeId,
            mut destination_type: StructuralTypeId,
            source_path: &[Path],
        ) -> Result<(Vec<Path>, StructuralTypeId, StructuralTypeId), TerminalInterpretError>
        {
            let mut path = Vec::with_capacity(source_path.len());
            let mut source_case_fields = None;
            let mut destination_case_fields = None;
            for (position, segment) in source_path.iter().enumerate() {
                let source = self.source_types.declaration(&source_type)?;
                let destination = self.destination_types.declaration(&destination_type)?;
                self.check_owner(
                    source.declaration_identity,
                    destination.declaration_identity,
                )?;
                if self.map_identity(source.identity)? != destination.identity {
                    return Err(malformed());
                }
                match segment {
                    Path::Case(case) => {
                        if source_case_fields.is_some() {
                            return Err(malformed());
                        }
                        let source = terminal_psi::find_structural_case(
                            source.shape.sum_cases().ok_or(malformed())?,
                            *case,
                        )
                        .ok_or(malformed())?;
                        let identity = self.map_identity(source.identity)?;
                        let destination = terminal_psi::structural_case_by_identity(
                            destination.shape.sum_cases().ok_or(malformed())?,
                            identity,
                        )
                        .ok_or(malformed())?;
                        self.check_owner(
                            source.declaration_identity,
                            destination.declaration_identity,
                        )?;
                        path.push(Path::Case(destination.id));
                        source_case_fields = Some(source.fields.as_slice());
                        destination_case_fields = Some(destination.fields.as_slice());
                    }
                    Path::Field(field) => {
                        let source_fields = source_case_fields
                            .take()
                            .or_else(|| source.shape.direct_fields())
                            .ok_or(malformed())?;
                        let source = source_fields
                            .iter()
                            .find(|candidate| candidate.id == *field)
                            .ok_or(malformed())?;
                        let destination_fields = destination_case_fields
                            .take()
                            .or_else(|| destination.shape.direct_fields())
                            .ok_or(malformed())?;
                        let destination = terminal_psi::live_field_by_identity(
                            destination_fields,
                            self.map_identity(source.identity)?,
                        )
                        .ok_or(malformed())?;
                        self.check_owner(
                            source.declaration_identity,
                            destination.declaration_identity,
                        )?;
                        if source.relevance.is_erased() {
                            return Err(malformed());
                        }
                        path.push(Path::Field(destination.id));
                        match (
                            source.field_type.as_structural(),
                            destination.field_type.as_structural(),
                        ) {
                            (Some(source), Some(destination)) => {
                                source_type = source;
                                destination_type = destination;
                            }
                            (None, None) if position + 1 == source_path.len() => {}
                            _ => return Err(malformed()),
                        }
                    }
                    Path::FixedIndex(element_index) => {
                        if source_case_fields.is_some() {
                            return Err(malformed());
                        }
                        let (
                            terminal_psi::StructuralTypeShape::FixedArray {
                                element: source,
                                length: source_length,
                            },
                            terminal_psi::StructuralTypeShape::FixedArray {
                                element: destination,
                                length: destination_length,
                            },
                        ) = (&source.shape, &destination.shape)
                        else {
                            return Err(malformed());
                        };
                        if source_length.literal() != destination_length.literal()
                            || !source_length
                                .literal()
                                .is_some_and(|length| *element_index < length)
                        {
                            return Err(malformed());
                        }
                        source_type = *source;
                        destination_type = *destination;
                        path.push(*segment);
                    }
                    Path::Referent => {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "component contents cannot cross a reference",
                        ));
                    }
                }
            }
            if source_case_fields.is_some() {
                return Err(malformed());
            }
            let source = self.source_types.declaration(&source_type)?;
            let destination = self.destination_types.declaration(&destination_type)?;
            self.check_owner(
                source.declaration_identity,
                destination.declaration_identity,
            )?;
            if self.map_identity(source.identity)? != destination.identity {
                return Err(malformed());
            }
            Ok((path, source_type, destination_type))
        }

        fn check_owner(
            &self,
            source: terminal_psi::TerminalIdentityIndex,
            destination: terminal_psi::TerminalIdentityIndex,
        ) -> Result<(), TerminalInterpretError> {
            if source.is_absent() && destination.is_absent() {
                return Ok(());
            }
            terminal_psi::NominalDeclarationIdentity::new(source)
                .same_identity_as(
                    self.source_identities,
                    &terminal_psi::NominalDeclarationIdentity::new(destination),
                    self.destination_identities,
                )
                .then_some(())
                .ok_or(malformed())
        }

        fn map_identity(
            &self,
            identity: terminal_psi::TerminalIdentityIndex,
        ) -> Result<terminal_psi::TerminalIdentityIndex, TerminalInterpretError> {
            let name = self.source_identities.text(identity).ok_or(malformed())?;
            let destination = self
                .destination_identities
                .index_of(name)
                .ok_or(malformed())?;
            if identity.is_absent() {
                return Err(malformed());
            }
            self.check_owner(identity, destination)?;
            Ok(destination)
        }
    }

    #[cfg(test)]
    pub(crate) mod tests {
        use super::*;
        use semantic_vocabulary::{ScalarType, StructuralCaseId, StructuralFieldId};
        use terminal_psi::{
            BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
            StructuralFieldType, StructuralTypeShape, TerminalIdentityTableBuilder,
        };

        struct Fixture {
            identities: TerminalIdentityTable,
            declarations: Vec<StructuralTypeDeclaration>,
            offset: u64,
        }

        impl Fixture {
            fn new(offset: u64) -> Self {
                let mut identities = TerminalIdentityTableBuilder::default();
                if offset != 0 {
                    identities.intern("unrelated table prefix");
                }
                let declaration =
                    |identities: &mut TerminalIdentityTableBuilder, ordinal, identity, shape| {
                        StructuralTypeDeclaration {
                            declaration_identity: Default::default(),
                            requires: Vec::new(),
                            quotient_carrier: None,
                            id: StructuralTypeId::new(offset + ordinal).unwrap(),
                            identity: identities.intern(identity),
                            owns_linear_claim: false,
                            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                            no_code_affine_cleanup: true,
                            descriptor_cleanup: false,
                            nominal_cleanup: None,
                            scalar_restriction: None,
                            shape,
                        }
                    };
                let field = |identities: &mut TerminalIdentityTableBuilder,
                             ordinal,
                             identity,
                             field_type| StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(offset + ordinal).unwrap(),
                    identity: identities.intern(identity),
                    relevance: BindingRelevance::Relevant,
                    field_type,
                    storage: None,
                };
                let common = field(
                    &mut identities,
                    11,
                    "flag",
                    StructuralFieldType::Scalar(ScalarType::Boolean),
                );
                let payload = field(
                    &mut identities,
                    12,
                    "bits",
                    StructuralFieldType::Structural(StructuralTypeId::new(offset + 2).unwrap()),
                );
                let case = StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(offset + 70).unwrap(),
                    identity: identities.intern("Active"),
                    fields: vec![payload],
                };
                let declarations = vec![
                    declaration(
                        &mut identities,
                        1,
                        "Envelope",
                        StructuralTypeShape::Mixed {
                            fields: vec![common],
                            cases: vec![case],
                        },
                    ),
                    declaration(
                        &mut identities,
                        2,
                        "[bool;2]",
                        StructuralTypeShape::FixedArray {
                            element: StructuralTypeId::new(offset + 3).unwrap(),
                            length: 2.into(),
                        },
                    ),
                    declaration(
                        &mut identities,
                        3,
                        "bool",
                        StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
                    ),
                ];
                Self {
                    identities: identities.build(),
                    declarations,
                    offset,
                }
            }
            fn root(&self) -> StructuralTypeId {
                self.declarations[0].id
            }
            fn payload_path(&self, element: u64) -> Vec<Path> {
                vec![
                    Path::Case(StructuralCaseId::new(self.offset + 70).unwrap()),
                    Path::Field(StructuralFieldId::new(self.offset + 12).unwrap()),
                    Path::FixedIndex(element),
                ]
            }
        }

        fn mapping<'source, 'destination>(
            source: &'source Fixture,
            destination: &'destination Fixture,
        ) -> ComponentContentsMapping<'source, 'destination> {
            ComponentContentsMapping {
                source_types: ProgramDeclarations::new(&source.declarations),
                source_identities: &source.identities,
                destination_types: ProgramDeclarations::new(&destination.declarations),
                destination_identities: &destination.identities,
            }
        }

        fn scalar(path: Vec<Path>) -> TerminalBoundaryStorageValue {
            TerminalBoundaryStorageValue {
                path,
                contents: TerminalStorageContents::Scalar {
                    value: crate::TerminalScalarValue::Boolean(true),
                    stored_scalar: ScalarType::Boolean,
                },
            }
        }

        #[test]
        fn component_contents_rehome_nominal_cases_payloads_and_array_cells() {
            let source = Fixture::new(0);
            let destination = Fixture::new(100);
            let mapping = mapping(&source, &destination);
            let selected = mapping
                .rehome(
                    source.root(),
                    destination.root(),
                    TerminalBoundaryStorageValue {
                        path: vec![],
                        contents: TerminalStorageContents::Case(StructuralCaseId::new(70).unwrap()),
                    },
                )
                .unwrap();
            assert_eq!(
                selected.contents,
                TerminalStorageContents::Case(StructuralCaseId::new(170).unwrap())
            );
            let payload = mapping
                .rehome(
                    source.root(),
                    destination.root(),
                    scalar(source.payload_path(1)),
                )
                .unwrap();
            assert_eq!(payload.path, destination.payload_path(1));
            let common = mapping
                .rehome(
                    source.root(),
                    destination.root(),
                    scalar(vec![Path::Field(StructuralFieldId::new(11).unwrap())]),
                )
                .unwrap();
            assert_eq!(
                common.path,
                vec![Path::Field(StructuralFieldId::new(111).unwrap())]
            );
        }

        #[test]
        fn component_contents_reject_same_field_label_from_a_different_declaration() {
            let source = Fixture::new(0);
            let mut destination = Fixture::new(100);
            let mut names = destination.identities.clone().into_builder();
            let unrelated = names.intern("other::Packet::bits");
            destination.identities = names.build();
            let StructuralTypeShape::Mixed { cases, .. } = &mut destination.declarations[0].shape
            else {
                panic!("fixture is mixed")
            };
            cases[0].fields[0].declaration_identity = unrelated;
            assert!(
                mapping(&source, &destination)
                    .rehome(
                        source.root(),
                        destination.root(),
                        scalar(source.payload_path(1))
                    )
                    .is_err()
            );
        }

        #[test]
        fn component_contents_refuse_reference_crossings_bad_indexes_and_nominal_substitutions() {
            let source = Fixture::new(0);
            let mut destination = Fixture::new(100);
            assert!(
                mapping(&source, &destination)
                    .rehome(
                        source.root(),
                        destination.root(),
                        scalar(vec![Path::Referent])
                    )
                    .is_err()
            );
            assert!(
                mapping(&source, &destination)
                    .rehome(
                        source.root(),
                        destination.root(),
                        scalar(source.payload_path(2))
                    )
                    .is_err()
            );
            let mut identities = destination.identities.clone().into_builder();
            destination.declarations[2].identity = identities.intern("OtherBool");
            destination.identities = identities.build();
            assert!(
                mapping(&source, &destination)
                    .rehome(
                        source.root(),
                        destination.root(),
                        scalar(source.payload_path(1))
                    )
                    .is_err()
            );
            let mut destination = Fixture::new(100);
            let mut identities = destination.identities.clone().into_builder();
            let wrong = identities.intern("unrelated_bits");
            let StructuralTypeShape::Mixed { cases, .. } = &mut destination.declarations[0].shape
            else {
                panic!("fixture is mixed")
            };
            cases[0].fields[0].identity = wrong;
            destination.identities = identities.build();
            assert!(
                mapping(&source, &destination)
                    .rehome(
                        source.root(),
                        destination.root(),
                        scalar(source.payload_path(1))
                    )
                    .is_err()
            );
        }
    }
}
pub(crate) mod component_empty_arguments {
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
    use crate::engine::execution::TerminalExecution;
    use crate::storage::storage_addresses::{ScalarStorageAddress, ScalarStorageAddressKey};
    use crate::storage::structural_storage::contents;
    use terminal_psi::{StructuralAccess, StructuralTypeShape};

    pub(crate) struct SharedEmptyArgument {
        index: usize,
        original: ScalarStorageAddress,
    }

    pub(super) fn empty_record(
        execution: &TerminalExecution<'_>,
        value: &TerminalStructuralValue,
    ) -> Result<bool, TerminalInterpretError> {
        if !matches!(execution.structural_declaration(value.structural_type)?.shape,
        StructuralTypeShape::Record { ref fields, .. } if fields.is_empty())
        {
            return Ok(false);
        }
        let described = contents::describe(execution, value, StructuralAccess::SharedBorrow, None)?;
        Ok(described.leaves.is_empty()
            && !described.requires_atomic_storage
            && !described.requires_erased_establishment)
    }

    impl TerminalExecution<'_> {
        pub(crate) fn prepare_shared_empty_argument(
            &self,
            value: &TerminalStructuralValue,
            index: usize,
        ) -> Result<Option<SharedEmptyArgument>, TerminalInterpretError> {
            if !empty_record(self, value)? {
                return Ok(None);
            }
            let home = StructuralRuntimePlace::from(value);
            let key = ScalarStorageAddressKey::Scalar(home.clone());
            let formed = self
                .local_structural_identities
                .owns_allocated(home.opaque_identity)
                && self.structural_values.values().any(|owner| {
                    owner.opaque_identity == home.opaque_identity
                        && home.path.starts_with(&owner.path)
                });
            if !formed && !self.component_borrowed_addresses.contains_key(&key) {
                return Ok(None);
            }
            Ok(Some(SharedEmptyArgument {
                index,
                original: self.scalar_storage_address(&key)?,
            }))
        }
    }

    impl SharedEmptyArgument {
        pub(crate) fn establish(
            &self,
            child: &mut TerminalExecution<'_>,
        ) -> Result<(), TerminalInterpretError> {
            let entry = child.program.verified_machine(child.current_machine)?;
            let parameter = entry
                .structural_parameters
                .get(self.index)
                .ok_or(malformed())?;
            if parameter.access != StructuralAccess::SharedBorrow {
                return Err(malformed());
            }
            let value = child.structural_value(parameter.place)?;
            if !empty_record(child, value)? {
                return Err(malformed());
            }
            let key = ScalarStorageAddressKey::Scalar(StructuralRuntimePlace::from(value));
            if let Some(existing) = child.component_borrowed_addresses.get(&key) {
                return if existing == &self.original {
                    Ok(())
                } else {
                    Err(malformed())
                };
            }
            child
                .component_borrowed_addresses
                .insert(key, self.original.clone())?;
            Ok(())
        }
    }
}
pub(crate) mod component_scalar_arguments {
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
    use crate::embedding::program::TerminalProgram;
    use crate::engine::execution::TerminalExecution;
    use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
    use crate::storage::scalar_storage::{ScalarCell, ScalarLoanAccess, ScalarLoanScope};
    use crate::storage::storage_addresses::{ScalarStorageAddress, ScalarStorageAddressKey};
    use crate::storage::structural_storage::contents::{self, StorageLeafKind};
    use semantic_vocabulary::{CanonicalStructuralPathSegment, ScalarType, StructuralTypeId};
    use std::collections::BTreeMap;
    use terminal_psi::{StructuralAccess, StructuralFieldType};

    pub(crate) struct PreparedScalarArgument {
        index: usize,
        root: StructuralRuntimePlace,
        access: StructuralAccess,
        cells: Vec<PreparedScalarCell>,
    }

    struct PreparedScalarCell {
        source: ScalarStorageAddressKey,
        path: Vec<CanonicalStructuralPathSegment>,
        scalar: ScalarType,
        stored_scalar: ScalarType,
        restriction: Option<StructuralFieldType>,
        address: ScalarStorageAddress,
        parent_addresses: Vec<ScalarStorageAddress>,
    }

    impl PreparedScalarCell {
        fn loan_access(&self, borrow: StructuralAccess) -> ScalarLoanAccess {
            ScalarLoanAccess {
                borrow,
                atomic: self
                    .restriction
                    .as_ref()
                    .and_then(StructuralFieldType::atomic_cell_type),
            }
        }
    }

    pub(crate) struct LentScalarArgument {
        index: usize,
        access: StructuralAccess,
        cells: Vec<(PreparedScalarCell, ScalarCell)>,
    }

    fn reject() -> TerminalInterpretError {
        TerminalInterpretError::UnsupportedSemanticVariant(
            "component borrowed input needs its original materialized storage carrier",
        )
    }

    fn scalar_key(
        endpoint: &PrimitiveStorageEndpoint,
    ) -> Result<ScalarStorageAddressKey, TerminalInterpretError> {
        match endpoint {
            PrimitiveStorageEndpoint::Scalar(home) => {
                Ok(ScalarStorageAddressKey::Scalar(home.clone()))
            }
            PrimitiveStorageEndpoint::ScalarField(field) => {
                Ok(ScalarStorageAddressKey::Field(field.clone()))
            }
            _ => Err(reject()),
        }
    }

    fn parent(key: &ScalarStorageAddressKey) -> &StructuralRuntimePlace {
        match key {
            ScalarStorageAddressKey::Scalar(home) => home,
            ScalarStorageAddressKey::Field(field) => &field.parent,
        }
    }

    fn cell(
        source: &TerminalExecution<'_>,
        key: &ScalarStorageAddressKey,
    ) -> Result<Option<ScalarCell>, TerminalInterpretError> {
        match key {
            ScalarStorageAddressKey::Scalar(home) => {
                source.primitive_cell(home)
            }
            ScalarStorageAddressKey::Field(field) => source.scalar_field_cell(field),
        }
    }

    fn cell_mut<'source>(
        source: &'source mut TerminalExecution<'_>,
        key: &ScalarStorageAddressKey,
    ) -> Result<Option<&'source mut ScalarCell>, TerminalInterpretError> {
        match key {
            ScalarStorageAddressKey::Scalar(home) => {
                source.primitive_cell_mut(home)
            }
            ScalarStorageAddressKey::Field(field) => source.scalar_field_cell_mut(field),
        }
    }

    impl TerminalExecution<'_> {
        pub(crate) fn prepare_component_scalar_argument(
            &self,
            value: &TerminalStructuralValue,
            index: usize,
            access: StructuralAccess,
            provider: &TerminalProgram<'_>,
            destination_type: StructuralTypeId,
        ) -> Result<PreparedScalarArgument, TerminalInterpretError> {
            let description = contents::describe_loan(self, value, access)?;
            if description.requires_erased_establishment || description.leaves.is_empty() {
                return Err(reject());
            }
            let root = StructuralRuntimePlace::from(value);
            let mut cells = Vec::with_capacity(description.leaves.len());
            for leaf in description.leaves {
                let StorageLeafKind::Scalar {
                    destination,
                    scalar,
                    restriction,
                    stored_scalar,
                } = leaf.kind
                else {
                    return Err(reject());
                };
                let source = scalar_key(&destination)?;
                let actual = cell(self, &source)?.ok_or_else(reject)?;
                if actual.scalar_type() != stored_scalar {
                    return Err(malformed());
                }
                let source_parent = parent(&source);
                if source_parent.opaque_identity != root.opaque_identity
                    || !source_parent.path.starts_with(&root.path)
                {
                    return Err(reject());
                }
                let parent_addresses = (root.path.len()..=source_parent.path.len())
                    .map(|length| {
                        self.scalar_storage_address(&ScalarStorageAddressKey::Scalar(
                            StructuralRuntimePlace {
                                opaque_identity: root.opaque_identity,
                                path: source_parent.path[..length].to_vec(),
                            },
                        ))
                    })
                    .collect::<Result<_, _>>()?;
                cells.push(PreparedScalarCell {
                    path: self.component_storage_path(
                        value.structural_type,
                        destination_type,
                        provider,
                        &leaf.path,
                    )?,
                    scalar,
                    stored_scalar,
                    restriction,
                    address: self.scalar_storage_address(&source)?,
                    source,
                    parent_addresses,
                });
            }
            Ok(PreparedScalarArgument {
                index,
                root,
                access,
                cells,
            })
        }
    }

    impl PreparedScalarArgument {
        pub(crate) fn mutated_home(&self) -> Option<&StructuralRuntimePlace> {
            let may_write = self
                .cells
                .iter()
                .any(|cell| cell.loan_access(self.access).writable());
            may_write.then_some(&self.root)
        }

        pub(crate) fn lend(
            self,
            source: &mut TerminalExecution<'_>,
            lifetime: &ScalarLoanScope,
            views: &mut BTreeMap<ScalarStorageAddressKey, (ScalarLoanAccess, ScalarCell)>,
        ) -> Result<LentScalarArgument, TerminalInterpretError> {
            let mut cells = Vec::with_capacity(self.cells.len());
            for prepared in self.cells {
                let access = prepared.loan_access(self.access);
                let borrowed = if let Some((prior, previous)) = views.get(&prepared.source) {
                    if !access.may_alias(*prior) {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "component inputs overlap an exclusive scalar home",
                        ));
                    }
                    previous.clone()
                } else {
                    let original = cell_mut(source, &prepared.source)?.ok_or(malformed())?;
                    let borrowed = lifetime.lend(original, access)?;
                    views.insert(prepared.source.clone(), (access, borrowed.clone()));
                    borrowed
                };
                cells.push((prepared, borrowed));
            }
            Ok(LentScalarArgument {
                index: self.index,
                access: self.access,
                cells,
            })
        }
    }

    impl LentScalarArgument {
        pub(crate) fn establish(
            &self,
            child: &mut TerminalExecution<'_>,
        ) -> Result<(), TerminalInterpretError> {
            let entry = child.program.verified_machine(child.current_machine)?;
            let parameter = entry
                .structural_parameters
                .get(self.index)
                .ok_or(malformed())?;
            if parameter.access != self.access {
                return Err(malformed());
            }
            let value = child.structural_value(parameter.place)?.clone();
            let root = StructuralRuntimePlace::from(&value);
            let description = contents::describe_loan(child, &value, self.access)?;
            if description.requires_erased_establishment
                || description.leaves.len() != self.cells.len()
            {
                return Err(reject());
            }
            let mut destinations = BTreeMap::new();
            for leaf in description.leaves {
                if destinations.insert(leaf.path, leaf.kind).is_some() {
                    return Err(malformed());
                }
            }
            let mut bindings = Vec::with_capacity(self.cells.len());
            let mut addresses = BTreeMap::new();
            for (prepared, original) in &self.cells {
                let Some(StorageLeafKind::Scalar {
                    destination,
                    scalar,
                    restriction,
                    stored_scalar,
                }) = destinations.remove(&prepared.path)
                else {
                    return Err(reject());
                };
                if scalar != prepared.scalar
                    || stored_scalar != prepared.stored_scalar
                    || restriction != prepared.restriction
                {
                    return Err(reject());
                }
                let key = scalar_key(&destination)?;
                let existing = match &key {
                    ScalarStorageAddressKey::Scalar(home) => {
                        child.structural_primitive_storage.get(home)
                    }
                    ScalarStorageAddressKey::Field(field) => {
                        child.structural_scalar_fields.get(field)
                    }
                };
                let needs_binding = if let Some(existing) = existing {
                    if self.access != StructuralAccess::SharedBorrow || existing != original {
                        return Err(malformed());
                    }
                    false
                } else {
                    true
                };
                let destination_parent = parent(&key);
                if destination_parent.opaque_identity != root.opaque_identity
                    || !destination_parent.path.starts_with(&root.path)
                    || destination_parent.path.len() - root.path.len() + 1
                        != prepared.parent_addresses.len()
                {
                    return Err(malformed());
                }
                for (suffix, original_address) in prepared.parent_addresses.iter().enumerate() {
                    let home = StructuralRuntimePlace {
                        opaque_identity: root.opaque_identity,
                        path: destination_parent.path[..root.path.len() + suffix].to_vec(),
                    };
                    insert_address(
                        &mut addresses,
                        ScalarStorageAddressKey::Scalar(home),
                        original_address,
                    )?;
                }
                insert_address(&mut addresses, key.clone(), &prepared.address)?;
                if needs_binding {
                    bindings.push((key, original.clone()));
                }
            }
            if !destinations.is_empty() {
                return Err(malformed());
            }
            for (key, address) in &addresses {
                if let Some(existing) = child.component_borrowed_addresses.get(key)
                    && (self.access != StructuralAccess::SharedBorrow || existing != address)
                {
                    return Err(malformed());
                }
            }
            for (key, original) in bindings {
                match key {
                    ScalarStorageAddressKey::Scalar(home) => {
                        child
                            .structural_primitive_storage
                            .insert_cell(home, original)?;
                    }
                    ScalarStorageAddressKey::Field(field) => {
                        child
                            .structural_scalar_fields
                            .insert_cell(field, original)?;
                    }
                }
            }
            for (key, address) in addresses {
                if !child.component_borrowed_addresses.contains_key(&key) {
                    child.component_borrowed_addresses.insert(key, address)?;
                }
            }
            Ok(())
        }
    }

    fn insert_address(
        addresses: &mut BTreeMap<ScalarStorageAddressKey, ScalarStorageAddress>,
        key: ScalarStorageAddressKey,
        original: &ScalarStorageAddress,
    ) -> Result<(), TerminalInterpretError> {
        if addresses
            .insert(key, original.clone())
            .is_some_and(|previous| previous != *original)
        {
            return Err(malformed());
        }
        Ok(())
    }
}
pub(crate) use component_arguments::{ComponentCallScope, ComponentInputCustody};

use crate::boundary::effects::results::TerminalEffectResult;
use crate::boundary::effects::{TerminalEffect, TerminalEffectHandler, TerminalEffectRejection};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::results::TerminalExecutionStatus;
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::custody::{
    bind_active_structural_arguments, bind_arguments, bind_boundary_arguments, complete_claims,
    remove_affine_root, validate_boundary_requirements,
};
use crate::engine::execution::{
    OperationFlow, SuspendedCall, SuspendedCallResult, TerminalExecution, dispatched_operation,
    operation_kind,
};
use crate::storage::runtime_rows::RuntimeRows;
use std::collections::{BTreeMap, BTreeSet};
use terminal_psi::{
    ClaimTransfer, OperationKind, StructuralAccess, StructuralMultiplicity, TerminalMachineResult,
};

pub(crate) struct PendingBoundaryCall {
    pub(crate) site: crate::boundary::results::TerminalEffectWait,
    pub(crate) park: Option<crate::suspension::ParkOccurrence>,
    arguments: crate::boundary::effects::byte_buffers::BoundaryArguments,
    remaining_claims: BTreeMap<semantic_vocabulary::ClaimId, crate::engine::execution::LiveClaim>,
    effect: TerminalEffect,
}

impl PendingBoundaryCall {
    /// The request the provider was polled with while the guest waited.
    pub(crate) const fn effect(&self) -> &TerminalEffect {
        &self.effect
    }
}

fn select_positions<T: Clone>(
    rows: &[T],
    positions: &[usize],
) -> Result<Vec<T>, TerminalInterpretError> {
    positions
        .iter()
        .map(|position| rows.get(*position).cloned().ok_or(malformed()))
        .collect()
}

impl<'artifact> TerminalExecution<'artifact> {
    pub(crate) fn execute_direct_structural_call(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        use terminal_psi::{DirectCallRole, OperationResult};
        let call = terminal_psi::direct_call_parts(&operation.kind).ok_or_else(malformed)?;
        match (call.role, &operation.result) {
            (DirectCallRole::Unit, OperationResult::Unit)
            | (DirectCallRole::Scalar, OperationResult::Scalar(_))
            | (DirectCallRole::Structural, OperationResult::Structural(_)) => {}
            (DirectCallRole::Structural, _) => {
                return Err(TerminalInterpretError::VerifiedOperationContractInvalid {
                    reason: "structural call operation has no structural result",
                });
            }
            _ => return Err(malformed()),
        }
        self.execute_selected_call(
            operation,
            call.callee,
            call.arguments,
            call.structural_arguments,
            operation.kind.claim_transfers(),
        )
    }

    pub(crate) fn execute_select_implementation(
        &mut self,
        operation: &terminal_psi::Operation,
        table: u32,
        program: &std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram>,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let result = operation.result.scalar().ok_or(malformed())?;
        let scalar_type = semantic_vocabulary::IntegerType::new(
            semantic_vocabulary::IntegerSign::Unsigned,
            64,
        )
        .map_err(|_| malformed())?;
        if result.scalar_type.as_integer() != Some(scalar_type) {
            return Err(malformed());
        }
        if program
            .catalogs
            .execution
            .dynamic_dispatch
            .table(table)
            .is_none()
        {
            return Err(malformed());
        }
        self.values.insert(
            result.id,
            crate::boundary::values::TerminalScalarValue::Integer {
                scalar_type,
                value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(table)),
            },
        )?;
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_call_machine(
        &mut self,
        operation: &terminal_psi::Operation,
        program: &std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram>,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => CallMachine {
            callee: operand, contract, ref arguments, ref structural_arguments,
            ref claim_transfers, ..
        });
        let descriptor = self.scalar_value(operand)?;
        let sites = program.package_sites()?;
        let catalog = &program.catalogs.execution.callables;
        let opened = sites.invocation_contract(self.current_machine, operation.id);
        let dispatch_contract = if let Some(required) = opened {
            let crate::boundary::values::TerminalScalarValue::Callable {
                contract: actual, ..
            } = descriptor
            else {
                return Err(malformed());
            };
            if required != contract
                || !sites.admits_descriptor(
                    &program.catalogs,
                    self.current_machine,
                    operation.id,
                    actual,
                )
            {
                return Err(malformed());
            }
            actual
        } else {
            contract
        };
        let callee = descriptor
            .selected_machine(catalog, dispatch_contract)
            .ok_or(malformed())?;
        if opened.is_some() {
            let concrete = catalog.contract(dispatch_contract).ok_or(malformed())?;
            self.opened_call_references = self.prepare_opened_call_references(
                sites,
                operation.id,
                structural_arguments,
                &concrete.structural_parameters,
            )?;
        }
        let outcome = self.execute_selected_call(
            operation,
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
        );
        self.opened_call_references.clear();
        outcome
    }

    fn prepare_opened_call_references(
        &self,
        sites: &terminal_semantics::packages::CheckedPackageSites,
        operation: semantic_vocabulary::OperationId,
        arguments: &[terminal_psi::StructuralArgument],
        parameters: &[terminal_psi::StructuralParameterDeclaration],
    ) -> Result<
        crate::storage::runtime_rows::RuntimeRows<
            crate::boundary::values::StructuralRuntimePlace,
            semantic_vocabulary::StructuralTypeId,
        >,
        TerminalInterpretError,
    > {
        let mut references = crate::storage::runtime_rows::RuntimeRows::new(self.account.as_ref());
        for (index, (arg, param)) in arguments.iter().zip(parameters).enumerate() {
            let Some(public) = sites.borrowed_argument(self.current_machine, operation, index)
            else {
                continue;
            };
            let Some((terminal_psi::StructuralPathSegment::Referent, prefix)) =
                arg.path.split_last()
            else {
                return Err(malformed());
            };
            let carrier = self.resolve_live_projection(arg.place, prefix, arg.access)?;
            let (referent, authority) = self.reference_contract(carrier.structural_type)?;
            if referent != public
                || arg.access != param.access
                || !terminal_psi::structural_access_covers(authority, param.access)
            {
                return Err(malformed());
            }
            let home = crate::boundary::values::StructuralRuntimePlace::from(&carrier);
            if references
                .insert(home, param.structural_type)?
                .is_some_and(|previous| previous != param.structural_type)
            {
                return Err(malformed());
            }
        }
        Ok(references)
    }

    pub(crate) fn execute_call_dynamic(
        &mut self,
        operation: &terminal_psi::Operation,
        program: &std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram>,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => CallDynamic {
            selector, interface, slot, ref arguments, ref family_actuals, ref structural_arguments,
            ref claim_transfers, ..
        });
        let Some(crate::boundary::values::TerminalScalarValue::Integer {
            value: semantic_vocabulary::IntegerValue::Unsigned(table),
            ..
        }) = self.values.get(&selector).cloned()
        else {
            return Err(TerminalInterpretError::VerifiedValueMissing(selector));
        };
        let catalog = &program.catalogs.execution.dynamic_dispatch;
        let table = u32::try_from(table).map_err(|_| malformed())?;
        if catalog.table(table).map(|table| table.interface) != Some(interface) {
            return Err(malformed());
        }
        let slot = if family_actuals.is_empty() {
            slot
        } else {
            let interface_slots = catalog
                .interface(interface)
                .map(|interface| interface.slots.as_slice())
                .ok_or(malformed())?;
            let base = interface_slots
                .get(usize::try_from(slot).map_err(|_| malformed())?)
                .ok_or(malformed())?;
            let actuals = family_actuals
                .iter()
                .map(|actual| self.family_actual_value(*actual))
                .collect::<Result<Vec<_>, _>>()?;
            let mut matched = None;
            for (index, candidate) in interface_slots
                .iter()
                .enumerate()
                .skip(usize::try_from(slot).map_err(|_| malformed())?)
            {
                if candidate.family_tuple.is_empty() {
                    break;
                }
                if candidate.requirement_identity != base.requirement_identity {
                    break;
                }
                if candidate.family_tuple.len() == actuals.len()
                    && candidate
                        .family_tuple
                        .iter()
                        .zip(&actuals)
                        .all(|(value, actual)| value == actual)
                {
                    matched = Some(u32::try_from(index).map_err(|_| malformed())?);
                    break;
                }
            }
            matched.ok_or(malformed())?
        };
        let callee = catalog.row(table, slot).ok_or(malformed())?;
        self.execute_selected_call(
            operation,
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
        )
    }

    fn execute_selected_call(
        &mut self,
        operation: &terminal_psi::Operation,
        callee: semantic_vocabulary::MachineId,
        arguments: &[semantic_vocabulary::ValueId],
        structural_arguments: &[terminal_psi::StructuralArgument],
        claim_transfers: &[ClaimTransfer],
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let scalar_arguments = self.scalar_values_at(arguments).map_err(|error| {
            if matches!(operation.kind, OperationKind::CallUnit { .. }) {
                error
            } else {
                error.in_argument_preparation("read scalar call arguments")
            }
        })?;
        let program = self.program.clone();
        let opened = program
            .package_sites()?
            .invocation_contract(self.current_machine, operation.id)
            .and_then(|contract| program.catalogs.execution.callables.contract(contract))
            .map(|contract| (operation, contract));
        let prepared_arguments =
            self.prepare_structural_call_at(callee, structural_arguments, opened)?;
        match &operation.result {
            terminal_psi::OperationResult::Unit => self.begin_unit_call(
                callee,
                &scalar_arguments,
                structural_arguments,
                prepared_arguments,
                claim_transfers,
            )?,
            terminal_psi::OperationResult::Scalar(result) => self.begin_structural_scalar_call(
                callee,
                *result,
                &scalar_arguments,
                structural_arguments,
                prepared_arguments,
                claim_transfers,
            )?,
            terminal_psi::OperationResult::Structural(result) => self
                .begin_structural_result_call(
                    callee,
                    result.clone(),
                    &scalar_arguments,
                    structural_arguments,
                    prepared_arguments,
                    claim_transfers,
                    crate::engine::execution::ResultClaimOrigin::CalleeReturn,
                    opened.map(|(_, contract)| contract),
                )?,
        }
        Ok(OperationFlow::Redispatch)
    }

    pub(crate) fn execute_boundary_call(
        &mut self,
        operation: &terminal_psi::Operation,
        handler: &mut impl TerminalEffectHandler,
        meter: &mut dyn terminal_work::ExecutionMeter,
        components: &mut crate::embedding::instance::ComponentBindings<'_, 'artifact>,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        if let Some(pending) = self.awaiting_effect.as_mut() {
            operation_kind!(operation => BoundaryCall { boundary, .. });
            if pending.site.program != self.program.identity
                || pending.site.machine != self.current_machine
                || pending.site.block != self.current
                || pending.site.operation != operation.id
                || pending.site.boundary != *boundary
            {
                return Err(malformed());
            }
            if let Some(status) = Self::boundary_effect_wait(
                operation,
                handler,
                pending,
                self.local_structural_identities.exposure_namespace,
                &mut self.last_park,
            )? {
                return Ok(OperationFlow::Yield(status));
            }
            let pending = self.awaiting_effect.take().ok_or(malformed())?;
            return self.complete_boundary_effect(operation, handler, *pending);
        }
        dispatched_operation!(operation => BoundaryCall {
            boundary, arguments: ref scalar_argument_ids, ref structural_arguments,
            ref completion_receipts, ..
        });
        let program = std::sync::Arc::clone(&self.program);
        let boundary_declaration = program.verified_boundary_machine(&boundary)?;
        if let Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(control)) =
            boundary_declaration
                .declaration
                .as_ref()
                .map(|row| row.execution)
        {
            return self.execute_activation_call(operation, control, boundary_declaration);
        }
        if boundary_declaration
            .declaration
            .as_ref()
            .map(|row| row.execution)
            == Some(terminal_psi::CheckedBoundaryExecution::EmptyRunRelease)
        {
            self.release_empty_run(operation, boundary_declaration)?;
            return Ok(OperationFlow::Advance);
        }
        if let Some(terminal_psi::CheckedBoundaryExecution::RunPartition(partition)) =
            boundary_declaration
                .declaration
                .as_ref()
                .map(|row| row.execution)
        {
            self.partition_run(operation, partition, boundary_declaration)?;
            return Ok(OperationFlow::Advance);
        }
        if boundary_declaration
            .declaration
            .as_ref()
            .is_some_and(|callable| callable.execution.static_interrupt_operation().is_some())
        {
            return Err(malformed());
        }
        if let Some(placement_operation) = boundary_declaration
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.execution.placement_operation())
        {
            let plan = program
                .access_lifecycle_plans()
                .iter()
                .find(|plan| plan.boundary == boundary)
                .ok_or(malformed())?;
            match placement_operation {
                terminal_psi::TerminalAccessLifecycleOperation::View => {
                    self.establish_access_view(operation, plan)?;
                    return Ok(OperationFlow::Advance);
                }
                terminal_psi::TerminalAccessLifecycleOperation::Initialize => {
                    let [storage_argument, value, profile_argument] =
                        structural_arguments.as_slice()
                    else {
                        return Err(malformed());
                    };
                    let storage = self.resolve_live_projection(
                        storage_argument.place,
                        &storage_argument.path,
                        storage_argument.access,
                    )?;
                    let profile = self.resolve_live_projection(
                        profile_argument.place,
                        &profile_argument.path,
                        profile_argument.access,
                    )?;
                    let (binding, supplied) =
                        self.lifecycle_profile(plan, 0, &storage, &profile)?;
                    let image = crate::storage::provider_storage::value_image::prepare(
                        self,
                        plan,
                        value,
                        layout_plans::ByteOrder::LittleEndian,
                    )?;
                    let mut prepared = self.provider_storage.prepare_initial_image(
                        binding,
                        supplied,
                        &plan.placement,
                        image,
                    )?;
                    if matches!(
                        plan.storage.owner,
                        terminal_psi::TerminalAccessOwner::Run { .. }
                    ) && plan.placement.layout().size != Some(binding.length)
                        && prepared.is_ok()
                    {
                        prepared = Err(crate::storage::provider_storage::initialization::InitializationRejection::IncompatibleSupply);
                    }
                    match prepared {
                        Err(rejection) => self.reject_access_transfer(
                            operation,
                            boundary_declaration,
                            plan,
                            rejection,
                        )?,
                        Ok(prepared) => self.complete_access_initialization(
                            operation,
                            boundary_declaration,
                            plan,
                            prepared,
                        )?,
                    }
                    return Ok(OperationFlow::Advance);
                }
                terminal_psi::TerminalAccessLifecycleOperation::MoveOut => {
                    self.extract_access_resident(operation, boundary_declaration, plan)?;
                    return Ok(OperationFlow::Advance);
                }
                terminal_psi::TerminalAccessLifecycleOperation::Relocate => {
                    self.relocate_access_run(operation, boundary_declaration, plan)?;
                    return Ok(OperationFlow::Advance);
                }
            }
        }
        let scalar_arguments = scalar_argument_ids
            .iter()
            .map(|argument| self.scalar_value(*argument))
            .collect::<Result<Vec<_>, _>>()?;
        bind_boundary_arguments(&boundary_declaration.scalar_parameters, &scalar_arguments)?;
        let supply = self.boundary_supplies.get(&boundary).copied();
        if supply == Some(crate::boundary::effects::AdmittedBoundarySupply::DeferredComponent) {
            return Err(TerminalInterpretError::EffectRejected {
                operation: operation.id,
                rejection: TerminalEffectRejection::new(
                    "component provider was called before its admitted installation",
                ),
            });
        }
        if let Some(crate::boundary::effects::AdmittedBoundarySupply::ComponentProvider {
            ..
        }) = supply
        {
            return self.execute_component_call(operation, &scalar_arguments, meter, components);
        }
        if matches!(
            supply,
            Some(crate::boundary::effects::AdmittedBoundarySupply::CheckedProvider(_))
        ) || (supply.is_none() && self.program.has_provider(&boundary))
        {
            let owned_arrays = boundary_declaration
                .structural_parameters
                .iter()
                .enumerate()
                .filter(|(_, parameter)| {
                    parameter.access == StructuralAccess::Owned
                        && terminal_semantics::scalar_array_leaf_shape(
                            self.structural_types().values(),
                            parameter.structural_type,
                        )
                        .is_some()
                })
                .map(|(position, _)| position)
                .collect::<Vec<_>>();
            let opaque_positions = (0..boundary_declaration.structural_parameters.len())
                .filter(|position| !owned_arrays.contains(position))
                .collect::<Vec<_>>();
            let opaque_parameters = select_positions(
                &boundary_declaration.structural_parameters,
                &opaque_positions,
            )?;
            let boundary_arguments = self.prepare_boundary_arguments(
                &opaque_parameters,
                &select_positions(structural_arguments, &opaque_positions)?,
            )?;
            bind_active_structural_arguments(
                &opaque_parameters,
                &boundary_arguments.values,
                &self.structural_types(),
                &self.array_initialization.cases(&self.structural_cases),
                self.account.as_ref(),
            )?;
            validate_boundary_requirements(boundary_declaration, |index| {
                opaque_positions
                    .iter()
                    .position(|position| *position == index)
                    .and_then(|position| boundary_arguments.values.get(position))
            })?;
            let Some(crate::boundary::effects::AdmittedBoundarySupply::CheckedProvider(callee_id)) =
                supply
            else {
                return Err(TerminalInterpretError::ProviderInstallationMissing(
                    boundary,
                ));
            };
            let callee = self.program.verified_machine(callee_id)?;
            let mut prepared_arguments = boundary_arguments.into_call_arguments(
                &select_positions(&callee.structural_parameters, &opaque_positions)?,
                &self.structural_types(),
                &self.array_initialization.cases(&self.structural_cases),
                None,
                self.account.as_ref(),
            )?;
            for position in owned_arrays {
                let formal = callee
                    .structural_parameters
                    .get(position)
                    .ok_or(malformed())?;
                let argument = structural_arguments.get(position).ok_or(malformed())?;
                if formal.structural_type
                    != boundary_declaration.structural_parameters[position].structural_type
                {
                    return Err(malformed());
                }
                prepared_arguments.scalar_arrays.publish(
                    formal.place,
                    self.prepare_scalar_array_argument(callee, formal, argument)?,
                )?;
            }
            let claim_transfers = completion_receipts
                .iter()
                .map(|receipt| ClaimTransfer {
                    claim: receipt.claim,
                    argument_index: receipt.argument_index,
                    path: receipt.path.clone(),
                })
                .collect::<Vec<_>>();
            match &operation.result {
                terminal_psi::OperationResult::Unit => self.begin_unit_call(
                    callee_id,
                    &scalar_arguments,
                    structural_arguments,
                    prepared_arguments,
                    &claim_transfers,
                )?,
                terminal_psi::OperationResult::Structural(result) => {
                    let profile_completion = self.capture_resource_profile_call(
                        boundary,
                        callee_id,
                        structural_arguments,
                        handler,
                    )?;
                    self.begin_structural_result_call(
                        callee_id,
                        result.clone(),
                        &scalar_arguments,
                        structural_arguments,
                        prepared_arguments,
                        &claim_transfers,
                        crate::engine::execution::ResultClaimOrigin::CheckedProvider,
                        None,
                    )?;
                    let Some(SuspendedCall {
                        result:
                            SuspendedCallResult::Structural {
                                profile_completion: pending,
                                ..
                            },
                        ..
                    }) = self.call_stack.last_mut()
                    else {
                        return Err(malformed());
                    };
                    *pending = profile_completion;
                }
                terminal_psi::OperationResult::Scalar(result) => {
                    self.begin_structural_scalar_call(
                        callee_id,
                        *result,
                        &scalar_arguments,
                        structural_arguments,
                        prepared_arguments,
                        &claim_transfers,
                    )?;
                }
            }
            return Ok(OperationFlow::Redispatch);
        }
        if self.execute_access_boundary(
            operation,
            boundary_declaration,
            &scalar_arguments,
            structural_arguments,
        )? {
            return Ok(OperationFlow::Advance);
        }
        if boundary_declaration
            .requires_checked_non_observation(|id| self.structural_types().get(&id))
        {
            return Err(TerminalInterpretError::RuntimeSupplySelectionRejected {
                boundary,
                reason: "opaque host provider requires an admitted write-only non-observation judgment bound to its exact selected implementation and receipt",
            });
        }
        // The evaluator owns an issued snapshot. Its shared argument requires
        // no host storage, readiness, or externally visible effect.
        let layout_snapshot =
            boundary_declaration
                .declaration
                .as_ref()
                .is_some_and(|declaration| {
                    declaration.execution
                        == terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
                });
        let requirements = if layout_snapshot {
            Default::default()
        } else {
            handler.storage_requirements(boundary, &scalar_arguments)
        };
        let original_storage = requirements.original;
        let mut boundary_arguments = self
            .resolve_boundary_arguments(
                &boundary_declaration.structural_parameters,
                structural_arguments,
                requirements.arguments,
                &boundary_declaration.normal_qualifications,
                original_storage,
            )
            .map_err(|error| error.in_argument_preparation("resolve host argument tuple"))?;
        bind_active_structural_arguments(
            &boundary_declaration.structural_parameters,
            &boundary_arguments.values,
            &self.structural_types(),
            &self.array_initialization.cases(&self.structural_cases),
            self.account.as_ref(),
        )
        .map_err(|error| error.in_argument_preparation("bind host argument declarations"))?;
        validate_boundary_requirements(boundary_declaration, |index| {
            boundary_arguments.values.get(index)
        })?;
        crate::boundary::effects::boundary_predicates::validate_input_requirements(
            boundary_declaration,
            &scalar_arguments,
            self,
            structural_arguments,
            &boundary_arguments.values,
        )?;
        self.preflight_boundary_result(boundary_declaration, &operation.result)?;
        let reference_result = operation.result.structural().is_some_and(|result| {
            self.supports_captured_reference_result(boundary_declaration, result)
        });
        if reference_result && !handler.accepts_reference_results(boundary) {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "host reference results require an explicit captured-input interface",
            ));
        }

        let remaining_claims =
            complete_claims(&self.live_claims, structural_arguments, completion_receipts)?;
        boundary_arguments.capture_reference_inputs(boundary_declaration, structural_arguments)?;
        if reference_result {
            boundary_arguments
                .storage_inputs
                .require_result_captures(boundary_declaration)?;
        }

        boundary_arguments
            .prepare_original_storage(self, handler, boundary, original_storage)
            .map_err(|error| error.in_argument_preparation("realize original host storage"))?;
        let mut exported_values = std::mem::take(&mut boundary_arguments.values);
        for (parameter, value) in boundary_declaration
            .structural_parameters
            .iter()
            .zip(&mut exported_values)
        {
            if parameter.access == StructuralAccess::Owned {
                self.export_host_atom(value)?;
            } else {
                // A lent host value is still the value its host issued. The
                // guest may keep it in a home of its own (an affine local
                // has one), and the host knows it only by the identity it
                // gave out, so a loan names that identity as a transfer
                // does. Only a home that holds the unchanged host value
                // whole is renamed; every other loan is the guest's own
                // storage and keeps its place.
                self.forward_host_atom(value);
            }
        }
        let site = crate::TerminalEffectWait {
            program: self.program.identity.clone(),
            machine: self.current_machine,
            block: self.current,
            operation: operation.id,
            boundary,
        };
        let effect = TerminalEffect::BoundaryCall {
            float_evaluation: self.float_evaluation,
            site: site.clone(),
            arguments: scalar_arguments,
            structural_arguments: exported_values,
            byte_sequence_arguments: std::mem::take(&mut boundary_arguments.bytes),
            completion_receipts: completion_receipts.clone(),
            result: boundary_declaration.result.clone(),
        };
        let mut pending = PendingBoundaryCall {
            park: None,
            site,
            arguments: boundary_arguments,
            remaining_claims,
            effect,
        };
        if layout_snapshot {
            return self.complete_boundary_effect(operation, handler, pending);
        }
        if let Some(status) = Self::boundary_effect_wait(
            operation,
            handler,
            &mut pending,
            self.local_structural_identities.exposure_namespace,
            &mut self.last_park,
        )? {
            self.awaiting_effect = Some(Box::new(pending));
            Ok(OperationFlow::Yield(status))
        } else {
            self.complete_boundary_effect(operation, handler, pending)
                .map_err(|error| error.in_argument_preparation("execute captured host call"))
        }
    }

    fn boundary_effect_wait(
        operation: &terminal_psi::Operation,
        handler: &mut impl TerminalEffectHandler,
        pending: &mut PendingBoundaryCall,
        namespace: Option<u64>,
        last_park: &mut u64,
    ) -> Result<Option<TerminalExecutionStatus>, TerminalInterpretError> {
        let ready = handler
            .poll_effect_readiness(&pending.effect)
            .map_err(|rejection| TerminalInterpretError::EffectRejected {
                operation: operation.id,
                rejection,
            })?;
        if !ready && operation.suspension_crossing.is_none() {
            return Err(TerminalInterpretError::EffectRejected {
                operation: operation.id,
                rejection: crate::boundary::effects::TerminalEffectRejection::new(
                    "host readiness cannot suspend a call without a checked suspension crossing",
                ),
            });
        }
        if !ready {
            let occurrence = match pending.park {
                Some(existing) => existing,
                None => crate::suspension::ParkOccurrence::fresh(namespace, last_park)?,
            };
            pending.park = Some(occurrence);
            return Ok(Some(TerminalExecutionStatus::AwaitingEffect(
                crate::TerminalSuspension {
                    site: pending.site.clone(),
                    occurrence,
                },
            )));
        }
        let computed = handler
            .poll_host_computation(&pending.effect)
            .map_err(|rejection| TerminalInterpretError::EffectRejected {
                operation: operation.id,
                rejection,
            })?;
        pending.park = None;
        Ok(
            (!computed).then_some(TerminalExecutionStatus::HostComputationPending(
                pending.site.clone(),
            )),
        )
    }

    fn complete_boundary_effect(
        &mut self,
        operation: &terminal_psi::Operation,
        handler: &mut impl TerminalEffectHandler,
        pending: PendingBoundaryCall,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall { boundary, structural_arguments, .. });
        let PendingBoundaryCall {
            arguments: mut boundary_arguments,
            remaining_claims,
            effect,
            ..
        } = pending;
        let program = std::sync::Arc::clone(&self.program);
        let boundary_declaration = program.verified_boundary_machine(boundary)?;
        let layout_snapshot =
            boundary_declaration
                .declaration
                .as_ref()
                .is_some_and(|declaration| {
                    declaration.execution
                        == terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
                });
        let returned = if layout_snapshot {
            self.issued_layout_target
                .as_ref()
                .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                    "layout target facts require an issued compiler invocation argument",
                ))?
                .snapshot(&program.catalogs, boundary_declaration, &effect)?
        } else {
            handler
                .handle_effect_with_buffers(
                    &effect,
                    &mut boundary_arguments.buffers,
                    &mut boundary_arguments.storage_inputs.buffers,
                )
                .map_err(|rejection| TerminalInterpretError::EffectRejected {
                    operation: operation.id,
                    rejection,
                })?
        };
        if let TerminalEffectResult::Crash(cause) = returned {
            let crash = self.admit_boundary_crash(boundary_declaration, &effect, cause)?;
            self.effects.push(effect);
            self.crash = Some(crash.clone());
            return Ok(OperationFlow::Yield(TerminalExecutionStatus::Crashed(
                crash,
            )));
        }
        // Live scalar results use the same exact provider frontier as
        // preflight and commit. Materialized contents retain their separate
        // legacy invocation contract; a lifetime alone grants no snapshot.
        let provider_reference = matches!(&returned, TerminalEffectResult::Reference(supply)
            if matches!(supply.referent, crate::TerminalReferencePayload::Resident { .. }))
            && operation.result.structural().is_some_and(|result| {
                self.supports_provider_reference_result(boundary_declaration, result)
            });
        // The call took the argument values into its effect; a guarantee
        // reads a shared borrow through the same values the host was given.
        let TerminalEffect::BoundaryCall {
            arguments,
            structural_arguments: exported_values,
            ..
        } = &effect
        else {
            return Err(malformed());
        };
        crate::boundary::effects::boundary_predicates::validate_output_guarantees(
            boundary_declaration,
            arguments,
            &returned,
            self,
            structural_arguments,
            exported_values,
        )?;
        if matches!(&returned, TerminalEffectResult::Reference(_))
            && !provider_reference
            && !boundary_declaration
                .result_reference_regions
                .iter()
                .any(|region| {
                    matches!(
                        region.origin,
                        terminal_psi::TerminalDynamicReferenceOrigin::Invocation { .. }
                    )
                })
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "materialized host reference result has no invocation-owned public region",
            ));
        }
        boundary_arguments
            .validate_writeback(self, boundary_declaration)
            .map_err(|error| error.in_argument_preparation("restore captured host storage"))?;
        let prepared_reference =
            if let TerminalEffectResult::CapturedReference(selection) = &returned {
                Some(boundary_arguments.prepare_reference_result(
                    self,
                    boundary_declaration,
                    operation.result.structural().ok_or(malformed())?,
                    selection,
                )?)
            } else {
                None
            };
        if let TerminalEffectResult::Structural(value) = &returned {
            boundary_arguments.reserve_host_result(&mut self.local_structural_identities, value)?;
        }
        boundary_arguments.commit_identity_cursor(self);
        if let Some(prepared) = prepared_reference {
            self.commit_boundary_reference_result(
                operation.result.structural().ok_or(malformed())?,
                prepared,
            )?;
        } else {
            self.commit_host_boundary_result(boundary_declaration, &operation.result, returned)
                .map_err(|error| error.in_argument_preparation("commit host result"))?;
        }
        for (argument, parameter) in structural_arguments
            .iter()
            .zip(&boundary_declaration.structural_parameters)
            .filter(|(argument, parameter)| {
                argument.path.is_empty()
                    && parameter.access == StructuralAccess::Owned
                    && parameter.multiplicity != StructuralMultiplicity::Unrestricted
            })
        {
            match self.structural_values.remove(&argument.place) {
                Some(retired) => {
                    let origin = self
                        .reference_referents
                        .get(&StructuralRuntimePlace::from(&retired))
                        .cloned();
                    self.retired_structural_homes
                        .push((argument.place, retired, origin));
                }
                None => {
                    return Err(TerminalInterpretError::VerifiedStructuralPlaceMissing(
                        argument.place,
                    ));
                }
            }
            if parameter.multiplicity == StructuralMultiplicity::Affine {
                remove_affine_root(&mut self.live_affine_frontier, argument.place);
            }
        }
        self.live_claims = remaining_claims;
        if let terminal_psi::OperationResult::Structural(result) = &operation.result {
            for binding in &result.claims {
                crate::engine::custody::bind_result_claim(&mut self.live_claims, binding, result)?;
            }
        }
        boundary_arguments
            .commit(self)
            .map_err(|error| error.in_argument_preparation("commit captured host storage"))?;
        let loan_completions = self.loan_completions_for_operation(operation.id)?;
        self.complete_loan_custody(&loan_completions)?;
        if !layout_snapshot {
            self.effects.push(effect);
        }
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_port_write(
        &mut self,
        operation: &terminal_psi::Operation,
        handler: &mut impl TerminalEffectHandler,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (service, port, value) = match operation.kind {
            OperationKind::PortWrite {
                service,
                port,
                value,
            } => (service, port, value),
            OperationKind::RegisterAccess {
                service: Some(service),
                event: terminal_psi::RegisterAccessEvent::PortWrite { port, value },
            } => {
                let operand = |id, width| {
                    let (ty, semantic_vocabulary::IntegerValue::Unsigned(value)) =
                        self.integer_operand(id)?
                    else {
                        return Err(malformed());
                    };
                    let expected = semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        width,
                    )
                    .map_err(|_| malformed())?;
                    if ty != expected {
                        return Err(malformed());
                    }
                    Ok(value)
                };
                let port = u16::try_from(operand(port, 16)?).map_err(|_| malformed())?;
                let byte = u8::try_from(operand(value, 8)?).map_err(|_| malformed())?;
                (service, port, byte)
            }
            _ => return Err(malformed()),
        };
        if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
            return Err(malformed());
        }
        let effect = TerminalEffect::PortWrite {
            operation: operation.id,
            service,
            port,
            value,
        };
        handler.handle_effect(&effect).map_err(|rejection| {
            TerminalInterpretError::EffectRejected {
                operation: operation.id,
                rejection,
            }
        })?;
        self.effects.push(effect);
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_call(
        &mut self,
        operation: &terminal_psi::Operation,
        program: &std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram>,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => Call { callee, ref arguments, .. });
        let arguments = arguments
            .iter()
            .map(|argument| self.scalar_value(*argument))
            .collect::<Result<Vec<_>, _>>()?;
        let callee_id = callee;
        let callee = program.verified_machine(callee_id)?;
        if !callee.structural_parameters.is_empty()
            || !callee.entry_claims.is_empty()
            || !callee.content_entry_claims.is_empty()
            || !matches!(callee.result, TerminalMachineResult::Scalar(_))
        {
            return Err(malformed());
        }
        let values = bind_arguments(&callee.parameters, &arguments, self.account.as_ref())?;
        let caller = self.suspend_with(
            SuspendedCallResult::Scalar(operation.result.expect_scalar().id),
            Vec::new(),
        )?;
        caller.next_operation += 1;
        self.values = values;
        self.structural_values = RuntimeRows::new(self.account.as_ref());
        self.live_affine_frontier = BTreeSet::new();
        self.live_claims = BTreeMap::new();
        self.current_machine = callee_id;
        self.current = callee.entry;
        self.next_operation = 0;
        Ok(OperationFlow::Redispatch)
    }
}

impl TerminalExecution<'_> {
    fn family_actual_value(
        &self,
        actual: semantic_vocabulary::ValueId,
    ) -> Result<terminal_psi::FiniteScalarValue, TerminalInterpretError> {
        use terminal_psi::FiniteScalarValue;
        match self.values.get(&actual).cloned() {
            Some(crate::boundary::values::TerminalScalarValue::Integer {
                value: semantic_vocabulary::IntegerValue::Signed(value),
                ..
            }) => Ok(FiniteScalarValue::Integer(value)),
            Some(crate::boundary::values::TerminalScalarValue::Integer {
                value: semantic_vocabulary::IntegerValue::Unsigned(value),
                ..
            }) => i128::try_from(value)
                .map(FiniteScalarValue::Integer)
                .map_err(|_| malformed()),
            Some(crate::boundary::values::TerminalScalarValue::Boolean(value)) => {
                Ok(FiniteScalarValue::Boolean(value))
            }
            Some(_) => Err(malformed()),
            None => Err(TerminalInterpretError::VerifiedValueMissing(actual)),
        }
    }
}

#[cfg(test)]
mod finite_family_tests {
    use super::*;
    use crate::boundary::results::TerminalExecutionResult;
    use crate::boundary::values::TerminalScalarValue;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, MachineId, OperationId, ValueId,
    };
    use terminal_psi::FiniteScalarValue;
    use terminal_psi::{
        BoundaryMachineResult, Operation, OperationResult, TerminalDynamicInterface,
        TerminalDynamicSlot, TerminalDynamicTable,
    };

    struct NoEffects;
    impl TerminalEffectHandler for NoEffects {
        fn handle_effect(&mut self, _: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
            Err(TerminalEffectRejection::new(
                "unexpected family-call effect",
            ))
        }
    }

    fn integer(value: i128) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Signed, 128).unwrap(),
            value: IntegerValue::Signed(value),
        }
    }

    #[test]
    fn finite_family_dispatch_uses_typed_values_and_refuses_absent_members() {
        let selector = ValueId::new(1).unwrap();
        let actual = ValueId::new(2).unwrap();
        let operation = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallDynamic {
                selector,
                interface: 0,
                slot: 0,
                arguments: Vec::new(),
                family_actuals: vec![actual],
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                structural_arguments: Vec::new(),
                claim_transfers: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );
        let mut program = frames::tests::empty_program();
        let module = std::sync::Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut();
        let mut identities = std::mem::take(&mut module.identities).into_builder();
        let identity = identities.intern("finite family interface");
        let requirement_identity = identities.intern("finite family requirement");
        let implementation_identity = identities.intern("finite family implementation");
        module.identities = identities.snapshot();
        let values = [
            FiniteScalarValue::Integer(-4),
            FiniteScalarValue::Integer(16),
            FiniteScalarValue::Boolean(false),
        ];
        let mut rows = Vec::new();
        for index in 0..values.len() {
            let mut callee = module.machines[0].clone();
            callee.id = MachineId::new(index as u64 + 2).unwrap();
            rows.push(Some(callee.id));
            module.machines.push(callee);
        }
        module.machines[0].blocks[0]
            .operations
            .push(operation.clone());
        module
            .execution
            .dynamic_dispatch
            .interfaces
            .push(TerminalDynamicInterface {
                id: 0,
                identity,
                slots: values
                    .iter()
                    .enumerate()
                    .map(|(index, value)| TerminalDynamicSlot {
                        slot: index as u32,
                        declaring_trait_identity: identity,
                        requirement_identity,
                        family_tuple: vec![*value],
                        scalar_parameters: Vec::new(),
                        structural_parameters: Vec::new(),
                        entry_claim_paths: Vec::new(),
                        result: BoundaryMachineResult::Unit,
                        result_claim_paths: Vec::new(),
                        result_reference_regions: Vec::new(),
                    })
                    .collect(),
            });
        module
            .execution
            .dynamic_dispatch
            .tables
            .push(TerminalDynamicTable {
                id: 0,
                interface: 0,
                implementation_identity,
                rows,
            });
        for (value, selected) in [
            (integer(-4), Some(2)),
            (integer(16), Some(3)),
            (TerminalScalarValue::Boolean(false), Some(4)),
            (integer(0), None),
            (integer(5), None),
            (TerminalScalarValue::Boolean(true), None),
        ] {
            let mut execution = TerminalExecution::start_with_program(
                program.clone(),
                &[],
                crate::TerminalStructuralInputs::default(),
                None,
                None,
            )
            .unwrap();
            execution
                .values
                .insert(
                    selector,
                    TerminalScalarValue::Integer {
                        scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
                        value: IntegerValue::Unsigned(0),
                    },
                )
                .unwrap();
            execution.values.insert(actual, value).unwrap();
            let result = execution.execute_call_dynamic(&operation, &program);
            if let Some(selected) = selected {
                assert!(matches!(result, Ok(OperationFlow::Redispatch)));
                assert_eq!(execution.current_machine, MachineId::new(selected).unwrap());
                assert!(matches!(
                    execution
                        .resume(
                            &mut terminal_work::WorkMeter::with_budget(16),
                            &mut NoEffects
                        )
                        .unwrap(),
                    TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit)
                ));
            } else {
                assert!(matches!(
                    result,
                    Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
                ));
                assert_eq!(execution.current_machine, MachineId::new(1).unwrap());
            }
        }
    }
}

#[cfg(test)]
mod port_output_tests {
    use super::*;
    use crate::TerminalScalarValue;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, OperationId, ServiceId, ValueId,
    };
    use terminal_psi::{Operation, OperationResult, RegisterAccessEvent};

    #[test]
    fn literal_and_runtime_operands_reach_the_supplied_port_handler() {
        #[derive(Default)]
        struct Ports(Vec<(ServiceId, u16, u8)>);
        impl TerminalEffectHandler for Ports {
            fn handle_effect(
                &mut self,
                effect: &TerminalEffect,
            ) -> Result<(), TerminalEffectRejection> {
                let TerminalEffect::PortWrite {
                    service,
                    port,
                    value,
                    ..
                } = *effect
                else {
                    return Err(TerminalEffectRejection::new(
                        "unexpected effect in port test",
                    ));
                };
                if !matches!(port, 0x20 | 0xa0) {
                    return Err(TerminalEffectRejection::new("port outside modeled PIC"));
                }
                self.0.push((service, port, value));
                Ok(())
            }
        }

        let mut execution = TerminalExecution::start_with_program(
            frames::tests::empty_program(),
            &[],
            Default::default(),
            None,
            None,
        )
        .unwrap();
        let port = ValueId::new(1).unwrap();
        let byte = ValueId::new(2).unwrap();
        for (id, width, value) in [(port, 16, 0xa0), (byte, 8, 0x31)] {
            execution
                .values
                .insert(
                    id,
                    TerminalScalarValue::Integer {
                        scalar_type: IntegerType::new(IntegerSign::Unsigned, width).unwrap(),
                        value: IntegerValue::Unsigned(value),
                    },
                )
                .unwrap();
        }
        let service = ServiceId::new(1).unwrap();
        let mut ports = Ports::default();
        let immediate = Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::PortWrite {
                service,
                port: 0x20,
                value: 0x20,
            },
        );
        let dynamic = Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: Some(service),
                event: RegisterAccessEvent::PortWrite { port, value: byte },
            },
        );
        execution
            .execute_port_write(&immediate, &mut ports)
            .unwrap();
        execution.execute_port_write(&dynamic, &mut ports).unwrap();
        assert_eq!(ports.0, [(service, 0x20, 0x20), (service, 0xa0, 0x31)]);

        execution
            .values
            .insert(
                port,
                TerminalScalarValue::Integer {
                    scalar_type: IntegerType::new(IntegerSign::Unsigned, 16).unwrap(),
                    value: IntegerValue::Unsigned(0x40),
                },
            )
            .unwrap();
        assert!(matches!(
            execution.execute_port_write(&dynamic, &mut ports),
            Err(TerminalInterpretError::EffectRejected { .. })
        ));
        assert_eq!(ports.0.len(), 2);
        assert_eq!(execution.effects.len(), 2);

        execution
            .values
            .insert(
                byte,
                TerminalScalarValue::Integer {
                    scalar_type: IntegerType::new(IntegerSign::Unsigned, 16).unwrap(),
                    value: IntegerValue::Unsigned(0x31),
                },
            )
            .unwrap();
        assert!(matches!(
            execution.execute_port_write(&dynamic, &mut ports),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert_eq!(ports.0.len(), 2);
    }
}
