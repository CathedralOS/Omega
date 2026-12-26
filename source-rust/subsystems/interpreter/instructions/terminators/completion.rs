// Drives nominal cleanup continuations, restores suspended caller frames, and installs completed return values (or preserves failed returns for storage accounting).

use super::*;
use crate::boundary::errors::malformed;
use crate::engine::execution::FailedReturn;
use terminal_psi::TerminalAffineCleanupAction;

pub(crate) enum ReturnDestination<'a> {
    Unit,
    Scalar(ValueId),
    Structural {
        result: &'a terminal_psi::StructuralOperationResult,
        profile_completion:
            Option<&'a crate::storage::provider_storage::profiles::PendingResourceProfile>,
        opened_owner: Option<semantic_vocabulary::CallableContractId>,
    },
}

impl TerminalExecution<'_> {
    pub(crate) fn reject_no_normal_return(&self) -> Result<(), TerminalInterpretError> {
        if let Some(SuspendedCall {
            result: SuspendedCallResult::NoNormal { callee, edge },
            ..
        }) = self.call_stack.last()
        {
            return Err(TerminalInterpretError::NoNormalInvocationReturned {
                callee: *callee,
                edge: *edge,
            });
        }
        Ok(())
    }

    pub(crate) fn retire_home_companions(&mut self, place: PlaceId) {
        self.aggregate_argument_backings.remove(&place);
        self.byte_sequence_values.remove(&place);
        self.element_view_values.remove(&place);
        self.primitive_loan_values.remove(&place);
    }

    pub(crate) fn continue_cleanup_actions(
        &mut self,
        mut remaining: std::vec::IntoIter<TerminalAffineCleanupAction>,
        continuation: CleanupContinuation,
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        while let Some(action) = remaining.next() {
            if let TerminalAffineCleanupAction::InvokeOwned(cleanup) = &action {
                self.collect_retired_descriptor_storage(Some(&continuation));
                self.begin_owned_cleanup_call(cleanup, remaining, continuation)?;
                return Ok(TerminatorFlow::Continue);
            }
            let retired = match &action {
                TerminalAffineCleanupAction::RetireHome(place) => self
                    .structural_values
                    .get(place)
                    .or_else(|| self.linear_homes.get(place))
                    .cloned(),
                TerminalAffineCleanupAction::DiscardRoot(_)
                | TerminalAffineCleanupAction::DiscardResidual(_)
                | TerminalAffineCleanupAction::InvokeOwned(_) => None,
            };
            commit_cleanup_action(
                &self.program.structural_types(),
                &self.array_initialization.cases(&self.structural_cases),
                self.program.verified_machine(self.current_machine)?,
                &mut self.structural_values,
                &mut self.linear_homes,
                &mut self.scalar_array_values,
                &mut self.reference_referents,
                &mut self.structural_element_view_fields,
                &mut self.live_affine_frontier,
                &mut self.live_claims,
                &mut self.retired_structural_homes,
                &action,
            )?;
            if let TerminalAffineCleanupAction::RetireHome(place) = &action {
                let mut retired_any = false;
                if let Some(retired) = retired {
                    retired_any = true;
                    let origin = self
                        .reference_referents
                        .get(&crate::boundary::values::StructuralRuntimePlace::from(
                            &retired,
                        ))
                        .cloned();
                    let descriptor_home = (&retired).into();
                    self.record_retired_structural_home(*place, retired, origin);
                    self.queue_retired_descriptor_home(descriptor_home);
                }
                self.retire_home_companions(*place);
                if retired_any || self.scalar_array_values.has_retired() {
                    self.mark_retired_storage_dirty_if_needed();
                }
            }
        }
        if matches!(&continuation, CleanupContinuation::Return(_)) {
            if !self.live_affine_frontier.is_empty() || !self.live_claims.is_empty() {
                return Err(TerminalInterpretError::UnsettledReturnFrontier {
                    affine: self.live_affine_frontier.iter().cloned().collect(),
                    claims: self.live_claims.keys().copied().collect(),
                });
            }
            if !self.structural_values.is_empty() || !self.linear_homes.is_empty() {
                let retired: Vec<_> = self
                    .structural_values
                    .values()
                    .chain(self.linear_homes.values())
                    .map(Into::into)
                    .collect();
                self.retire_plain_locals();
                self.structural_values.clear();
                self.linear_homes.clear();
                for root in retired {
                    self.queue_retired_descriptor_home(root);
                }
            } else {
                self.retire_plain_locals();
            }
            self.collect_retired_descriptor_storage(Some(&continuation));
        }
        match continuation {
            CleanupContinuation::Return(result) => self.finish_return(result),
            CleanupContinuation::Successor { target, bindings } => {
                bindings.commit(self, target)?;
                self.current = target;
                self.next_operation = 0;
                Ok(TerminatorFlow::Continue)
            }
        }
    }

    pub(crate) fn restore_return_caller(&mut self, caller: SuspendedCall) -> SuspendedCallResult {
        self.retired_structural_homes = caller.retired_structural_homes;
        self.access_view_occurrences = caller.access_view_occurrences;
        let finished_values = std::mem::replace(&mut self.values, caller.values);
        finished_values.recycle_into(&mut self.free_scalar_slabs);
        self.structural_values = caller.structural_values;
        self.linear_homes = caller.linear_homes;
        self.aggregate_argument_backings = caller.aggregate_argument_backings;
        self.scalar_array_values = caller.scalar_array_values;
        self.element_view_values = caller.element_view_values;
        self.byte_sequence_values = caller.byte_sequence_values;
        self.primitive_loan_values = caller.primitive_loan_values;
        self.live_affine_frontier = caller.live_affine_frontier;
        self.live_claims = caller.live_claims;
        self.current_machine = caller.current_machine;
        self.current = caller.current;
        self.next_operation = caller.next_operation;
        caller.result
    }

    pub(crate) fn finish_return(
        &mut self,
        mut completed: CompletedReturn,
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        // Stash `completed` inside `self.failed_return` on any return-installation
        // error so detached payload bytes stay accounted to this execution until drop.
        if let Err(error) = self.complete_activation_storage() {
            self.failed_return = Some(FailedReturn {
                _completed: completed,
                _expected: None,
                _loan_completions: Vec::new(),
            });
            return Err(error);
        }
        if self.returning_owned_activation() {
            return self.finish_owned_activation(completed);
        }
        let Some(mut caller) = self.call_stack.pop() else {
            if completed.destination.is_some() {
                self.failed_return = Some(FailedReturn {
                    _completed: completed,
                    _expected: None,
                    _loan_completions: Vec::new(),
                });
                return Err(malformed());
            }
            if let Err(error) = self
                .require_entry_results_complete()
                .and_then(|()| self.require_scalar_entry_checks_complete())
                .and_then(|()| {
                    self.prepare_observable_views(
                        Some(&completed.value),
                        completed.element_view.as_ref(),
                    )
                })
                .and_then(|()| self.charge_completed_result(&completed))
            {
                self.failed_return = Some(FailedReturn {
                    _completed: completed,
                    _expected: None,
                    _loan_completions: Vec::new(),
                });
                return Err(error);
            }
            if let TerminalExecutionResult::Structural(returned) = &mut completed.value {
                returned.observation_home = self.forward_host_atom(&mut returned.value);
            }
            self.returned_claims = completed.returned_claims;
            self.returned_byte_sequence = completed.byte_sequence;
            self.returned_element_view = completed.element_view;
            self.result = Some(completed.value.clone());
            return Ok(TerminatorFlow::Yield(TerminalExecutionStatus::Complete(
                completed.value,
            )));
        };
        let loan_completions = std::mem::take(&mut caller.loan_completions);
        let expected = self.restore_return_caller(caller);
        if !self.retired_descriptor_homes.is_empty() || self.scalar_array_values.has_retired() {
            self.retired_storage_dirty = true;
        }
        if let Err(error) = self.install_return(&mut completed, &expected, &loan_completions) {
            self.failed_return = Some(FailedReturn {
                _completed: completed,
                _expected: Some(expected),
                _loan_completions: loan_completions,
            });
            return Err(error);
        }
        if let SuspendedCallResult::OwnedCleanups {
            remaining,
            continuation,
        } = expected
        {
            return self.continue_cleanup_actions(remaining, continuation);
        }
        Ok(TerminatorFlow::Continue)
    }

    fn install_return(
        &mut self,
        completed: &mut CompletedReturn,
        expected: &SuspendedCallResult,
        loan_completions: &[terminal_psi::LoanCompletion],
    ) -> Result<(), TerminalInterpretError> {
        let destination = match expected {
            SuspendedCallResult::NoNormal { callee, edge } => {
                return Err(TerminalInterpretError::NoNormalInvocationReturned {
                    callee: *callee,
                    edge: *edge,
                });
            }
            SuspendedCallResult::ExternalCompletion { boundary, edge } => {
                return Err(TerminalInterpretError::ExternalCompletionProviderReturned {
                    boundary: *boundary,
                    edge: *edge,
                });
            }
            SuspendedCallResult::Unit | SuspendedCallResult::OwnedCleanups { .. } => {
                ReturnDestination::Unit
            }
            SuspendedCallResult::Scalar(id) => ReturnDestination::Scalar(*id),
            SuspendedCallResult::Structural {
                result,
                profile_completion,
                opened_owner,
                ..
            } => ReturnDestination::Structural {
                result,
                profile_completion: profile_completion.as_ref(),
                opened_owner: *opened_owner,
            },
        };
        self.install_completed_value(completed, destination, loan_completions)
    }

    pub(crate) fn install_completed_value(
        &mut self,
        completed: &mut CompletedReturn,
        destination: ReturnDestination<'_>,
        loan_completions: &[terminal_psi::LoanCompletion],
    ) -> Result<(), TerminalInterpretError> {
        if let Some(claims) = completed.rebound_claims.take() {
            self.live_claims = claims;
        }
        self.complete_loan_custody(loan_completions)?;
        match destination {
            ReturnDestination::Unit => {
                if completed.value != TerminalExecutionResult::Unit {
                    return Err(malformed());
                }
                Ok(())
            }
            ReturnDestination::Scalar(destination) => {
                let TerminalExecutionResult::Scalar(value) = &completed.value else {
                    return Err(malformed());
                };
                self.values.insert(destination, value.clone())?;
                self.observe_completed_entry_result(destination)
            }
            ReturnDestination::Structural {
                result,
                profile_completion,
                opened_owner,
            } => {
                if completed.destination.as_ref() != Some(result) {
                    return Err(malformed());
                }
                let program;
                let public_owner = if let Some(id) = opened_owner {
                    program = std::sync::Arc::clone(&self.program);
                    Some(
                        program
                            .catalogs
                            .execution
                            .callables
                            .contract(id)
                            .and_then(|contract| contract.proof_result.structural())
                            .ok_or_else(malformed)?,
                    )
                } else {
                    None
                };
                match &completed.value {
                    TerminalExecutionResult::Structural(returned) => {
                        if let Some(pending) = profile_completion {
                            self.complete_resource_profile_call(pending, &returned.value)?;
                        }
                        let mut value = returned.value.clone();
                        let mut package_row = None;
                        if let Some(public) = public_owner {
                            if value.structural_type != result.structural_type
                                || value.qualifications != result.qualifications
                                || value.projected_qualifications != result.projected_qualifications
                                || completed.byte_sequence.is_some()
                                || completed.element_view.is_some()
                            {
                                return Err(malformed());
                            }
                            let home =
                                crate::boundary::values::StructuralRuntimePlace::from(&value);
                            if !self.package_owner_storage.contains_key(&home) {
                                package_row = Some(RuntimeRows::from_rows(
                                    self.account.as_ref(),
                                    [(home, value.structural_type)],
                                )?);
                            }
                            value.structural_type = public.structural_type;
                            value.qualifications.clone_from(&public.qualifications);
                            value
                                .projected_qualifications
                                .clone_from(&public.projected_qualifications);
                        }
                        if self.structural_values.contains_key(&result.place)
                            || (completed.byte_sequence.is_some()
                                && self.byte_sequence_values.contains_key(&result.place))
                            || (completed.element_view.is_some()
                                && self.element_view_values.contains_key(&result.place))
                        {
                            return Err(malformed());
                        }
                        let mut value_row =
                            crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                                self.local_account.as_ref(),
                                [(result.place, value)],
                            )?;
                        let byte_row = completed
                            .byte_sequence
                            .as_ref()
                            .map(|binding| {
                                crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                                    self.local_account.as_ref(),
                                    [(result.place, binding.clone())],
                                )
                            })
                            .transpose()?;
                        let view_row = completed
                            .element_view
                            .as_ref()
                            .map(|binding| {
                                crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                                    self.local_account.as_ref(),
                                    [(result.place, binding.clone())],
                                )
                            })
                            .transpose()?;
                        if let Some(package_row) = &package_row {
                            self.package_owner_storage.validate_append(package_row)?;
                        }
                        self.structural_values.validate_append(&value_row)?;
                        if let Some(byte_row) = &byte_row {
                            self.byte_sequence_values.validate_append(byte_row)?;
                        }
                        if let Some(view_row) = &view_row {
                            self.element_view_values.validate_append(view_row)?;
                        }
                        if let Some(mut package_row) = package_row {
                            self.package_owner_storage.append(&mut package_row)?;
                        }
                        self.structural_values.append(&mut value_row)?;
                        if let Some(mut byte_row) = byte_row {
                            self.byte_sequence_values.append(&mut byte_row)?;
                        }
                        if let Some(mut view_row) = view_row {
                            self.element_view_values.append(&mut view_row)?;
                        }
                    }
                    TerminalExecutionResult::ScalarArray(returned) => {
                        self.scalar_array_values
                            .publish(result.place, returned.value.clone())?;
                    }
                    TerminalExecutionResult::Unit
                    | TerminalExecutionResult::Scalar(_)
                    | TerminalExecutionResult::ScalarCase(_) => return Err(malformed()),
                }
                let carried = crate::engine::custody::whole_value_frontier(
                    &self.structural_types(),
                    result.place,
                    public_owner.map_or(result.structural_type, |public| public.structural_type),
                    result.multiplicity,
                    self.live_claim_paths_at(result.place),
                    &|current| self.stored_case_at_discard(&self.structural_values, current),
                )?;
                if carried
                    .iter()
                    .any(|entry| self.live_affine_frontier.contains(entry))
                {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
                self.live_affine_frontier.extend(carried);
                Ok(())
            }
        }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::engine::calls::frames::tests::empty_program;
    use crate::engine::execution::ResultClaimOrigin;
    use crate::storage::byte_sequences::{
        ByteSequenceView, binding::ByteSequenceBinding, storage::ByteSequenceStorage,
    };
    use build_model::accounting::BuildEvaluationSponsor;
    use build_model::contracts::{
        BuildEvaluationSponsorLimits, EvaluationMeasurementIdentity,
        TerminalStorageScheduleIdentity,
    };
    use semantic_vocabulary::{ClaimId, StructuralTypeId};
    use terminal_psi::{
        StructuralMultiplicity, StructuralOperationResult, StructuralResultClaimBinding,
    };

    #[test]
    fn refused_return_descriptor_retains_detached_backing() {
        check_refused_return(false);
        check_refused_return(true);
    }

    fn check_refused_return(retain_header: bool) {
        let measurement = EvaluationMeasurementIdentity::TerminalPsi {
            work_schedule: terminal_work::WorkSchedule::CURRENT.identity(),
            storage_schedule: TerminalStorageScheduleIdentity::CURRENT,
        };
        let sponsor = BuildEvaluationSponsor::new_with_measurement(
            BuildEvaluationSponsorLimits::new(100, 8, 2, 2, 2, 100, 100, 100).unwrap(),
            measurement,
        )
        .unwrap();
        let account = sponsor.begin_invocation(measurement, 100).unwrap();
        let mut execution = TerminalExecution::start_with_program(
            empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            Some(account.clone()),
        )
        .unwrap();
        let claim = ClaimId::new(1).unwrap();
        let claims = vec![StructuralResultClaimBinding {
            claim,
            path: Vec::new(),
        }];
        let structural_type = StructuralTypeId::new(1).unwrap();
        let result = StructuralOperationResult {
            place: PlaceId::new(1).unwrap(),
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: claims.clone(),
        };
        execution
            .suspend_with(
                SuspendedCallResult::Structural {
                    result: result.clone(),
                    claim_origin: ResultClaimOrigin::CalleeReturn,
                    expected_reference_backings:
                        crate::storage::reference::ReferenceBackingRows::default(),
                    preserved_projected_qualifications: Vec::new(),
                    opened_owner: None,
                    profile_completion: None,
                },
                Vec::new(),
            )
            .unwrap();
        let retained_header = if retain_header {
            execution
                .call_stack
                .last_mut()
                .unwrap()
                ._frame_storage
                .take()
        } else {
            None
        };
        let mut outgoing = CompletedReturn::plain(TerminalExecutionResult::Structural(
            TerminalStructuralResult {
                value: crate::boundary::values::TerminalStructuralValue::minted(
                    42,
                    structural_type,
                    Vec::new(),
                ),
                claims: vec![claim],
                observation_home: None,
            },
        ));
        outgoing.destination = Some(result.clone());
        outgoing.returned_claims = claims.clone();
        outgoing.byte_sequence = Some(ByteSequenceBinding::Immutable(ByteSequenceView::new(
            ByteSequenceStorage::copy(b"retained", Some(&account)).unwrap(),
        )));
        let error = execution
            .finish_return(outgoing)
            .err()
            .expect("descriptor refusal");
        assert!(
            format!("{error:?}").contains("BudgetExhausted(LiveStorage)"),
            "{error:?}"
        );
        assert_eq!(
            sponsor.live_payload_bytes(),
            8,
            "detached return stays with failed activation"
        );
        assert_eq!(
            sponsor.live_storage_cells(),
            1 + u64::from(retain_header),
            "transactional staging rolls back partial descriptor rows on budget failure"
        );
        assert!(execution.structural_values.is_empty());
        assert!(execution.byte_sequence_values.is_empty());
        let failed = execution
            .failed_return
            .as_ref()
            .expect("failed return owner");
        let retained = &failed._completed;
        assert_eq!(retained.returned_claims, claims);
        assert_eq!(retained.destination.as_ref(), Some(&result));
        let TerminalExecutionResult::Structural(value) = &retained.value else {
            panic!("returned carrier lost");
        };
        assert_eq!(value.claims, [claim]);
        assert_eq!(value.value.opaque_identity, 42);
        assert!(
            matches!(failed._expected.as_ref(), Some(SuspendedCallResult::Structural { result: retained, .. }) if retained == &result)
        );
        assert!(failed._loan_completions.is_empty());
        let Some(ByteSequenceBinding::Immutable(bytes)) = &retained.byte_sequence else {
            panic!("returned bytes lost");
        };
        assert_eq!(bytes.bytes(), b"retained");
        drop(execution);
        assert_eq!(sponsor.live_payload_bytes(), 0);
        assert_eq!(sponsor.live_storage_cells(), u64::from(retain_header));
        drop(retained_header);
        assert_eq!(sponsor.live_storage_cells(), 0);
    }

    #[test]
    fn duplicate_return_place_preserves_existing_structural_binding() {
        let mut execution = TerminalExecution::start_with_program(
            empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let place = PlaceId::new(1).unwrap();
        let structural_type = StructuralTypeId::new(1).unwrap();
        let original = crate::boundary::values::TerminalStructuralValue::minted(
            7,
            structural_type,
            Vec::new(),
        );
        execution
            .structural_values
            .insert(place, original.clone())
            .unwrap();
        let result = StructuralOperationResult {
            place,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: Vec::new(),
        };
        let mut outgoing = CompletedReturn::plain(TerminalExecutionResult::Structural(
            TerminalStructuralResult {
                value: crate::boundary::values::TerminalStructuralValue::minted(
                    42,
                    structural_type,
                    Vec::new(),
                ),
                claims: Vec::new(),
                observation_home: None,
            },
        ));
        outgoing.destination = Some(result.clone());
        let error = execution
            .install_completed_value(
                &mut outgoing,
                ReturnDestination::Structural {
                    result: &result,
                    profile_completion: None,
                    opened_owner: None,
                },
                &[],
            )
            .expect_err("duplicate return place must fail");
        assert!(matches!(
            error,
            TerminalInterpretError::VerifiedOperationMalformed { .. }
        ));
        assert_eq!(execution.structural_values.get(&place), Some(&original));
    }
}
