use super::*;
use crate::boundary::errors::malformed;
use crate::boundary::values::aggregates::result_cases;
use crate::engine::custody::verified_structural_place;
use crate::storage::scalar_array::TerminalScalarArrayResult;
use semantic_vocabulary::StructuralTypeId;
use terminal_semantics::normal_completion::structural_return_carrier_matches;

fn frontier_place_start(place: PlaceId) -> StructuralAffineDiscard {
    StructuralAffineDiscard {
        place,
        path: Vec::new(),
        structural_type: StructuralTypeId::new(1).expect("1 is nonzero"),
    }
}

impl TerminalExecution<'_> {
    // A prepared worker returns into its ActivationStep case, while
    // ordinary nested calls retain their own declared return destinations.
    fn ordinary_return_caller(&self) -> Option<&SuspendedCall> {
        self.call_stack
            .last()
            .filter(|_| !self.returning_owned_activation())
    }

    pub(crate) fn settle_return_structural(
        &mut self,
        terminator: &Terminator,
        meter: &mut dyn ExecutionMeter,
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        self.reject_no_normal_return()?;
        let Terminator::ReturnStructural {
            source,
            returned_claims,
            cleanup_actions,
            ..
        } = terminator
        else {
            unreachable!("dispatched settle_return_structural")
        };
        let signature = self
            .program
            .machines()
            .get(&self.current_machine)
            .and_then(|machine| machine.result.structural())
            .cloned()
            .ok_or(malformed())?;
        self.require_owned_value_claims(&StructuralArgument {
            place: *source,
            path: Vec::new(),
            access: StructuralAccess::Owned,
        })?;
        let active_returned_claims = self.active_structural_claims(*source, returned_claims)?;
        if cleanup_actions
            .iter()
            .any(|action| action.place() == *source)
        {
            return Err(malformed());
        }
        let destination = match self.ordinary_return_caller() {
            Some(SuspendedCall {
                structural_values,
                scalar_array_values,
                element_view_values,
                byte_sequence_values,
                live_affine_frontier,
                result:
                    SuspendedCallResult::Structural {
                        result,
                        claim_origin,
                        preserved_projected_qualifications,
                        ..
                    },
                ..
            }) if result.structural_type == signature.structural_type
                && result.multiplicity == signature.multiplicity
                && claim_origin.result_qualifications_match(result, &signature.qualifications)
                && claim_origin.result_projected_qualifications_match(
                    result,
                    &signature.projected_qualifications,
                    preserved_projected_qualifications,
                )
                && !structural_values.contains_key(&result.place)
                && !scalar_array_values.contains_key(&result.place)
                && !element_view_values.contains_key(&result.place)
                && !byte_sequence_values.contains_key(&result.place)
                && !live_affine_frontier
                    .range(frontier_place_start(result.place)..)
                    .next()
                    .is_some_and(|entry| entry.place == result.place) =>
            {
                Some(result.clone())
            }
            Some(_) => return Err(malformed()),
            None => None,
        };
        let mut identity_cursor = self.local_structural_identities.cursor();
        let mut completed = if self.scalar_array_values.contains_key(source) {
            let mut value = self.scalar_array_snapshot(
                &StructuralArgument {
                    place: *source,
                    path: Vec::new(),
                    access: StructuralAccess::Owned,
                },
                signature.structural_type,
            )?;
            if value.structural_type != signature.structural_type
                || signature.multiplicity != StructuralMultiplicity::Unrestricted
                || !returned_claims.is_empty()
                || destination
                    .as_ref()
                    .is_some_and(|result| !result.claims.is_empty())
                || !signature
                    .projected_qualifications
                    .iter()
                    .all(|row| value.projected_qualifications.contains(row))
            {
                return Err(malformed());
            }
            self.validate_scalar_array_qualifications(&value, &signature.qualifications)?;
            value.qualifications.clone_from(&signature.qualifications);
            value
                .projected_qualifications
                .clone_from(&signature.projected_qualifications);
            if let Some(destination) = &destination {
                self.validate_scalar_array_qualifications(&value, &destination.qualifications)?;
                if !destination
                    .projected_qualifications
                    .iter()
                    .all(|row| value.projected_qualifications.contains(row))
                {
                    return Err(malformed());
                }
                value.qualifications.clone_from(&destination.qualifications);
                value
                    .projected_qualifications
                    .clone_from(&destination.projected_qualifications);
            }
            CompletedReturn::plain(TerminalExecutionResult::ScalarArray(
                TerminalScalarArrayResult { value },
            ))
        } else {
            let mut value = verified_structural_place(&self.structural_values, *source).cloned()?;
            let byte_sequence = self.byte_sequence_values.get(source).cloned();
            let element_view = self.element_view_values.get(source).cloned();
            if byte_sequence.as_ref().is_some_and(|binding| {
                binding.access() == StructuralAccess::SharedBorrow
                    && !binding.matches_shared_home(&value)
            }) || element_view
                .as_ref()
                .is_some_and(|view| !view.matches_descriptor_home(&value))
            {
                return Err(malformed());
            }
            value.absorb_qualifications(&signature.qualifications);
            if let Some(destination) = &destination {
                value.absorb_qualifications(&destination.qualifications);
            }
            self.validate_reference_return(&signature, &value)
                .map_err(|error| error.in_reference_formation("validate returned references"))?;
            if let Some(SuspendedCall {
                result:
                    SuspendedCallResult::Structural {
                        preserved_projected_qualifications,
                        ..
                    },
                ..
            }) = self.ordinary_return_caller()
                && !preserved_projected_qualifications.is_empty()
            {
                let types = self.structural_types();
                let cases = self.array_initialization.cases(&self.structural_cases);
                for row in preserved_projected_qualifications {
                    if crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
                        &types,
                        &value,
                        &cases,
                        &row.path,
                    )? {
                        value.projected_qualifications.push(row.clone());
                    }
                }
                if value.projected_qualifications.len() > 1
                    && !value
                        .projected_qualifications
                        .windows(2)
                        .all(|pair| pair[0] < pair[1])
                {
                    if !value.projected_qualifications.is_sorted() {
                        value.projected_qualifications.sort_unstable();
                    }
                    value.projected_qualifications.dedup();
                }
            }
            if let Some(SuspendedCall {
                result:
                    SuspendedCallResult::Structural {
                        result,
                        claim_origin: crate::engine::execution::ResultClaimOrigin::CalleeReturn,
                        ..
                    },
                ..
            }) = self.ordinary_return_caller()
            {
                if result.projected_qualifications.is_empty() {
                    value.projected_qualifications.clear();
                } else {
                    let types = self.structural_types();
                    let cases = self.array_initialization.cases(&self.structural_cases);
                    let projected_sorted = value.projected_qualifications.is_sorted();
                    let mut receiving = Vec::with_capacity(result.projected_qualifications.len());
                    for row in &result.projected_qualifications {
                        if crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
                            &types,
                            &value,
                            &cases,
                            &row.path,
                        )? {
                            let present = if projected_sorted {
                                let last_index =
                                    value.projected_qualifications.len().saturating_sub(1);
                                match (
                                    value.projected_qualifications.first(),
                                    value.projected_qualifications.get(last_index),
                                ) {
                                    (Some(first), Some(last)) if row >= first && row <= last => {
                                        row == first
                                            || row == last
                                            || (last_index > 1
                                                && value.projected_qualifications[1..last_index]
                                                    .binary_search(row)
                                                    .is_ok())
                                    }
                                    _ => false,
                                }
                            } else {
                                value.projected_qualifications.contains(row)
                            };
                            if !present {
                                return Err(malformed());
                            }
                            receiving.push(row.clone());
                        }
                    }
                    value.projected_qualifications = receiving;
                }
            }
            if value.structural_type != signature.structural_type
                || signature
                    .qualifications
                    .iter()
                    .any(|domain| !value.qualifications.contains(domain))
            {
                return Err(malformed());
            }
            self.validate_complete_owned_value_claims(*source, value.structural_type, &[])?;
            let types = self.structural_types();
            let borrowed_descriptor = signature.multiplicity == StructuralMultiplicity::Affine
                && signature.qualifications.is_empty()
                && terminal_semantics::view_descriptor_projected_qualifications(
                    types,
                    signature.structural_type,
                    &signature.projected_qualifications,
                )
                && signature
                    .projected_qualifications
                    .iter()
                    .all(|row| value.projected_qualifications.contains(row))
                && active_returned_claims.is_empty()
                && value.qualifications.is_empty()
                && terminal_semantics::view_descriptor_projected_qualifications(
                    types,
                    value.structural_type,
                    &value.projected_qualifications,
                )
                && self
                    .program
                    .machines()
                    .get(&self.current_machine)
                    .and_then(|machine| terminal_semantics::arrival_parameter(machine, *source))
                    .is_some_and(|parameter| {
                        parameter.access == StructuralAccess::MutableBorrow
                            && parameter.multiplicity == StructuralMultiplicity::Unrestricted
                            && terminal_semantics::view_descriptor_parameter(parameter, types)
                            && terminal_semantics::borrowed_referent_presentation(
                                types,
                                parameter.structural_type,
                                signature.structural_type,
                            ) == Some(
                                terminal_semantics::BorrowedReferentPresentation::Unchanged,
                            )
                            && parameter.qualifications.is_empty()
                            && terminal_semantics::view_descriptor_projected_qualifications(
                                types,
                                parameter.structural_type,
                                &parameter.projected_qualifications,
                            )
                    })
                && (element_view
                    .as_ref()
                    .is_some_and(|view| view.access() == StructuralAccess::MutableBorrow)
                    || (types
                        .get(&signature.structural_type)
                        .is_some_and(|declaration| declaration.shape.is_borrowed_byte_view())
                        && matches!(byte_sequence, Some(ref binding) if binding.access() == StructuralAccess::MutableBorrow
                        && binding.validate_mutable_referent(self, &value).is_ok())));
            let declaration = self.structural_declaration(signature.structural_type)?;
            let carried_multiplicity = if borrowed_descriptor {
                StructuralMultiplicity::Unrestricted
            } else if signature.multiplicity == StructuralMultiplicity::Unrestricted
                && structural_return_carrier_matches(
                    &signature,
                    declaration,
                    StructuralMultiplicity::Affine,
                )
            {
                // A freshly formed shared reference can transfer its
                // affine loan into a copyable result. Authenticate the
                // actual source's frontier before transferring it.
                let machine = self.program.machine(self.current_machine)?;
                let origin = terminal_semantics::structural_argument_source(machine, *source, 0)
                    .ok_or(malformed())?;
                if origin.structural_type != declaration.id
                    || !structural_return_carrier_matches(
                        &signature,
                        declaration,
                        origin.multiplicity,
                    )
                {
                    return Err(malformed());
                }
                if origin.access == StructuralAccess::Owned {
                    origin.multiplicity
                } else {
                    signature.multiplicity
                }
            } else {
                signature.multiplicity
            };
            let carried = crate::engine::custody::whole_value_frontier(
                &self.structural_types(),
                *source,
                signature.structural_type,
                carried_multiplicity,
                self.live_claim_paths_at(*source),
                &|current| self.stored_case_at_discard(&self.structural_values, current),
            )?;
            if self
                .live_affine_frontier
                .range(frontier_place_start(*source)..)
                .take_while(|entry| entry.place == *source)
                .ne(carried.iter())
            {
                return Err(
                    TerminalInterpretError::StructuralReturnAffineFrontierMismatch {
                        source: *source,
                        expected: carried.into_iter().collect(),
                        actual: self
                            .live_affine_frontier
                            .range(frontier_place_start(*source)..)
                            .take_while(|entry| entry.place == *source)
                            .cloned()
                            .collect(),
                    },
                );
            }
            let rebound_claims = match self.ordinary_return_caller() {
                Some(SuspendedCall {
                    live_claims,
                    result:
                        SuspendedCallResult::Structural {
                            result,
                            claim_origin,
                            ..
                        },
                    ..
                }) => Some(match claim_origin {
                    crate::engine::execution::ResultClaimOrigin::CalleeReturn
                    | crate::engine::execution::ResultClaimOrigin::CheckedProvider => {
                        let mut active_result = result.clone();
                        active_result.claims =
                            self.active_structural_claims(*source, &result.claims)?;
                        rebind_structural_result_claims(
                            live_claims,
                            |id| self.live_claims.get(&id),
                            *source,
                            &active_result,
                            &active_returned_claims,
                        )?
                    }
                }),
                Some(_) => return Err(malformed()),
                None => None,
            };
            if let Some(SuspendedCall {
                result:
                    SuspendedCallResult::Structural {
                        result,
                        claim_origin: crate::engine::execution::ResultClaimOrigin::CheckedProvider,
                        ..
                    },
                ..
            }) = self.ordinary_return_caller()
            {
                if result.projected_qualifications.is_empty() {
                    value.projected_qualifications.clear();
                } else {
                    let types = self.structural_types();
                    let cases = self.array_initialization.cases(&self.structural_cases);
                    let mut active = Vec::with_capacity(result.projected_qualifications.len());
                    for row in &result.projected_qualifications {
                        if crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
                            &types,
                            &value,
                            &cases,
                            &row.path,
                        )? {
                            if !value.projected_qualifications.contains(row) {
                                return Err(malformed());
                            }
                            active.push(row.clone());
                        }
                    }
                    value.projected_qualifications = active;
                }
            }
            let byte_sequence = byte_sequence.map(|binding| {
                if binding.access() == StructuralAccess::SharedBorrow {
                    binding.with_descriptor_home(value.clone())
                } else {
                    binding
                }
            });
            if borrowed_descriptor && element_view.is_some() {
                value.opaque_identity = self
                    .local_structural_identities
                    .allocate_staged(&mut identity_cursor)?;
                value.path.clear();
            }
            let element_view = element_view.map(|view| view.with_descriptor_home(value.clone()));
            let scalar_case = if self.call_stack.is_empty()
                && signature.qualifications.is_empty()
                && signature.projected_qualifications.is_empty()
                && returned_claims.is_empty()
            {
                self.snapshot_scalar_case(&value, crate::storage::scalar_storage::ScalarCell::read)?
            } else {
                None
            };
            CompletedReturn {
                returned_claims: active_returned_claims.clone(),
                value: if let Some(value) = scalar_case {
                    TerminalExecutionResult::ScalarCase(value)
                } else {
                    TerminalExecutionResult::Structural(TerminalStructuralResult {
                        value,
                        claims: active_returned_claims
                            .iter()
                            .map(|binding| binding.claim)
                            .collect(),
                        observation_home: None,
                    })
                },
                destination: None,
                rebound_claims,
                byte_sequence,
                element_view,
            }
        };
        completed.destination = destination;
        let (cleanup_actions, _) = block_bindings::BlockBindings::default()
            .prepare_cleanup_actions(
                self,
                &[],
                cleanup_actions,
                block_bindings::CleanupExit::ReturnStructural(*source, &active_returned_claims),
            )?;
        if let Err(error) = meter.charge_terminator(terminator) {
            return meter_status(error).map(TerminatorFlow::Yield);
        }
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        if let Some(retired) = self.structural_values.remove(source) {
            let origin = self
                .reference_referents
                .get(&crate::boundary::values::StructuralRuntimePlace::from(
                    &retired,
                ))
                .cloned();
            self.record_retired_structural_home(*source, retired, origin);
        }
        self.scalar_array_values.remove(source);
        self.byte_sequence_values.remove(source);
        self.element_view_values.remove(source);
        crate::engine::custody::remove_frontier_entries_for_place(
            &mut self.live_affine_frontier,
            *source,
            |_| true,
        );
        for binding in &active_returned_claims {
            self.live_claims.remove(&binding.claim);
        }
        self.continue_cleanup_actions(
            cleanup_actions.into_iter(),
            CleanupContinuation::Return(completed),
        )
        .map_err(|error| error.in_reference_formation("complete structural return"))
    }

    pub(crate) fn snapshot_scalar_case(
        &self,
        value: &crate::boundary::values::TerminalStructuralValue,
        read: fn(
            &crate::storage::scalar_storage::ScalarCell,
        ) -> Result<crate::TerminalScalarValue, TerminalInterpretError>,
    ) -> Result<Option<TerminalScalarCaseResult>, TerminalInterpretError> {
        if !value.qualifications.is_empty() || !value.projected_qualifications.is_empty() {
            return Ok(None);
        }
        let declaration = self.structural_declaration(value.structural_type)?;
        let Some(cases) = result_cases(&declaration.shape) else {
            return Ok(None);
        };
        let root = crate::boundary::values::StructuralRuntimePlace::from(value);
        let Some(contents) = self.case_at(&root) else {
            return Ok(None);
        };
        if contents.structural_type != value.structural_type {
            return Err(malformed());
        }
        let selected =
            terminal_psi::find_structural_case(cases, contents.case).ok_or(malformed())?;
        if selected
            .fields
            .iter()
            .any(|field| field.relevance.is_erased() || field.field_type.scalar_type().is_none())
        {
            return Ok(None);
        }
        let fields = selected.fields.iter().map(|field| {
            let cell = crate::boundary::values::StructuralScalarRuntimeField::case_payload(
                root.clone(),
                field.id,
            );
            self.structural_scalar_fields
                .get(&cell)
                .map(read)
                .transpose()?
                .map(|scalar| (field.id, scalar))
                .ok_or(malformed())
        });
        let snapshot = TerminalScalarCaseResult::collect(
            declaration,
            contents.case,
            selected.fields.len(),
            fields,
            self.account.as_ref(),
        )?;
        Ok(Some(snapshot))
    }
}
