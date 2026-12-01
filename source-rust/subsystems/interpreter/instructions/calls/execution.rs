use super::*;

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
        let scalar_type =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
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
        } else if let crate::boundary::values::TerminalScalarValue::Callable {
            contract: actual,
            ..
        } = descriptor
            && catalog.structural_widens_from(contract, actual)
        {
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
            if let Some((terminal_psi::StructuralPathSegment::Referent, prefix)) =
                arg.path.split_last()
            {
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
            } else {
                let projected = self.resolve_live_projection(arg.place, &arg.path, arg.access)?;
                if projected.structural_type != public || arg.access != param.access {
                    return Err(malformed());
                }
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
