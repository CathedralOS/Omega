// We drive machine, indirect callable, port-write, and boundary call execution
// for the Terminal Psi interpreter. Direct scalar calls (`execute_call`) bypass
// structural staging and recycle scalar slabs; structural and indirect calls
// (`execute_direct_structural_call`, `execute_call_machine`) prepare arguments
// (rewriting opened-package contracts when needed) and push a suspended caller
// frame. `execute_boundary_call` routes checked intrinsics (activations, core
// resident/each, placement views), component providers (`component_calls`), checked local
// providers, layout-target snapshots, and host effect handlers. Host effects
// run in two phases: `boundary_effect_wait` polls readiness/host computation
// and parks `PendingBoundaryCall` in `self.awaiting_effect` on yield; once
// ready, `complete_boundary_effect` dispatches the handler, validates output
// guarantees and storage writeback, commits results/claims, and retires owned
// caller sources.

// Frame-arena storage lives in `frame_store`, and cross-artifact component
// argument marshaling/rehoming lives in `component_arguments` and
// `component_contents`; this anchor owns dispatch routing, readiness yielding,
// and the commit order of writeback, result claims, and affine retirement.

pub(crate) mod arguments;
pub(crate) mod boundary_calls;
pub(crate) mod component_calls;
pub(crate) mod component_contents;
pub(crate) mod component_empty_arguments;
mod component_references;
pub(crate) mod component_scalar_arguments;
pub(crate) mod frames;
#[cfg(test)]
mod port_output_tests;

#[path = "component_arguments/component_arguments.rs"]
pub(crate) mod component_arguments;

pub(crate) use component_arguments::{ComponentCallScope, ComponentInputCustody};

use crate::boundary::effects::results::TerminalEffectResult;
use crate::boundary::effects::{TerminalEffect, TerminalEffectHandler, TerminalEffectRejection};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::results::TerminalExecutionStatus;
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::custody::{
    bind_arguments_with_slab, bind_boundary_arguments, complete_claims, remove_affine_root,
    validate_active_structural_arguments, validate_boundary_requirements,
};
use crate::engine::execution::{
    OperationFlow, SuspendedCall, SuspendedCallResult, TerminalExecution, dispatched_operation,
    operation_kind,
};
use terminal_psi::{
    ClaimTransfer, OperationKind, StructuralAccess, StructuralMultiplicity, TerminalMachineResult,
};

pub(crate) struct PendingBoundaryCall {
    pub(crate) park: Option<crate::suspension::ParkOccurrence>, // Reused across repeated `AwaitingEffect` polls for the same wait.
    arguments: crate::boundary::effects::byte_buffers::BoundaryArguments,
    reference_result: bool,
    capture_candidate: Option<terminal_psi::TerminalDynamicReferenceRegion>,
    remaining_claims:
        crate::SortedIdMap<semantic_vocabulary::ClaimId, crate::engine::execution::LiveClaim>, // Pre-computed caller claims installed after effect commit.
    effect: TerminalEffect,
}

impl PendingBoundaryCall {
    /// The request the provider was polled with while the guest waited.
    pub(crate) const fn effect(&self) -> &TerminalEffect {
        &self.effect
    }

    pub(crate) fn site(
        &self,
    ) -> Result<&crate::boundary::results::TerminalEffectWait, TerminalInterpretError> {
        match &self.effect {
            TerminalEffect::BoundaryCall { site, .. }
            | TerminalEffect::ComponentCall { site, .. } => Ok(site),
            TerminalEffect::MemoryFence { .. } | TerminalEffect::PortWrite { .. } => {
                Err(malformed())
            }
        }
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

    pub(crate) fn execute_call_machine(
        &mut self,
        operation: &terminal_psi::Operation,
        program: &std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram>,
        handler: &mut impl crate::TerminalEffectHandler,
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
        if let crate::boundary::values::TerminalScalarValue::Callable {
            contract: actual_contract,
            descriptor: descriptor_id,
        } = descriptor
            && crate::is_runtime_provider_descriptor(descriptor_id)
        {
            if actual_contract != dispatch_contract
                || !self.is_registered_runtime_callable(dispatch_contract, descriptor_id)
            {
                return Err(malformed());
            }
            if !handler.admits_runtime_callable(dispatch_contract, descriptor_id) {
                let crash = crate::boundary::results::TerminalCrash {
                    site: crate::boundary::results::TerminalCrashSite::Operation {
                        machine: self.current_machine,
                        block: self.current,
                        operation: operation.id,
                    },
                    cause: terminal_psi::CrashCause::Trap,
                    site_guard: Vec::new(),
                    frontier_lower_bound: self.live_claims.keys().copied().collect(),
                };
                self.crash = Some(crash.clone());
                return Ok(OperationFlow::Yield(
                    crate::boundary::results::TerminalExecutionStatus::Crashed(crash),
                ));
            }
            if !claim_transfers.is_empty() {
                return Err(malformed());
            }
            let concrete = catalog.contract(dispatch_contract).ok_or(malformed())?;
            return self.execute_runtime_provider_callable(
                operation,
                dispatch_contract,
                descriptor_id,
                arguments,
                &concrete.structural_parameters,
                structural_arguments,
                handler,
            );
        }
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

    fn execute_runtime_provider_callable(
        &mut self,
        operation: &terminal_psi::Operation,
        contract: semantic_vocabulary::CallableContractId,
        descriptor: semantic_vocabulary::MachineDescriptorId,
        arguments: &[semantic_vocabulary::ValueId],
        structural_parameters: &[terminal_psi::StructuralParameterDeclaration],
        structural_arguments: &[terminal_psi::StructuralArgument],
        handler: &mut impl crate::TerminalEffectHandler,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        use crate::boundary::effects::byte_buffers::writeback::{
            BoundaryByteBufferBinding, BoundaryByteWriteScope,
        };
        use crate::storage::byte_sequences::binding::ByteSequenceBinding;
        use terminal_psi::StructuralAccess;

        let mut scalar_arguments = Vec::with_capacity(arguments.len());
        for &argument in arguments {
            scalar_arguments.push(self.scalar_value(argument)?);
        }
        if structural_parameters.len() != structural_arguments.len() {
            return Err(malformed());
        }
        let mut byte_slices = Vec::with_capacity(structural_arguments.len());
        let mut mutable_writebacks = Vec::new();
        if !structural_arguments.is_empty() {
            let prepared =
                self.prepare_boundary_arguments(structural_parameters, structural_arguments)?;
            if prepared.byte_sequences().len() != structural_parameters.len() {
                return Err(malformed());
            }
            for (arg_index, (parameter, binding_opt)) in structural_parameters
                .iter()
                .zip(prepared.byte_sequences().iter())
                .enumerate()
            {
                let declaration = self.structural_declaration(parameter.structural_type)?;
                if !declaration.shape.is_borrowed_byte_carrier() {
                    return Err(malformed());
                }
                let Some(binding) = binding_opt.as_ref() else {
                    return Err(malformed());
                };
                match parameter.access {
                    StructuralAccess::SharedBorrow => {
                        let bytes = match binding {
                            ByteSequenceBinding::Immutable(view) => view.bytes().to_vec(),
                            ByteSequenceBinding::Representation(_)
                            | ByteSequenceBinding::MutableArray { .. }
                            | ByteSequenceBinding::MutableField { .. }
                            | ByteSequenceBinding::MutableOwner { .. } => {
                                binding.snapshot(self)?.bytes().to_vec()
                            }
                        };
                        byte_slices.push(crate::RuntimeCallableByteSliceArgument {
                            mutable: false,
                            bytes,
                        });
                    }
                    StructuralAccess::MutableBorrow => {
                        let (write_binding, buffer) = BoundaryByteBufferBinding::capture(
                            self,
                            arg_index,
                            binding,
                            BoundaryByteWriteScope::View,
                        )?;
                        let bytes = buffer.bytes().to_vec();
                        byte_slices.push(crate::RuntimeCallableByteSliceArgument {
                            mutable: true,
                            bytes,
                        });
                        mutable_writebacks.push((arg_index, write_binding, buffer));
                    }
                    StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => {
                        return Err(malformed());
                    }
                }
            }
        }
        let returned = handler
            .invoke_runtime_callable(contract, descriptor, &scalar_arguments, &mut byte_slices)
            .map_err(|rejection| TerminalInterpretError::EffectRejected {
                operation: operation.id,
                rejection,
            })?;
        match (&operation.result, returned) {
            (terminal_psi::OperationResult::Unit, TerminalEffectResult::Unit) => {
                for (slice_index, write_binding, mut buffer) in mutable_writebacks {
                    let updated = &byte_slices[slice_index].bytes;
                    if updated.len() != buffer.bytes().len() {
                        return Err(malformed());
                    }
                    buffer.bytes_mut().copy_from_slice(updated);
                    write_binding.validate(self, &buffer)?;
                    write_binding.commit(self, buffer)?;
                }
                Ok(OperationFlow::Advance)
            }
            (
                terminal_psi::OperationResult::Scalar(result_decl),
                TerminalEffectResult::Scalar(value),
            ) if value.scalar_type() == result_decl.scalar_type
                && crate::engine::scalar_operations::terminal_scalar_belongs_to_type(&value) =>
            {
                for (slice_index, write_binding, mut buffer) in mutable_writebacks {
                    let updated = &byte_slices[slice_index].bytes;
                    if updated.len() != buffer.bytes().len() {
                        return Err(malformed());
                    }
                    buffer.bytes_mut().copy_from_slice(updated);
                    write_binding.validate(self, &buffer)?;
                    write_binding.commit(self, buffer)?;
                }
                self.values
                    .insert_with_secrecy(result_decl.id, value, result_decl.secrecy)?;
                Ok(OperationFlow::Advance)
            }
            (_, TerminalEffectResult::Crash(cause)) => {
                let crash = crate::boundary::results::TerminalCrash {
                    site: crate::boundary::results::TerminalCrashSite::Operation {
                        machine: self.current_machine,
                        block: self.current,
                        operation: operation.id,
                    },
                    cause,
                    site_guard: Vec::new(),
                    frontier_lower_bound: self.live_claims.keys().copied().collect(),
                };
                self.crash = Some(crash.clone());
                Ok(OperationFlow::Yield(
                    crate::boundary::results::TerminalExecutionStatus::Crashed(crash),
                ))
            }
            _ => Err(malformed()),
        }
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

    fn execute_selected_call(
        &mut self,
        operation: &terminal_psi::Operation,
        callee: semantic_vocabulary::MachineId,
        arguments: &[semantic_vocabulary::ValueId],
        structural_arguments: &[terminal_psi::StructuralArgument],
        claim_transfers: &[ClaimTransfer],
    ) -> Result<OperationFlow, TerminalInterpretError> {
        self.with_scalar_arguments(arguments, |execution, arguments| {
            let scalar_arguments = arguments.map_err(|error| {
                if matches!(operation.kind, OperationKind::CallUnit { .. }) {
                    error
                } else {
                    error.in_argument_preparation("read scalar call arguments")
                }
            })?;
            let program = execution.program.clone();
            let opened = program
                .package_sites()?
                .invocation_contract(execution.current_machine, operation.id)
                .and_then(|contract| program.catalogs.execution.callables.contract(contract))
                .map(|contract| (operation, contract));
            let prepared_arguments =
                execution.prepare_structural_call_at(callee, structural_arguments, opened)?;
            match &operation.result {
                terminal_psi::OperationResult::Unit => execution.begin_unit_call(
                    callee,
                    scalar_arguments,
                    structural_arguments,
                    prepared_arguments,
                    claim_transfers,
                )?,
                terminal_psi::OperationResult::Scalar(result) => execution
                    .begin_structural_scalar_call(
                        callee,
                        *result,
                        scalar_arguments,
                        structural_arguments,
                        prepared_arguments,
                        claim_transfers,
                    )?,
                terminal_psi::OperationResult::Structural(result) => execution
                    .begin_structural_result_call(
                        callee,
                        (**result).clone(),
                        scalar_arguments,
                        structural_arguments,
                        prepared_arguments,
                        claim_transfers,
                        crate::engine::execution::ResultClaimOrigin::CalleeReturn,
                        opened.map(|(_, contract)| contract),
                    )?,
            }
            Ok(OperationFlow::Redispatch)
        })
    }

    pub(crate) fn execute_boundary_call(
        &mut self,
        operation: &terminal_psi::Operation,
        handler: &mut impl TerminalEffectHandler,
        meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
        components: &mut crate::embedding::instance::ComponentBindings<'_, 'artifact>,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        if let Some(pending) = self.awaiting_effect.as_mut() {
            operation_kind!(operation => BoundaryCall { boundary, .. });
            let pending_site = pending.site()?;
            if pending_site.program != self.program.identity
                || pending_site.machine != self.current_machine
                || pending_site.block != self.current
                || pending_site.operation != operation.id
                || pending_site.boundary != *boundary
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
        if let Some(execution) = boundary_declaration
            .declaration
            .as_ref()
            .map(|row| row.execution)
        {
            match execution {
                terminal_psi::CheckedBoundaryExecution::OwnedActivation(control) => {
                    return self.execute_activation_call(operation, control, boundary_declaration);
                }
                terminal_psi::CheckedBoundaryExecution::CoreResident(resident_op) => {
                    self.execute_core_resident(operation, resident_op, boundary_declaration)?;
                    let loan_completions = self.loan_completions_for_operation(operation.id)?;
                    self.complete_loan_custody(&loan_completions)?;
                    self.mark_retired_storage_dirty_if_needed();
                    return Ok(OperationFlow::Advance);
                }
                terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut {
                    owner,
                    field,
                } => {
                    self.execute_core_resident_pinned_field_mut(operation, owner, field)?;
                    let loan_completions = self.loan_completions_for_operation(operation.id)?;
                    self.complete_loan_custody(&loan_completions)?;
                    self.mark_retired_storage_dirty_if_needed();
                    return Ok(OperationFlow::Advance);
                }
                terminal_psi::CheckedBoundaryExecution::CoreEach(each_op) => {
                    self.execute_core_each(operation, each_op, boundary_declaration)?;
                    let loan_completions = self.loan_completions_for_operation(operation.id)?;
                    self.complete_loan_custody(&loan_completions)?;
                    self.mark_retired_storage_dirty_if_needed();
                    return Ok(OperationFlow::Advance);
                }
                _ if execution.static_interrupt_operation().is_some() => {
                    return Err(malformed());
                }
                terminal_psi::CheckedBoundaryExecution::Provider
                | terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                | terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
                | terminal_psi::CheckedBoundaryExecution::HostedPrimitive { .. }
                | terminal_psi::CheckedBoundaryExecution::AccessView
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptInstall
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptContext
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptBeginCompletion
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptFinishCompletion
                | terminal_psi::CheckedBoundaryExecution::StaticInterruptArrivalFrame
                | terminal_psi::CheckedBoundaryExecution::AlphaConsoleReadByte
                | terminal_psi::CheckedBoundaryExecution::AlphaConsoleWriteByte => {}
            }
            if let Some(placement_operation) = execution.placement_operation() {
                let plan = program
                    .access_lifecycle_plans()
                    .iter()
                    .find(|plan| plan.boundary == boundary)
                    .ok_or(malformed())?;
                match placement_operation {
                    terminal_psi::TerminalAccessLifecycleOperation::View => {
                        self.establish_access_view(operation, plan)?;
                        self.mark_retired_storage_dirty_if_needed();
                        return Ok(OperationFlow::Advance);
                    }
                }
            }
        }
        let scalar_arguments = if scalar_argument_ids.is_empty() {
            Vec::new()
        } else {
            scalar_argument_ids
                .iter()
                .map(|argument| self.scalar_value(*argument))
                .collect::<Result<Vec<_>, _>>()?
        };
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
            let (owned_arrays, opaque_positions, boundary_arguments) = if boundary_declaration
                .structural_parameters
                .is_empty()
            {
                if !structural_arguments.is_empty() {
                    return Err(malformed());
                }
                validate_boundary_requirements(boundary_declaration, |_| None)?;
                (
                    Vec::new(),
                    Vec::new(),
                    self.prepare_boundary_arguments(&[], &[])?,
                )
            } else {
                let types = self.structural_types();
                let has_owned_array =
                    boundary_declaration
                        .structural_parameters
                        .iter()
                        .any(|parameter| {
                            parameter.access == StructuralAccess::Owned
                                && types
                                    .scalar_array_leaf_shape(parameter.structural_type)
                                    .is_some()
                        });
                let owned_arrays = if has_owned_array {
                    boundary_declaration
                        .structural_parameters
                        .iter()
                        .enumerate()
                        .filter_map(|(position, parameter)| {
                            (parameter.access == StructuralAccess::Owned
                                && types
                                    .scalar_array_leaf_shape(parameter.structural_type)
                                    .is_some())
                            .then_some(position)
                        })
                        .collect()
                } else {
                    Vec::new()
                };
                let opaque_positions = if owned_arrays.is_empty() {
                    Vec::new()
                } else {
                    let mut positions = Vec::with_capacity(
                        boundary_declaration.structural_parameters.len() - owned_arrays.len(),
                    );
                    let mut owned_cursor = 0usize;
                    for position in 0..boundary_declaration.structural_parameters.len() {
                        if owned_arrays.get(owned_cursor) == Some(&position) {
                            owned_cursor += 1;
                        } else {
                            positions.push(position);
                        }
                    }
                    positions
                };
                let cases = self.array_initialization.cases(&self.structural_cases);
                let boundary_arguments = if owned_arrays.is_empty() {
                    let args = self.prepare_boundary_arguments(
                        &boundary_declaration.structural_parameters,
                        structural_arguments,
                    )?;
                    validate_active_structural_arguments(
                        &boundary_declaration.structural_parameters,
                        &args.values,
                        &types,
                        &cases,
                    )?;
                    validate_boundary_requirements(boundary_declaration, |index| {
                        args.values.get(index)
                    })?;
                    args
                } else {
                    let opaque_parameters = select_positions(
                        &boundary_declaration.structural_parameters,
                        &opaque_positions,
                    )?;
                    let args = self.prepare_boundary_arguments(
                        &opaque_parameters,
                        &select_positions(structural_arguments, &opaque_positions)?,
                    )?;
                    validate_active_structural_arguments(
                        &opaque_parameters,
                        &args.values,
                        &types,
                        &cases,
                    )?;
                    validate_boundary_requirements(boundary_declaration, |index| {
                        let first = *opaque_positions.first()?;
                        let position = if index < first {
                            return None;
                        } else if index == first {
                            0
                        } else {
                            let last_index = opaque_positions.len() - 1;
                            if last_index == 0 {
                                return None;
                            }
                            let last = opaque_positions[last_index];
                            if index > last {
                                return None;
                            } else if index == last {
                                last_index
                            } else if last_index <= 1 {
                                return None;
                            } else if last - first == last_index {
                                index - first
                            } else if let Some(&candidate) = opaque_positions.get(index - first)
                                && candidate == index
                            {
                                index - first
                            } else {
                                1 + opaque_positions[1..last_index].binary_search(&index).ok()?
                            }
                        };
                        args.values.get(position)
                    })?;
                    args
                };
                (owned_arrays, opaque_positions, boundary_arguments)
            };
            let Some(crate::boundary::effects::AdmittedBoundarySupply::CheckedProvider(callee_id)) =
                supply
            else {
                return Err(TerminalInterpretError::ProviderInstallationMissing(
                    boundary,
                ));
            };
            let callee = self.program.verified_machine(callee_id)?;
            let mut prepared_arguments = if owned_arrays.is_empty() {
                if boundary_arguments.byte_sequences_empty()
                    && callee.structural_parameters == boundary_declaration.structural_parameters
                {
                    boundary_arguments
                        .into_validated_call_arguments(&callee.structural_parameters, self)?
                } else {
                    boundary_arguments.into_call_arguments(
                        &callee.structural_parameters,
                        self,
                        None,
                    )?
                }
            } else {
                let opaque_parameters =
                    select_positions(&callee.structural_parameters, &opaque_positions)?;
                let mut prepared =
                    boundary_arguments.into_call_arguments(&opaque_parameters, self, None)?;
                prepared.descriptor_parameters = Some(opaque_parameters);
                prepared
            };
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
            let claim_transfers = if completion_receipts.is_empty() {
                Vec::new()
            } else {
                completion_receipts
                    .iter()
                    .map(|receipt| ClaimTransfer {
                        claim: receipt.claim,
                        argument_index: receipt.argument_index,
                        path: receipt.path.clone(),
                    })
                    .collect::<Vec<_>>()
            };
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
                        (**result).clone(),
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
            self.mark_retired_storage_dirty_if_needed();
            return Ok(OperationFlow::Advance);
        }
        if self
            .program
            .boundary_requires_checked_non_observation(boundary_declaration)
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
                boundary_declaration,
                structural_arguments,
                requirements.arguments,
                original_storage,
            )
            .map_err(|error| error.in_argument_preparation("resolve host argument tuple"))?;
        if !boundary_declaration.structural_parameters.is_empty() {
            validate_active_structural_arguments(
                &boundary_declaration.structural_parameters,
                &boundary_arguments.values,
                &self.structural_types(),
                &self.array_initialization.cases(&self.structural_cases),
            )
            .map_err(|error| error.in_argument_preparation("bind host argument declarations"))?;
        }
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
        let accepts_captured_result = handler.accepts_reference_results(boundary);
        let capture_candidate = if accepts_captured_result {
            terminal_semantics::references::mutable_result_capture_candidate(
                boundary_declaration,
                |identity| self.structural_types().get(&identity),
            )
        } else {
            None
        };
        let result_regions = capture_candidate.as_slice();
        let reference_result = !result_regions.is_empty()
            && operation.result.structural().is_some_and(|result| {
                self.supports_captured_reference_result(result_regions, result)
            });
        if reference_result && !accepts_captured_result {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "host reference results require an explicit captured-input interface",
            ));
        }

        let remaining_claims =
            complete_claims(&self.live_claims, structural_arguments, completion_receipts)?;
        boundary_arguments.capture_reference_inputs(
            boundary_declaration,
            structural_arguments,
            !result_regions.is_empty(),
        )?;
        if reference_result {
            boundary_arguments
                .storage_inputs
                .require_result_captures(result_regions)?;
        }

        boundary_arguments
            .prepare_original_storage(self, handler, boundary, original_storage)
            .map_err(|error| error.in_argument_preparation("realize original host storage"))?;
        let mut exported_values = std::mem::take(&mut boundary_arguments.values);
        if !self.structural_host_atoms.is_empty() {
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
            site,
            arguments: scalar_arguments,
            structural_arguments: exported_values,
            byte_sequence_arguments: std::mem::take(&mut boundary_arguments.bytes),
            completion_receipts: completion_receipts.to_vec(),
            result: boundary_declaration.result.clone(),
        };
        let mut pending = PendingBoundaryCall {
            park: None,
            arguments: boundary_arguments,
            reference_result,
            capture_candidate,
            remaining_claims,
            effect,
        };
        if layout_snapshot {
            return self.complete_boundary_effect_with(
                operation,
                handler,
                pending,
                &program,
                boundary_declaration,
                true,
            );
        }
        if let Some(status) = Self::boundary_effect_wait(
            operation,
            handler,
            &mut pending,
            self.local_structural_identities.exposure_namespace,
            &mut self.last_park,
        )? {
            if pending.park.is_none() {
                self.prepare_observable_views(None, None)?;
            }
            self.awaiting_effect = Some(Box::new(pending));
            Ok(OperationFlow::Yield(status))
        } else {
            self.complete_boundary_effect_with(
                operation,
                handler,
                pending,
                &program,
                boundary_declaration,
                false,
            )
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
                    site: pending.site()?.clone(),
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
        if computed {
            Ok(None)
        } else {
            Ok(Some(TerminalExecutionStatus::HostComputationPending(
                pending.site()?.clone(),
            )))
        }
    }

    fn complete_boundary_effect(
        &mut self,
        operation: &terminal_psi::Operation,
        handler: &mut impl TerminalEffectHandler,
        pending: PendingBoundaryCall,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall { boundary, .. });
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
        self.complete_boundary_effect_with(
            operation,
            handler,
            pending,
            &program,
            boundary_declaration,
            layout_snapshot,
        )
    }

    fn complete_boundary_effect_with(
        &mut self,
        operation: &terminal_psi::Operation,
        handler: &mut impl TerminalEffectHandler,
        pending: PendingBoundaryCall,
        program: &crate::embedding::program::AdmittedTerminalProgram<'_>,
        boundary_declaration: &terminal_psi::BoundaryMachineDeclaration,
        layout_snapshot: bool,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall { boundary, structural_arguments, .. });
        let PendingBoundaryCall {
            arguments: mut boundary_arguments,
            reference_result,
            capture_candidate,
            remaining_claims,
            effect,
            ..
        } = pending;
        let returned = if layout_snapshot {
            self.issued_layout_target
                .as_ref()
                .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                    "layout target facts require an issued compiler invocation argument",
                ))?
                .snapshot(&program.catalogs, boundary_declaration, &effect)?
        } else {
            let rejected = |rejection| TerminalInterpretError::EffectRejected {
                operation: operation.id,
                rejection,
            };
            let loans = crate::TerminalEffectMemory::Buffers {
                bytes: &mut boundary_arguments.buffers,
                storage: &mut boundary_arguments.storage_inputs.buffers,
            };
            let mut guest_memory;
            let memory = if handler.uses_wasm_guest_memory(*boundary) {
                loans.require_empty().map_err(rejected)?;
                guest_memory =
                    crate::storage_primitives::guest_memory::TerminalExecutionGuestMemory {
                        execution: self,
                    };
                crate::TerminalEffectMemory::Wasm(&mut guest_memory)
            } else {
                loans
            };
            handler.handle_effect(&effect, memory).map_err(rejected)?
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
        if matches!(&returned, TerminalEffectResult::Reference(_)) && !provider_reference {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "materialized host reference result has no provider reference result slot",
            ));
        }
        boundary_arguments
            .validate_writeback(self, boundary_declaration)
            .map_err(|error| error.in_argument_preparation("restore captured host storage"))?;
        if capture_candidate.is_some()
            && !matches!(returned, TerminalEffectResult::CapturedReference(_))
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "host opted into captured mutable reference completion without selecting a capture",
            ));
        }
        let prepared_reference =
            if let TerminalEffectResult::CapturedReference(selection) = &returned {
                if !reference_result {
                    return Err(malformed());
                }
                let result_regions = capture_candidate.as_slice();
                Some(boundary_arguments.prepare_reference_result(
                    self,
                    result_regions,
                    capture_candidate.is_some(),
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
            if let TerminalEffectResult::Aggregate(aggregate) = &returned {
                for field in &aggregate.fields {
                    if let crate::TerminalStorageContents::Scalar {
                        value:
                            crate::boundary::values::TerminalScalarValue::Callable {
                                contract,
                                descriptor,
                            },
                        ..
                    } = &field.contents
                        && crate::is_runtime_provider_descriptor(*descriptor)
                    {
                        if !handler.admits_runtime_callable(*contract, *descriptor) {
                            return Err(malformed());
                        }
                        self.register_runtime_provider_callable(*descriptor, *contract)?;
                    }
                }
            }
            self.commit_host_boundary_result(boundary_declaration, &operation.result, returned)
                .map_err(|error| error.in_argument_preparation("commit host result"))?;
        }
        if self
            .program
            .boundary_has_owned_non_unrestricted_param(boundary_declaration)
        {
            let mut removed_structural = false;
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
                        removed_structural = true;
                        let origin = if self.reference_referents.is_empty() {
                            None
                        } else {
                            self.reference_referents
                                .get(&StructuralRuntimePlace::from(&retired))
                                .cloned()
                        };
                        self.record_retired_structural_home(argument.place, retired, origin);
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
            if removed_structural {
                self.mark_retired_storage_dirty_if_needed();
            }
        }
        if !(self.live_claims.is_empty() && remaining_claims.is_empty()) {
            self.live_claims = remaining_claims;
        }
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
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::StoreStructuralField { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::AtomicFence { .. } => return Err(malformed()),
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
        let returned = handler
            .handle_effect(&effect, crate::TerminalEffectMemory::empty())
            .map_err(|rejection| TerminalInterpretError::EffectRejected {
                operation: operation.id,
                rejection,
            })?;
        if !matches!(returned, TerminalEffectResult::Unit) {
            return Err(malformed());
        }
        self.effects.push(effect);
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_call(
        &mut self,
        operation: &terminal_psi::Operation,
        program: &std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram>,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => Call { callee, ref arguments, .. });
        let callee_id = callee;
        let callee = program.verified_machine(callee_id)?;
        let TerminalMachineResult::Scalar(expected_result) = &callee.result else {
            return Err(malformed());
        };
        let result = operation.result.scalar().ok_or_else(malformed)?;
        if !callee.structural_parameters.is_empty()
            || !callee.entry_claims.is_empty()
            || !callee.content_entry_claims.is_empty()
            || result.scalar_type != expected_result.scalar_type
        {
            return Err(malformed());
        }
        let values = self.with_scalar_arguments(arguments, |execution, arguments| {
            let arguments = arguments?;
            let slab = crate::storage::scalar_slots::ScalarSlots::acquire(
                &mut execution.free_scalar_slabs,
                execution.local_account.as_ref(),
            );
            bind_arguments_with_slab(&callee.parameters, arguments, slab)
        })?;
        self.suspend_with_values(SuspendedCallResult::Scalar(result.id), Vec::new(), values)?;
        self.structural_values =
            crate::storage::runtime_rows::DensePlaceRows::new_local(self.local_account.as_ref());
        self.live_affine_frontier = crate::SortedIdSet::new();
        self.live_claims = crate::SortedIdMap::new();
        self.current_machine = callee_id;
        self.current = callee.entry;
        self.next_operation = 0;
        Ok(OperationFlow::Redispatch)
    }
}
