use super::*;
use crate::descriptors::descriptor_lifetimes::{descriptor_location, descriptor_location_type};
use terminal_psi::BoundaryMachineResult;

impl FlowAdapter<'_> {
    pub(super) fn resolve_direct_call<'op>(
        &self,
        operation: &'op Operation,
    ) -> Option<Option<(MachineId, &'op [StructuralArgument])>> {
        match &operation.kind {
            kind if terminal_psi::direct_call_parts(kind).is_some() => {
                let call = terminal_psi::direct_call_parts(kind)?;
                Some(Some((call.callee, call.structural_arguments)))
            }
            OperationKind::BoundaryCall {
                boundary,
                structural_arguments,
                ..
            } => {
                let mut selections = self
                    .selected_calls
                    .iter()
                    .filter(|(head, _)| head == boundary);
                match (selections.next(), selections.next()) {
                    (Some((_, callee)), None) => {
                        Some(Some((*callee, structural_arguments.as_slice())))
                    }
                    (None, None) => Some(None),
                    _ => None,
                }
            }
            _ => Some(None),
        }
    }

    pub(super) fn adapt_call_machine(
        &mut self,
        position: DescriptorPosition,
        operation: &Operation,
        contract: semantic_vocabulary::CallableContractId,
        structural_arguments: &[StructuralArgument],
        result: Option<&terminal_psi::StructuralOperationResult>,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let contract = crate::references::callable_reference_result(
            &self.module.types.structural_types,
            self.module.execution.callables.contract(contract)?,
        )
        .inspect_err(|detail| *self.failure_detail = Some(*detail))
        .ok()?;
        // A public callable supplies result origins and access ceilings.
        // Its unknown body supplies no stored-content summary. Invalidate
        // only writable argument paths, retaining unrelated storage.
        let call = public_invocation(
            operation.id,
            &self.module.types.structural_types,
            self.slot_kind,
            &contract,
            Vec::new(),
            structural_arguments,
            result,
            &self.graph.place_types,
        )?;
        for actual in structural_arguments
            .iter()
            .filter(|actual| actual.access != StructuralAccess::SharedBorrow)
        {
            step.definitions.extend(writable_descriptor_slots(
                &self.module.types.structural_types,
                &self.graph.place_types,
                actual,
                self.slot_kind,
            )?);
        }
        if matches!(
            call.target,
            DescriptorInvocationTarget::Public {
                invalidates_contents: true,
                ..
            }
        ) {
            self.graph.unresolved_contents_writes.insert(position);
            step.may_escape = true;
        }
        insert_invocation(&mut self.graph.calls, position, call)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn adapt_call_dynamic(
        &mut self,
        position: DescriptorPosition,
        operation: &Operation,
        selector: semantic_vocabulary::ValueId,
        interface: u32,
        slot: u32,
        structural_arguments: &[StructuralArgument],
        arguments: &[semantic_vocabulary::ValueId],
        result: Option<&terminal_psi::StructuralOperationResult>,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let effects_machine = selected_effects_machine(
            self.module,
            self.machine,
            self.selector_graph,
            selector,
            interface,
            slot,
        );
        let realizations =
            public_realizations(&self.module.execution.dynamic_dispatch, interface, slot)?;
        let slot = self
            .module
            .execution
            .dynamic_dispatch
            .interface(interface)?
            .slots
            .get(usize::try_from(slot).ok()?)?;
        let mut call = public_invocation(
            operation.id,
            &self.module.types.structural_types,
            self.slot_kind,
            slot,
            realizations.clone(),
            structural_arguments,
            result,
            &self.graph.place_types,
        )?;
        let complete_contents = call.argument_contents.iter().all(Option::is_some);
        let effects_machine = effects_machine.filter(|_| complete_contents);
        if let Some(selected) = effects_machine {
            self.graph.bind_terminal_native_addresses(
                self.tracks_native_addresses,
                &mut call,
                self.module,
                self.machine,
                terminal_graph_machine(self.machines, selected)?,
                position,
                arguments,
                result,
            )?;
        }
        if let DescriptorInvocationTarget::Public {
            effects_machine: target,
            ..
        } = &mut call.target
        {
            *target = effects_machine;
        }
        let has_stored_effects =
            complete_contents && (effects_machine.is_some() || !realizations.is_empty());
        if !has_stored_effects {
            for actual in structural_arguments
                .iter()
                .filter(|actual| actual.access != StructuralAccess::SharedBorrow)
            {
                step.definitions.extend(writable_descriptor_slots(
                    &self.module.types.structural_types,
                    &self.graph.place_types,
                    actual,
                    self.slot_kind,
                )?);
            }
        }
        if matches!(
            call.target,
            DescriptorInvocationTarget::Public {
                invalidates_contents: true,
                ..
            }
        ) && !has_stored_effects
        {
            self.graph.unresolved_contents_writes.insert(position);
            step.may_escape = true;
        }
        insert_invocation(&mut self.graph.calls, position, call)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn adapt_direct_call(
        &mut self,
        position: DescriptorPosition,
        operation: &Operation,
        callee: MachineId,
        structural_arguments: &[StructuralArgument],
        result: Option<&terminal_psi::StructuralOperationResult>,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let returns_reference = result.is_some_and(|result| {
            terminal_psi::structural_type_contains_reference_by(
                |id| self.module.structural_type(id),
                result.structural_type,
            )
        });
        // A selected call reads its public requirement;
        // a rigid call reaches the bodiless requirement
        // itself. Both read one declared lifetime account,
        // and only a selected body supplies stored effects.
        let public = if returns_reference {
            crate::public_reference_result(
                self.module,
                self.machine.id,
                callee,
                operation.required_contract,
            )
            .inspect_err(|detail| *self.failure_detail = Some(*detail))
            .ok()?
        } else {
            crate::requirement_reference_result(self.module, callee)
                .inspect_err(|detail| *self.failure_detail = Some(*detail))
                .ok()?
        };
        let implemented = operation.required_contract.is_some();
        if let Some(public) = public {
            if !implemented
                && let Some(positions) = self
                    .generic_calls
                    .scoped
                    .and_then(|scope| scope.get(callee))
            {
                let formals = &public.contract().structural_parameters;
                if formals.len() == structural_arguments.len()
                    && formals
                        .iter()
                        .zip(structural_arguments)
                        .all(|(formal, actual)| {
                            positions.contains(&(formal.position as usize))
                                && formal.access != StructuralAccess::Owned
                                && formal.access == actual.access
                                && actual.path.is_empty()
                                && self.slot_kind.borrows_inline_storage(
                                    &self.module.types.structural_types,
                                    actual.place,
                                    formal.structural_type,
                                )
                        })
                {
                    step.invocation_addresses.extend(
                        structural_arguments
                            .iter()
                            .map(|actual| DescriptorLocation::whole(actual.place)),
                    );
                }
            }
            let mut call = public_invocation(
                operation.id,
                &self.module.types.structural_types,
                self.slot_kind,
                &public,
                if implemented {
                    vec![callee]
                } else {
                    Vec::new()
                },
                structural_arguments,
                result,
                &self.graph.place_types,
            )?;
            if implemented {
                let arguments = match &operation.kind {
                    OperationKind::BoundaryCall { arguments, .. } => arguments.as_slice(),
                    _ => operation.module_invocation()?.arguments,
                };
                self.graph.bind_terminal_native_addresses(
                    self.tracks_native_addresses,
                    &mut call,
                    self.module,
                    self.machine,
                    terminal_graph_machine(self.machines, callee)?,
                    position,
                    arguments,
                    result,
                )?;
            }
            call.retain_whole_scalar_result_address(self.module, &public);
            let complete = call.arguments.iter().all(Option::is_some)
                && call.argument_contents.iter().all(Option::is_some);
            if !complete {
                self.mark_opaque_call_occupancy(step, position, structural_arguments)?;
                if matches!(
                    call.target,
                    DescriptorInvocationTarget::Public {
                        invalidates_contents: true,
                        ..
                    }
                ) {
                    self.graph.unresolved_contents_writes.insert(position);
                    step.may_escape = true;
                }
            }
            if let DescriptorInvocationTarget::Public {
                effects_machine,
                contents,
                ..
            } = &mut call.target
            {
                *effects_machine = (complete && implemented).then_some(callee);
                if !implemented
                    && self.slot_kind.tracks_references()
                    && let Some(result) = result
                {
                    let inventory = self.slot_kind.owned_inventory(
                        &self.module.types.structural_types,
                        result.place,
                        result.structural_type,
                    )?;
                    let all_lifetime_dependencies = if inventory.unknown_contents.is_empty() {
                        Vec::new()
                    } else {
                        replay::retained_input_debts(
                            &self.module.types.structural_types,
                            &public.contract().structural_parameters,
                        )?
                    };
                    let is_caller_local_stack_borrow =
                        |position: usize| {
                            let Some(actual) = structural_arguments.get(position) else {
                                return false;
                            };
                            let is_borrowed_formal =
                                self.machine.structural_parameters.iter().any(|parameter| {
                                    parameter.place == actual.place
                                        && parameter.access != StructuralAccess::Owned
                                });
                            !is_borrowed_formal
                                && !actual.path.contains(&StructuralPathSegment::Referent)
                                && self.graph.place_types.get(&actual.place).is_some_and(
                                    |root_ty| {
                                        !super::super::external_backing(
                                            &self.module.types.structural_types,
                                            *root_ty,
                                            &actual.path,
                                        )
                                    },
                                )
                        };
                    for packet in inventory.unknown_contents {
                        let path = packet.location.path;
                        let (last, prefix) = path.split_last()?;
                        if *last != DescriptorPathSegment::UnknownContents {
                            return None;
                        }
                        let structural_type = descriptor_location_type(
                            &self.module.types.structural_types,
                            result.structural_type,
                            prefix,
                        )?;
                        // A rigid TypeParameter of the caller is instantiated before
                        // this activation begins, so its concrete lifetimes outlive
                        // the caller's own stack slots. Borrows of caller-local stack
                        // storage cannot appear in that TypeParameter, whereas
                        // references carried inside those locals (IncomingSlot /
                        // IncomingContents) and all BorrowingOpaque debts remain live.
                        let is_type_parameter = self
                            .module
                            .structural_type(structural_type)
                            .is_some_and(|decl| {
                                matches!(decl.shape, StructuralTypeShape::TypeParameter)
                            });
                        let lifetime_dependencies = if is_type_parameter {
                            all_lifetime_dependencies
                                .iter()
                                .filter(|debt| match &debt.origin {
                                    DescriptorStoredOrigin::Parameter { position, .. } => {
                                        !is_caller_local_stack_borrow(*position)
                                    }
                                    _ => true,
                                })
                                .cloned()
                                .collect()
                        } else {
                            all_lifetime_dependencies.clone()
                        };
                        let produced = crate::descriptors::replay::ProducedContents {
                            producer: DescriptorInvocationSite {
                                machine: self.machine.id,
                                owner: call.owner,
                            },
                            path: path.clone(),
                            structural_type,
                            activation_backing: None,
                            lifetime_dependencies,
                        };
                        contents.push(DescriptorResultSlot {
                            path,
                            origins: vec![DescriptorStoredOrigin::ProducedContents(produced)],
                        });
                    }
                }
            }
            self.record_mutable_call_restorations(
                position,
                structural_arguments,
                &public.contract().structural_parameters,
            );
            insert_invocation(&mut self.graph.calls, position, call)
        } else {
            let inputs = match &operation.kind {
                OperationKind::BoundaryCall {
                    arguments,
                    structural_arguments: boundary_arguments,
                    completion_receipts,
                    requirement_obligations,
                    ..
                } => terminal_psi::ModuleInvocationInputs {
                    callee,
                    required_contract: operation.required_contract,
                    arguments: arguments.as_slice(),
                    erased_arguments: &[],
                    erased_proof_arguments: &[],
                    structural_arguments: boundary_arguments.as_slice(),
                    claim_transfers: &[],
                    completion_receipts: completion_receipts.as_slice(),
                    requirement_obligations: requirement_obligations.as_slice(),
                    crash_continuations: &[],
                },
                _ => operation.module_invocation()?,
            };
            if inputs.callee != callee || inputs.structural_arguments != structural_arguments {
                return None;
            }
            let expressions = self.scalar_expressions();
            let scalar_formals = &self.scalar_formals;
            let selector = |value| {
                super::super::entry_selector(expressions.expression(value)?, |id| {
                    scalar_formals.binary_search(&id).is_ok()
                })
            };
            let callee_body = terminal_graph_machine(self.machines, callee)?;
            let call = self.graph.direct_invocation(
                self.tracks_native_addresses,
                self.machine,
                position,
                self.module,
                callee_body,
                self.slot_kind,
                semantic_vocabulary::InvocationSite::Operation(operation.id),
                inputs,
                result,
                selector,
            )?;
            if call.arguments.iter().any(Option::is_none) {
                self.mark_opaque_call_occupancy(step, position, structural_arguments)?;
            }
            self.record_mutable_call_restorations(
                position,
                structural_arguments,
                &callee_body.structural_parameters,
            );
            insert_invocation(&mut self.graph.calls, position, call)
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn adapt_boundary_call(
        &mut self,
        position: DescriptorPosition,
        operation: &Operation,
        boundary: semantic_vocabulary::BoundaryMachineId,
        structural_arguments: &[StructuralArgument],
        result: Option<&terminal_psi::StructuralOperationResult>,
        step: &mut DescriptorFlowStep,
        needs_invocation_summary: &mut bool,
    ) -> Option<()> {
        let mut is_access_view_formation = false;
        if self.slot_kind == DescriptorSlotKind::AccessOrigins
            && let Some(plan) = self
                .module
                .access
                .access_lifecycle_plans
                .iter()
                .find(|plan| {
                    plan.boundary == boundary
                        && plan.operation == terminal_psi::TerminalAccessLifecycleOperation::View
                })
        {
            let crate::AccessResultContract::View { ready, carrier, .. } =
                crate::access_result_contract(self.module, plan).ok()?
            else {
                return None;
            };
            let result = result?;
            let shape = &self.module.structural_type(result.structural_type)?.shape;
            let path = terminal_psi::structural_case_initializer_path(
                shape,
                ready.id,
                0,
                ready.fields.first()?.id,
            )?;
            let destination = self.location(result.place, &path, None)?;
            self.graph.originations.entry(position).or_default().push((
                destination,
                DescriptorCallOrigin::AccessFormation {
                    machine: self.machine.id,
                    operation: operation.id,
                    place: result.place,
                    carrier,
                    projection: Projection::new(&[]),
                },
            ));
            is_access_view_formation = true;
            *needs_invocation_summary = false;
        }
        let preserves_access_token = self.slot_kind == DescriptorSlotKind::AccessOrigins
            && self.module.access.access_view_plans.iter().any(|plan| {
                self.module
                    .access
                    .access_view_plans
                    .iter()
                    .filter(|other| other.carrier == plan.carrier)
                    .count()
                    == 1
                    && crate::access_ram_plan_correspondence(
                        &self.module.types.structural_types,
                        &self.module.access.access_view_plans,
                        plan,
                        plan.schema,
                    )
                    .is_ok()
                    && plan.fields.iter().any(|field| {
                        field.operations.iter().any(|accessor| {
                            accessor.boundary == boundary
                                && matches!(
                                    accessor.kind,
                                    terminal_psi::TerminalAccessorKind::Read
                                        | terminal_psi::TerminalAccessorKind::Write
                                )
                        })
                    })
            });
        let declaration = self.module.boundary_machine(boundary)?;
        let preparation = match declaration.declaration.as_ref().map(|d| &d.execution) {
            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::Prepare
                | language_core::sealed_intrinsics::ActivationOperation::StepFixed
                | language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress
                | language_core::sealed_intrinsics::ActivationOperation::Resume
                | language_core::sealed_intrinsics::ActivationOperation::OpenLease
                | language_core::sealed_intrinsics::ActivationOperation::ResumeLease,
            )) => Some(super::super::prepared_owner::invocation(
                self.module,
                self.machine,
                operation,
                declaration,
                self.slot_kind,
                self.failure_detail,
                step,
            )?),
            _ => None,
        };
        let park = super::super::boundary_calls::checked_park_anchor(
            self.module,
            self.machine,
            operation,
            declaration,
        );
        let write_effect = boundary_call_write_effect(self.module, self.machine, operation);
        if preparation.is_none()
            && park.is_none()
            && !is_access_view_formation
            && !preserves_access_token
            && write_effect == ProviderWriteEffect::Opaque
            && !boundary_call_preserves_descriptor_storage(self.module, self.machine, operation)
        {
            self.mark_opaque_call_occupancy(step, position, structural_arguments)?;
        }
        let mut declarations = self
            .module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|declaration| declaration.id == boundary);
        if let (Some(declaration), None) = (declarations.next(), declarations.next()) {
            if let Some(call) = preparation {
                insert_invocation(&mut self.graph.calls, position, call)?;
            } else if let Some(shape) = park
                && matches!(
                    self.slot_kind,
                    DescriptorSlotKind::BorrowedStorage | DescriptorSlotKind::AccessOrigins
                )
                && result.is_none_or(|r| {
                    plain_owned_shape(self.module.types.structural_types.iter(), r.structural_type)
                })
            {
                // The sealed park reads the stored reference, not the
                // contents it points to. Keep that read at the actual
                // argument path so its owner's field policy still applies.
                let [request, ..] = structural_arguments else {
                    return None;
                };
                let mut anchor = descriptor_location(
                    &self.module.types.structural_types,
                    request.place,
                    *self.graph.place_types.get(&request.place)?,
                    &request.path,
                    None,
                )?;
                anchor.path.push(DescriptorPathSegment::Field(shape.anchor));
                step.inputs.push((
                    Some(anchor.clone()),
                    Some((access_vocabulary::AccessOperation::Read, anchor.into())),
                ));
                // This graph records the operation itself. There is
                // no implementation to call for a second summary.
                *needs_invocation_summary = false;
            } else if self.slot_kind == DescriptorSlotKind::AccessOrigins
                && declaration.declaration.as_ref().is_some_and(|decl| {
                    matches!(
                        decl.execution,
                        terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                            language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                                | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                        )
                    )
                })
            {
                if let Some(result) = result
                    && let Some(terminal_psi::StructuralTypeShape::Reference {
                        referent: carrier,
                        ..
                    }) = self
                        .module
                        .structural_type(result.structural_type)
                        .map(|ty| &ty.shape)
                {
                    self.graph.originations.entry(position).or_default().push((
                        DescriptorLocation::whole(result.place),
                        DescriptorCallOrigin::AccessFormation {
                            machine: self.machine.id,
                            operation: operation.id,
                            place: result.place,
                            carrier: *carrier,
                            projection: Projection::new(&[]),
                        },
                    ));
                }
                // Returning the published payload reference from a SuspensionLease
                // executes no helper body and writes no protected field.
                *needs_invocation_summary = false;
            } else if self.slot_kind != DescriptorSlotKind::AccessOrigins {
                let call = provider_invocation_with_write_effect(
                    operation.id,
                    &self.module.types.structural_types,
                    self.slot_kind,
                    declaration,
                    structural_arguments,
                    result,
                    |place| self.graph.place_types.get(&place).copied(),
                    write_effect,
                )?;
                if matches!(write_effect, ProviderWriteEffect::CheckedProvider(_))
                    && call.arguments.iter().any(Option::is_none)
                {
                    self.mark_opaque_call_occupancy(step, position, structural_arguments)?;
                }
                self.record_mutable_call_restorations(
                    position,
                    structural_arguments,
                    &declaration.structural_parameters,
                );
                if declaration.declaration.as_ref().is_some_and(|decl| {
                    matches!(
                        decl.execution,
                        terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                            language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                                | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                        )
                    )
                }) {
                    step.activation_access = Some((
                        operation.id,
                        crate::descriptor_lifetimes::ActivationAccess::Resume,
                    ));
                }
                insert_invocation(&mut self.graph.calls, position, call)?;
            }
        }
        Some(())
    }

    fn record_mutable_call_restorations(
        &mut self,
        position: DescriptorPosition,
        actuals: &[StructuralArgument],
        formals: &[terminal_psi::StructuralParameterDeclaration],
    ) {
        use super::super::private_parameters::RestoredMutableArgument;
        let types = &self.module.types.structural_types;
        let mut rows = Vec::new();
        for (actual, formal) in actuals.iter().zip(formals) {
            if actual.access != StructuralAccess::MutableBorrow
                || formal.access != StructuralAccess::MutableBorrow
                || (formal.qualifications.is_empty() && formal.projected_qualifications.is_empty())
            {
                continue;
            }
            if actual.path.iter().any(|segment| {
                matches!(
                    segment,
                    StructuralPathSegment::Referent
                        | StructuralPathSegment::AllElements
                        | StructuralPathSegment::FixedRange { .. }
                        | StructuralPathSegment::RepresentationView { .. }
                )
            }) {
                continue;
            }
            let Some(&root_type) = self.graph.place_types.get(&actual.place) else {
                continue;
            };
            let has_runtime_index = actual
                .path
                .iter()
                .any(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }));
            let exact_path = (!has_runtime_index).then(|| actual.path.clone());
            let fixed_array_prefix = match actual.path.split_last() {
                Some((
                    StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. },
                    prefix,
                )) if !prefix.iter().any(|segment| {
                    matches!(segment, StructuralPathSegment::RuntimeIndex { .. })
                }) =>
                {
                    crate::runtime_structural_path_tip(types.iter(), root_type, prefix)
                        .is_some_and(|tip| {
                            matches!(tip.shape, StructuralTypeShape::FixedArray { .. })
                        })
                        .then(|| prefix.to_vec())
                }
                _ => None,
            };
            if exact_path.is_none() && fixed_array_prefix.is_none() {
                continue;
            }
            rows.push(RestoredMutableArgument {
                root: actual.place,
                exact_path,
                fixed_array_prefix,
                qualifications: formal.qualifications.clone(),
                projected_qualifications: formal.projected_qualifications.clone(),
            });
        }
        if !rows.is_empty() {
            self.graph
                .private_storage
                .call_restorations
                .entry(position)
                .or_default()
                .extend(rows);
        }
    }

    fn mark_opaque_call_occupancy(
        &mut self,
        step: &mut DescriptorFlowStep,
        position: DescriptorPosition,
        actuals: &[StructuralArgument],
    ) -> Option<()> {
        let types = &self.module.types.structural_types;
        step.may_escape = true;
        if actuals.iter().any(|actual| {
            self.graph
                .place_types
                .get(&actual.place)
                .is_none_or(|root_type| {
                    self.slot_kind
                        .may_write_indirect_contents(types, *root_type, actual)
                })
        }) {
            self.graph.unresolved_contents_writes.insert(position);
        }
        for actual in actuals
            .iter()
            .filter(|actual| actual.access != StructuralAccess::SharedBorrow)
        {
            step.definitions.extend(self.slot_kind.slots(
                types,
                actual.place,
                *self.graph.place_types.get(&actual.place)?,
            )?);
        }
        Some(())
    }
}

fn selected_effects_machine(
    module: &TerminalModule,
    machine: &TerminalMachine,
    selector_graph: Option<&[DescriptorMachine]>,
    selector: semantic_vocabulary::ValueId,
    interface: u32,
    slot: u32,
) -> Option<semantic_vocabulary::MachineId> {
    #[derive(Clone, PartialEq, Eq)]
    struct SelectedTable(u32);
    let table = crate::unchanged_scalar_identity(selector, |value| {
        let mut definitions = machine.operations().filter(|operation| {
            operation
                .result
                .scalar_ref()
                .is_some_and(|result| result.id == value)
        });
        if let Some(operation) = definitions.next() {
            if definitions.next().is_some() {
                return None;
            }
            if let OperationKind::SelectImplementation { table } = operation.kind {
                return Some(crate::UnchangedScalarOrigin::Known(SelectedTable(table)));
            }
            let selector_machine = selector_graph?.iter().find(|row| row.id == machine.id)?;
            let sources = super::super::unchanged_stored_scalar_sources(
                &module.types.structural_types,
                selector_graph?,
                machine.id,
                value,
                |(block, index)| {
                    let Some(operation) = machine
                        .blocks
                        .iter()
                        .find(|row| row.id == block)
                        .and_then(|block| block.operations.get(index as usize))
                    else {
                        return Vec::new();
                    };
                    super::super::scalar_storage_writes(
                        module,
                        |root| selector_machine.place_types.get(&root).copied(),
                        operation,
                    )
                    .and_then(Result::ok)
                    .unwrap_or_default()
                },
            )?;
            return Some(crate::UnchangedScalarOrigin::Incoming(sources));
        }
        let mut owners = machine.blocks.iter().filter_map(|block| {
            block
                .parameters
                .iter()
                .position(|parameter| parameter.id == value)
                .map(|ordinal| (block.id, ordinal))
        });
        let (owner, ordinal) = owners.next()?;
        if owners.next().is_some() || owner == machine.entry {
            return None;
        }
        let mut incoming = Vec::new();
        for block in &machine.blocks {
            if crate::control_graph::reaches_by_case(block, owner) {
                return None;
            }
            for binding in crate::control_graph::forwarded_bindings(block) {
                if binding.target == owner {
                    incoming.push(*binding.arguments?.get(ordinal)?);
                }
            }
        }
        Some(crate::UnchangedScalarOrigin::Incoming(incoming))
    })?
    .0;
    let target = super::super::selected_stored_effects_row(
        &module.execution.dynamic_dispatch,
        table,
        interface,
        slot,
    )?;
    let signature = module
        .execution
        .dynamic_dispatch
        .interface(interface)?
        .slots
        .get(usize::try_from(slot).ok()?)?;
    let mut bodies = module.machines.iter().filter(|body| body.id == target);
    let body = bodies.next()?;
    if bodies.next().is_some()
        || matches!(&signature.result, BoundaryMachineResult::Scalar(result)
            if result.qualifications != semantic_vocabulary::ScalarQualificationSetId::ZERO)
        || !signature.result.matches_machine_result(&body.result)
        || body.parameters.len() != signature.scalar_parameters.len()
        || !body
            .parameters
            .iter()
            .zip(&signature.scalar_parameters)
            .all(|(actual, expected)| actual.scalar_type == *expected)
        || body.structural_parameters.len() != signature.structural_parameters.len()
        || !body
            .structural_parameters
            .iter()
            .zip(&signature.structural_parameters)
            .all(|(actual, expected)| {
                actual.position == expected.position
                    && actual.structural_type == expected.structural_type
                    && actual.access == expected.access
                    && actual.multiplicity == expected.multiplicity
            })
    {
        return None;
    }
    Some(target)
}
