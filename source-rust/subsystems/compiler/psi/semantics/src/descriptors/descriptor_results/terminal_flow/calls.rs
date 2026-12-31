// Adapts indirect machine calls, direct/requirement calls, and boundary/provider
// calls into `DescriptorInvocation` entries, opaque occupancy fallbacks, and
// mutable-argument restoration records.

use super::*;
use crate::access::access_ram_correspondence::validate_access_ram_plan_correspondence;
use crate::exactly_one::exactly_one;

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
        let contract_id = contract;
        let contract = crate::references::callable_reference_result_indexed(
            self.zeroed_cases.types(),
            self.module.execution.callables.contract(contract_id)?,
        )
        .inspect_err(|detail| *self.failure_detail = Some(*detail))
        .ok()?;
        let mut realizations = Vec::new();
        let mut closed = true;
        for descriptor in &self.module.execution.callables.descriptors {
            if descriptor.contract != contract_id {
                continue;
            }
            if descriptor.machine == self.machine.id || !self.callee_has_body(descriptor.machine) {
                closed = false;
                break;
            }
            if !realizations.contains(&descriptor.machine) {
                realizations.push(descriptor.machine);
            }
        }
        if !closed {
            realizations.clear();
        }
        // A public callable supplies result origins and access ceilings.
        // When the module provides a closed finite roster of realized
        // descriptors for this contract, dataflow joins their summaries instead
        // of retiring every writable argument slot.
        let has_realizations = !realizations.is_empty();
        let call = public_invocation_indexed(
            operation.id,
            self.zeroed_cases.types(),
            self.slot_kind,
            &contract,
            realizations,
            structural_arguments,
            result,
            &self.graph.place_types,
        )?;
        let complete_contents = call.argument_contents.iter().all(Option::is_some);
        let has_stored_effects = complete_contents && has_realizations;
        if !has_stored_effects {
            for actual in structural_arguments
                .iter()
                .filter(|actual| actual.access != StructuralAccess::SharedBorrow)
            {
                step.definitions.extend(writable_descriptor_slots_indexed(
                    self.zeroed_cases.types(),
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
            self.zeroed_cases
                .types()
                .contains_reference(result.structural_type)
        });
        let callee_body = self.callee_machine(callee);
        // A selected call reads its public requirement;
        // a rigid call reaches the bodiless requirement
        // itself. Both read one declared lifetime account,
        // and only a selected body supplies stored effects.
        let public = if returns_reference && operation.required_contract.is_some() {
            crate::public_reference_result_indexed(
                self.module,
                self.zeroed_cases.types(),
                self.machine.id,
                callee,
                operation.required_contract,
            )
            .inspect_err(|detail| *self.failure_detail = Some(*detail))
            .ok()?
        } else {
            let callee_machine = callee_body
                .ok_or("requirement reference call has no callee declaration")
                .inspect_err(|detail| *self.failure_detail = Some(*detail))
                .ok()?;
            if self.callee_has_body(callee) {
                None
            } else {
                crate::requirement_reference_result_for_machine_indexed(
                    self.zeroed_cases.types(),
                    callee_machine,
                )
                .inspect_err(|detail| *self.failure_detail = Some(*detail))
                .ok()?
            }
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
                                && self.slot_kind.borrows_inline_storage_indexed(
                                    self.zeroed_cases.types(),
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
            let mut call = public_invocation_indexed(
                operation.id,
                self.zeroed_cases.types(),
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
                let module = self.module;
                let machine = self.machine;
                let zeroed_cases = self.zeroed_cases;
                let machine_slots = self.machine_slots;
                let address_index = &self.address_index;
                let return_sources = &self.return_sources;
                let address_origin = |actual| {
                    let machine_index = address_index.get_or_init(|| {
                        crate::storage::native_borrows::MachineAddressIndex::new(machine)
                    });
                    let mut return_sources = return_sources.borrow_mut();
                    crate::storage::native_borrows::address_origin_indexed(
                        module,
                        zeroed_cases.types(),
                        machine_slots,
                        machine_index,
                        &mut return_sources,
                        actual,
                    )
                };
                self.graph.bind_terminal_native_addresses(
                    self.tracks_native_addresses,
                    &mut call,
                    self.zeroed_cases.types(),
                    callee_body?,
                    position,
                    arguments,
                    result,
                    address_origin,
                )?;
            }
            call.retain_whole_scalar_result_address(self.module, &public);
            let complete = call.arguments.iter().all(Option::is_some)
                && call.argument_contents.iter().all(Option::is_some);
            if !complete {
                self.mark_opaque_call_occupancy(
                    step,
                    position,
                    structural_arguments,
                    &public.contract().structural_parameters,
                )?;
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
                    let inventory = self.slot_kind.owned_inventory_template_indexed(
                        self.zeroed_cases.types(),
                        result.structural_type,
                    )?;
                    let all_lifetime_dependencies = if inventory.unknown_contents.is_empty() {
                        Vec::new()
                    } else {
                        dataflow::retained_input_debts_indexed(
                            self.zeroed_cases.types(),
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
                                            self.zeroed_cases.types(),
                                            *root_ty,
                                            &actual.path,
                                        )
                                    },
                                )
                        };
                    for (path, _) in &inventory.unknown_contents {
                        let (last, prefix) = path.split_last()?;
                        if *last != DescriptorPathSegment::UnknownContents {
                            return None;
                        }
                        let structural_type = self
                            .zeroed_cases
                            .types()
                            .descriptor_location_type(result.structural_type, prefix)?;
                        // A rigid TypeParameter of the caller is instantiated before
                        // this activation begins, so its concrete lifetimes outlive
                        // the caller's own stack slots. Borrows of caller-local stack
                        // storage cannot appear in that TypeParameter, whereas
                        // references carried inside those locals (IncomingSlot /
                        // IncomingContents) and all BorrowingOpaque debts remain live.
                        let is_type_parameter = self
                            .zeroed_cases
                            .types()
                            .find(structural_type)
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
                                    DescriptorStoredOrigin::Invocation { .. }
                                    | DescriptorStoredOrigin::Provider(_)
                                    | DescriptorStoredOrigin::AccessFormation { .. }
                                    | DescriptorStoredOrigin::NativeAddress { .. }
                                    | DescriptorStoredOrigin::Empty
                                    | DescriptorStoredOrigin::IncomingSlot { .. }
                                    | DescriptorStoredOrigin::IncomingContents { .. }
                                    | DescriptorStoredOrigin::ProducedContents(_)
                                    | DescriptorStoredOrigin::OwnerBacking(_)
                                    | DescriptorStoredOrigin::Literal { .. }
                                    | DescriptorStoredOrigin::Carried { .. } => true,
                                })
                                .cloned()
                                .collect()
                        } else {
                            all_lifetime_dependencies.clone()
                        };
                        let produced = crate::descriptors::dataflow::ProducedContents {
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
                            path: path.clone(),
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
            let scalar_expressions = &self.scalar_expressions;
            let machine = self.machine;
            let scalar_formals = &self.scalar_formals;
            let selector = |value| {
                let expressions = scalar_expressions.get_or_init(|| {
                    super::super::payload_predicates::TerminalScalarExpressions::new(machine)
                });
                super::super::entry_selector(expressions.expression(value)?, |id| {
                    scalar_formals.binary_search(&id).is_ok()
                })
            };
            let callee_body = callee_body?;
            let module = self.module;
            let machine = self.machine;
            let zeroed_cases = self.zeroed_cases;
            let machine_slots = self.machine_slots;
            let address_index = &self.address_index;
            let return_sources = &self.return_sources;
            let address_origin = |actual| {
                let machine_index = address_index.get_or_init(|| {
                    crate::storage::native_borrows::MachineAddressIndex::new(machine)
                });
                let mut return_sources = return_sources.borrow_mut();
                crate::storage::native_borrows::address_origin_indexed(
                    module,
                    zeroed_cases.types(),
                    machine_slots,
                    machine_index,
                    &mut return_sources,
                    actual,
                )
            };
            let call = self.graph.direct_invocation(
                self.tracks_native_addresses,
                position,
                self.zeroed_cases.types(),
                callee_body,
                self.slot_kind,
                semantic_vocabulary::InvocationSite::Operation(operation.id),
                inputs,
                result,
                address_origin,
                selector,
            )?;
            self.graph.capture_indexed_arguments(
                self.zeroed_cases.types(),
                position,
                &call,
                structural_arguments,
                &callee_body.structural_parameters,
            )?;
            // Dataflow (`states.rs`) and invocation flow (`flow_preparation.rs`)
            // apply the callee summary whenever every argument has a contents
            // query, including runtime-indexed borrows like `@mutable view[i]`.
            // Fall back to opaque call occupancy only when an argument lacks a
            // contents query.
            if call.argument_contents.iter().any(Option::is_none) {
                self.mark_opaque_call_occupancy(
                    step,
                    position,
                    structural_arguments,
                    &callee_body.structural_parameters,
                )?;
            }
            self.record_mutable_call_restorations(
                position,
                structural_arguments,
                &callee_body.structural_parameters,
            );
            insert_invocation(&mut self.graph.calls, position, call)
        }
    }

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
                crate::access_result_contract(self.module, plan).ok()?;
            let result = result?;
            let shape = &self
                .zeroed_cases
                .types()
                .find(result.structural_type)?
                .shape;
            let path = terminal_psi::structural_case_initializer_path(
                shape,
                ready.id,
                0,
                ready.fields.first()?.id,
            )?;
            let destination = self.location(result.place, &path, None)?;
            self.graph.originations.push(
                position,
                (
                    destination,
                    DescriptorCallOrigin::AccessFormation {
                        machine: self.machine.id,
                        operation: operation.id,
                        place: result.place,
                        carrier,
                        projection: Projection::new(&[]),
                    },
                ),
            );
            is_access_view_formation = true;
            *needs_invocation_summary = false;
        }
        let preserves_access_token = self.slot_kind == DescriptorSlotKind::AccessOrigins
            && self.module.access.access_view_plans.iter().any(|plan| {
                plan.fields.iter().any(|field| {
                    field
                        .operations
                        .iter()
                        .any(|accessor| accessor.boundary == boundary)
                }) && exactly_one(self.module.access.access_view_plans.iter(), |other| {
                    other.carrier == plan.carrier
                })
                .is_some()
                    && validate_access_ram_plan_correspondence(
                        self.zeroed_cases.types(),
                        &self.module.access.access_view_plans,
                        plan,
                        plan.schema,
                    )
                    .is_ok()
            });
        let declaration = self.module.boundary_machine(boundary)?;
        let preparation = match declaration
            .declaration
            .as_ref()
            .map(|checked_declaration| &checked_declaration.execution)
        {
            Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                language_core::sealed_intrinsics::ActivationOperation::Prepare
                | language_core::sealed_intrinsics::ActivationOperation::StepFixed
                | language_core::sealed_intrinsics::ActivationOperation::StepFixedProgress
                | language_core::sealed_intrinsics::ActivationOperation::StepSplit
                | language_core::sealed_intrinsics::ActivationOperation::StepSplitProgress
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
        let write_effect =
            super::super::boundary_calls::boundary_call_write_effect_for_row_indexed_with_providers(
                self.module,
                self.zeroed_cases.types(),
                self.unsafe_write_services,
                self.boundary_providers,
                self.machine,
                operation,
                self.allow_checked_provider,
                |place| self.graph.place_types.get(&place).copied(),
            );
        if preparation.is_none()
            && park.is_none()
            && !is_access_view_formation
            && !preserves_access_token
            && write_effect == ProviderWriteEffect::Opaque
            && !super::super::boundary_calls::boundary_call_preserves_descriptor_storage_indexed(
                self.module,
                self.zeroed_cases.types(),
                self.machine,
                operation,
                false,
                |place| self.graph.place_types.get(&place).copied(),
            )
        {
            self.mark_opaque_call_occupancy(
                step,
                position,
                structural_arguments,
                &declaration.structural_parameters,
            )?;
            // A provider can keep a caller loan past return only through its
            // result or a reference it writes into an argument. When the
            // declaration names an output for every writable reference slot
            // and no argument reaches a reference through another reference,
            // the stored effects below carry every such loan to its slot, so
            // no loan escapes anywhere else.
            if self.declared_provider_footprint(declaration, result, structural_arguments) {
                step.may_escape = false;
            }
        }
        {
            if let Some(call) = preparation {
                insert_invocation(&mut self.graph.calls, position, call)?;
            } else if let Some(shape) = park
                && matches!(
                    self.slot_kind,
                    DescriptorSlotKind::BorrowedStorage | DescriptorSlotKind::AccessOrigins
                )
                && !result.is_some_and(|result_value| {
                    !plain_owned_shape_indexed(
                        self.zeroed_cases.types(),
                        result_value.structural_type,
                    )
                })
            {
                // The sealed park reads the stored reference, not the
                // contents it points to. Keep that read at the actual
                // argument path so its owner's field policy still applies.
                let [request, ..] = structural_arguments else {
                    return None;
                };
                let mut anchor = self.location(request.place, &request.path, None)?;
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
                        ) | terminal_psi::CheckedBoundaryExecution::CoreResident(
                            language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                                | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice
                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut
                        ) | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                        | terminal_psi::CheckedBoundaryExecution::CoreEach(
                            language_core::sealed_intrinsics::CoreEachOperation::BorrowOne
                                | language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                                | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOne
                                | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut
                        )
                    )
                })
            {
                if let Some(result) = result
                    && let Some(terminal_psi::StructuralTypeShape::Reference {
                        referent: carrier,
                        ..
                    }) = self
                        .zeroed_cases
                        .types()
                        .find(result.structural_type)
                        .map(|ty| &ty.shape)
                {
                    self.graph.originations.push(
                        position,
                        (
                            DescriptorLocation::whole(result.place),
                            DescriptorCallOrigin::AccessFormation {
                                machine: self.machine.id,
                                operation: operation.id,
                                place: result.place,
                                carrier: *carrier,
                                projection: Projection::new(&[]),
                            },
                        ),
                    );
                }
                // Returning the published payload reference from a SuspensionLease
                // executes no helper body and writes no protected field.
                *needs_invocation_summary = false;
            } else if self.slot_kind == DescriptorSlotKind::AccessOrigins
                && declaration
                    .declaration
                    .as_ref()
                    .and_then(|decl| decl.execution.static_interrupt_operation())
                    == Some(language_core::static_interrupts::StaticInterruptOperation::Install)
            {
                if matches!(structural_arguments.len(), 6 | 7)
                    && declaration.structural_parameters.len() == structural_arguments.len()
                {
                    let mut selections = self
                        .module
                        .interfaces
                        .callback_applications
                        .iter()
                        .filter(|row| {
                            row.registrar_machine == self.machine.id
                                && row.registrar == operation.id
                                && row.static_machine_ordinal == 2
                                && !row.entry_admitted
                                && row.boundary.is_none()
                        });
                    if let (Some(selection), None) = (selections.next(), selections.next()) {
                        let mut bodies = self.module.machines.iter().filter(|body| {
                            body.declaration.as_ref().is_some_and(|decl| {
                                decl.same_identity_as(
                                    &self.module.identities,
                                    &selection.body,
                                    &self.module.identities,
                                )
                            })
                        });
                        if let (Some(work_callee), None) = (bodies.next(), bodies.next()) {
                            let work_arguments = &structural_arguments[5..];
                            let work_formals = &declaration.structural_parameters[5..];
                            let valid_signature = work_callee.parameters.is_empty()
                                && work_callee.structural_parameters.len() == work_arguments.len()
                                && work_callee
                                    .structural_parameters
                                    .iter()
                                    .zip(work_formals)
                                    .zip(work_arguments)
                                    .all(|((callee_formal, install_formal), actual)| {
                                        callee_formal.access == install_formal.access
                                            && callee_formal.access == actual.access
                                            && callee_formal.structural_type
                                                == install_formal.structural_type
                                    });
                            if valid_signature {
                                let inputs = terminal_psi::ModuleInvocationInputs {
                                    callee: work_callee.id,
                                    required_contract: None,
                                    arguments: &[],
                                    erased_arguments: &[],
                                    erased_proof_arguments: &[],
                                    structural_arguments: work_arguments,
                                    claim_transfers: &[],
                                    completion_receipts: &[],
                                    requirement_obligations: &[],
                                    crash_continuations: &[],
                                };
                                let scalar_expressions = &self.scalar_expressions;
                                let machine = self.machine;
                                let scalar_formals = &self.scalar_formals;
                                let selector = |value| {
                                    let expressions = scalar_expressions.get_or_init(|| {
                                        super::super::payload_predicates::TerminalScalarExpressions::new(
                                            machine,
                                        )
                                    });
                                    super::super::entry_selector(
                                        expressions.expression(value)?,
                                        |id| scalar_formals.binary_search(&id).is_ok(),
                                    )
                                };
                                let module = self.module;
                                let zeroed_cases = self.zeroed_cases;
                                let machine_slots = self.machine_slots;
                                let address_index = &self.address_index;
                                let return_sources = &self.return_sources;
                                let address_origin = |actual| {
                                    let machine_index = address_index.get_or_init(|| {
                                        crate::storage::native_borrows::MachineAddressIndex::new(
                                            machine,
                                        )
                                    });
                                    let mut return_sources = return_sources.borrow_mut();
                                    crate::storage::native_borrows::address_origin_indexed(
                                        module,
                                        zeroed_cases.types(),
                                        machine_slots,
                                        machine_index,
                                        &mut return_sources,
                                        actual,
                                    )
                                };
                                if let Some(call) = self.graph.direct_invocation(
                                    self.tracks_native_addresses,
                                    position,
                                    self.zeroed_cases.types(),
                                    work_callee,
                                    self.slot_kind,
                                    semantic_vocabulary::InvocationSite::Operation(operation.id),
                                    inputs,
                                    None,
                                    address_origin,
                                    selector,
                                ) {
                                    insert_invocation(&mut self.graph.calls, position, call)?;
                                }
                            }
                        }
                    }
                }
                *needs_invocation_summary = false;
            } else if self.slot_kind != DescriptorSlotKind::AccessOrigins {
                let call = provider_invocation_with_write_effect_indexed(
                    operation.id,
                    self.zeroed_cases.types(),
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
                    self.mark_opaque_call_occupancy(
                        step,
                        position,
                        structural_arguments,
                        &declaration.structural_parameters,
                    )?;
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

    // Only inline paths without indirections or view projections can be
    // restored directly onto caller storage or a fixed-array prefix.
    fn record_mutable_call_restorations(
        &mut self,
        position: DescriptorPosition,
        actuals: &[StructuralArgument],
        formals: &[terminal_psi::StructuralParameterDeclaration],
    ) {
        use super::super::private_parameters::RestoredMutableArgument;
        let types = self.zeroed_cases.types();
        let mut rows = Vec::new();
        for (actual, formal) in actuals.iter().zip(formals) {
            if actual.access != StructuralAccess::MutableBorrow
                || formal.access != StructuralAccess::MutableBorrow
                || (formal.qualifications.is_empty() && formal.projected_qualifications.is_empty())
            {
                continue;
            }
            let mut has_forbidden_segment = false;
            let mut has_runtime_index = false;
            let mut prefix_has_runtime_index = false;
            let last_index = actual.path.len().saturating_sub(1);
            for (segment_index, segment) in actual.path.iter().enumerate() {
                match segment {
                    StructuralPathSegment::Referent
                    | StructuralPathSegment::AllElements
                    | StructuralPathSegment::FixedRange { .. }
                    | StructuralPathSegment::RepresentationView { .. } => {
                        has_forbidden_segment = true;
                        break;
                    }
                    StructuralPathSegment::RuntimeIndex { .. } => {
                        has_runtime_index = true;
                        if segment_index < last_index {
                            prefix_has_runtime_index = true;
                        }
                    }
                    StructuralPathSegment::Case(_)
                    | StructuralPathSegment::Field(_)
                    | StructuralPathSegment::FixedIndex(_) => {}
                }
            }
            if has_forbidden_segment {
                continue;
            }
            let Some(&root_type) = self.graph.place_types.get(&actual.place) else {
                continue;
            };
            let exact_path = (!has_runtime_index).then(|| actual.path.clone());
            let fixed_array_prefix = match actual.path.split_last() {
                Some((
                    StructuralPathSegment::FixedIndex(_)
                    | StructuralPathSegment::RuntimeIndex { .. },
                    prefix,
                )) if !prefix_has_runtime_index => {
                    crate::runtime_structural_path_tip(types, root_type, prefix)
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
                exact_path: exact_path.map(|path| path.into_vec()),
                fixed_array_prefix,
                qualifications: formal.qualifications.to_vec(),
                projected_qualifications: formal.projected_qualifications.to_vec(),
            });
        }
        if !rows.is_empty() {
            self.graph
                .private_storage
                .record_call_restorations(position, rows);
        }
    }

    fn declared_provider_footprint(
        &self,
        declaration: &terminal_psi::BoundaryMachineDeclaration,
        result: Option<&terminal_psi::StructuralOperationResult>,
        actuals: &[StructuralArgument],
    ) -> bool {
        let indexed = self.zeroed_cases.types();
        !declaration.reference_outputs.is_empty()
            // A result holds caller loans only in descriptor slots. When the
            // declared result lifetimes name every such slot, the provider
            // invocation gives each one debts that retain the inputs its
            // group names, so the result carries no loan undeclared.
            && !result.is_some_and(|result| {
                !plain_owned_shape_indexed(indexed, result.structural_type)
                    && !self
                        .slot_kind
                        .slots_indexed(indexed, result.place, result.structural_type)
                        .is_some_and(|slots| {
                            slots.is_empty()
                                || crate::references::boundary_results::boundary_result_slots_indexed(
                                    indexed,
                                    declaration,
                                    self.slot_kind,
                                    result,
                                )
                                .is_ok_and(|declared| declared.len() == slots.len())
                        })
            })
            && super::super::provider_outputs_cover_writable_slots_indexed(indexed, declaration)
            && actuals.iter().all(|actual| {
                let Some(root_type) = self.graph.place_types.get(&actual.place) else {
                    return false;
                };
                // A moved value can stay in provider custody with its loans.
                if actual.access == StructuralAccess::Owned {
                    return crate::runtime_structural_path_tip(indexed, *root_type, &actual.path)
                        .is_some_and(|selected| plain_owned_shape_indexed(indexed, selected.id));
                }
                !self
                    .slot_kind
                    .may_write_indirect_contents_indexed(indexed, *root_type, actual)
            })
    }

    fn mark_opaque_call_occupancy(
        &mut self,
        step: &mut DescriptorFlowStep,
        position: DescriptorPosition,
        actuals: &[StructuralArgument],
        formals: &[terminal_psi::StructuralParameterDeclaration],
    ) -> Option<()> {
        let indexed = self.zeroed_cases.types();
        step.may_escape = true;
        if actuals.iter().any(|actual| {
            !self
                .graph
                .place_types
                .get(&actual.place)
                .is_some_and(|root_type| {
                    !self
                        .slot_kind
                        .may_write_indirect_contents_indexed(indexed, *root_type, actual)
                })
        }) {
            self.graph.unresolved_contents_writes.insert(position);
        }
        for (index, actual) in actuals.iter().enumerate() {
            if actual.access == StructuralAccess::SharedBorrow {
                continue;
            }
            let root_type = *self.graph.place_types.get(&actual.place)?;
            // A borrowed view formal (`@mutable [T]`) or an element borrowed
            // behind a view (`@mutable view[i]`) lends only the elements
            // behind the view, never the caller's view descriptor slot itself
            // (matching `DescriptorSlotKind::writable_inventory_indexed`).
            // Writes to descriptors inside those elements are already recorded
            // by `may_write_indirect_contents_indexed` above.
            if actual.access != StructuralAccess::Owned {
                let is_borrowed_view_shape = |ty: StructuralTypeId| {
                    indexed.find(ty).is_some_and(|decl| {
                        matches!(
                            decl.shape,
                            StructuralTypeShape::ByteSequence(
                                terminal_psi::ByteSequenceCarrier::BorrowedView { access: None }
                                    | terminal_psi::ByteSequenceCarrier::BoundedView {
                                        access: None,
                                        ..
                                    }
                            ) | StructuralTypeShape::ElementView { access: None, .. }
                        )
                    })
                };
                let indexes_behind_view =
                    actual.path.iter().enumerate().any(|(path_index, segment)| {
                        matches!(
                            segment,
                            terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
                                | terminal_psi::StructuralPathSegment::FixedIndex(_)
                        ) && crate::runtime_structural_path_tip(
                            indexed,
                            root_type,
                            &actual.path[..path_index],
                        )
                        .is_some_and(|prefix| {
                            matches!(
                                prefix.shape,
                                StructuralTypeShape::ElementView { .. }
                                    | StructuralTypeShape::ByteSequence(_)
                            )
                        })
                    });
                if indexes_behind_view
                    || (self.slot_kind.tracks_views()
                        && (is_borrowed_view_shape(root_type)
                            || (actual.path.is_empty()
                                && formals.get(index).is_some_and(|formal| {
                                    formal.access == actual.access
                                        && is_borrowed_view_shape(formal.structural_type)
                                }))))
                {
                    continue;
                }
            }
            let slots = self
                .slot_kind
                .slots_indexed(indexed, actual.place, root_type)?;
            // A borrowed argument reaches only storage at or below its own
            // path. When that path has no exact location, such as an
            // element at a runtime index, its longest located prefix still
            // bounds what the callee can write: descriptors above that
            // prefix, like the reference the path is reached through, keep
            // their accounts.
            let reach = (actual.access != StructuralAccess::Owned)
                .then(|| {
                    (0..=actual.path.len()).rev().find_map(|length| {
                        self.location(actual.place, &actual.path[..length], None)
                    })
                })
                .flatten();
            step.definitions.extend(
                slots
                    .into_iter()
                    .filter(|slot| !reach.as_ref().is_some_and(|reach| !reach.contains(slot))),
            );
        }
        Some(())
    }
}
