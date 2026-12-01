use super::*;
use crate::unit_validation::operation_contracts::structural_source_contract;
use optimization_unit::OptimizationNode;
use terminal_psi::TerminalDynamicDispatchCatalog;

impl<'a, F, P> UnitFlowAdapter<'a, F, P>
where
    F: for<'node> Fn(&PsiOptimizationFunction, &'node OptimizationNode) -> Option<Cow<'node, O>>,
    P: Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool,
{
    pub(super) fn bind_address_arguments(
        &self,
        position: (BlockId, u32),
        result: Option<&terminal_psi::StructuralOperationResult>,
        call: &mut kernel::DescriptorInvocation,
        callee: &PsiOptimizationFunction,
        actuals: &[ValueId],
    ) -> Option<()> {
        if callee.parameters.len() != actuals.len() {
            return None;
        }
        self.graph.bind_native_address_arguments(
            call,
            self.types,
            position,
            &callee.structural_parameters,
            result,
            callee
                .parameters
                .iter()
                .map(|formal| formal.value)
                .zip(actuals.iter().copied()),
            |actual| {
                self.scalar_expressions
                    .native_address(self.functions, self.types, actual)
            },
            self.track_native_address_effects,
        )
    }

    pub(super) fn record_escaped_invocation(
        &mut self,
        step: &mut DescriptorFlowStep,
        structural_arguments: &[StructuralArgument],
        position: (BlockId, u32),
    ) -> Option<()> {
        if structural_arguments.iter().any(|actual| {
            self.graph
                .place_types
                .get(&actual.place)
                .is_none_or(|root_type| {
                    self.slot_kind
                        .may_write_indirect_contents(self.types, *root_type, actual)
                })
        }) {
            self.graph.unresolved_contents_writes.insert(position);
        }
        for actual in structural_arguments
            .iter()
            .filter(|actual| actual.access != StructuralAccess::SharedBorrow)
        {
            step.definitions.extend(writable_descriptor_slots(
                self.types,
                &self.graph.place_types,
                actual,
                self.slot_kind,
            )?);
        }
        Some(())
    }

    pub(super) fn adapt_callable_call(
        &mut self,
        position: (BlockId, u32),
        node: &OptimizationNode,
        contract: semantic_vocabulary::CallableContractId,
        structural_arguments: &[StructuralArgument],
        result: Option<&terminal_psi::StructuralOperationResult>,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let declared = terminal_semantics::references::callable_reference_result(
            self.types,
            self.callables.contract(contract)?,
        )
        .ok()?;
        let call = kernel::public_invocation(
            node.operation.psi_operation()?,
            self.types,
            self.slot_kind,
            &declared,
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
                self.types,
                &self.graph.place_types,
                actual,
                self.slot_kind,
            )?);
        }
        if matches!(
            call.target,
            kernel::DescriptorInvocationTarget::Public {
                invalidates_contents: true,
                ..
            }
        ) {
            self.graph.unresolved_contents_writes.insert(position);
            step.may_escape = true;
        }
        kernel::insert_invocation(&mut self.graph.calls, position, call)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn adapt_dynamic_call(
        &mut self,
        position: (BlockId, u32),
        node: &OptimizationNode,
        selector: ValueId,
        interface: u32,
        slot: u32,
        scalar_actuals: &[ValueId],
        structural_arguments: &[StructuralArgument],
        result: Option<&terminal_psi::StructuralOperationResult>,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let effects_machine = selected_effects_machine(
            self.dynamic_dispatch,
            self.functions,
            self.function,
            self.types,
            self.selector_graph,
            self.operation_projection,
            selector,
            interface,
            slot,
        );
        let realizations = kernel::public_realizations(self.dynamic_dispatch, interface, slot)?;
        let slot = self
            .dynamic_dispatch
            .interface(interface)?
            .slots
            .get(usize::try_from(slot).ok()?)?;
        let mut call = kernel::public_invocation(
            node.operation.psi_operation()?,
            self.types,
            self.slot_kind,
            slot,
            realizations.clone(),
            structural_arguments,
            result,
            &self.graph.place_types,
        )?;
        let complete_contents = call.argument_contents.iter().all(Option::is_some);
        let effects_machine = effects_machine.filter(|_| complete_contents);
        if let Some(machine) = effects_machine {
            let callee = self
                .functions
                .iter()
                .copied()
                .find(|body| body.machine == machine)?;
            self.bind_address_arguments(position, result, &mut call, callee, scalar_actuals)?;
        }
        if let kernel::DescriptorInvocationTarget::Public {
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
                    self.types,
                    &self.graph.place_types,
                    actual,
                    self.slot_kind,
                )?);
            }
        }
        if matches!(
            call.target,
            kernel::DescriptorInvocationTarget::Public {
                invalidates_contents: true,
                ..
            }
        ) && !has_stored_effects
        {
            self.graph.unresolved_contents_writes.insert(position);
            step.may_escape = true;
        }
        kernel::insert_invocation(&mut self.graph.calls, position, call)
    }

    pub(super) fn adapt_module_call(
        &mut self,
        position: (BlockId, u32),
        node: &OptimizationNode,
        operation: &O,
        result: Option<&terminal_psi::StructuralOperationResult>,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let invocation = operation.module_invocation()?;
        let scalar_actuals = invocation.arguments;
        let structural_arguments = invocation.structural_arguments;
        let mut matching = self
            .functions
            .iter()
            .filter(|function| function.machine == invocation.callee);
        if let Some(callee) = matching.next().copied() {
            if matching.next().is_some()
                || callee.structural_parameters.len() != structural_arguments.len()
            {
                return None;
            }
            let mut call = machine_invocation_for_signature(
                DescriptorInvocationOwner::Operation(node.operation.psi_operation()?),
                self.types,
                self.slot_kind,
                DescriptorMachineSignature {
                    machine: callee.machine,
                    structural_parameters: &callee.structural_parameters,
                    result: callee.result.structural(),
                },
                structural_arguments,
                result,
                structural_arguments
                    .iter()
                    .map(|actual| self.graph.place_types.get(&actual.place).copied()),
            )?;
            self.bind_address_arguments(position, result, &mut call, callee, scalar_actuals)?;
            call.scalar_arguments = kernel::descriptor_scalar_arguments(
                callee
                    .parameters
                    .iter()
                    .map(|formal| (formal.value, formal.scalar_type)),
                scalar_actuals,
                |value| self.selector(value),
            );
            let exact_arguments = call.arguments.iter().all(Option::is_some);
            kernel::insert_invocation(&mut self.graph.calls, position, call)?;
            if !exact_arguments {
                step.may_escape = true;
                self.record_escaped_invocation(step, structural_arguments, position)?;
            }
        } else {
            let declarations = self.types.iter().map(|ty| (ty.id, ty)).collect();
            let mut closed_storage = BTreeMap::new();
            let closed = result.is_none()
                && invocation.claim_transfers.is_empty()
                && structural_arguments.iter().all(|actual| {
                    actual.access == StructuralAccess::SharedBorrow
                        || self.graph.place_types.get(&actual.place).is_some_and(|ty| {
                            crate::current_ownership::argument_storage_is_closed(
                                &declarations,
                                *ty,
                                &actual.path,
                                actual.access,
                                &mut closed_storage,
                            )
                        })
                });
            step.may_escape |= !closed;
            self.record_escaped_invocation(step, structural_arguments, position)?;
        }
        Some(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn adapt_boundary_call(
        &mut self,
        position: (BlockId, u32),
        node: &OptimizationNode,
        operation: &O,
        boundary: semantic_vocabulary::BoundaryMachineId,
        result: &abstract_operations::AbstractBoundaryResult,
        structural_arguments: &[StructuralArgument],
        completion_receipts: &[terminal_psi::CompletionReceipt],
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        if self.slot_kind == kernel::DescriptorSlotKind::References
            && let abstract_operations::AbstractBoundaryResult::Structural(result) = result
            && let Some(declaration) = self.boundaries.iter().find(|row| row.id == boundary)
        {
            if declaration.declaration.as_ref().is_some_and(|head| {
                head.execution.placement_operation()
                    == Some(terminal_psi::TerminalAccessLifecycleOperation::View)
            }) && let Some((path, carrier)) =
                terminal_semantics::access_view_reference_slot(self.types, result.structural_type)
            {
                self.graph.originations.entry(position).or_default().push((
                    descriptor_location(
                        self.types,
                        result.place,
                        result.structural_type,
                        &path,
                        None,
                    )?,
                    kernel::DescriptorCallOrigin::AccessFormation {
                        machine: self.function.machine,
                        operation: operation.psi_operation()?,
                        place: result.place,
                        carrier,
                        projection: Projection::new(&[]),
                    },
                ));
            } else if declaration.declaration.as_ref().is_some_and(|head| {
                matches!(
                    head.execution,
                    terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                        language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                            | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                    )
                )
            }) && let Some(terminal_psi::StructuralTypeShape::Reference {
                referent: carrier,
                ..
            }) = self
                .types
                .iter()
                .find(|row| row.id == result.structural_type)
                .map(|row| &row.shape)
            {
                self.graph.originations.entry(position).or_default().push((
                    DescriptorLocation::whole(result.place),
                    kernel::DescriptorCallOrigin::AccessFormation {
                        machine: self.function.machine,
                        operation: operation.psi_operation()?,
                        place: result.place,
                        carrier: *carrier,
                        projection: Projection::new(&[]),
                    },
                ));
            }
        }
        let mut declarations = self
            .boundaries
            .iter()
            .filter(|declaration| declaration.id == boundary);
        let preserved = match (declarations.next(), declarations.next()) {
            (Some(declaration), None) => kernel::boundary_completion_preserves_descriptor_storage(
                self.types.iter(),
                declaration,
                match result {
                    abstract_operations::AbstractBoundaryResult::Unit => {
                        kernel::BoundaryCompletionResult::Unit
                    }
                    abstract_operations::AbstractBoundaryResult::Scalar(result) => {
                        kernel::BoundaryCompletionResult::Scalar(result.scalar_type)
                    }
                    abstract_operations::AbstractBoundaryResult::Structural(result) => {
                        kernel::BoundaryCompletionResult::Structural(result.structural_type)
                    }
                },
                !completion_receipts.is_empty(),
                structural_arguments,
                |place| self.graph.place_types.get(&place).copied(),
            ),
            _ => false,
        };
        let is_lease_get = self
            .boundaries
            .iter()
            .find(|row| row.id == boundary)
            .and_then(|decl| decl.declaration.as_ref())
            .is_some_and(|head| {
                matches!(
                    head.execution,
                    terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                        language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                            | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                    )
                )
            });
        let preserved = preserved
            || is_lease_get
            || (self.slot_kind.tracks_references()
                && (self.preserves_boundary)(self.function, node));
        if !preserved {
            step.may_escape = true;
            self.record_escaped_invocation(step, structural_arguments, position)?;
        }
        let mut declarations = self
            .boundaries
            .iter()
            .filter(|declaration| declaration.id == boundary);
        if let (Some(declaration), None) = (declarations.next(), declarations.next())
            && (!declaration.reference_outputs.is_empty()
                || !declaration.result_reference_regions.is_empty())
            && self.slot_kind != kernel::DescriptorSlotKind::AccessOrigins
            && !(self.slot_kind == kernel::DescriptorSlotKind::References
                && declaration.declaration.as_ref().is_some_and(|head| {
                    head.execution.placement_operation()
                        == Some(terminal_psi::TerminalAccessLifecycleOperation::View)
                        || matches!(
                            head.execution,
                            terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                                    | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                            )
                        )
                }))
        {
            kernel::insert_invocation(
                &mut self.graph.calls,
                position,
                kernel::provider_invocation(
                    node.operation.psi_operation()?,
                    self.types,
                    self.slot_kind,
                    declaration,
                    structural_arguments,
                    match result {
                        abstract_operations::AbstractBoundaryResult::Structural(value) => {
                            Some(value)
                        }
                        _ => None,
                    },
                    &self.graph.place_types,
                )?,
            )?;
        }
        Some(())
    }
}

pub(crate) fn element_coordinates_preserved<'a>(
    function: &PsiOptimizationFunction,
    types: impl Iterator<Item = &'a StructuralTypeDeclaration> + Clone,
    source: &StructuralArgument,
    element: StructuralTypeId,
    region: terminal_psi::ElementViewRegion,
) -> bool {
    let Some(root) = structural_source_contract(function, source.place) else {
        return false;
    };
    let path = match source.path.split_last() {
        Some((StructuralPathSegment::FixedRange { .. }, backing)) => {
            if !types.clone().any(|declaration| {
                declaration.id == element
                    && matches!(declaration.shape,
                        StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(integer))
                            if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                                && integer.bits() == Some(8) && !integer.is_address())
            }) {
                return false;
            }
            backing
        }
        _ => source.path.as_slice(),
    };
    let Some(collection) = runtime_structural_path_tip(types.clone(), root.structural_type, path)
    else {
        return false;
    };
    terminal_semantics::collection_view_preserves_coordinates(types, collection.id, element, region)
}

pub(crate) fn scalar_call_guarantees<'function>(
    operation: &O,
    callee: &impl Fn(MachineId) -> Option<&'function PsiOptimizationFunction>,
    scalar_type: &impl Fn(ValueId) -> Option<semantic_vocabulary::ScalarType>,
) -> Option<Vec<semantic_vocabulary::Proposition>> {
    let (identity, arguments, result) = match operation {
        O::Call {
            callee,
            arguments,
            result,
            scalar_type,
            ..
        } => (
            *callee,
            arguments,
            abstract_operations::AbstractResult {
                value: *result,
                scalar_type: *scalar_type,
            },
        ),
        O::CallStructural {
            callee,
            arguments,
            result,
            ..
        } => (callee.machine()?, arguments, result.scalar()?),
        _ => return None,
    };
    let callee = callee(identity)?;
    let contract = callee.verified_contract.as_ref()?;
    let signature = callee.result.scalar()?;
    if arguments.contains(&result.value)
        || signature.scalar_type != result.scalar_type
        || arguments.len() != callee.parameters.len()
        || !contract.erased_scalar_formals.is_empty()
        || !contract.erased_proof_formals.is_empty()
    {
        return None;
    }
    let mut bindings = Vec::new();
    for (formal, actual) in callee.parameters.iter().zip(arguments) {
        if scalar_type(*actual) != Some(formal.scalar_type) {
            return None;
        }
        bindings.push((
            formal.value,
            semantic_vocabulary::ScalarTerm::value(*actual, formal.scalar_type),
        ));
    }
    bindings.push((
        signature.value,
        semantic_vocabulary::ScalarTerm::value(result.value, result.scalar_type),
    ));
    Some(kernel::instantiate_payload_scalar_guarantees(
        contract, &bindings,
    ))
}

#[allow(clippy::too_many_arguments)]
fn selected_effects_machine(
    catalog: &TerminalDynamicDispatchCatalog,
    functions: &[&PsiOptimizationFunction],
    function: &PsiOptimizationFunction,
    types: &[StructuralTypeDeclaration],
    selector_graph: Option<&[DescriptorMachine]>,
    operation: &impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>,
    selector: ValueId,
    interface: u32,
    slot: u32,
) -> Option<MachineId> {
    #[derive(Clone, PartialEq, Eq)]
    struct SelectedTable(u32);
    let table = terminal_semantics::unchanged_scalar_identity(selector, |value| {
        let mut definitions = function.block_nodes().filter(|node| {
            node.definitions
                .iter()
                .any(|definition| definition.value == value)
        });
        if let Some(node) = definitions.next() {
            if definitions.next().is_some() {
                return None;
            }
            let projected = operation(function, node)?;
            if let O::SelectImplementation { table, .. } = projected.as_ref() {
                return Some(terminal_semantics::UnchangedScalarOrigin::Known(
                    SelectedTable(*table),
                ));
            }
            let machines = selector_graph?;
            let machine = kernel::descriptor_machine(machines, function.machine)?;
            let sources = kernel::unchanged_stored_scalar_sources(
                types,
                machines,
                function.machine,
                value,
                |at| {
                    machine
                        .flow
                        .get(&at)
                        .map_or_else(Vec::new, |step| step.scalar_value_stores.clone())
                },
            )?;
            return Some(terminal_semantics::UnchangedScalarOrigin::Incoming(sources));
        }
        let mut owners = function.blocks.iter().filter(|block| {
            block
                .parameters
                .iter()
                .any(|parameter| parameter.value == value)
        });
        let owner = owners.next()?;
        if owners.next().is_some() || owner.id == function.entry {
            return None;
        }
        let incoming = function
            .block_nodes()
            .flat_map(|node| &node.successors)
            .filter(|edge| edge.target == owner.id)
            .map(|edge| edge.binding(value).map(|binding| binding.argument))
            .collect::<Option<Vec<_>>>()?;
        Some(terminal_semantics::UnchangedScalarOrigin::Incoming(
            incoming,
        ))
    })?
    .0;
    let target = kernel::selected_stored_effects_row(catalog, table, interface, slot)?;
    let signature = catalog
        .interface(interface)?
        .slots
        .get(usize::try_from(slot).ok()?)?;
    let mut bodies = functions
        .iter()
        .copied()
        .filter(|body| body.machine == target);
    let body = bodies.next()?;
    let result_matches = match &signature.result {
        terminal_psi::BoundaryMachineResult::Unit => matches!(
            body.result,
            abstract_operations::AbstractFunctionResult::Unit
        ),
        terminal_psi::BoundaryMachineResult::Scalar(expected) => {
            body.result.scalar().is_some_and(|result| {
                expected.qualifications == semantic_vocabulary::ScalarQualificationSetId::ZERO
                    && result.scalar_type == expected.scalar_type
            })
        }
        terminal_psi::BoundaryMachineResult::Structural(_) => body
            .result
            .structural()
            .is_some_and(|result| signature.result.matches_structural_result(result)),
    };
    if bodies.next().is_some()
        || !result_matches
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
