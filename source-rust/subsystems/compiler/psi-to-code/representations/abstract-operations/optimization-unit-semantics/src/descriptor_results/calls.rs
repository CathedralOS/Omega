// Adapts callable, module, and boundary calls into descriptor-flow invocations and computes scalar call postconditions.

use super::*;
use crate::unit_validation::operation_contracts::structural_source_contract;
use optimization_unit::OptimizationNode;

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
            self.graph.capture_indexed_arguments(
                self.type_index,
                position,
                &call,
                structural_arguments,
                &callee.structural_parameters,
            )?;
            let exact_arguments = call.arguments.iter().all(Option::is_some);
            kernel::insert_invocation(&mut self.graph.calls, position, call)?;
            if !exact_arguments {
                step.may_escape = true;
                self.record_escaped_invocation(step, structural_arguments, position)?;
            }
        } else {
            // The callee is outside this cohort, so we cannot trace its body. We
            // only keep `step.may_escape` false when the call returns no structural
            // result, transfers no claims, and every non-shared structural argument
            // points to loan-free storage.
            struct IndexedTypes<'a>(
                &'a [StructuralTypeDeclaration],
                &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
            );
            impl crate::StructuralTypes for IndexedTypes<'_> {
                fn declaration(&self, id: StructuralTypeId) -> Option<&StructuralTypeDeclaration> {
                    self.1.find(id)
                }
                fn declarations(&self) -> impl Iterator<Item = &StructuralTypeDeclaration> + Clone {
                    self.0.iter()
                }
            }
            let declarations = IndexedTypes(self.types, self.type_index);
            let mut closed_storage = crate::current_ownership::EstablishedLoanFreedom::default();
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
        let declaration = find_boundary_machine_ref(self.boundaries, boundary);
        let is_run_slice = declaration
            .and_then(|row| row.declaration.as_ref())
            .is_some_and(|head| {
                matches!(
                    head.execution,
                    terminal_psi::CheckedBoundaryExecution::RunSlice(_)
                        | terminal_psi::CheckedBoundaryExecution::CoreResident(
                            language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice
                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut
                        )
                )
            });
        // Sealed `Run::as_slice` / `Run::as_mut_slice` views borrow the backing
        // allocation owned by their `Run` argument. Model them as address-erased
        // derivations from the `Run` argument so returned views retain concrete
        // caller-argument origins across machine boundaries.
        if is_run_slice
            && self.slot_kind != kernel::DescriptorSlotKind::AccessOrigins
            && let abstract_operations::AbstractBoundaryResult::Structural(result) = result
            && let [source] = structural_arguments
            && self.slot_kind.is_slot(self.types, result.structural_type)
        {
            let destination = DescriptorLocation::whole(result.place);
            let mut projection = Projection::new(&[]);
            projection.forget_address();
            let root_type = *self.graph.place_types.get(&source.place)?;
            let alternatives =
                terminal_semantics::descriptor_lifetimes::fixed_runtime_index_alternatives(
                    self.types,
                    source.place,
                    root_type,
                    &source.path,
                );
            if let Some(alternatives) = alternatives {
                for alternative in alternatives {
                    step.derivations
                        .push((alternative.clone(), destination.clone()));
                    self.graph.projections.insert(
                        (position, alternative, destination.clone()),
                        projection.clone(),
                    );
                }
            } else if let Some(source_location) = self.location(source.place, &source.path, None) {
                step.derivations
                    .push((source_location.clone(), destination.clone()));
                self.graph
                    .projections
                    .insert((position, source_location, destination), projection);
            } else if let Some(prefix_length) = source
                .path
                .iter()
                .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
                && let Some(source_location) =
                    self.location(source.place, &source.path[..prefix_length], None)
            {
                let mut combined = Projection::new(&source.path[prefix_length..]).at(position);
                combined.forget_address();
                step.derivations
                    .push((source_location.clone(), destination.clone()));
                self.graph
                    .projections
                    .insert((position, source_location, destination), combined);
            } else {
                return None;
            }
        }
        // View placements and activation lease gets originate fresh access-formed
        // references directly from the boundary call rather than forwarding an
        // existing descriptor slot.
        if self.slot_kind == kernel::DescriptorSlotKind::References
            && let abstract_operations::AbstractBoundaryResult::Structural(result) = result
            && let Some(declaration) = declaration
        {
            if declaration.declaration.as_ref().is_some_and(|head| {
                head.execution.placement_operation()
                    == Some(terminal_psi::TerminalAccessLifecycleOperation::View)
            }) && let Some((path, carrier)) =
                terminal_semantics::access_view_reference_slot(self.types, result.structural_type)
            {
                self.graph.originations.entry_or_default(position).push((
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
                self.graph.originations.entry_or_default(position).push((
                    DescriptorLocation::whole(result.place),
                    kernel::DescriptorCallOrigin::AccessFormation {
                        machine: self.function.machine,
                        operation: operation.psi_operation()?,
                        place: result.place,
                        carrier: *carrier,
                        projection: Projection::new(&[]),
                    },
                ));
            } else if declaration.declaration.as_ref().is_some_and(|head| {
                matches!(
                    head.execution,
                    terminal_psi::CheckedBoundaryExecution::CoreResident(
                        language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                            | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                            | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
                    ) | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                    | terminal_psi::CheckedBoundaryExecution::CoreEach(
                        language_core::sealed_intrinsics::CoreEachOperation::BorrowOne
                            | language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                            | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOne
                            | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut
                    )
                )
            }) && matches!(
                self.types
                    .iter()
                    .find(|row| row.id == result.structural_type)
                    .map(|row| &row.shape),
                Some(terminal_psi::StructuralTypeShape::Reference { .. })
            ) {
                self.graph.native_address_borrow(
                    self.types,
                    position,
                    step,
                    operation.psi_operation()?,
                    result,
                    std::iter::empty(),
                    false,
                    Vec::new(),
                    true,
                )?;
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
        let is_core_resident_borrow = self
            .boundaries
            .iter()
            .find(|row| row.id == boundary)
            .and_then(|decl| decl.declaration.as_ref())
            .is_some_and(|head| {
                matches!(
                    head.execution,
                    terminal_psi::CheckedBoundaryExecution::CoreResident(
                        language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                            | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                            | language_core::sealed_intrinsics::CoreResidentOperation::BorrowPinnedMut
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
            });
        let preserved = preserved
            || is_lease_get
            || is_core_resident_borrow
            || is_run_slice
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
        if let (Some(declaration), None) = (declarations.next(), declarations.next()) {
            if let Some(invocation) = kernel::owned_activation_prepare_invocation(
                self.function.machine,
                node.operation.psi_operation()?,
                self.types,
                self.slot_kind,
                declaration,
                structural_arguments,
                match result {
                    abstract_operations::AbstractBoundaryResult::Structural(value) => Some(value),
                    abstract_operations::AbstractBoundaryResult::Unit | abstract_operations::AbstractBoundaryResult::Scalar(_) => None,
                },
                |place| self.graph.place_types.get(&place).copied(),
            ) {
                kernel::insert_invocation(&mut self.graph.calls, position, invocation)?;
            } else if (!declaration.reference_outputs.is_empty()
                || !declaration.result_reference_regions.is_empty())
                && self.slot_kind != kernel::DescriptorSlotKind::AccessOrigins
                && !is_run_slice
                && !(self.slot_kind == kernel::DescriptorSlotKind::References
                    && declaration.declaration.as_ref().is_some_and(|head| {
                        head.execution.placement_operation()
                            == Some(terminal_psi::TerminalAccessLifecycleOperation::View)
                            || matches!(
                                head.execution,
                                terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                    language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                                        | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                                ) | terminal_psi::CheckedBoundaryExecution::CoreResident(
                                    language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                                        | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                                        | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
                                ) | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                                | terminal_psi::CheckedBoundaryExecution::CoreEach(
                                    language_core::sealed_intrinsics::CoreEachOperation::BorrowOne
                                        | language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                                        | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOne
                                        | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut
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
                            abstract_operations::AbstractBoundaryResult::Unit | abstract_operations::AbstractBoundaryResult::Scalar(_) => None,
                        },
                        &self.graph.place_types,
                    )?,
                )?;
            }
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
        O::EstablishActivationClaim { .. }
        | O::ReleaseActivationClaim { .. }
        | O::SplitActivationClaim { .. }
        | O::MergeActivationClaim { .. }
        | O::EstablishNativeCodeLayout { .. }
        | O::MachineAddress { .. }
        | O::ActivateTaskRegister { .. }
        | O::ReloadSegmentDescriptors { .. }
        | O::ReadSegmentSelector { .. }
        | O::ReadTaskRegister { .. }
        | O::GlobalDescriptorTable { .. }
        | O::FxState { .. }
        | O::ObserveStorageLocation { .. }
        | O::EstablishScalarArray { .. }
        | O::EstablishStructuralArray { .. }
        | O::EstablishPrimitiveLocal { .. }
        | O::PrimitiveLocalStore { .. }
        | O::PrimitiveScalarRead { .. }
        | O::StructuralCaseMembership { .. }
        | O::ByteSequenceSubslice { .. }
        | O::ByteSequenceRead { .. }
        | O::ByteSequencePredicate { .. }
        | O::ByteSequenceEqual { .. }
        | O::ByteSequenceWrite { .. }
        | O::StructuralByteSequenceFieldByteStore { .. }
        | O::ByteSequenceStore { .. }
        | O::StructuralByteSequenceFieldStore { .. }
        | O::StructuralByteViewFieldStore { .. }
        | O::StructuralByteSequenceFieldRead { .. }
        | O::StructuralByteSequenceFieldLength { .. }
        | O::ByteSequenceLength { .. }
        | O::EstablishElementView { .. }
        | O::ElementViewLength { .. }
        | O::ElementViewRead { .. }
        | O::ElementViewWrite { .. }
        | O::ElementViewSubslice { .. }
        | O::ElementViewFixedArray { .. }
        | O::WriteOnlyPrimitiveStore { .. }
        | O::StructuralScalarFieldStore { .. }
        | O::MoveStructuralField { .. }
        | O::MoveStructuralValue { .. }
        | O::DecomposeStructuralValue { .. }
        | O::TransformContent { .. }
        | O::PackedIntegerUnary { .. }
        | O::PackedIntegerBinary { .. }
        | O::PackedFloatUnary { .. }
        | O::PackedFloatBinary { .. }
        | O::PackedIntegerTernary { .. }
        | O::PackedFloatTernary { .. }
        | O::StructuralLeafCopy { .. }
        | O::StoreStructuralField { .. }
        | O::AtomicEvent { .. }
        | O::EstablishCase { .. }
        | O::EstablishByteSequenceConcatenation { .. }
        | O::EstablishByteSequenceLiteral { .. }
        | O::EstablishTrivialAffineLocal { .. }
        | O::EstablishZeroedStructural { .. }
        | O::EstablishStructuralLocal { .. }
        | O::EstablishRecord { .. }
        | O::SelectMachine { .. }
        | O::BoundaryCall { .. }
        | O::PortWrite { .. }
        | O::RegisterAccess { .. }
        | O::IntegerConstant { .. }
        | O::IeeeFloatConstant { .. }
        | O::FloatResultPolicy { .. }
        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
        | O::IeeeFloatCompare { .. }
        | O::BooleanConstant { .. }
        | O::StructuralScalarFieldRead { .. }
        | O::BooleanNot { .. }
        | O::BooleanEqual { .. }
        | O::IntegerEqual { .. }
        | O::IntegerLessThan { .. }
        | O::IntegerLessOrEqual { .. }
        | O::IntegerBitwiseNot { .. }
        | O::IntegerBitOp { .. }
        | O::IntegerWiden { .. }
        | O::IntegerExactCast { .. }
        | O::ScalarRepresentationView { .. }
        | O::IntegerBitwiseAnd { .. }
        | O::IntegerBitwiseOr { .. }
        | O::IntegerBitwiseXor { .. }
        | O::IntegerShift { .. }
        | O::IntegerArithmetic { .. }
        | O::TrappingInteger { .. }
        | O::Jump { .. }
        | O::Conditional { .. }
        | O::StructuralCase { .. }
        | O::Return { .. }
        | O::ReturnUnit { .. }
        | O::ReturnStructural { .. }
        | O::EstablishAccessReference { .. }
        | O::BorrowAt { .. }
        | O::UpgradeMutability { .. }
        | O::EstablishReference { .. }
        | O::ReleaseReference { .. }
        | O::EliminateEmpty { .. }
        | O::InvokeNoNormal { .. }
        | O::ExternalCompletion { .. }
        | O::Crash { .. }
        | O::PrivilegeExit { .. } => return None,
    };
    let callee = callee(identity)?;
    let contract = callee.verified_contract.as_ref()?;
    let signature = callee.result.scalar()?;
    // Reject self-aliasing results or contracts with erased formals because we
    // only have concrete scalar actuals to substitute into the postcondition.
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
    kernel::instantiate_payload_scalar_guarantees(contract, &bindings)
}
