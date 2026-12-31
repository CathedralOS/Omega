// Records per-operation scalar observations, storage uses, payload write
// invalidations, private-home exposure, and owned-value consumption.

use super::*;
use semantic_vocabulary::ScalarTerm;

enum WriteTarget {
    Value,    // Overwrites the descriptor/value slot itself without touching any view's backing.
    Contents, // Overwrites the contents behind an `ElementView` (or fails closed on opaque byte-sequence descriptors).
}

// Owned access also presents unrestricted copies, except that an owned
// reference-containing carrier still transfers its tracked permission custody
// at a call (matching `plain_affine::walk`).
fn consume_call(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    arguments: &[StructuralArgument],
    mut parameters: impl Iterator<
        Item = (
            StructuralAccess,
            StructuralMultiplicity,
            semantic_vocabulary::StructuralTypeId,
        ),
    >,
    mut consume: impl FnMut(&StructuralArgument) -> Option<()>,
) -> Option<()> {
    for argument in arguments {
        let (access, multiplicity, structural_type) = parameters.next()?;
        if argument.access == StructuralAccess::Owned
            && access == StructuralAccess::Owned
            && (multiplicity != StructuralMultiplicity::Unrestricted
                || types.contains_reference(structural_type))
        {
            consume(argument)?;
        }
    }
    parameters.next().is_none().then_some(())
}

// Authority follows the value into its destination, but a consumed
// carrier cannot remain another authorized spelling. Keep these
// definitions alongside the operation's derivations: dataflow reads
// every transported origin from the same pre-operation state.
pub(super) fn record_owned_consumption(
    module: &TerminalModule,
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    place_types: &FlatIdMap<PlaceId, StructuralTypeId>,
    owned_place_retained: &FlatIdMap<PlaceId, bool>,
    operation: &Operation,
    step: &mut DescriptorFlowStep,
) -> Option<()> {
    let mut consume = |argument: &StructuralArgument| {
        let root_type = *place_types.get(&argument.place)?;
        if let Some(consumed) =
            types.descriptor_location(argument.place, root_type, &argument.path, None)
        {
            step.definitions.push(consumed.clone());
            step.consumed.push(consumed);
            return Some(());
        }
        if super::super::invocation::erased_argument_runtime_prefix(
            types,
            root_type,
            &argument.path,
        )
        .is_some()
        {
            // Moving an `[erased]` field (such as `live` or `tail` out of a
            // core-memory wrapper) retires zero runtime bytes and consumes no
            // runtime descriptor locations.
            return Some(());
        }
        // Moving a runtime-indexed element that carries no descriptors,
        // references, or hidden borrowing contents consumes no descriptor
        // locations.
        let tip = crate::runtime_structural_path_tip(types, root_type, &argument.path)?;
        let carries_descriptor = types.any_with_id(tip.id, |ty| {
            ty.shape.is_borrowed_descriptor() || ty.shape.carries_hidden_contents()
        });
        (!carries_descriptor).then_some(())
    };
    let retained = |argument: &StructuralArgument| {
        if argument.access != StructuralAccess::Owned {
            return Some(false);
        }
        owned_place_retained.get(&argument.place).copied()
    };
    if let OperationKind::MoveStructuralValue { source }
    | OperationKind::TransformContent { source, .. } = &operation.kind
    {
        if source.access == StructuralAccess::Owned {
            consume(source)?;
        }
        return Some(());
    }
    if let OperationKind::StoreStructuralField { value, .. } = &operation.kind {
        if retained(value)? {
            consume(value)?;
        }
        return Some(());
    }
    if let OperationKind::EstablishStructuralArray { .. }
    | OperationKind::EstablishRecord { .. }
    | OperationKind::EstablishStructuralCase { .. } = &operation.kind
    {
        for argument in operation.kind.constructor_arguments() {
            if retained(argument)? {
                consume(argument)?;
            }
        }
        return Some(());
    }
    if let OperationKind::Call { .. }
    | OperationKind::CallUnit { .. }
    | OperationKind::CallStructuralScalar { .. }
    | OperationKind::CallStructuralWithScalarArguments { .. }
    | OperationKind::CallStructural { .. }
    | OperationKind::BoundaryCall { .. } = &operation.kind
        && let Some(invocation) = operation.declared_invocation()
    {
        let parameters = module
            .invocation_structural_parameters(invocation.callee, invocation.required_contract)?;
        consume_call(
            types,
            invocation.structural_arguments,
            parameters.iter().map(|parameter| {
                (
                    parameter.access,
                    parameter.multiplicity,
                    parameter.structural_type,
                )
            }),
            &mut consume,
        )?;
    }
    Some(())
}

impl FlowAdapter<'_> {
    pub(super) fn record_scalar_observations(
        &mut self,
        position: DescriptorPosition,
        operation: &Operation,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        if self.scalar_premises
            && super::super::scalar_contracts::has_terminal_postcondition_candidate(
                self.module,
                operation,
                self.machine_slots,
            )
        {
            let expressions = self.scalar_expressions();
            let value_types = self.scalar_value_types();
            if let Some(postconditions) = super::super::scalar_contracts::terminal_postconditions(
                self.module,
                self.zeroed_cases.types(),
                self.machine,
                operation,
                expressions,
                value_types,
                self.machine_slots,
                self.generic_calls.nominal,
            ) {
                if !postconditions.scalar.is_empty() {
                    self.graph
                        .payload_scalar_postconditions
                        .insert(position, postconditions.scalar);
                }
                if !postconditions.stored.is_empty() {
                    self.graph
                        .scalar_payload_writes
                        .extend_key(position, postconditions.stored);
                }
            }
        }
        if let Some(result) = operation.result.scalar_ref() {
            if let OperationKind::IntegerConstant {
                value: semantic_vocabulary::IntegerValue::Unsigned(value),
            } = operation.kind
                && let Ok(index) = u64::try_from(value)
            {
                self.graph.unsigned_index_literals.push((result.id, index));
            }
            if self.scalar_premises {
                self.graph
                    .payload_scalar_definitions
                    .insert(position, ScalarIdList::Single(result.id));
            }
        }
        match &operation.kind {
            OperationKind::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                ..
            } => {
                if let Some(destination) = self.location(*destination, path, None) {
                    step.scalar_value_stores.push((destination.clone(), *value));
                    if self.scalar_premises
                        && let Some(value) = self.scalar_expression(*value)
                    {
                        self.graph
                            .scalar_payload_writes
                            .push(position, (destination, value));
                    }
                }
            }
            OperationKind::StructuralScalarFieldStore {
                destination,
                path,
                field,
                value,
                ..
            } => {
                if let Some(destination) = self.location(*destination, path, Some(*field)) {
                    step.scalar_value_stores.push((destination.clone(), *value));
                    if self.scalar_premises
                        && let Some(value) = self.scalar_expression(*value)
                    {
                        self.graph
                            .scalar_payload_writes
                            .push(position, (destination, value));
                    }
                }
            }
            OperationKind::ScalarStructuralField {
                source,
                path,
                field,
            } => {
                if self.scalar_premises
                    && let Some(result) = operation.result.scalar_ref()
                    && let Some(location) = self
                        .zeroed_cases
                        .types()
                        .canonical_descriptor_location_with_field(
                            *source,
                            *self.graph.place_types.get(source)?,
                            path,
                            Some(*field),
                        )
                {
                    self.graph.scalar_payload_reads.push(
                        position,
                        (location, ScalarTerm::value(result.id, result.scalar_type)),
                    );
                }
            }
            OperationKind::PrimitiveScalarRead { source, path } => {
                if self.scalar_premises
                    && let Some(result) = operation.result.scalar_ref()
                    && let Some(location) = self.location(*source, path, None)
                {
                    self.graph.scalar_payload_reads.push(
                        position,
                        (location, ScalarTerm::value(result.id, result.scalar_type)),
                    );
                }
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
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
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
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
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
            | OperationKind::AtomicFence { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. } => {}
        }
        Some(())
    }

    // A caller may lend one owner for reading while the callee writes
    // through an unrelated view. Keep the owner's inline image private
    // only if none of its actuals can convey a writable alias. In
    // particular, a shared borrow of atomic storage can still write.
    fn read_only_owner_input(&self, operation: &Operation, root: PlaceId, ordinal: usize) -> bool {
        if !self.graph.private_storage.typed_memory
            || !self.graph.private_storage.no_native_write_reach
        {
            return false;
        }
        let types = self.zeroed_cases.types();
        if let Some(result) = operation.result.as_structural()
            && !plain_owned_shape_indexed(types, result.structural_type)
        {
            return false;
        }
        let Some(call) = operation.module_invocation() else {
            return false;
        };
        let Some(callee) = self.callee_machine(call.callee) else {
            return false;
        };
        let Some(&carrier) = self.graph.place_types.get(&root) else {
            return false;
        };
        if call.structural_arguments.iter().any(|other| {
            matches!(
                other.access,
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
            ) && !self
                .graph
                .place_types
                .get(&other.place)
                .and_then(|place_type| {
                    crate::runtime_structural_path_tip(types, *place_type, &other.path)
                })
                .is_some_and(|tip| plain_owned_shape_indexed(types, tip.id))
        }) {
            return false;
        }
        // Direct calls enumerate structural storage uses in argument
        // order. Each occurrence must qualify independently. Observing
        // even one writable use permanently removes the home.
        let Some(argument) = call.structural_arguments.get(ordinal) else {
            return false;
        };
        let Some(formal) = callee.structural_parameters.get(ordinal) else {
            return false;
        };
        argument.place == root
            && argument.path.is_empty()
            && argument.access == StructuralAccess::SharedBorrow
            && formal.access == StructuralAccess::SharedBorrow
            && formal.structural_type == carrier
            && plain_owned_shape_indexed(types, carrier)
            && crate::shared_mutation_indexed(types, carrier, &[]) == crate::SharedMutation::None
    }

    pub(super) fn record_storage_uses(
        &mut self,
        operation: &Operation,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let types = self.zeroed_cases.types();
        // A scalar sibling does not observe the reference leaves
        // beside it. Retain the representation's projected uses;
        // reducing them to roots spuriously extends those loans.
        let mut ordinal = 0usize;
        let call_structural_arguments = (operation.kind.module_invocation().is_some()
            || operation.kind.callable_invocation().is_some()
            || matches!(operation.kind, OperationKind::BoundaryCall { .. }))
        .then(|| operation.kind.structural_arguments());
        let mut uses_ok = true;
        operation.kind.visit_storage_uses_with_arguments(|_| true, |used, access| {
            if !uses_ok {
                return;
            }
            let current_ordinal = ordinal;
            ordinal += 1;
            use terminal_psi::StructuralStorageUse;
            let root = match used {
                StructuralStorageUse::Place(root)
                | StructuralStorageUse::Canonical { root, .. }
                | StructuralStorageUse::ObservedField { root, .. } => root,
                StructuralStorageUse::Projection(projection)
                | StructuralStorageUse::Element {
                    descriptor: projection,
                    ..
                } => projection.root,
                StructuralStorageUse::Type(_) => return,
            };
            let root_type = self.graph.place_types.get(&root).copied();
            let selected = match used {
                StructuralStorageUse::Place(_) => Some(DescriptorLocation::whole(root)),
                StructuralStorageUse::Projection(projection)
                    if projection.path.is_empty() && projection.field.is_none() =>
                {
                    Some(DescriptorLocation::whole(root))
                }
                StructuralStorageUse::Projection(projection) => {
                    root_type.and_then(|root_type| {
                        types
                            .descriptor_location(root, root_type, projection.path, projection.field)
                            .or_else(|| {
                                // No location names the element a runtime index
                                // selects; the containing array covers every
                                // element that index may select.
                                let at = projection.path.iter().position(|segment| {
                                    matches!(segment, StructuralPathSegment::RuntimeIndex { .. })
                                })?;
                                types.descriptor_location(
                                    root,
                                    root_type,
                                    &projection.path[..at],
                                    None,
                                )
                            })
                            .or_else(|| {
                                if projection.field.is_some() {
                                    return None;
                                }
                                let prefix =
                                    super::super::invocation::erased_argument_runtime_prefix(
                                        types,
                                        root_type,
                                        projection.path,
                                    )?;
                                types.descriptor_location(root, root_type, prefix, None)
                            })
                    })
                }
                StructuralStorageUse::Element {
                    descriptor: projection,
                    ..
                } => root_type.and_then(|root_type| {
                    types.descriptor_location(root, root_type, projection.path, projection.field)
                }),
                StructuralStorageUse::Canonical { path, .. } => {
                    let Some(root_type) = root_type else {
                        uses_ok = false;
                        return;
                    };
                    types.canonical_descriptor_location(root, root_type, path)
                }
                StructuralStorageUse::ObservedField { path, field, .. } => {
                    let Some(root_type) = root_type else {
                        uses_ok = false;
                        return;
                    };
                    types.canonical_descriptor_location_with_field(root, root_type, path, Some(field))
                }
                StructuralStorageUse::Type(_) => unreachable!(),
            };
            let exposed = match operation.kind {
                OperationKind::StorageAddress { .. } => None,
                _ => selected.as_ref(),
            };
            self.private_tags.observe(root, exposed);
            if self.local_homes.contains_root(root) {
                // Initializing a local or moving a value out of it gives no
                // other machine an address into that local's inline storage.
                let inline = |path: &[StructuralPathSegment], field| {
                    root_type.is_some_and(|carrier| {
                        types
                            .descriptor_location(root, carrier, path, field)
                            .and_then(|location| {
                                DescriptorContentsQuery::from_location(&location)
                                    .inline_layout_indexed(types, carrier)
                            })
                            .is_some_and(|layout| layout.is_inline())
                    })
                };
                let value_only = match &operation.kind {
                    OperationKind::StoreStructuralField {
                        destination, value, ..
                    } => *destination == root && value.place != root,
                    OperationKind::MoveStructuralValue { source } => {
                        source.place == root && source.access == StructuralAccess::Owned
                    }
                    _ if call_structural_arguments.as_ref().is_some_and(|args| {
                        args.iter()
                            .all(|arg| arg.place != root || arg.access == StructuralAccess::Owned)
                    }) =>
                    {
                        true
                    }
                    // Copying an inline owned leaf (such as an error case)
                    // exports no address into the source or its other cases.
                    OperationKind::StructuralLeafCopy { source, path } => {
                        *source == root
                            && inline(path, None)
                            && operation.result.as_structural().is_some_and(|result| {
                                plain_owned_shape_indexed(types, result.structural_type)
                            })
                    }
                    OperationKind::PrimitiveScalarRead { .. } => true,
                    // An inline scalar store exports no address. Its precise
                    // payload write still invalidates overlapping observations.
                    OperationKind::StructuralScalarFieldStore {
                        destination,
                        path,
                        field,
                        ..
                    } => *destination == root && inline(path, Some(*field)),
                    // A sealed Run slice exposes the allocation's elements. The
                    // caller retains the inline Run descriptor in its own home.
                    OperationKind::BoundaryCall {
                        boundary,
                        structural_arguments,
                        ..
                    } if matches!(structural_arguments.as_slice(), [run] if run.place == root) => {
                        let run = &structural_arguments[0];
                        self.module
                            .boundary_machine(*boundary)
                            .and_then(|row| row.declaration.as_ref())
                            .is_some_and(|decl| {
                                matches!(
                                    decl.execution,
                                    terminal_psi::CheckedBoundaryExecution::AccessView
                                        | terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                                            language_core::sealed_intrinsics::ActivationOperation::LeaseGet
                                                | language_core::sealed_intrinsics::ActivationOperation::LeaseGetMutable
                                        )
                                        | terminal_psi::CheckedBoundaryExecution::CoreResident(
                                            language_core::sealed_intrinsics::CoreResidentOperation::BorrowShared
                                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowMut
                                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowPinnedMut
                                                | language_core::sealed_intrinsics::CoreResidentOperation::PinnedAsRef
                                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSlice
                                                | language_core::sealed_intrinsics::CoreResidentOperation::BorrowSliceMut
                                        )
                                        | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                                        | terminal_psi::CheckedBoundaryExecution::CoreEach(
                                            language_core::sealed_intrinsics::CoreEachOperation::BorrowOne
                                                | language_core::sealed_intrinsics::CoreEachOperation::BorrowOneMut
                                                | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOne
                                                | language_core::sealed_intrinsics::CoreEachOperation::SparseBorrowOneMut
                                        )
                                )
                            })
                            && super::super::boundary_calls::boundary_call_write_effect_for_row_indexed_with_providers(
                                self.module,
                                types,
                                self.unsafe_write_services,
                                self.boundary_providers,
                                self.machine,
                                operation,
                                true,
                                |place| self.graph.place_types.get(&place).copied(),
                            ) == ProviderWriteEffect::None
                            // Resolve the entire projection. A prefix covering a
                            // dynamic element or a view into other storage does
                            // not identify an inline field of this local.
                            && (run.path.is_empty()
                                || inline(&run.path, None)
                                || root_type.is_some_and(|carrier| {
                                    super::super::invocation::erased_argument_runtime_prefix(
                                        types, carrier, &run.path,
                                    )
                                    .is_some_and(|prefix| prefix.is_empty() || inline(prefix, None))
                                }))
                    }
                    _ => false,
                };
                if !value_only && !self.read_only_owner_input(operation, root, current_ordinal) {
                    self.local_homes.observe(root, None);
                }
            }
            let selected_is_precomputed_static = selected.is_some()
                && matches!(
                    used,
                    StructuralStorageUse::Projection(projection)
                        if !projection.path.iter().any(|segment| {
                            matches!(
                                segment,
                                StructuralPathSegment::RuntimeIndex { .. }
                                    | StructuralPathSegment::FixedIndex(_)
                            )
                        })
                );
            let selected = match selected {
                Some(selected) => selected,
                None => {
                    // A scalar access uses its reference to address
                    // storage; it cannot carry a descriptor out of this
                    // operation. Keep observing the root and retain the
                    // exact memory query. Unknown or descriptor-bearing
                    // selections still retain authority conservatively.
                    let primitive = access.is_some()
                        && match used {
                            StructuralStorageUse::Projection(projection) => {
                                root_type.is_some_and(|root_type| {
                                    crate::primitive_operation_projection_type(
                                        types, root_type, projection,
                                    )
                                    .is_some()
                                })
                            }
                            _ => false,
                        };
                    // An indexed structural copy inventories the selected value
                    // below. The address used to read it is a distinct input.
                    if !matches!(operation.kind, OperationKind::StructuralLeafCopy { .. }) {
                        step.may_escape |= !primitive;
                    }
                    DescriptorLocation::whole(root)
                }
            };
            let selected_ref = selected_is_precomputed_static.then_some(&selected);
            let access = access.map(|access| {
                let source = if let Some(precomputed) = selected_ref {
                    let query = DescriptorContentsQuery::from_location(precomputed);
                    let kept = root_type.is_some_and(|root_type| {
                        super::super::contents::storage_use_keeps_query(
                            &operation.kind,
                            &query,
                            query.access_byte_carrier_indexed(types, root_type),
                        )
                    });
                    crate::descriptor_lifetimes::DescriptorFlowSource::from_query(
                        root,
                        kept.then_some(query),
                    )
                } else {
                    descriptor_storage_use_source_indexed(
                        types,
                        root_type,
                        &operation.kind,
                        used,
                        |value| {
                            if self.scalar_premises {
                                self.scalar_expression(value)
                            } else {
                                None
                            }
                        },
                    )
                };
                (access, source)
            });
            step.inputs.push((Some(selected), access));
        });
        if !uses_ok {
            return None;
        }
        Some(())
    }

    fn value_query(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<StructuralFieldId>,
    ) -> Option<DescriptorContentsQuery> {
        super::super::contents::descriptor_contents_query_indexed(
            self.zeroed_cases.types(),
            root,
            *self.graph.place_types.get(&root)?,
            path,
            field,
        )
    }

    fn payload_query(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<StructuralFieldId>,
    ) -> Option<DescriptorContentsQuery> {
        self.write_query(WriteTarget::Contents, root, path, field)
    }

    fn write_query(
        &self,
        target: WriteTarget,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<StructuralFieldId>,
    ) -> Option<DescriptorContentsQuery> {
        let types = self.zeroed_cases.types();
        let root_type = *self.graph.place_types.get(&root)?;
        let mut query = super::super::contents::descriptor_contents_query_indexed(
            types, root, root_type, path, field,
        )?;
        if let Some(index) = path
            .iter()
            .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
        {
            let collection = crate::runtime_structural_path_tip(types, root_type, &path[..index])?;
            if matches!(collection.shape, StructuralTypeShape::FixedArray { .. }) {
                // A later reference/view step names backing
                // outside this array. Preserve that full query
                // rather than turning it into an array write.
                if !query
                    .inline_layout_indexed(types, root_type)
                    .is_some_and(|layout| layout.tail_start <= index)
                {
                    return Some(query);
                }
                // Any element may be written. Keep the array
                // region rather than enumerating its extent;
                // the complete destination was checked above.
                return super::super::contents::descriptor_contents_query_indexed(
                    types,
                    root,
                    root_type,
                    &path[..index],
                    None,
                );
            }
        }
        if matches!(target, WriteTarget::Contents) && field.is_none() {
            let selected = crate::runtime_structural_path_tip(types, root_type, path)?;
            match selected.shape {
                StructuralTypeShape::ElementView { element, .. } => {
                    query
                        .steps
                        .push(DescriptorContentsStep::any_element(element));
                }
                StructuralTypeShape::ByteSequence(_) if types.is_descriptor(selected.id) => {
                    return None;
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => {}
            }
        }
        Some(query)
    }

    pub(super) fn record_payload_invalidations(
        &mut self,
        position: DescriptorPosition,
        operation: &Operation,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let mut payload_writes = Vec::new();
        match &operation.kind {
            OperationKind::DecomposeStructuralValue { subject } => {
                if operation.result != terminal_psi::OperationResult::Unit {
                    return None;
                }
                crate::nominal_cleanup::decomposition_indexed(
                    self.zeroed_cases.types(),
                    self.machine,
                    subject,
                )
                .ok()?;
                // Partitioning ownership does not write the value
                // or any backing reached through its descriptors.
            }
            OperationKind::ActivateTaskRegister { gdt, scratch, .. }
            | OperationKind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                for source in [gdt, scratch] {
                    payload_writes.push(self.payload_query(source.place, &source.path, None));
                }
            }
            OperationKind::GlobalDescriptorTable {
                operation: terminal_psi::GlobalDescriptorTableOperation::Store,
                source,
                ..
            }
            | OperationKind::FxState {
                operation: terminal_psi::FxStateOperation::Save,
                source,
            } => {
                payload_writes.push(self.payload_query(source.place, &source.path, None));
            }
            OperationKind::WriteOnlyPrimitiveStore {
                destination, path, ..
            } => {
                payload_writes.push(self.payload_query(*destination, path, None));
            }
            // A move retires the selected value, including a
            // view descriptor. It does not write the backing the
            // descriptor names. Explicit source projections still
            // retain any actual referent or element selection.
            OperationKind::MoveStructuralValue { source } => {
                let types = self.zeroed_cases.types();
                let is_erased =
                    self.graph
                        .place_types
                        .get(&source.place)
                        .is_some_and(|root_type| {
                            super::super::invocation::erased_argument_runtime_prefix(
                                types,
                                *root_type,
                                &source.path,
                            )
                            .is_some()
                        });
                if !is_erased {
                    payload_writes.push(self.value_query(source.place, &source.path, None));
                }
            }
            OperationKind::MoveStructuralField {
                source,
                path,
                field,
            } => {
                payload_writes.push(self.value_query(*source, path, *field));
            }
            OperationKind::StructuralScalarFieldStore {
                destination,
                path,
                field,
                ..
            } => {
                payload_writes.push(self.payload_query(*destination, path, Some(*field)));
            }
            OperationKind::StructuralByteSequenceFieldByteStore {
                destination,
                path,
                field,
                ..
            }
            | OperationKind::StructuralByteSequenceFieldStore {
                destination,
                path,
                field,
                ..
            } => {
                payload_writes.push(self.payload_query(*destination, path, Some(*field)));
            }
            OperationKind::StructuralByteViewFieldStore {
                destination,
                path,
                field,
                ..
            }
            | OperationKind::StoreStructuralField {
                destination,
                path,
                field,
                ..
            } => {
                // A store replaces the selected value. A destination ending at
                // a view writes the descriptor slot, preserving its backing.
                payload_writes.push(self.write_query(
                    WriteTarget::Value,
                    *destination,
                    path,
                    *field,
                ));
            }
            OperationKind::ByteSequenceWrite { destination, .. } => {
                // `byte_write` names the byte-sequence descriptor slot itself,
                // matching `ByteSequenceStore`, so `writes_incoming_bytes` can
                // trace borrowed slice destinations instead of dropping them in
                // `WriteTarget::Contents`.
                step.byte_write = self.value_query(destination.place, &destination.path, None);
                payload_writes.push(None);
            }
            OperationKind::ByteSequenceStore { destination, .. } => {
                step.byte_write = Some(DescriptorContentsQuery::from_location(
                    &DescriptorLocation::whole(*destination),
                ));
                payload_writes.push(None);
            }
            OperationKind::ElementViewWrite {
                destination,
                index,
                obligation,
                path,
                ..
            } => {
                let mut selected = Vec::with_capacity(destination.path.len() + 1 + path.len());
                selected.extend_from_slice(&destination.path);
                selected.push(StructuralPathSegment::RuntimeIndex {
                    index: *index,
                    obligation: *obligation,
                });
                selected.extend_from_slice(path);
                payload_writes.push(self.payload_query(destination.place, &selected, None));
            }
            terminal_psi::call_structural_argument_variants!(arguments) => {
                let types = self.zeroed_cases.types();
                for argument in arguments {
                    let root_type = *self.graph.place_types.get(&argument.place)?;
                    let (runtime_path, selected) = match crate::runtime_structural_path_tip(
                        types,
                        root_type,
                        &argument.path,
                    ) {
                        Some(tip) => (argument.path.as_slice(), Some(tip)),
                        None => {
                            let prefix = super::super::invocation::erased_argument_runtime_prefix(
                                types,
                                root_type,
                                &argument.path,
                            )
                            .unwrap_or(argument.path.as_slice());
                            (
                                prefix,
                                crate::runtime_structural_path_tip(types, root_type, prefix),
                            )
                        }
                    };
                    let mutation = selected
                        .map(|selected| crate::shared_mutation_indexed(types, selected.id, &[]))
                        .unwrap_or(crate::SharedMutation::Unbounded);
                    if mutation == crate::SharedMutation::Unbounded {
                        payload_writes.push(None);
                    } else if argument.access != StructuralAccess::SharedBorrow
                        || mutation != crate::SharedMutation::None
                    {
                        payload_writes.push(self.payload_query(argument.place, runtime_path, None));
                    }
                }
            }
            OperationKind::AtomicAccess {
                place, path, event, ..
            } if event.modifies_resident() => {
                payload_writes.push(self.payload_query(*place, path, None));
            }
            OperationKind::SelectMachine { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::AtomicFence { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::GlobalDescriptorTable {
                operation: terminal_psi::GlobalDescriptorTableOperation::Load,
                ..
            }
            | OperationKind::FxState {
                operation: terminal_psi::FxStateOperation::Restore,
                ..
            }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishZeroedStructural { .. } => {}
            kind if kind.declared_invocation().is_some() => {}
            kind => {
                let tag = crate::OperationSemanticTag::for_operation(kind);
                let scalar = crate::operation_semantic_row(kind)
                    .ok()?
                    .goal_free_scalar_leaf()
                    .is_some()
                    || crate::ProofBearingScalarSemanticRow::for_tag(tag).is_some();
                let structural =
                    crate::StructuralEffectSemanticRow::for_tag(tag).is_some_and(|row| {
                        row.schema().external_effect()
                            == crate::StructuralEffectExternalEffect::None
                    });
                if !scalar && !structural {
                    // A semantic family not represented by this
                    // storage flow cannot publish an empty frame.
                    payload_writes.push(None);
                }
            }
        }
        if !payload_writes.is_empty() {
            self.graph
                .payload_invalidations
                .insert(position, payload_writes);
        }
        Some(())
    }
}
