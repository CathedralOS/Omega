use super::*;
use crate::descriptors::descriptor_lifetimes::descriptor_location;
use crate::exactly_one::exactly_one;
use semantic_vocabulary::ScalarTerm;

// Owned access also presents unrestricted copies, except that an owned
// reference-containing carrier still transfers its tracked permission custody
// at a call (matching `plain_affine::walk`).
fn consume_call(
    module: &TerminalModule,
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
                || terminal_psi::structural_type_contains_reference_by(
                    |id| module.structural_type(id),
                    structural_type,
                ))
        {
            consume(argument)?;
        }
    }
    parameters.next().is_none().then_some(())
}

// Authority follows the value into its destination, but a consumed
// carrier cannot remain another authorized spelling. Keep these
// definitions alongside the operation's derivations: replay reads
// every transported origin from the same pre-operation state.
pub(super) fn record_owned_consumption(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    step: &mut DescriptorFlowStep,
) -> Option<()> {
    let mut consume = |argument: &StructuralArgument| {
        let root_type = machine.structural_place_type(argument.place)?;
        if let Some(consumed) = descriptor_location(
            &module.types.structural_types,
            argument.place,
            root_type,
            &argument.path,
            None,
        ) {
            step.definitions.push(consumed.clone());
            step.consumed.push(consumed);
            return Some(());
        }
        // Moving a runtime-indexed element that carries no descriptors,
        // references, or hidden borrowing contents consumes no descriptor
        // locations.
        let tip = crate::runtime_structural_path_tip(
            module.types.structural_types.iter(),
            root_type,
            &argument.path,
        )?;
        let types = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let carries_descriptor = types.any_with_id(tip.id, |ty| {
            ty.shape.is_borrowed_descriptor() || ty.shape.carries_hidden_contents()
        });
        (!carries_descriptor).then_some(())
    };
    let retained = |argument: &StructuralArgument| {
        if argument.access != StructuralAccess::Owned {
            return Some(false);
        }
        if let Some(source) = crate::structural_argument_source(machine, argument.place, 0) {
            return Some(source.multiplicity != StructuralMultiplicity::Unrestricted);
        }
        match &exactly_one(machine.structural_places.iter(), |place| {
            place.id == argument.place
        })?
        .kind
        {
            StructuralPlaceKind::TrivialAffineLocal { .. } => Some(true),
            StructuralPlaceKind::ByteSequenceLiteral { .. } => Some(false),
            _ => None,
        }
    };
    match &operation.kind {
        OperationKind::DecomposeStructuralValue { .. } => {
            // Only the nominal disposition ends. Its contained
            // descriptors keep their same storage and derivations.
        }
        OperationKind::MoveStructuralValue { source }
        | OperationKind::TransformContent { source, .. } => {
            if source.access == StructuralAccess::Owned {
                consume(source)?;
            }
        }
        OperationKind::StoreStructuralField { value, .. } => {
            if retained(value)? {
                consume(value)?;
            }
        }
        kind => {
            for argument in kind.constructor_arguments() {
                if retained(argument)? {
                    consume(argument)?;
                }
            }
        }
    }
    if let Some(invocation) = operation.declared_invocation() {
        let parameters = module
            .invocation_structural_parameters(invocation.callee, invocation.required_contract)?;
        consume_call(
            module,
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
    } else if let OperationKind::BoundaryCall {
        boundary,
        structural_arguments,
        ..
    } = &operation.kind
    {
        let parameters = &module.boundary_machine(*boundary)?.structural_parameters;
        consume_call(
            module,
            structural_arguments,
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
        if self.scalar_premises {
            let expressions = self.scalar_expressions();
            let value_types = self.scalar_value_types();
            if let Some(postconditions) = super::super::scalar_contracts::terminal_postconditions(
                self.module,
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
                        .entry(position)
                        .or_default()
                        .extend(postconditions.stored);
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
            self.graph
                .payload_scalar_definitions
                .insert(position, vec![result.id]);
        }
        let scalar_store = match &operation.kind {
            OperationKind::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                ..
            } => Some((*destination, path.as_slice(), None, *value)),
            OperationKind::StructuralScalarFieldStore {
                destination,
                path,
                field,
                value,
                ..
            } => Some((*destination, path.as_slice(), Some(*field), *value)),
            _ => None,
        };
        if let Some((destination, path, field, source)) = scalar_store
            && let Some(destination) = self.location(destination, path, field)
        {
            step.scalar_value_stores.push((destination.clone(), source));
            if self.scalar_premises
                && let Some(value) = self.scalar_expression(source)
            {
                self.graph
                    .scalar_payload_writes
                    .entry(position)
                    .or_default()
                    .push((destination, value));
            }
        }
        if let OperationKind::ScalarStructuralField {
            source,
            path,
            field,
        }
        | OperationKind::BooleanStructuralField {
            source,
            path,
            field,
        } = &operation.kind
        {
            let mut path = path.clone();
            path.push(semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                *field,
            ));
            if let Some(location) =
                crate::descriptors::descriptor_lifetimes::canonical_descriptor_location(
                    &self.module.types.structural_types,
                    *source,
                    *self.graph.place_types.get(source)?,
                    &path,
                )
                && let Some(result) = operation.result.scalar_ref()
            {
                self.graph
                    .scalar_payload_reads
                    .entry(position)
                    .or_default()
                    .push((location, ScalarTerm::value(result.id, result.scalar_type)));
            }
        }
        if let OperationKind::PrimitiveScalarRead { source, path } = &operation.kind
            && let Some(location) = self.location(*source, path, None)
            && let Some(result) = operation.result.scalar_ref()
        {
            self.graph
                .scalar_payload_reads
                .entry(position)
                .or_default()
                .push((location, ScalarTerm::value(result.id, result.scalar_type)));
        }
        Some(())
    }

    pub(super) fn record_storage_uses(
        &mut self,
        operation: &Operation,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        // A scalar sibling does not observe the reference leaves
        // beside it. Retain the representation's projected uses;
        // reducing them to roots spuriously extends those loans.
        for (used, access) in operation.kind.storage_uses() {
            use terminal_psi::StructuralStorageUse;
            let (root, selected) = match used {
                StructuralStorageUse::Place(root) => (root, Some(DescriptorLocation::whole(root))),
                StructuralStorageUse::Projection(projection) => (
                    projection.root,
                    self.location(projection.root, projection.path, projection.field)
                        .or_else(|| {
                            // No location names the element a runtime index
                            // selects; the containing array covers every
                            // element that index may select.
                            let at = projection.path.iter().position(|segment| {
                                matches!(segment, StructuralPathSegment::RuntimeIndex { .. })
                            })?;
                            self.location(projection.root, &projection.path[..at], None)
                        }),
                ),
                StructuralStorageUse::Element {
                    descriptor: projection,
                    ..
                } => (
                    projection.root,
                    self.location(projection.root, projection.path, projection.field),
                ),
                StructuralStorageUse::Canonical { root, path } => (
                    root,
                    crate::descriptor_lifetimes::canonical_descriptor_location(
                        &self.module.types.structural_types,
                        root,
                        *self.graph.place_types.get(&root)?,
                        path,
                    ),
                ),
                StructuralStorageUse::ObservedField { root, path, field } => {
                    let mut selected = path.to_vec();
                    selected.push(semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                        field,
                    ));
                    (
                        root,
                        crate::descriptor_lifetimes::canonical_descriptor_location(
                            &self.module.types.structural_types,
                            root,
                            *self.graph.place_types.get(&root)?,
                            &selected,
                        ),
                    )
                }
                StructuralStorageUse::Type(_) => continue,
            };
            let exposed = match operation.kind {
                OperationKind::StorageAddress { .. } => None,
                _ => selected.as_ref(),
            };
            self.private_tags.observe(root, exposed);
            // Initializing a local or moving a value out of it gives no
            // other machine an address into that local's inline storage.
            let value_only = match &operation.kind {
                OperationKind::StoreStructuralField {
                    destination, value, ..
                } => *destination == root && value.place != root,
                OperationKind::MoveStructuralValue { source } => {
                    source.place == root && source.access == StructuralAccess::Owned
                }
                OperationKind::PrimitiveScalarRead { .. } => true,
                _ => false,
            };
            if !value_only {
                self.local_homes.observe(root, None);
            }
            if let Some(selected) = selected {
                let access = access.map(|access| {
                    (
                        access,
                        descriptor_storage_use_source(
                            &self.module.types.structural_types,
                            self.graph.place_types.get(&root).copied(),
                            &operation.kind,
                            used,
                            |value| self.scalar_expression(value),
                        ),
                    )
                });
                step.inputs.push((Some(selected), access));
            } else {
                // A scalar access uses its reference to address
                // storage; it cannot carry a descriptor out of this
                // operation. Keep observing the root and retain the
                // exact memory query. Unknown or descriptor-bearing
                // selections still retain authority conservatively.
                let primitive = access.is_some()
                    && match used {
                        StructuralStorageUse::Projection(projection) => {
                            crate::primitive_operation_projection_type(
                                self.module.types.structural_types.iter(),
                                *self.graph.place_types.get(&root)?,
                                projection,
                            )
                            .is_some()
                        }
                        _ => false,
                    };
                // An indexed structural copy inventories the selected value
                // below. The address used to read it is a distinct input.
                if !matches!(operation.kind, OperationKind::StructuralLeafCopy { .. }) {
                    step.may_escape |= !primitive;
                }
                let selected = DescriptorLocation::whole(root);
                let access = access.map(|access| {
                    (
                        access,
                        descriptor_storage_use_source(
                            &self.module.types.structural_types,
                            self.graph.place_types.get(&root).copied(),
                            &operation.kind,
                            used,
                            |value| self.scalar_expression(value),
                        ),
                    )
                });
                step.inputs.push((Some(selected), access));
            }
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
        let mut query = self.value_query(root, path, field)?;
        if let Some(index) = path
            .iter()
            .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
        {
            let collection = crate::runtime_structural_path_tip(
                self.zeroed_cases.types(),
                *self.graph.place_types.get(&root)?,
                &path[..index],
            )?;
            if matches!(collection.shape, StructuralTypeShape::FixedArray { .. }) {
                // A later reference/view step names backing
                // outside this array. Preserve that full query
                // rather than turning it into an array write.
                if query
                    .inline_steps(
                        &self.module.types.structural_types,
                        *self.graph.place_types.get(&root)?,
                    )
                    .is_none_or(|inline| inline[index..].contains(&false))
                {
                    return Some(query);
                }
                // Any element may be written. Keep the array
                // region rather than enumerating its extent;
                // the complete destination was checked above.
                return super::super::contents::descriptor_contents_query_indexed(
                    self.zeroed_cases.types(),
                    root,
                    *self.graph.place_types.get(&root)?,
                    &path[..index],
                    None,
                );
            }
        }
        if field.is_none() {
            let selected = crate::runtime_structural_path_tip(
                self.zeroed_cases.types(),
                *self.graph.place_types.get(&root)?,
                path,
            )?;
            match selected.shape {
                StructuralTypeShape::ElementView { element, .. } => {
                    query
                        .steps
                        .push(DescriptorContentsStep::any_element(element));
                }
                StructuralTypeShape::ByteSequence(_)
                    if is_descriptor(self.module.types.structural_types.iter(), selected.id) =>
                {
                    return None;
                }
                _ => {}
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
                crate::nominal_cleanup::decomposition(self.module, self.machine.id, subject)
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
                payload_writes.push(self.value_query(source.place, &source.path, None));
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
                payload_writes.push(self.payload_query(*destination, path, *field));
            }
            OperationKind::ByteSequenceWrite { destination, .. } => {
                step.byte_write = self.payload_query(destination.place, &destination.path, None);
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
                let mut selected = destination.path.clone();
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
                    let selected = crate::runtime_structural_path_tip(
                        types,
                        *self.graph.place_types.get(&argument.place)?,
                        &argument.path,
                    );
                    let mutation = selected
                        .map(|selected| crate::shared_mutation_indexed(types, selected.id, &[]))
                        .unwrap_or(crate::SharedMutation::Unbounded);
                    if mutation == crate::SharedMutation::Unbounded {
                        payload_writes.push(None);
                    } else if argument.access != StructuralAccess::SharedBorrow
                        || mutation != crate::SharedMutation::None
                    {
                        payload_writes.push(self.payload_query(
                            argument.place,
                            &argument.path,
                            None,
                        ));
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
                    || crate::ProofBearingScalarSemanticRow::ALL
                        .iter()
                        .any(|row| row.tag() == tag);
                let structural = crate::StructuralEffectSemanticRow::ALL.iter().any(|row| {
                    row.tag() == tag
                        && row.schema().external_effect()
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
