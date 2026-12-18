// Adapts individual `OptimizationNode` operations into `DescriptorFlowStep` entries, recording scalar observations, payload invalidations, and structural derivations.

use super::*;
use optimization_unit::OptimizationNode;

impl<'a, F, P> UnitFlowAdapter<'a, F, P>
where
    F: for<'node> Fn(&PsiOptimizationFunction, &'node OptimizationNode) -> Option<Cow<'node, O>>,
    P: Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool,
{
    pub(super) fn adapt_node(
        &mut self,
        block: &optimization_unit::OptimizationBlock,
        index: usize,
        node: &OptimizationNode,
    ) -> Option<()> {
        let position = (block.id, u32::try_from(index).ok()?);
        let selected = (self.operation_projection)(self.function, node)?;
        let operation = selected.as_ref();

        if let Some(guarantees) = scalar_call_guarantees(
            operation,
            &|identity| self.find_function(identity),
            &|value| {
                self.scalar_expressions
                    .expression(value)
                    .map(|term| term.scalar_type())
            },
        ) {
            self.graph
                .payload_scalar_postconditions
                .insert(position, guarantees);
        }

        let result = operation.structural_result().map(|(_, result)| result);
        let mut step = DescriptorFlowStep {
            inputs: crate::unit_validation::function_structure::operation_place_inputs(operation)
                .into_iter()
                .map(|place| (Some(DescriptorLocation::whole(place)), None))
                .collect(),
            ..Default::default()
        };

        self.record_scalar_observations(position, node, operation, &mut step)?;
        if let Some(result) = result {
            self.record_structural_result(position, result, &mut step)?;
        }
        self.record_payload_invalidations(position, operation, &mut step)?;

        match operation {
            O::DecomposeStructuralValue { subject, .. } => {
                if subject.access != StructuralAccess::Owned
                    || subject.path.contains(&StructuralPathSegment::Referent)
                {
                    return None;
                }
                step.replace_value_inputs([self.location(subject.place, &subject.path, None)?]);
            }
            O::ReleaseReference { source, path, .. } => {
                let source = self.location(*source, path, None)?;
                step.inputs = vec![(Some(source.clone()), None)];
                step.definitions.push(source);
            }
            O::ByteSequenceLength { source, .. } | O::ElementViewLength { source, .. } => {
                let query = kernel::descriptor_contents_query(
                    self.types,
                    source.place,
                    *self.graph.place_types.get(&source.place)?,
                    &source.path,
                    None,
                )?;
                step.inputs = vec![(Some(query.observation()), None)];
            }
            O::EstablishByteSequenceLiteral { place, .. } => {
                self.graph.payload_producers.insert(position, place.id);
                let destination = DescriptorLocation::whole(place.id);
                step.definitions.push(destination.clone());
                self.graph.originations.entry_or_default(position).push((
                    destination,
                    kernel::DescriptorCallOrigin::Literal {
                        machine: self.function.machine,
                        place: place.id,
                    },
                ));
            }
            O::EstablishNativeCodeLayout { result, .. } if self.slot_kind.tracks_views() => {
                let destination = kernel::native_code_layout_regions(self.types, result)?;
                step.definitions.push(destination.clone());
                self.graph.originations.entry_or_default(position).push((
                    destination,
                    kernel::DescriptorCallOrigin::Literal {
                        machine: self.function.machine,
                        place: result.place,
                    },
                ));
            }
            O::EstablishZeroedStructural { result, .. } => {
                for slot in self
                    .slot_kind
                    .inventory_indexed(self.type_index, result.place, result.structural_type)?
                    .slots
                {
                    self.graph
                        .originations
                        .entry_or_default(position)
                        .push((slot, kernel::DescriptorCallOrigin::Empty));
                }
            }
            O::EstablishAccessReference {
                psi_operation,
                result,
                correspondence,
                ..
            } if self.slot_kind.tracks_references() => {
                self.graph.originations.entry_or_default(position).push((
                    DescriptorLocation::whole(result.place),
                    kernel::DescriptorCallOrigin::AccessFormation {
                        machine: self.function.machine,
                        operation: *psi_operation,
                        place: result.place,
                        carrier: correspondence.carrier(),
                        projection: Projection::new(&[]),
                    },
                ));
            }
            O::BorrowAt {
                psi_operation,
                result,
                address,
                element_count,
            } if match element_count {
                None => self.slot_kind.tracks_references(),
                Some(_) => self.slot_kind.is_slot(self.types, result.structural_type),
            } =>
            {
                let origin =
                    self.scalar_expressions
                        .native_address(self.functions, self.types, *address);
                if origin.expired {
                    return None;
                }
                self.graph.native_address_borrow(
                    self.types,
                    position,
                    &mut step,
                    *psi_operation,
                    result,
                    origin.observed_sources(),
                    origin.exact,
                    origin.parameters.clone(),
                    origin.opaque,
                )?;
            }
            O::UpgradeMutability { result, source, .. }
                if self.slot_kind != kernel::DescriptorSlotKind::AccessOrigins
                    && self.slot_kind.is_slot(self.types, result.structural_type) =>
            {
                self.graph
                    .mutability_upgrade(self.types, position, &mut step, source, result)?;
            }
            O::EstablishElementView { result, source, .. }
            | O::EstablishReference { result, source, .. } => {
                self.adapt_reference_or_view(position, operation, result, source, &mut step)?;
            }
            abstract_operations::element_view_or_byte_subslice_pattern!(
                result,
                source,
                start,
                end,
                ..
            ) => {
                let query = kernel::descriptor_contents_query(
                    self.types,
                    source.place,
                    *self.graph.place_types.get(&source.place)?,
                    &source.path,
                    None,
                )?;
                let source = query.observation();
                step.inputs = vec![(Some(source.clone()), None)];
                let destination = DescriptorLocation::whole(result.place);
                step.derivations.push((source.clone(), destination.clone()));
                self.graph
                    .contents_queries
                    .insert((position, source.clone(), destination.clone()), query);
                self.graph.projections.insert(
                    (position, source, destination),
                    Projection::window(*start, *end, position),
                );
            }
            O::StructuralLeafCopy { .. }
            | O::MoveStructuralValue { .. }
            | O::TransformContent { .. } => {
                self.adapt_structural_transport(position, node, &mut step)?;
            }
            abstract_operations::byte_len_or_field_read_pattern!(source, path, field, ..) => {
                if let Some(source) = self.location(*source, path, Some(*field)) {
                    step.inputs = vec![(Some(source), None)];
                } else {
                    step.may_escape = true;
                }
            }
            O::MoveStructuralField {
                source,
                path,
                field,
                ..
            } => {
                let result = result?;
                let scalar_expressions = &self.scalar_expressions;
                let selector = |value| {
                    kernel::entry_selector(scalar_expressions.expression(value)?, |id| {
                        scalar_expressions.is_formal(id)
                    })
                };
                self.graph.contents_transfers.insert(
                    position,
                    kernel::descriptor_contents_transfers(
                        self.types,
                        self.slot_kind,
                        kernel::DescriptorContentsOperand {
                            root: source.place(),
                            root_type: *self.graph.place_types.get(&source.place())?,
                            path,
                            field: *field,
                        },
                        kernel::DescriptorContentsOperand {
                            root: result.place,
                            root_type: result.structural_type,
                            path: &[],
                            field: None,
                        },
                        result.structural_type,
                        true,
                        selector,
                    )?,
                );
                if let Some(source) = self.location(source.place(), path, *field) {
                    let destination = DescriptorLocation::whole(result.place);
                    step.inputs = vec![(Some(source.clone()), None)];
                    step.definitions.push(source.clone());
                    step.derivations.push((source, destination));
                } else {
                    step.may_escape = true;
                }
            }
            O::StoreStructuralField {
                destination,
                path,
                field,
                value,
                ..
            } => {
                self.adapt_store_structural_field(
                    position,
                    destination.place(),
                    path,
                    *field,
                    value,
                    &mut step,
                )?;
            }
            O::StructuralByteViewFieldStore {
                destination,
                path,
                field,
                source,
                ..
            } => {
                let root_type = *self.graph.place_types.get(destination)?;
                let scalar_expressions = &self.scalar_expressions;
                let selector = |value| {
                    kernel::entry_selector(scalar_expressions.expression(value)?, |id| {
                        scalar_expressions.is_formal(id)
                    })
                };
                kernel::descriptor_leaf_store(
                    kernel::DescriptorStoreFlow {
                        position,
                        transfers: &mut self.graph.contents_transfers,
                        unresolved: &mut self.graph.unresolved_contents_writes,
                    },
                    &mut step,
                    self.types,
                    self.slot_kind,
                    kernel::DescriptorContentsOperand {
                        root: *destination,
                        root_type,
                        path,
                        field: *field,
                    },
                    *source,
                    selector,
                )?;
            }
            O::EstablishPrimitiveLocal { result, value, .. } => {
                let destination = self.location(result.place, &[], None)?;
                self.record_scalar(position, &mut step, destination, value.value);
            }
            O::PrimitiveLocalStore {
                destination, value, ..
            } => {
                let target = self.location(*destination, &[], None)?;
                self.record_scalar(position, &mut step, target, value.value);
            }
            O::EstablishScalarArray {
                result, elements, ..
            } => {
                for (ordinal, value) in elements.iter().enumerate() {
                    let path = terminal_semantics::scalar_array_leaf_path(
                        self.types.iter(),
                        result.structural_type,
                        u64::try_from(ordinal).ok()?,
                    )?;
                    let destination = self.location(result.place, &path, None)?;
                    self.record_scalar(position, &mut step, destination, *value);
                }
            }
            // An owned element sequence keeps its roster in read-only image storage,
            // like a byte literal, so its descriptor originates at this construction.
            // Target lowering refuses any construction whose roster has no constant
            // pool bytes, so no other backing reaches native code under this origin.
            O::EstablishStructuralArray { result, .. }
                if self
                    .type_index
                    .find(result.structural_type)
                    .is_some_and(|row| {
                        matches!(
                            row.shape,
                            StructuralTypeShape::ElementView { access: None, .. }
                        )
                    }) =>
            {
                let destination = DescriptorLocation::whole(result.place);
                step.definitions.push(destination.clone());
                self.graph.originations.entry_or_default(position).push((
                    destination,
                    kernel::DescriptorCallOrigin::Literal {
                        machine: self.function.machine,
                        place: result.place,
                    },
                ));
            }
            O::EstablishStructuralArray {
                result, elements, ..
            } => {
                for (index, argument) in elements.iter().enumerate() {
                    let destination = self.location(
                        result.place,
                        &[StructuralPathSegment::FixedIndex(index as u64)],
                        None,
                    )?;
                    if let Some(source) = self.location(argument.place, &argument.path, None) {
                        step.derivations.push((source, destination));
                    } else {
                        step.may_escape = true;
                    }
                }
            }
            abstract_operations::establish_record_or_case_pattern!(result, fields, ..) => {
                self.adapt_record_or_case(position, operation, result, fields, &mut step)?;
            }
            O::CallStructural {
                callee: abstract_operations::AbstractCallTarget::Callable { contract, .. },
                structural_arguments,
                ..
            } => {
                self.adapt_callable_call(
                    position,
                    node,
                    *contract,
                    structural_arguments,
                    result,
                    &mut step,
                )?;
            }
            O::CallStructural { .. } | O::Call { .. }
                if self.track_native_address_effects
                    || matches!(operation, O::CallStructural { .. }) =>
            {
                self.adapt_module_call(position, node, operation, result, &mut step)?;
            }
            O::BoundaryCall {
                boundary,
                result,
                structural_arguments,
                completion_receipts,
                ..
            } => {
                self.adapt_boundary_call(
                    position,
                    node,
                    operation,
                    *boundary,
                    result,
                    structural_arguments,
                    completion_receipts,
                    &mut step,
                )?;
            }
            O::InvokeNoNormal {
                structural_arguments,
                ..
            } => {
                step.inputs.clear();
                for argument in structural_arguments {
                    step.inputs.push((
                        Some(
                            self.location(argument.place, &argument.path, None)
                                .unwrap_or_else(|| DescriptorLocation::whole(argument.place)),
                        ),
                        None,
                    ));
                }
                step.may_escape = true;
            }
            O::ReturnStructural { source, .. } => {
                if let Some(returns) = &mut self.graph.returns {
                    if self.graph.place_types.get(source)
                        != Some(&self.function.result.structural()?.structural_type)
                    {
                        return None;
                    }
                    returns.push((position, DescriptorLocation::whole(*source)));
                }
                self.graph.normal_exits.push(position);
                step.may_escape = true;
            }
            abstract_operations::return_or_return_unit_pattern!() => {
                self.graph.normal_exits.push(position);
            }
            _ => {}
        }

        if matches!(
            operation,
            O::Call { .. }
                | O::CallStructural { .. }
                | O::BoundaryCall { .. }
                | O::InvokeNoNormal { .. }
        ) && !self.graph.calls.contains_key(&position)
        {
            self.graph.calls.insert(position, None);
        }
        if let O::EstablishZeroedStructural { result, .. } = operation {
            self.graph.case_constructors.insert(
                position,
                kernel::zeroed_case_predicates(self.types, result.place, result.structural_type),
            );
        }
        if let O::EstablishCase {
            result,
            result_case,
            ..
        } = operation
        {
            self.graph.case_constructors.insert(
                position,
                vec![kernel::DescriptorCasePredicate {
                    subject: DescriptorLocation::whole(result.place).into(),
                    case: *result_case,
                }],
            );
        }
        if let O::StructuralCase {
            source,
            path,
            cases,
            ..
        } = operation
        {
            self.record_case_successors(position, node, *source, path, cases)?;
        }
        // Capturing a descriptor's slot forms a child loan; it does not
        // transport the permission already stored in that slot.
        if !matches!(
            operation,
            O::EstablishAccessReference { .. }
                | O::EstablishElementView { .. }
                | O::EstablishReference { .. }
                | O::BorrowAt { .. }
                | O::UpgradeMutability { .. }
        ) {
            step.authority_derivations = step.derivations.clone();
        }
        self.adapt_cleanup_rosters(position, node, operation, &mut step)?;
        if self.graph.normal_exits.contains(&position) {
            self.record_normal_exit_handbacks(&mut step)?;
        }
        self.adapt_successors(block, index, position, node, operation, &mut step)?;
        if let O::Conditional { condition, .. } = operation
            && let Some(term) = self.scalar_expressions.expression(*condition)
        {
            self.graph.payload_edge_predicates.insert(
                position,
                [true, false]
                    .into_iter()
                    .map(|polarity| {
                        Some(semantic_vocabulary::Proposition::Equal(
                            semantic_vocabulary::ScalarTerm::Boolean(polarity),
                            term.clone(),
                        ))
                    })
                    .collect(),
            );
        }
        if self.graph.flow.insert(position, step).is_some() {
            return None;
        }
        Some(())
    }

    // A saved callback retains its machine even when it has no scalar
    // expression. Record every stored value at its exact location.
    fn record_scalar(
        &mut self,
        position: (BlockId, u32),
        step: &mut DescriptorFlowStep,
        destination: DescriptorLocation,
        source: ValueId,
    ) {
        step.scalar_value_stores.push((destination.clone(), source));
        if let Some(value) = self.scalar_expressions.expression(source) {
            self.graph
                .scalar_payload_writes
                .entry_or_default(position)
                .push((destination, value));
        }
    }

    fn record_scalar_observations(
        &mut self,
        position: (BlockId, u32),
        node: &OptimizationNode,
        operation: &O,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        if let O::IntegerConstant {
            result,
            value: semantic_vocabulary::IntegerValue::Unsigned(value),
            ..
        } = operation
            && let Ok(index) = u64::try_from(*value)
        {
            self.graph.unsigned_index_literals.push((*result, index));
        }
        if !node.definitions.is_empty() {
            self.graph.payload_scalar_definitions.insert(
                position,
                node.definitions.iter().map(|value| value.value).collect(),
            );
        }
        if let O::PrimitiveScalarRead {
            source,
            path,
            result,
            ..
        } = operation
            && let Some(location) = self.location(*source, path, None)
        {
            self.graph
                .scalar_payload_reads
                .entry_or_default(position)
                .push((
                    location,
                    semantic_vocabulary::ScalarTerm::value(result.value, result.scalar_type),
                ));
        }
        if let O::StructuralScalarFieldRead {
            source,
            path,
            field,
            result,
            ..
        } = operation
        {
            let mut path = path.clone();
            path.push(semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                *field,
            ));
            if let Some(location) = canonical_descriptor_location(
                self.types,
                *source,
                *self.graph.place_types.get(source)?,
                &path,
            ) {
                self.graph
                    .scalar_payload_reads
                    .entry_or_default(position)
                    .push((
                        location,
                        semantic_vocabulary::ScalarTerm::value(result.value, result.scalar_type),
                    ));
            }
        }
        let field_store = match operation {
            O::StructuralScalarFieldStore {
                destination,
                path,
                field,
                value,
                ..
            } => Some((destination.place(), path, Some(*field), value.value)),
            O::WriteOnlyPrimitiveStore {
                destination,
                path,
                value,
                ..
            } => Some((destination.place(), path, None, value.value)),
            _ => None,
        };
        if let Some((root, path, field, value)) = field_store
            && let Some(destination) = self.location(root, path, field)
        {
            self.record_scalar(position, step, destination, value);
        }
        Some(())
    }

    fn record_structural_result(
        &mut self,
        position: (BlockId, u32),
        result: &terminal_psi::StructuralOperationResult,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        self.graph.payload_producers.insert(position, result.place);
        let index = self
            .graph
            .places
            .binary_search_by_key(&result.place, |row| row.place)
            .ok()?;
        if self.graph.places[index]
            .producer
            .replace(position)
            .is_some()
        {
            return None;
        }
        let destination = DescriptorLocation::whole(result.place);
        step.definitions.push(destination.clone());
        if !kernel::is_descriptor(self.types.iter(), result.structural_type)
            && !self.slot_kind.is_slot(self.types, result.structural_type)
        {
            self.graph.originations.entry_or_default(position).push((
                destination,
                kernel::DescriptorCallOrigin::Argument {
                    source: result.place,
                    projection: Projection::new(&[]),
                },
            ));
        }
        Some(())
    }

    fn payload_query(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<semantic_vocabulary::StructuralFieldId>,
    ) -> Option<kernel::DescriptorContentsQuery> {
        let mut query = kernel::descriptor_contents_query(
            self.types,
            root,
            *self.graph.place_types.get(&root)?,
            path,
            field,
        )?;
        if field.is_none() {
            let selected = runtime_structural_path_tip(
                self.types.iter(),
                *self.graph.place_types.get(&root)?,
                path,
            )?;
            // Writing through an element view can mutate any element behind the
            // view, whereas writing to a descriptor-backed byte sequence has no
            // narrower cell query and must fail closed to a full invalidation.
            match selected.shape {
                StructuralTypeShape::ElementView { element, .. } => {
                    query
                        .steps
                        .push(kernel::DescriptorContentsStep::any_element(element));
                }
                StructuralTypeShape::ByteSequence(_)
                    if kernel::is_descriptor(self.types.iter(), selected.id) =>
                {
                    return None;
                }
                _ => {}
            }
        }
        Some(query)
    }

    fn record_payload_invalidations(
        &mut self,
        position: (BlockId, u32),
        operation: &O,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let mut payload_writes = Vec::new();
        match operation {
            O::WriteOnlyPrimitiveStore {
                destination, path, ..
            } => {
                payload_writes.push(self.payload_query(destination.place(), path, None));
            }
            O::StructuralScalarFieldStore {
                destination,
                path,
                field,
                ..
            } => {
                payload_writes.push(self.payload_query(destination.place(), path, Some(*field)));
            }
            O::StructuralByteSequenceFieldByteStore {
                destination,
                path,
                field,
                ..
            }
            | O::StructuralByteSequenceFieldStore {
                destination,
                path,
                field,
                ..
            } => {
                payload_writes.push(self.payload_query(*destination, path, Some(*field)));
            }
            O::StructuralByteViewFieldStore {
                destination,
                path,
                field,
                ..
            } => {
                payload_writes.push(self.payload_query(*destination, path, *field));
            }
            O::ByteSequenceWrite { destination, .. } => {
                step.byte_write = self.payload_query(destination.place, &destination.path, None);
                payload_writes.push(None);
            }
            O::ByteSequenceStore { destination, .. } => {
                step.byte_write = Some(kernel::DescriptorContentsQuery::from_location(
                    &DescriptorLocation::whole(*destination),
                ));
                payload_writes.push(None);
            }
            O::ElementViewWrite {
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
            O::CallStructural {
                structural_arguments: arguments,
                ..
            }
            | O::BoundaryCall {
                structural_arguments: arguments,
                ..
            } => {
                for argument in arguments {
                    let selected = runtime_structural_path_tip(
                        self.types.iter(),
                        *self.graph.place_types.get(&argument.place)?,
                        &argument.path,
                    );
                    let mutation = selected
                        .map(|selected| {
                            terminal_semantics::shared_mutation_indexed(
                                self.type_index,
                                selected.id,
                                &[],
                            )
                        })
                        .unwrap_or(terminal_semantics::SharedMutation::Unbounded);
                    if mutation == terminal_semantics::SharedMutation::Unbounded {
                        payload_writes.push(None);
                    } else if argument.access != StructuralAccess::SharedBorrow
                        || mutation != terminal_semantics::SharedMutation::None
                    {
                        payload_writes.push(self.payload_query(
                            argument.place,
                            &argument.path,
                            None,
                        ));
                    }
                }
            }
            O::AtomicEvent { event, .. } => {
                if let Some(location) = event.location() {
                    payload_writes.push(self.payload_query(location.root, &location.path, None));
                }
            }
            _ => {}
        }
        if !payload_writes.is_empty() {
            self.graph
                .payload_invalidations
                .insert(position, payload_writes);
        }
        Some(())
    }

    fn adapt_reference_or_view(
        &mut self,
        position: (BlockId, u32),
        operation: &O,
        result: &terminal_psi::StructuralOperationResult,
        source: &StructuralArgument,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let destination = DescriptorLocation::whole(result.place);
        let (path, mut projection) = match source.path.split_last() {
            Some((range @ StructuralPathSegment::FixedRange { .. }, path))
                if matches!(operation, O::EstablishElementView { .. }) =>
            {
                (path, Some(Projection::new(std::slice::from_ref(range))))
            }
            _ => (source.path.as_slice(), None),
        };
        if let O::EstablishElementView {
            element, region, ..
        } = operation
            && !element_coordinates_preserved(
                self.function,
                self.types.iter(),
                source,
                *element,
                *region,
            )
        {
            projection
                .get_or_insert_with(|| Projection::new(&[]))
                .forget_address();
        }
        let alternatives =
            terminal_semantics::descriptor_lifetimes::fixed_runtime_index_alternatives(
                self.types,
                source.place,
                *self.graph.place_types.get(&source.place)?,
                path,
            );
        if let Some(alternatives) = alternatives {
            for alternative in alternatives {
                step.derivations.push((alternative, destination.clone()));
            }
        } else if let Some(source_location) = self.location(source.place, path, None) {
            step.derivations
                .push((source_location.clone(), destination.clone()));
            let captures_storage = match operation {
                O::EstablishReference { .. } => true,
                O::EstablishElementView { element, .. } => {
                    terminal_semantics::runtime_structural_path_tip(
                        self.types.iter(),
                        *self.graph.place_types.get(&source.place)?,
                        path,
                    )
                    .and_then(|collection| {
                        terminal_semantics::collection_backing(
                            self.types.iter(),
                            collection.id,
                            *element,
                        )
                    })
                    .is_some_and(|backing| {
                        matches!(
                            backing.storage,
                            terminal_semantics::CollectionStorage::Inline
                        )
                    })
                }
                _ => false,
            };
            if self.slot_kind.tracks_references() && captures_storage {
                self.graph.storage_derivations.insert((
                    position,
                    source_location.clone(),
                    destination.clone(),
                ));
            }
            if let Some(projection) = projection {
                self.graph
                    .projections
                    .insert((position, source_location, destination.clone()), projection);
            }
        } else if let Some(prefix_length) = path
            .iter()
            .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
            && matches!(operation, O::EstablishReference { .. })
            && let Some(source_location) = self.location(source.place, &path[..prefix_length], None)
        {
            let suffix = Projection::new(&path[prefix_length..]).at(position);
            let combined = match projection {
                Some(prefix) => prefix.then(&suffix),
                None => suffix,
            };
            step.derivations
                .push((source_location.clone(), destination.clone()));
            self.graph
                .projections
                .insert((position, source_location, destination.clone()), combined);
        } else {
            step.may_escape = true;
        }
        // `record_structural_result` seeds a fresh `Argument` origination for
        // non-descriptor results; drop it once this reference or view derives
        // directly from `source`.
        if let Some(origins) = self.graph.originations.get_mut(&position) {
            origins.retain(|(location, _)| location != &destination);
        }
        Some(())
    }

    fn adapt_structural_transport(
        &mut self,
        position: (BlockId, u32),
        node: &OptimizationNode,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let owned_path;
        let (result, source, path) = match &node.operation {
            O::StructuralLeafCopy {
                result,
                source,
                path,
                ..
            } => (result, source, path),
            O::MoveStructuralValue { result, source, .. }
            | O::TransformContent { result, source, .. } => {
                owned_path = StructuralCopyPath::Ordinary(source.path.clone());
                (result, &source.place, &owned_path)
            }
            _ => return None,
        };
        let destination = DescriptorLocation::whole(result.place);
        let location = match path {
            StructuralCopyPath::Ordinary(path) => self.location(*source, path, None),
            StructuralCopyPath::Case(path) => canonical_descriptor_location(
                self.types,
                *source,
                *self.graph.place_types.get(source)?,
                path,
            ),
        };
        if let Some(source) = location {
            step.inputs = vec![(Some(source.clone()), None)];
            step.derivations.push((source, destination.clone()));
        } else if let (O::StructuralLeafCopy { .. }, StructuralCopyPath::Ordinary(path)) =
            (&node.operation, path)
        {
            let scalar_expressions = &self.scalar_expressions;
            let selector = |value| {
                kernel::entry_selector(scalar_expressions.expression(value)?, |id| {
                    scalar_expressions.is_formal(id)
                })
            };
            let query = kernel::descriptor_contents_query_with(
                self.types,
                *source,
                *self.graph.place_types.get(source)?,
                path,
                None,
                selector,
            );
            step.record_selected_copy(
                self.types,
                self.slot_kind,
                position,
                &mut self.graph.contents_queries,
                (query, *self.graph.place_types.get(source)?),
                (result.place, result.structural_type),
            );
        } else {
            step.may_escape = true;
        }
        if (kernel::is_descriptor(self.types.iter(), result.structural_type)
            || self
                .type_index
                .find(result.structural_type)
                .is_some_and(|ty| matches!(ty.shape, StructuralTypeShape::Reference { .. })))
            && let Some(origins) = self.graph.originations.get_mut(&position)
        {
            origins.retain(|(location, _)| location != &destination);
        }
        Some(())
    }

    fn adapt_store_structural_field(
        &mut self,
        position: (BlockId, u32),
        destination: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<semantic_vocabulary::StructuralFieldId>,
        value: &StructuralArgument,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let value_type = runtime_structural_path_tip(
            self.types.iter(),
            *self.graph.place_types.get(&value.place)?,
            &value.path,
        )?
        .id;
        let scalar_expressions = &self.scalar_expressions;
        let selector = |value| {
            kernel::entry_selector(scalar_expressions.expression(value)?, |id| {
                scalar_expressions.is_formal(id)
            })
        };
        self.graph.contents_transfers.insert(
            position,
            kernel::descriptor_contents_transfers(
                self.types,
                self.slot_kind,
                kernel::DescriptorContentsOperand {
                    root: value.place,
                    root_type: *self.graph.place_types.get(&value.place)?,
                    path: &value.path,
                    field: None,
                },
                kernel::DescriptorContentsOperand {
                    root: destination,
                    root_type: *self.graph.place_types.get(&destination)?,
                    path,
                    field,
                },
                value_type,
                false,
                selector,
            )?,
        );
        if let (Some(destination), Some(source)) = (
            self.location(destination, path, field),
            self.location(value.place, &value.path, None),
        ) {
            step.definitions.push(destination.clone());
            step.derivations.push((source, destination.clone()));
            if destination.path.is_empty()
                && !kernel::is_descriptor(
                    self.types.iter(),
                    *self.graph.place_types.get(&destination.root)?,
                )
                && !self
                    .slot_kind
                    .is_slot(self.types, *self.graph.place_types.get(&destination.root)?)
            {
                self.graph.originations.entry_or_default(position).push((
                    destination.clone(),
                    kernel::DescriptorCallOrigin::Argument {
                        source: destination.root,
                        projection: Projection::new(&[]),
                    },
                ));
            }
        } else {
            step.definitions.extend(self.slot_kind.overwritten_slots(
                self.types,
                destination,
                *self.graph.place_types.get(&destination)?,
                path,
                field,
                self.graph.contents_transfers.get(&position)?,
            )?);
            step.may_escape = true;
        }
        Some(())
    }

    fn adapt_record_or_case(
        &mut self,
        position: (BlockId, u32),
        operation: &O,
        result: &terminal_psi::StructuralOperationResult,
        fields: &[terminal_psi::RecordFieldInitializer],
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        if self.slot_kind == kernel::DescriptorSlotKind::BorrowedStorage
            && self
                .type_index
                .find(result.structural_type)
                .is_some_and(|declaration| {
                    declaration.has_erased_lifetimes && !declaration.shape.is_borrowed_descriptor()
                })
        {
            self.graph.originations.entry_or_default(position).push((
                DescriptorLocation::whole(result.place),
                kernel::DescriptorCallOrigin::Empty,
            ));
        }
        if let O::EstablishCase { result_case, .. } = operation {
            let shape = &self
                .types
                .iter()
                .find(|row| row.id == result.structural_type)?
                .shape;
            let cases = shape.sum_cases()?;
            if !cases.iter().any(|case| case.id == *result_case) {
                return None;
            }
            // Inactive sum variants can never hold a live descriptor after
            // constructing `result_case`, so mark their slots `Empty` here.
            for slot in self
                .slot_kind
                .inventory_indexed(self.type_index, result.place, result.structural_type)?
                .slots
            {
                if matches!(
                    slot.path.first(),
                    Some(terminal_semantics::descriptor_lifetimes::DescriptorPathSegment::Case(
                        case
                    )) if case != result_case
                ) {
                    self.graph
                        .originations
                        .entry_or_default(position)
                        .push((slot, kernel::DescriptorCallOrigin::Empty));
                }
            }
        }
        for (field_ordinal, field) in fields.iter().enumerate() {
            let destination = match operation {
                O::EstablishCase { result_case, .. } => {
                    let shape = &self
                        .types
                        .iter()
                        .find(|row| row.id == result.structural_type)?
                        .shape;
                    let path = terminal_psi::structural_case_initializer_path(
                        shape,
                        *result_case,
                        field_ordinal,
                        field.field,
                    )?;
                    self.location(result.place, &path, None)?
                }
                _ => self.location(result.place, &[], Some(field.field))?,
            };
            if let terminal_psi::RecordFieldValue::Scalar { value, .. }
            | terminal_psi::RecordFieldValue::PendingScalar { value } = &field.value
            {
                self.record_scalar(position, step, destination.clone(), *value);
            }
            if let terminal_psi::RecordFieldValue::Structural(source) = &field.value {
                if let Some(source) = self.location(source.place, &source.path, None) {
                    step.derivations.push((source, destination));
                } else {
                    step.may_escape = true;
                }
            }
        }
        Some(())
    }
}
