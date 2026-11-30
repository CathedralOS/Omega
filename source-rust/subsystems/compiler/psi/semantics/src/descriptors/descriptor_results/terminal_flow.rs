use super::*;
use crate::descriptors::descriptor_lifetimes::{
    DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowSource, descriptor_location,
    descriptor_location_type,
};
use crate::exactly_one::exactly_one;
use semantic_vocabulary::ScalarTerm;
use terminal_psi::BoundaryMachineResult;
use terminal_psi::RecordFieldValue;
use terminal_psi::element_view_establish_pair_pattern;
use terminal_psi::find_structural_type;

enum ScalarArrival<'a> {
    Values(&'a [semantic_vocabulary::ValueId]),
    CasePayload {
        source: PlaceId,
        path: &'a [StructuralPathSegment],
        case: semantic_vocabulary::StructuralCaseId,
        fields: &'a [semantic_vocabulary::StructuralFieldId],
    },
}

// Owned access also presents unrestricted copies. Only a call's
// retained affine/linear formal transfers its source custody.
fn consume_call(
    arguments: &[StructuralArgument],
    mut parameters: impl Iterator<Item = (StructuralAccess, StructuralMultiplicity)>,
    mut consume: impl FnMut(&StructuralArgument) -> Option<()>,
) -> Option<()> {
    for argument in arguments {
        let (access, multiplicity) = parameters.next()?;
        if argument.access == StructuralAccess::Owned
            && access == StructuralAccess::Owned
            && multiplicity != StructuralMultiplicity::Unrestricted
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
fn record_owned_consumption(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    step: &mut DescriptorFlowStep,
) -> Option<()> {
    let mut consume = |argument: &StructuralArgument| {
        let consumed = descriptor_location(
            &module.types.structural_types,
            argument.place,
            machine.structural_place_type(argument.place)?,
            &argument.path,
            None,
        )?;
        step.definitions.push(consumed.clone());
        step.consumed.push(consumed);
        Some(())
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
            invocation.structural_arguments,
            parameters
                .iter()
                .map(|parameter| (parameter.access, parameter.multiplicity)),
            &mut consume,
        )?;
    } else if let OperationKind::CallDynamic {
        interface,
        slot,
        structural_arguments,
        ..
    } = &operation.kind
    {
        let parameters = &module
            .execution
            .dynamic_dispatch
            .interface(*interface)?
            .slots
            .get(usize::try_from(*slot).ok()?)?
            .structural_parameters;
        consume_call(
            structural_arguments,
            parameters
                .iter()
                .map(|parameter| (parameter.access, parameter.multiplicity)),
            &mut consume,
        )?;
    }
    Some(())
}

pub(crate) fn residence_rules(
    module: &TerminalModule,
    machine: &TerminalMachine,
) -> Option<crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules> {
    let mut rules = crate::descriptors::descriptor_lifetimes::DescriptorResidenceRules::default();
    for block in &machine.blocks {
        for (ordinal, operation) in block.operations.iter().enumerate() {
            let position = (block.id, u32::try_from(ordinal).ok()?);
            let capture = |source: &StructuralArgument, at| {
                let (location, _, backing) = captured_storage_source(
                    &module.types.structural_types,
                    source.place,
                    &source.path,
                    machine.structural_place_type(source.place)?,
                    at,
                )?;
                Some((backing == CapturedBacking::StorageAddress).then_some(location))
            };
            match &operation.kind {
                element_view_establish_pair_pattern!(source, ..)
                | OperationKind::EstablishAccessReference { source, .. }
                | OperationKind::EstablishReference { source, .. } => {
                    if let Some(source) = capture(source, position)? {
                        let destination =
                            DescriptorLocation::whole(operation.result.structural()?.place);
                        rules.captures.insert((position, source, destination));
                    }
                }
                OperationKind::BorrowAt { address } => {
                    let destination =
                        DescriptorLocation::whole(operation.result.structural()?.place);
                    for (at, source) in
                        crate::storage::native_borrows::address_origin(module, machine, *address)
                            .observed_sources()
                    {
                        if let Some(source) = capture(source, at)? {
                            rules
                                .observations
                                .push((position, at, source, destination.clone()));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    Some(rules)
}

#[derive(Clone, Copy)]
pub(crate) enum RowPurpose {
    Analysis(DescriptorSlotKind),
    WriteFrame,
}

impl From<DescriptorSlotKind> for RowPurpose {
    fn from(kind: DescriptorSlotKind) -> Self {
        Self::Analysis(kind)
    }
}

pub(crate) fn adapt(
    tracks_native_addresses: bool,
    module: &TerminalModule,
    machines: &[&TerminalMachine],
    machine: &TerminalMachine,
    purpose: impl Into<RowPurpose>,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    selector_graph: Option<&[DescriptorMachine]>,
    generic_calls: super::GenericCallInputs<'_>,
    zeroed_cases: &crate::module_analyses::ZeroedCases<'_>,
) -> Result<DescriptorMachine, super::DescriptorGraphError> {
    // Setup failures have no operation. Reuse the same typed error
    // as the reader advances, so a later failure keeps its real site.
    let mut failure = super::DescriptorGraphError::IncompleteMachine {
        machine: machine.id,
        position: None,
        successor: None,
        detail: None,
    };
    adapt_flow(
        tracks_native_addresses,
        module,
        machines,
        machine,
        purpose.into(),
        selected_calls,
        selector_graph,
        generic_calls,
        zeroed_cases,
        &mut failure,
    )
    .ok_or(failure)
}

#[allow(clippy::too_many_arguments)]
fn adapt_flow(
    tracks_native_addresses: bool,
    module: &TerminalModule,
    machines: &[&TerminalMachine],
    machine: &TerminalMachine,
    purpose: RowPurpose,
    selected_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    selector_graph: Option<&[DescriptorMachine]>,
    generic_calls: super::GenericCallInputs<'_>,
    zeroed_cases: &crate::module_analyses::ZeroedCases<'_>,
    failure: &mut super::DescriptorGraphError,
) -> Option<DescriptorMachine> {
    let super::DescriptorGraphError::IncompleteMachine {
        position: failure_position,
        successor: failure_successor,
        detail: failure_detail,
        ..
    } = failure
    else {
        return None;
    };
    let slot_kind = match purpose {
        RowPurpose::Analysis(kind) => kind,
        RowPurpose::WriteFrame => DescriptorSlotKind::BorrowedStorage,
    };
    let scalar_premises = matches!(purpose, RowPurpose::Analysis(_));
    let scalar_expressions = std::cell::LazyCell::new(|| {
        super::payload_predicates::TerminalScalarExpressions::new(machine)
    });
    let mut scalar_formals = machine
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .collect::<Vec<_>>();
    scalar_formals.sort_unstable();
    let selector = |value| {
        super::entry_selector(scalar_expressions.expression(value)?, |id| {
            scalar_formals.binary_search(&id).is_ok()
        })
    };
    let mut graph = DescriptorMachine {
        id: machine.id,
        returns: machine
            .result
            .structural()
            .filter(|result| {
                slot_kind.tracks_returned_value(
                    &module.types.structural_types,
                    result.place,
                    result.structural_type,
                )
            })
            .map(|_| Vec::new()),
        places: Vec::new(),
        place_types: BTreeMap::new(),
        entry: (machine.entry, 0),
        flow: BTreeMap::new(),
        case_constructors: BTreeMap::new(),
        case_successors: BTreeMap::new(),
        originations: BTreeMap::new(),
        projections: BTreeMap::new(),
        contents_queries: BTreeMap::new(),
        contents_transfers: BTreeMap::new(),
        payload_invalidations: BTreeMap::new(),
        payload_producers: BTreeMap::new(),
        payload_entry_predicates: {
            let formals = machine
                .parameters
                .iter()
                .chain(&machine.contract.erased_scalar_formals);
            let types = formals.clone().map(|value| (value.id, value.scalar_type));
            if scalar_premises {
                Some((
                    semantic_vocabulary::PropositionContext::from_value_types_and_places(
                        types,
                        machine
                            .structural_places
                            .iter()
                            .map(|place| (place.id, place.kind)),
                    )
                    .ok()?,
                    machine.contract.requires.clone(),
                ))
            } else {
                // Conflicting declarations still make the body unreadable. Ordered,
                // distinct scalar IDs cannot conflict. adapt_places checks place IDs.
                if !formals.is_sorted_by(|a, b| a.id < b.id) {
                    semantic_vocabulary::PropositionContext::from_value_types(types).ok()?;
                }
                None
            }
        },
        scalar_payload_writes: BTreeMap::new(),
        scalar_payload_reads: BTreeMap::new(),
        unsigned_index_literals: Vec::new(),
        payload_scalar_definitions: BTreeMap::new(),
        payload_scalar_postconditions: BTreeMap::new(),
        payload_scalar_parameters: BTreeMap::new(),
        payload_edge_predicates: BTreeMap::new(),
        payload_scalar_bindings: BTreeMap::new(),
        private_storage: super::private_parameters::across_closed_observations(module, machine),
        unresolved_contents_writes: BTreeSet::new(),
        storage_derivations: BTreeSet::new(),
        calls: BTreeMap::new(),
        normal_exits: Vec::new(),
    };
    graph.private_storage.typed_memory = machine.operations().all(|operation| {
        matches!(
            crate::storage::native_borrows::required_authority(module, operation),
            Ok(None)
        ) && !matches!(
            operation.kind,
            OperationKind::PortWrite { .. } | OperationKind::RegisterAccess { .. }
        )
    });
    let declarations = definitions::adapt_places(machine, &mut graph)?;
    let location = |graph: &DescriptorMachine, root, path: &[StructuralPathSegment], field| {
        descriptor_location(
            &module.types.structural_types,
            root,
            *graph.place_types.get(&root)?,
            path,
            field,
        )
    };
    let mut local_homes = super::private_parameters::PrivateLocations::new(
        machine
            .operations()
            .filter_map(|operation| {
                let result = operation.result.structural()?;
                matches!(operation.kind, OperationKind::EstablishStructuralLocal {})
                    .then(|| DescriptorLocation::whole(result.place))
            })
            .collect(),
    );
    let mut private_tags = super::private_parameters::PrivateLocations::new(
        machine
            .blocks
            .iter()
            .filter_map(|block| {
                let Terminator::StructuralCase { source, path, .. } = &block.terminator else {
                    return None;
                };
                if !matches!(
                    machine.structural_place(*source)?.kind,
                    StructuralPlaceKind::OperationResult { .. }
                ) {
                    return None;
                }
                location(&graph, *source, path, None)
            })
            .collect(),
    );
    for block in &machine.blocks {
        graph.payload_scalar_parameters.insert(
            block.id,
            block.parameters.iter().map(|value| value.id).collect(),
        );
        for (index, operation) in block.operations.iter().enumerate() {
            *failure_position = None;
            *failure_successor = None;
            *failure_detail = None;
            let position = (block.id, u32::try_from(index).ok()?);
            *failure_position = Some(position);
            if scalar_premises
                && let Some(postconditions) = super::scalar_contracts::terminal_postconditions(
                    module,
                    machine,
                    operation,
                    &scalar_expressions,
                    generic_calls.nominal,
                )
            {
                graph
                    .payload_scalar_postconditions
                    .insert(position, postconditions.scalar);
                graph
                    .scalar_payload_writes
                    .entry(position)
                    .or_default()
                    .extend(postconditions.stored);
            }
            if let Some(result) = operation.result.scalar_ref() {
                if let OperationKind::IntegerConstant {
                    value: semantic_vocabulary::IntegerValue::Unsigned(value),
                } = operation.kind
                    && let Ok(index) = u64::try_from(value)
                {
                    graph.unsigned_index_literals.push((result.id, index));
                }
                graph
                    .payload_scalar_definitions
                    .insert(position, vec![result.id]);
            }
            let mut step = DescriptorFlowStep::default();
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
                && let Some(destination) = location(&graph, destination, path, field)
            {
                step.scalar_value_stores.push((destination.clone(), source));
                if scalar_premises && let Some(value) = scalar_expressions.expression(source) {
                    graph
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
                        &module.types.structural_types,
                        *source,
                        *graph.place_types.get(source)?,
                        &path,
                    )
                    && let Some(result) = operation.result.scalar_ref()
                {
                    graph
                        .scalar_payload_reads
                        .entry(position)
                        .or_default()
                        .push((location, ScalarTerm::value(result.id, result.scalar_type)));
                }
            }
            if let OperationKind::PrimitiveScalarRead { source, path } = &operation.kind
                && let Some(location) = location(&graph, *source, path, None)
                && let Some(result) = operation.result.scalar_ref()
            {
                graph
                    .scalar_payload_reads
                    .entry(position)
                    .or_default()
                    .push((location, ScalarTerm::value(result.id, result.scalar_type)));
            }
            let mut needs_invocation_summary =
                matches!(
                    &operation.kind,
                    terminal_psi::call_structural_argument_variants!(_arguments)
                ) || matches!(&operation.kind, OperationKind::Call { .. });
            // A scalar sibling does not observe the reference leaves
            // beside it. Retain the representation's projected uses;
            // reducing them to roots spuriously extends those loans.
            for (used, access) in operation.kind.storage_uses() {
                use terminal_psi::StructuralStorageUse;
                let (root, selected) = match used {
                    StructuralStorageUse::Place(root) => {
                        (root, Some(DescriptorLocation::whole(root)))
                    }
                    StructuralStorageUse::Projection(projection)
                    | StructuralStorageUse::Element {
                        descriptor: projection,
                        ..
                    } => (
                        projection.root,
                        location(&graph, projection.root, projection.path, projection.field),
                    ),
                    StructuralStorageUse::Canonical { root, path } => (
                        root,
                        crate::descriptor_lifetimes::canonical_descriptor_location(
                            &module.types.structural_types,
                            root,
                            *graph.place_types.get(&root)?,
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
                                &module.types.structural_types,
                                root,
                                *graph.place_types.get(&root)?,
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
                private_tags.observe(root, exposed);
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
                    local_homes.observe(root, None);
                }
                if let Some(selected) = selected {
                    let access = access.map(|access| {
                        (
                            access,
                            descriptor_storage_use_source(
                                &module.types.structural_types,
                                graph.place_types.get(&root).copied(),
                                &operation.kind,
                                used,
                                |value| scalar_expressions.expression(value),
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
                                    module.types.structural_types.iter(),
                                    *graph.place_types.get(&root)?,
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
                                &module.types.structural_types,
                                graph.place_types.get(&root).copied(),
                                &operation.kind,
                                used,
                                |value| scalar_expressions.expression(value),
                            ),
                        )
                    });
                    step.inputs.push((Some(selected), access));
                }
            }
            let result = operation.result.structural();
            if let Some(result) = result {
                graph.payload_producers.insert(position, result.place);
                let index = declarations
                    .binary_search_by_key(&result.place, |row| row.id)
                    .ok()?;
                if declarations[index].kind
                    != (StructuralPlaceKind::OperationResult {
                        producer: operation.id,
                        structural_type: result.structural_type,
                    })
                {
                    return None;
                }
                if graph.places[index].producer.replace(position).is_some() {
                    return None;
                }
                step.definitions
                    .push(DescriptorLocation::whole(result.place));
                if !is_descriptor(module.types.structural_types.iter(), result.structural_type)
                    && !slot_kind.is_slot(&module.types.structural_types, result.structural_type)
                {
                    graph.originations.entry(position).or_default().push((
                        DescriptorLocation::whole(result.place),
                        DescriptorCallOrigin::Argument {
                            source: result.place,
                            projection: Projection::new(&[]),
                        },
                    ));
                }
            }
            let value_query = |root, path: &[StructuralPathSegment], field| {
                descriptor_contents_query(
                    &module.types.structural_types,
                    root,
                    *graph.place_types.get(&root)?,
                    path,
                    field,
                )
            };
            let payload_query = |root, path: &[StructuralPathSegment], field| {
                let mut query = value_query(root, path, field)?;
                if let Some(index) = path.iter().position(|segment| {
                    matches!(segment, StructuralPathSegment::RuntimeIndex { .. })
                }) {
                    let collection = crate::runtime_structural_path_tip(
                        module.types.structural_types.iter(),
                        *graph.place_types.get(&root)?,
                        &path[..index],
                    )?;
                    if matches!(collection.shape, StructuralTypeShape::FixedArray { .. }) {
                        // A later reference/view step names backing
                        // outside this array. Preserve that full query
                        // rather than turning it into an array write.
                        if query
                            .inline_steps(
                                &module.types.structural_types,
                                *graph.place_types.get(&root)?,
                            )
                            .is_none_or(|inline| inline[index..].contains(&false))
                        {
                            return Some(query);
                        }
                        // Any element may be written. Keep the array
                        // region rather than enumerating its extent;
                        // the complete destination was checked above.
                        return descriptor_contents_query(
                            &module.types.structural_types,
                            root,
                            *graph.place_types.get(&root)?,
                            &path[..index],
                            None,
                        );
                    }
                }
                if field.is_none() {
                    let selected = crate::runtime_structural_path_tip(
                        module.types.structural_types.iter(),
                        *graph.place_types.get(&root)?,
                        path,
                    )?;
                    match selected.shape {
                        StructuralTypeShape::ElementView { element, .. } => {
                            query
                                .steps
                                .push(DescriptorContentsStep::any_element(element));
                        }
                        StructuralTypeShape::ByteSequence(_)
                            if is_descriptor(module.types.structural_types.iter(), selected.id) =>
                        {
                            return None;
                        }
                        _ => {}
                    }
                }
                Some(query)
            };
            let mut payload_writes = Vec::new();
            match &operation.kind {
                OperationKind::DecomposeStructuralValue { subject } => {
                    if operation.result != terminal_psi::OperationResult::Unit {
                        return None;
                    }
                    crate::nominal_cleanup::decomposition(module, machine.id, subject).ok()?;
                    // Partitioning ownership does not write the value
                    // or any backing reached through its descriptors.
                }
                OperationKind::ActivateTaskRegister { gdt, scratch, .. }
                | OperationKind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                    for source in [gdt, scratch] {
                        payload_writes.push(payload_query(source.place, &source.path, None));
                    }
                }
                OperationKind::GlobalDescriptorTable {
                    operation: terminal_psi::GlobalDescriptorTableOperation::Store,
                    source,
                    ..
                } => {
                    payload_writes.push(payload_query(source.place, &source.path, None));
                }
                OperationKind::WriteOnlyPrimitiveStore {
                    destination, path, ..
                } => {
                    payload_writes.push(payload_query(*destination, path, None));
                }
                // A move retires the selected value, including a
                // view descriptor. It does not write the backing the
                // descriptor names. Explicit source projections still
                // retain any actual referent or element selection.
                OperationKind::MoveStructuralValue { source } => {
                    payload_writes.push(value_query(source.place, &source.path, None));
                }
                OperationKind::MoveStructuralField {
                    source,
                    path,
                    field,
                } => {
                    payload_writes.push(value_query(*source, path, *field));
                }
                OperationKind::StructuralScalarFieldStore {
                    destination,
                    path,
                    field,
                    ..
                } => {
                    payload_writes.push(payload_query(*destination, path, Some(*field)));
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
                    payload_writes.push(payload_query(*destination, path, Some(*field)));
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
                    payload_writes.push(payload_query(*destination, path, *field));
                }
                OperationKind::ByteSequenceWrite { destination, .. }
                | OperationKind::ByteSequenceStore { destination, .. } => {
                    step.byte_write = Some(*destination);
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
                    payload_writes.push(payload_query(destination.place, &selected, None));
                }
                terminal_psi::call_structural_argument_variants!(arguments) => {
                    for argument in arguments {
                        let selected = crate::runtime_structural_path_tip(
                            module.types.structural_types.iter(),
                            *graph.place_types.get(&argument.place)?,
                            &argument.path,
                        );
                        let mutation = selected
                            .map(|selected| {
                                crate::shared_mutation(
                                    module.types.structural_types.iter(),
                                    selected.id,
                                    &[],
                                )
                            })
                            .unwrap_or(crate::SharedMutation::Unbounded);
                        if mutation == crate::SharedMutation::Unbounded {
                            payload_writes.push(None);
                        } else if argument.access != StructuralAccess::SharedBorrow
                            || mutation != crate::SharedMutation::None
                        {
                            payload_writes.push(payload_query(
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
                    payload_writes.push(payload_query(*place, path, None));
                }
                OperationKind::SelectMachine { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. }
                | OperationKind::ReadScalarApplication { .. }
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
                graph.payload_invalidations.insert(position, payload_writes);
            }
            let direct_call = match &operation.kind {
                kind if terminal_psi::direct_call_parts(kind).is_some() => {
                    let call = terminal_psi::direct_call_parts(kind)?;
                    Some((call.callee, call.structural_arguments))
                }
                OperationKind::BoundaryCall {
                    boundary,
                    structural_arguments,
                    ..
                } => {
                    let mut selections = selected_calls.iter().filter(|(head, _)| head == boundary);
                    match (selections.next(), selections.next()) {
                        (Some((_, callee)), None) => {
                            Some((*callee, structural_arguments.as_slice()))
                        }
                        (None, None) => None,
                        _ => return None,
                    }
                }
                _ => None,
            };
            // Every constructor establishes the same case membership,
            // whether its payload contains scalars, values or no fields.
            if let OperationKind::EstablishScalarCase { result_case, .. }
            | OperationKind::EstablishStructuralCase { result_case, .. } = &operation.kind
            {
                graph.case_constructors.insert(
                    position,
                    vec![DescriptorCasePredicate {
                        subject: DescriptorLocation::whole(result?.place).into(),
                        case: *result_case,
                    }],
                );
                let result_type = result?.structural_type;
                let shape = &module.structural_type(result_type)?.shape;
                let cases = match shape {
                    StructuralTypeShape::Sum { cases }
                    | StructuralTypeShape::Mixed { cases, .. } => cases,
                    _ => return None,
                };
                terminal_psi::find_structural_case(cases, *result_case)?;
                for slot in slot_kind
                    .inventory(
                        &module.types.structural_types,
                        result?.place,
                        result?.structural_type,
                    )?
                    .slots
                {
                    if matches!(slot.path.first(), Some(crate::descriptors::descriptor_lifetimes::DescriptorPathSegment::Case(case)) if case != result_case)
                    {
                        graph
                            .originations
                            .entry(position)
                            .or_default()
                            .push((slot, DescriptorCallOrigin::Empty));
                    }
                }
            }
            match &operation.kind {
                OperationKind::DecomposeStructuralValue { subject } => {
                    // Observe every contained descriptor through the
                    // event; no value is consumed or newly derived.
                    step.replace_value_inputs([location(
                        &graph,
                        subject.place,
                        &subject.path,
                        None,
                    )?]);
                }
                OperationKind::ReleaseReference { source, path } => {
                    let source = location(&graph, *source, path, None)?;
                    step.replace_value_inputs([source.clone()]);
                    step.definitions.push(source);
                }
                OperationKind::ByteSequenceLength { source }
                | OperationKind::ElementViewLength { source } => {
                    let query = descriptor_contents_query(
                        &module.types.structural_types,
                        source.place,
                        *graph.place_types.get(&source.place)?,
                        &source.path,
                        None,
                    )?;
                    step.replace_value_inputs([query.observation()]);
                }
                OperationKind::EstablishNativeCodeLayout { .. } if slot_kind.tracks_views() => {
                    let result = result?;
                    let destination =
                        native_code_layout_regions(&module.types.structural_types, result)?;
                    step.definitions.push(destination.clone());
                    graph.originations.entry(position).or_default().push((
                        destination,
                        DescriptorCallOrigin::Literal {
                            machine: machine.id,
                            place: result.place,
                        },
                    ));
                }
                OperationKind::EstablishZeroedStructural {} => {
                    let result = result?;
                    graph.case_constructors.insert(
                        position,
                        zeroed_cases.predicates_for(result.place, result.structural_type),
                    );
                    for slot in slot_kind
                        .inventory(
                            &module.types.structural_types,
                            result.place,
                            result.structural_type,
                        )?
                        .slots
                    {
                        graph
                            .originations
                            .entry(position)
                            .or_default()
                            .push((slot, DescriptorCallOrigin::Empty));
                    }
                }
                OperationKind::EstablishByteSequenceLiteral { destination, .. } => {
                    graph.payload_producers.insert(position, *destination);
                    let destination = DescriptorLocation::whole(*destination);
                    step.definitions.push(destination.clone());
                    graph.originations.entry(position).or_default().push((
                        destination,
                        DescriptorCallOrigin::Literal {
                            machine: machine.id,
                            place: *destination_root(&operation.kind)?,
                        },
                    ));
                }
                OperationKind::BorrowAt { address } => {
                    let origin =
                        crate::storage::native_borrows::address_origin(module, machine, *address);
                    graph.native_address_borrow(
                        &module.types.structural_types,
                        position,
                        &mut step,
                        operation.id,
                        result?,
                        origin.observed_sources(),
                        origin.exact,
                        origin.parameters.clone(),
                        origin.opaque,
                    )?;
                }
                OperationKind::UpgradeMutability { source } => {
                    graph.mutability_upgrade(
                        &module.types.structural_types,
                        position,
                        &mut step,
                        source,
                        result?,
                    )?;
                }
                OperationKind::EstablishAccessReference { .. }
                    if slot_kind == DescriptorSlotKind::AccessOrigins
                        || slot_kind.tracks_references() =>
                {
                    let result = result?;
                    let StructuralTypeShape::Reference {
                        referent: carrier, ..
                    } = find_structural_type(
                        &module.types.structural_types,
                        result.structural_type,
                    )?
                    .shape
                    else {
                        return None;
                    };
                    graph.originations.entry(position).or_default().push((
                        DescriptorLocation::whole(result.place),
                        DescriptorCallOrigin::AccessFormation {
                            machine: machine.id,
                            operation: operation.id,
                            place: result.place,
                            carrier,
                            projection: Projection::new(&[]),
                        },
                    ));
                }
                element_view_establish_pair_pattern!(source, ..)
                | OperationKind::EstablishAccessReference { source, .. }
                | OperationKind::EstablishReference { source, .. } => {
                    let destination = DescriptorLocation::whole(result?.place);
                    let (source_location, mut backing_projection, capture) =
                        captured_storage_source(
                            &module.types.structural_types,
                            source.place,
                            &source.path,
                            *graph.place_types.get(&source.place)?,
                            position,
                        )?;
                    if let OperationKind::EstablishReference {
                        storage: Some(storage),
                        ..
                    } = &operation.kind
                    {
                        let StructuralTypeShape::Reference { referent, .. } = find_structural_type(
                            &module.types.structural_types,
                            result?.structural_type,
                        )?
                        .shape
                        else {
                            return None;
                        };
                        // The loan keeps the source address and its
                        // new presentation together. Dropping this
                        // step would compare the record to its bytes
                        // as though they were different allocations.
                        let view = Projection::new(&[StructuralPathSegment::RepresentationView {
                            structural_type: referent,
                            stored_scalar: storage.stored_scalar,
                        }]);
                        backing_projection = Some(match backing_projection {
                            Some(prefix) => prefix.then(&view),
                            None => view,
                        });
                    }
                    step.derivations
                        .push((source_location.clone(), destination.clone()));
                    // Inline collections lend their current storage
                    // address, just as references do. A view of another
                    // descriptor instead retains that descriptor's
                    // payload origin, never the descriptor's home.
                    let captures_storage = match &operation.kind {
                        element_view_establish_pair_pattern!(source, element, ..) => {
                            let access = if matches!(
                                operation.kind,
                                OperationKind::EstablishElementView { .. }
                            ) {
                                StructuralAccess::SharedBorrow
                            } else {
                                StructuralAccess::MutableBorrow
                            };
                            crate::runtime_structural_path_tip(
                                module.types.structural_types.iter(),
                                *graph.place_types.get(&source.place)?,
                                &source.path,
                            )
                            .and_then(|collection| {
                                crate::collection_backing(
                                    module.types.structural_types.iter(),
                                    collection.id,
                                    *element,
                                )
                            })
                            .is_some_and(|backing| {
                                match backing.storage {
                                    crate::CollectionStorage::Inline => true,
                                    crate::CollectionStorage::Borrowed => {
                                        step.view_reborrow = Some(access);
                                        false
                                    }
                                }
                            })
                        }
                        _ => true,
                    };
                    if capture == CapturedBacking::StorageAddress && captures_storage {
                        graph.storage_derivations.insert((
                            position,
                            source_location.clone(),
                            destination.clone(),
                        ));
                    }
                    let preserves_coordinates = match &operation.kind {
                        element_view_establish_pair_pattern!(source, element, region, ..) => {
                            crate::runtime_structural_path_tip(
                                module.types.structural_types.iter(),
                                *graph.place_types.get(&source.place)?,
                                &source.path,
                            )
                            .is_some_and(|collection| {
                                crate::collection_view_preserves_coordinates(
                                    module.types.structural_types.iter(),
                                    collection.id,
                                    *element,
                                    *region,
                                )
                            })
                        }
                        _ => true,
                    };
                    if !preserves_coordinates {
                        backing_projection
                            .get_or_insert_with(|| Projection::new(&[]))
                            .forget_address();
                    }
                    if let Some(projection) = backing_projection {
                        graph
                            .projections
                            .insert((position, source_location, destination.clone()), projection);
                    }
                    if let Some(origins) = graph.originations.get_mut(&position) {
                        origins.retain(|(location, _)| location != &destination);
                    }
                }
                OperationKind::ByteSequenceSubslice {
                    source, start, end, ..
                }
                | OperationKind::ElementViewSubslice {
                    source, start, end, ..
                } => {
                    let query = descriptor_contents_query(
                        &module.types.structural_types,
                        source.place,
                        *graph.place_types.get(&source.place)?,
                        &source.path,
                        None,
                    )?;
                    let source = query.observation();
                    step.replace_value_inputs([source.clone()]);
                    let destination = DescriptorLocation::whole(result?.place);
                    step.derivations.push((source.clone(), destination.clone()));
                    graph
                        .contents_queries
                        .insert((position, source.clone(), destination.clone()), query);
                    graph.projections.insert(
                        (position, source, destination),
                        Projection::window(*start, *end, position),
                    );
                }
                // The fixed-array reference presents the source view's whole
                // window, so its payload is the view's own.
                OperationKind::ElementViewFixedArray { source, .. } => {
                    let query = descriptor_contents_query(
                        &module.types.structural_types,
                        source.place,
                        *graph.place_types.get(&source.place)?,
                        &source.path,
                        None,
                    )?;
                    let source = query.observation();
                    step.replace_value_inputs([source.clone()]);
                    let destination = DescriptorLocation::whole(result?.place);
                    step.derivations.push((source.clone(), destination.clone()));
                    graph
                        .contents_queries
                        .insert((position, source.clone(), destination.clone()), query);
                    graph
                        .projections
                        .insert((position, source, destination), Projection::new(&[]));
                }
                terminal_psi::structural_leaf_copy_pair_pattern!()
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::TransformContent { .. } => {
                    let destination = DescriptorLocation::whole(result?.place);
                    let source = match &operation.kind {
                        OperationKind::StructuralLeafCopy { source, path } => {
                            location(&graph, *source, path, None)
                        }
                        OperationKind::MoveStructuralValue { source }
                        | OperationKind::TransformContent { source, .. } => {
                            location(&graph, source.place, &source.path, None)
                        }
                        OperationKind::StructuralCaseLeafCopy { source, path } => {
                            crate::descriptors::descriptor_lifetimes::canonical_descriptor_location(
                                &module.types.structural_types,
                                *source,
                                *graph.place_types.get(source)?,
                                path,
                            )
                        }
                        _ => unreachable!("selected structural value transport"),
                    };
                    if let Some(source) = source {
                        step.replace_value_inputs([source.clone()]);
                        if matches!(operation.kind, OperationKind::TransformContent { .. }) {
                            step.derivations.push((source, destination.clone()));
                        } else {
                            step.copy_value(source, destination.clone());
                        }
                    } else if let OperationKind::StructuralLeafCopy { source, path } =
                        &operation.kind
                    {
                        let query = super::contents::descriptor_contents_query_with(
                            &module.types.structural_types,
                            *source,
                            *graph.place_types.get(source)?,
                            path,
                            None,
                            selector,
                        );
                        step.record_selected_copy(
                            &module.types.structural_types,
                            slot_kind,
                            position,
                            &mut graph.contents_queries,
                            (query, *graph.place_types.get(source)?),
                            (result?.place, result?.structural_type),
                        );
                    } else {
                        step.may_escape = true;
                    }
                    if (is_descriptor(
                        module.types.structural_types.iter(),
                        result?.structural_type,
                    ) || module.types.structural_types.iter().any(|ty| {
                        ty.id == result.unwrap().structural_type
                            && matches!(ty.shape, StructuralTypeShape::Reference { .. })
                    })) && let Some(origins) = graph.originations.get_mut(&position)
                    {
                        origins.retain(|(location, _)| location != &destination);
                    }
                }
                OperationKind::StructuralByteSequenceFieldLength {
                    source,
                    path,
                    field,
                }
                | OperationKind::StructuralByteSequenceFieldRead {
                    source,
                    path,
                    field,
                    ..
                } => {
                    if let Some(source) = location(&graph, *source, path, Some(*field)) {
                        step.replace_value_inputs([source]);
                    } else {
                        step.may_escape = true;
                    }
                }
                OperationKind::MoveStructuralField {
                    source,
                    path,
                    field,
                    ..
                } => {
                    let result = result?;
                    graph.contents_transfers.insert(
                        position,
                        descriptor_contents_transfers(
                            &module.types.structural_types,
                            slot_kind,
                            DescriptorContentsOperand {
                                root: *source,
                                root_type: *graph.place_types.get(source)?,
                                path,
                                field: *field,
                            },
                            DescriptorContentsOperand {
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
                    if let Some(source) = location(&graph, *source, path, *field) {
                        let destination = DescriptorLocation::whole(result.place);
                        step.replace_value_inputs([source.clone()]);
                        step.definitions.push(source.clone());
                        step.copy_value(source, destination);
                    } else {
                        step.may_escape = true;
                    }
                }
                OperationKind::StoreStructuralField {
                    destination,
                    path,
                    field,
                    value,
                    ..
                } => {
                    let value_type = crate::runtime_structural_path_tip(
                        module.types.structural_types.iter(),
                        *graph.place_types.get(&value.place)?,
                        &value.path,
                    )?
                    .id;
                    graph.contents_transfers.insert(
                        position,
                        descriptor_contents_transfers(
                            &module.types.structural_types,
                            slot_kind,
                            DescriptorContentsOperand {
                                root: value.place,
                                root_type: *graph.place_types.get(&value.place)?,
                                path: &value.path,
                                field: None,
                            },
                            DescriptorContentsOperand {
                                root: *destination,
                                root_type: *graph.place_types.get(destination)?,
                                path,
                                field: *field,
                            },
                            value_type,
                            false,
                            selector,
                        )?,
                    );
                    if let (Some(destination), Some(source)) = (
                        location(&graph, *destination, path, *field),
                        location(&graph, value.place, &value.path, None),
                    ) {
                        step.definitions.push(destination.clone());
                        step.copy_value(source, destination.clone());
                        if destination.path.is_empty()
                            && !is_descriptor(
                                module.types.structural_types.iter(),
                                *graph.place_types.get(&destination.root)?,
                            )
                            && !slot_kind.is_slot(
                                &module.types.structural_types,
                                *graph.place_types.get(&destination.root)?,
                            )
                        {
                            graph.originations.entry(position).or_default().push((
                                destination.clone(),
                                DescriptorCallOrigin::Argument {
                                    source: destination.root,
                                    projection: Projection::new(&[]),
                                },
                            ));
                        }
                    } else {
                        step.definitions.extend(slot_kind.overwritten_slots(
                            &module.types.structural_types,
                            *destination,
                            *graph.place_types.get(destination)?,
                            path,
                            *field,
                            graph.contents_transfers.get(&position)?,
                        )?);
                        step.may_escape = true;
                    }
                }
                OperationKind::StructuralByteViewFieldStore {
                    destination,
                    path,
                    field,
                    source,
                    ..
                } => {
                    let root_type = *graph.place_types.get(destination)?;
                    super::descriptor_leaf_store(
                        super::DescriptorStoreFlow {
                            position,
                            transfers: &mut graph.contents_transfers,
                            unresolved: &mut graph.unresolved_contents_writes,
                        },
                        &mut step,
                        &module.types.structural_types,
                        slot_kind,
                        super::DescriptorContentsOperand {
                            root: *destination,
                            root_type,
                            path,
                            field: *field,
                        },
                        *source,
                        selector,
                    )?;
                }
                OperationKind::EstablishPrimitiveLocal { value, .. } => {
                    let destination = location(&graph, result?.place, &[], None)?;
                    step.scalar_value_stores.push((destination.clone(), *value));
                    if scalar_premises && let Some(value) = scalar_expressions.expression(*value) {
                        graph
                            .scalar_payload_writes
                            .entry(position)
                            .or_default()
                            .push((destination, value));
                    }
                }
                OperationKind::EstablishScalarArray { elements } => {
                    let result = result?;
                    if crate::scalar_array_application_leaf(
                        module.types.structural_types.iter(),
                        result.structural_type,
                    )
                    .is_none()
                    {
                        for (ordinal, value) in elements.iter().enumerate() {
                            let path = crate::scalar_array_leaf_path(
                                module.types.structural_types.iter(),
                                result.structural_type,
                                u64::try_from(ordinal).ok()?,
                            )?;
                            let destination = location(&graph, result.place, &path, None)?;
                            step.scalar_value_stores.push((destination.clone(), *value));
                            if scalar_premises
                                && let Some(value) = scalar_expressions.expression(*value)
                            {
                                graph
                                    .scalar_payload_writes
                                    .entry(position)
                                    .or_default()
                                    .push((destination, value));
                            }
                        }
                    }
                }
                OperationKind::EstablishStructuralArray { elements } => {
                    let result = result?;
                    let (element, stored) =
                        match module.structural_type(result.structural_type)?.shape {
                            StructuralTypeShape::ElementView {
                                element,
                                access: None | Some(StructuralAccess::SharedBorrow),
                            } => (element, true),
                            StructuralTypeShape::FixedArray {
                                element,
                                length: terminal_psi::ArrayExtent::Literal(length),
                            } if usize::try_from(length).ok() == Some(elements.len()) => {
                                (element, false)
                            }
                            StructuralTypeShape::FixedArray {
                                element,
                                length: terminal_psi::ArrayExtent::Application(_),
                            } => (element, true),
                            _ => return None,
                        };
                    if stored {
                        // These ordinals belong to this constructor's
                        // real operand roster. They are not unchecked
                        // source indexes under a view descriptor.
                        graph.originations.entry(position).or_default().push((
                            DescriptorLocation::whole(result.place),
                            DescriptorCallOrigin::Argument {
                                source: result.place,
                                projection: Projection::new(&[]),
                            },
                        ));
                    }
                    for (index, source) in elements.iter().enumerate() {
                        if source.access != StructuralAccess::Owned
                            || source.place == result.place
                            || crate::runtime_structural_path_tip(
                                module.types.structural_types.iter(),
                                *graph.place_types.get(&source.place)?,
                                &source.path,
                            )?
                            .id != element
                        {
                            return None;
                        }
                        let index = u64::try_from(index).ok()?;
                        let destination = if stored {
                            DescriptorLocation {
                                root: result.place,
                                path: vec![DescriptorPathSegment::FixedIndex(index)],
                            }
                        } else {
                            location(
                                &graph,
                                result.place,
                                &[StructuralPathSegment::FixedIndex(index)],
                                None,
                            )?
                        };
                        let source = location(&graph, source.place, &source.path, None)?;
                        step.copy_value(source, destination);
                    }
                }
                OperationKind::ElementViewRead {
                    source,
                    index,
                    obligation,
                    path,
                    ..
                } => {
                    if let Some(result) = result {
                        let mut selected = source.path.clone();
                        selected.push(StructuralPathSegment::RuntimeIndex {
                            index: *index,
                            obligation: *obligation,
                        });
                        selected.extend_from_slice(path);
                        graph.contents_transfers.insert(
                            position,
                            descriptor_contents_transfers(
                                &module.types.structural_types,
                                slot_kind,
                                DescriptorContentsOperand {
                                    root: source.place,
                                    root_type: *graph.place_types.get(&source.place)?,
                                    path: &selected,
                                    field: None,
                                },
                                DescriptorContentsOperand {
                                    root: result.place,
                                    root_type: result.structural_type,
                                    path: &[],
                                    field: None,
                                },
                                result.structural_type,
                                false,
                                selector,
                            )?,
                        );
                    } else if operation.result.scalar_ref().is_none() {
                        return None;
                    }
                }
                OperationKind::EstablishRecord { fields }
                | OperationKind::EstablishStructuralCase { fields, .. } => {
                    let is_package = result.is_some_and(|result| {
                        crate::packages::schema(module, result.structural_type).is_ok()
                    });
                    for (field_ordinal, field) in fields.iter().enumerate() {
                        let destination = match &operation.kind {
                            OperationKind::EstablishStructuralCase { result_case, .. } => {
                                let shape = &module.structural_type(result?.structural_type)?.shape;
                                let path = terminal_psi::structural_case_initializer_path(
                                    shape,
                                    *result_case,
                                    field_ordinal,
                                    field.field,
                                )?;
                                location(&graph, result?.place, &path, None)?
                            }
                            _ => location(&graph, result?.place, &[], Some(field.field))?,
                        };
                        if let RecordFieldValue::Scalar { value, .. } = &field.value {
                            step.scalar_value_stores.push((destination.clone(), *value));
                            if scalar_premises
                                && let Some(value) = scalar_expressions.expression(*value)
                            {
                                graph
                                    .scalar_payload_writes
                                    .entry(position)
                                    .or_default()
                                    .push((destination.clone(), value));
                            }
                        }
                        if let Some(source) = field.value.as_structural() {
                            if let Some(source) = location(&graph, source.place, &source.path, None)
                            {
                                if is_package {
                                    let source_type = *graph.place_types.get(&source.root)?;
                                    step.copy_package_field(
                                        &module.types.structural_types,
                                        (source, source_type),
                                        (destination, result?.structural_type),
                                    )?;
                                } else {
                                    step.copy_value(source, destination);
                                }
                            } else {
                                step.may_escape = true;
                            }
                        }
                    }
                }
                OperationKind::CallMachine {
                    contract,
                    structural_arguments,
                    ..
                } => {
                    let contract = crate::references::callable_reference_result(
                        &module.types.structural_types,
                        module.execution.callables.contract(*contract)?,
                    )
                    .inspect_err(|detail| *failure_detail = Some(*detail))
                    .ok()?;
                    // A public callable supplies result origins and access ceilings.
                    // Its unknown body supplies no stored-content summary. Invalidate
                    // only writable argument paths, retaining unrelated storage.
                    let call = public_invocation(
                        operation.id,
                        &module.types.structural_types,
                        slot_kind,
                        &contract,
                        Vec::new(),
                        structural_arguments,
                        result,
                        &graph.place_types,
                    )?;
                    for actual in structural_arguments
                        .iter()
                        .filter(|actual| actual.access != StructuralAccess::SharedBorrow)
                    {
                        step.definitions.extend(writable_descriptor_slots(
                            &module.types.structural_types,
                            &graph.place_types,
                            actual,
                            slot_kind,
                        )?);
                    }
                    if matches!(
                        call.target,
                        DescriptorInvocationTarget::Public {
                            invalidates_contents: true,
                            ..
                        }
                    ) {
                        graph.unresolved_contents_writes.insert(position);
                        step.may_escape = true;
                    }
                    insert_invocation(&mut graph.calls, position, call)?;
                }
                OperationKind::CallDynamic {
                    selector,
                    interface,
                    slot,
                    structural_arguments,
                    arguments,
                    ..
                } => {
                    let effects_machine = selected_effects_machine(
                        module,
                        machine,
                        selector_graph,
                        *selector,
                        *interface,
                        *slot,
                    );
                    let realizations =
                        public_realizations(&module.execution.dynamic_dispatch, *interface, *slot)?;
                    let slot = module
                        .execution
                        .dynamic_dispatch
                        .interface(*interface)?
                        .slots
                        .get(usize::try_from(*slot).ok()?)?;
                    let mut call = public_invocation(
                        operation.id,
                        &module.types.structural_types,
                        slot_kind,
                        slot,
                        realizations.clone(),
                        structural_arguments,
                        result,
                        &graph.place_types,
                    )?;
                    let complete_contents = call.argument_contents.iter().all(Option::is_some);
                    let effects_machine = effects_machine.filter(|_| complete_contents);
                    if let Some(selected) = effects_machine {
                        graph.bind_terminal_native_addresses(
                            tracks_native_addresses,
                            &mut call,
                            module,
                            machine,
                            terminal_graph_machine(machines, selected)?,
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
                    let has_stored_effects = complete_contents
                        && (effects_machine.is_some() || !realizations.is_empty());
                    if !has_stored_effects {
                        for actual in structural_arguments
                            .iter()
                            .filter(|actual| actual.access != StructuralAccess::SharedBorrow)
                        {
                            step.definitions.extend(writable_descriptor_slots(
                                &module.types.structural_types,
                                &graph.place_types,
                                actual,
                                slot_kind,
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
                        graph.unresolved_contents_writes.insert(position);
                        step.may_escape = true;
                    }
                    insert_invocation(&mut graph.calls, position, call)?;
                }
                _ if direct_call.is_some() => {
                    let (callee, structural_arguments) = direct_call?;
                    let returns_reference = result.is_some_and(|result| {
                        terminal_psi::structural_type_contains_reference_by(
                            |id| module.structural_type(id),
                            result.structural_type,
                        )
                    });
                    // A selected call reads its public requirement;
                    // a rigid call reaches the bodiless requirement
                    // itself. Both read one declared lifetime account,
                    // and only a selected body supplies stored effects.
                    let public = if returns_reference {
                        crate::public_reference_result(
                            module,
                            machine.id,
                            callee,
                            operation.required_contract,
                        )
                        .inspect_err(|detail| *failure_detail = Some(*detail))
                        .ok()?
                    } else {
                        crate::requirement_reference_result(module, callee)
                            .inspect_err(|detail| *failure_detail = Some(*detail))
                            .ok()?
                    };
                    let implemented = operation.required_contract.is_some();
                    if let Some(public) = public {
                        if !implemented
                            && let Some(positions) =
                                generic_calls.scoped.and_then(|scope| scope.get(callee))
                        {
                            let formals = &public.contract().structural_parameters;
                            if formals.len() == structural_arguments.len()
                                && formals.iter().zip(structural_arguments).all(
                                    |(formal, actual)| {
                                        positions.contains(&(formal.position as usize))
                                            && formal.access != StructuralAccess::Owned
                                            && formal.access == actual.access
                                            && actual.path.is_empty()
                                            && slot_kind.borrows_inline_storage(
                                                &module.types.structural_types,
                                                actual.place,
                                                formal.structural_type,
                                            )
                                    },
                                )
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
                            &module.types.structural_types,
                            slot_kind,
                            &public,
                            if implemented {
                                vec![callee]
                            } else {
                                Vec::new()
                            },
                            structural_arguments,
                            result,
                            &graph.place_types,
                        )?;
                        if implemented {
                            let arguments = match &operation.kind {
                                OperationKind::BoundaryCall { arguments, .. } => {
                                    arguments.as_slice()
                                }
                                _ => operation.module_invocation()?.arguments,
                            };
                            graph.bind_terminal_native_addresses(
                                tracks_native_addresses,
                                &mut call,
                                module,
                                machine,
                                terminal_graph_machine(machines, callee)?,
                                position,
                                arguments,
                                result,
                            )?;
                        }
                        call.retain_whole_scalar_result_address(module, &public);
                        let complete = call.arguments.iter().all(Option::is_some)
                            && call.argument_contents.iter().all(Option::is_some);
                        if !complete {
                            mark_opaque_call_occupancy(
                                &graph.place_types,
                                &mut graph.unresolved_contents_writes,
                                &mut step,
                                slot_kind,
                                &module.types.structural_types,
                                position,
                                structural_arguments,
                            )?;
                            if matches!(
                                call.target,
                                DescriptorInvocationTarget::Public {
                                    invalidates_contents: true,
                                    ..
                                }
                            ) {
                                graph.unresolved_contents_writes.insert(position);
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
                                && slot_kind.tracks_references()
                                && let Some(result) = result
                            {
                                let inventory = slot_kind.owned_inventory(
                                    &module.types.structural_types,
                                    result.place,
                                    result.structural_type,
                                )?;
                                let lifetime_dependencies = if inventory.unknown_contents.is_empty()
                                {
                                    Vec::new()
                                } else {
                                    replay::retained_input_debts(
                                        &module.types.structural_types,
                                        &public.contract().structural_parameters,
                                    )?
                                };
                                for packet in inventory.unknown_contents {
                                    let path = packet.location.path;
                                    let (last, prefix) = path.split_last()?;
                                    if *last != DescriptorPathSegment::UnknownContents {
                                        return None;
                                    }
                                    let structural_type = descriptor_location_type(
                                        &module.types.structural_types,
                                        result.structural_type,
                                        prefix,
                                    )?;
                                    let produced = crate::descriptors::replay::ProducedContents {
                                        producer: DescriptorInvocationSite {
                                            machine: machine.id,
                                            owner: call.owner,
                                        },
                                        path: path.clone(),
                                        structural_type,
                                        activation_backing: None,
                                        lifetime_dependencies: lifetime_dependencies.clone(),
                                    };
                                    contents.push(DescriptorResultSlot {
                                        path,
                                        origins: vec![DescriptorStoredOrigin::ProducedContents(
                                            produced,
                                        )],
                                    });
                                }
                            }
                        }
                        insert_invocation(&mut graph.calls, position, call)?;
                    } else {
                        let inputs = operation.module_invocation()?;
                        if inputs.callee != callee
                            || inputs.structural_arguments != structural_arguments
                        {
                            return None;
                        }
                        let call = graph.direct_invocation(
                            tracks_native_addresses,
                            machine,
                            position,
                            module,
                            terminal_graph_machine(machines, callee)?,
                            slot_kind,
                            semantic_vocabulary::InvocationSite::Operation(operation.id),
                            inputs,
                            result,
                            selector,
                        )?;
                        if call.arguments.iter().any(Option::is_none) {
                            mark_opaque_call_occupancy(
                                &graph.place_types,
                                &mut graph.unresolved_contents_writes,
                                &mut step,
                                slot_kind,
                                &module.types.structural_types,
                                position,
                                structural_arguments,
                            )?;
                        }
                        insert_invocation(&mut graph.calls, position, call)?;
                    }
                }
                OperationKind::BoundaryCall {
                    boundary,
                    structural_arguments,
                    ..
                } => {
                    if slot_kind == DescriptorSlotKind::AccessOrigins
                        && let Some(plan) =
                            module.access.access_lifecycle_plans.iter().find(|plan| {
                                plan.boundary == *boundary
                                    && plan.operation
                                        == terminal_psi::TerminalAccessLifecycleOperation::View
                            })
                    {
                        let crate::AccessResultContract::View { ready, carrier, .. } =
                            crate::access_result_contract(module, plan).ok()?
                        else {
                            return None;
                        };
                        let result = result?;
                        let shape = &module.structural_type(result.structural_type)?.shape;
                        let path = terminal_psi::structural_case_initializer_path(
                            shape,
                            ready.id,
                            0,
                            ready.fields.first()?.id,
                        )?;
                        let destination = location(&graph, result.place, &path, None)?;
                        graph.originations.entry(position).or_default().push((
                            destination,
                            DescriptorCallOrigin::AccessFormation {
                                machine: machine.id,
                                operation: operation.id,
                                place: result.place,
                                carrier,
                                projection: Projection::new(&[]),
                            },
                        ));
                    }
                    let preserves_access_token = slot_kind == DescriptorSlotKind::AccessOrigins
                        && module.access.access_view_plans.iter().any(|plan| {
                            module
                                .access
                                .access_view_plans
                                .iter()
                                .filter(|other| other.carrier == plan.carrier)
                                .count()
                                == 1
                                && crate::access_ram_plan_correspondence(
                                    &module.types.structural_types,
                                    &module.access.access_view_plans,
                                    plan,
                                    plan.schema,
                                )
                                .is_ok()
                                && plan.fields.iter().any(|field| {
                                    field.operations.iter().any(|accessor| {
                                        accessor.boundary == *boundary
                                            && matches!(
                                                accessor.kind,
                                                terminal_psi::TerminalAccessorKind::Read
                                                    | terminal_psi::TerminalAccessorKind::Write
                                            )
                                    })
                                })
                        });
                    let declaration = module.boundary_machine(*boundary)?;
                    let preparation = match declaration.declaration.as_ref().map(|d| &d.execution) {
                        Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                            language_core::sealed_intrinsics::ActivationOperation::Prepare
                            | language_core::sealed_intrinsics::ActivationOperation::StepFixed
                            | language_core::sealed_intrinsics::ActivationOperation::Resume,
                        )) => Some(super::prepared_owner::invocation(
                            module,
                            machine,
                            operation,
                            declaration,
                            slot_kind,
                            failure_detail,
                            &mut step,
                        )?),
                        _ => None,
                    };
                    if preparation.is_none()
                        && !preserves_access_token
                        && !boundary_call_preserves_descriptor_storage(module, machine, operation)
                    {
                        mark_opaque_call_occupancy(
                            &graph.place_types,
                            &mut graph.unresolved_contents_writes,
                            &mut step,
                            slot_kind,
                            &module.types.structural_types,
                            position,
                            structural_arguments,
                        )?;
                    }
                    let mut declarations = module
                        .interfaces
                        .boundary_machines
                        .iter()
                        .filter(|declaration| declaration.id == *boundary);
                    if let (Some(declaration), None) = (declarations.next(), declarations.next()) {
                        let park = super::boundary_calls::checked_park_anchor(
                            module,
                            machine,
                            operation,
                            declaration,
                        );
                        if let Some(call) = preparation {
                            insert_invocation(&mut graph.calls, position, call)?;
                        } else if let Some(shape) = park
                            && matches!(
                                slot_kind,
                                DescriptorSlotKind::BorrowedStorage
                                    | DescriptorSlotKind::AccessOrigins
                            )
                            && result.is_none_or(|r| {
                                plain_owned_shape(
                                    module.types.structural_types.iter(),
                                    r.structural_type,
                                )
                            })
                        {
                            // The sealed park reads the stored reference, not the
                            // contents it points to. Keep that read at the actual
                            // argument path so its owner's field policy still applies.
                            let [request] = structural_arguments.as_slice() else {
                                return None;
                            };
                            let mut anchor = descriptor_location(
                                &module.types.structural_types,
                                request.place,
                                *graph.place_types.get(&request.place)?,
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
                            needs_invocation_summary = false;
                        } else if slot_kind != DescriptorSlotKind::AccessOrigins {
                            insert_invocation(
                                &mut graph.calls,
                                position,
                                provider_invocation(
                                    operation.id,
                                    &module.types.structural_types,
                                    slot_kind,
                                    declaration,
                                    structural_arguments,
                                    result,
                                    &graph.place_types,
                                )?,
                            )?;
                        }
                    }
                }
                _ => {}
            }
            // Record unresolved invocations only after attempting exact
            // construction; a later cohort cannot overwrite unknown effects.
            if needs_invocation_summary && !graph.calls.contains_key(&position) {
                graph.calls.insert(position, None);
            }
            record_owned_consumption(module, machine, operation, &mut step)?;
            // Borrowing a carrier slot makes a child resource, not
            // another spelling of the parent's permission. Payload
            // and residence still follow the captured address.
            if !matches!(
                operation.kind,
                OperationKind::EstablishReference { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
            ) {
                step.authority_derivations = step.derivations.clone();
            }
            step.successors.push(DescriptorFlowEdge {
                borrowed_header_ends: Box::default(),
                edge: None,
                effects: Vec::new(),
                definitions: Vec::new(),
                target: (block.id, position.1 + 1),
                parameters: Vec::new(),
                bindings: Vec::new(),
            });
            if graph.flow.insert(position, step).is_some() {
                return None;
            }
        }
        *failure_position = None;
        *failure_successor = None;
        *failure_detail = None;
        let position = (block.id, u32::try_from(block.operations.len()).ok()?);
        *failure_position = Some(position);
        let mut step = DescriptorFlowStep::default();
        let mut edge = |identity,
                        target,
                        scalar_arrival: ScalarArrival<'_>,
                        arguments: &[StructuralArgument]|
         -> Option<()> {
            *failure_successor = Some((identity, target));
            let result = (|| -> Result<(), &'static str> {
                let block = exactly_one(machine.blocks.iter(), |block| block.id == target)
                    .ok_or("descriptor arrival has no unique target block")?;
                if arguments.len() != block.structural_parameters.len() {
                    return Err(
                        "descriptor arrival structural arity differs from target parameters",
                    );
                }
                let scalar_bindings = match scalar_arrival {
                    ScalarArrival::Values(arguments) => {
                        if arguments.len() != block.parameters.len() {
                            return Err(
                                "descriptor arrival scalar arity differs from target parameters",
                            );
                        }
                        block.parameters.iter().zip(arguments).map(|(parameter, actual)| {
                            let value = scalar_expressions.expression(*actual)
                                .ok_or("descriptor arrival scalar operand has no current typed expression")?;
                            if value.scalar_type() != parameter.scalar_type {
                                return Err("descriptor arrival scalar type differs from target parameter");
                            }
                            Ok((parameter.id, value))
                        }).collect::<Result<Vec<_>, _>>()?
                    }
                    ScalarArrival::CasePayload {
                        source,
                        path,
                        case,
                        fields,
                    } => {
                        if fields.len() != block.parameters.len() {
                            return Err(
                                "descriptor arrival case payload arity differs from target parameters",
                            );
                        }
                        let root = *graph
                            .place_types
                            .get(&source)
                            .ok_or("descriptor arrival case payload has no declared source type")?;
                        let captured = super::scalar_contracts::case_payload_scalar_types(
                            &module.types.structural_types,
                            root,
                            path,
                            case,
                            fields,
                        )?;
                        if captured
                            .iter()
                            .zip(&block.parameters)
                            .any(|(actual, parameter)| *actual != parameter.scalar_type)
                        {
                            return Err(
                                "descriptor arrival case payload type differs from target parameter",
                            );
                        }
                        Vec::new()
                    }
                };
                graph
                    .payload_scalar_bindings
                    .entry(position)
                    .or_default()
                    .push(scalar_bindings);
                let parameters = block
                    .structural_parameters
                    .iter()
                    .map(|parameter| DescriptorLocation::whole(parameter.place))
                    .collect::<Vec<_>>();
                let mut bindings = Vec::new();
                let mut definitions = Vec::new();
                for (argument, parameter) in arguments.iter().zip(&block.structural_parameters) {
                    if argument.access != parameter.access {
                        return Err("descriptor arrival access differs from target parameter");
                    }
                    let source = if let Some(source) =
                        location(&graph, argument.place, &argument.path, None)
                    {
                        DescriptorFlowSource::Location(source)
                    } else {
                        DescriptorFlowSource::from_query(
                            argument.place,
                            descriptor_contents_query(
                                &module.types.structural_types,
                                argument.place,
                                *graph.place_types.get(&argument.place).ok_or(
                                    "descriptor arrival structural source has no declared type",
                                )?,
                                &argument.path,
                                None,
                            ),
                        )
                    };
                    step.inputs.push((Some(source.observation()), None));
                    if parameter.access == StructuralAccess::Owned
                        && parameter.multiplicity != StructuralMultiplicity::Unrestricted
                    {
                        definitions.push(source.observation());
                    }
                    let mut binding = DescriptorFlowBinding::new(
                        source,
                        DescriptorLocation::whole(parameter.place),
                        argument.access,
                        parameter.access,
                    )
                    .ok_or("descriptor arrival has no valid source-to-parameter binding")?;
                    if binding.source.exact_location().is_none()
                        && let Some(index) = argument
                            .path
                            .iter()
                            .position(|step| step.runtime_index().is_some())
                    {
                        let descriptor =
                            location(&graph, argument.place, &argument.path[..index], None).ok_or(
                                "descriptor arrival indexed source has no exact descriptor prefix",
                            )?;
                        binding.captured_storage = Some((
                            descriptor,
                            Projection::new(&argument.path[index..]).at(position),
                        ));
                    }
                    binding.source_access = crate::structural_projection_authority(
                        machine,
                        &module.types.structural_types,
                        argument,
                    )
                    .ok_or(
                        "descriptor arrival structural source has no exact projection authority",
                    )?;
                    if binding.source.exact_location().is_none() {
                        let types = &module.types.structural_types;
                        let parent_type = binding.indexed_borrow_source().and_then(|parent| {
                            let root = *graph.place_types.get(&parent.root)?;
                            let view = descriptor_location_type(types, root, &parent.path)?;
                            find_structural_type(types, view)
                        });
                        // The successor holds the indexed address and the
                        // element's loan observations. Moving them into a local
                        // header keeps its source live through uses of that header.
                        let tracked_element = matches!(
                            parent_type.map(|declaration| &declaration.shape),
                            Some(StructuralTypeShape::ElementView { element, .. })
                                if *element == parameter.structural_type
                        ) && slot_kind
                            .owned_inventory(types, parameter.place, parameter.structural_type)
                            .is_some();
                        step.may_escape |= !tracked_element;
                    }
                    bindings.push(binding);
                }
                step.successors.push(DescriptorFlowEdge {
                    borrowed_header_ends: Box::default(),
                    edge: None,
                    effects: Vec::new(),
                    definitions,
                    target: (target, 0),
                    parameters,
                    bindings,
                });
                Ok(())
            })();
            if let Err(detail) = result {
                *failure_detail = Some(detail);
                return None;
            }
            *failure_successor = None;
            Some(())
        };
        match &block.terminator {
            Terminator::Jump {
                edge: identity,
                target,
                arguments,
                structural_arguments,
                ..
            } => edge(
                *identity,
                *target,
                ScalarArrival::Values(arguments),
                structural_arguments,
            )?,
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                for successor in [when_true, when_false] {
                    edge(
                        successor.edge,
                        successor.target,
                        ScalarArrival::Values(&successor.arguments),
                        &successor.structural_arguments,
                    )?;
                }
            }
            Terminator::StructuralCase {
                source,
                path,
                cases,
            } => {
                for case in cases {
                    edge(
                        case.edge,
                        case.target,
                        ScalarArrival::CasePayload {
                            source: *source,
                            path,
                            case: case.case,
                            fields: &case.payload_fields,
                        },
                        &case.structural_arguments,
                    )?;
                }
            }
            Terminator::ReturnStructural { source, .. } => {
                let mut uninhabited_exit = false;
                if let Some(returns) = &mut graph.returns {
                    *failure_detail =
                        Some("descriptor structural return source has no declared type");
                    let actual = machine.structural_place_type(*source)?;
                    *failure_detail =
                        Some("descriptor structural return has no declared structural result");
                    let expected = machine.result.structural()?.structural_type;
                    if actual != expected {
                        // Match `ReturnSources::validate_return`: an owned `ProvedEmpty`
                        // value terminates control without producing a normal result of
                        // `expected`, so treat it like `EliminateEmpty`.
                        let uninhabited = crate::inhabitation::Inhabitation::prepare(
                            &crate::inhabitation::TerminalContracts::new(
                                module.types.structural_types.iter(),
                            ),
                        )
                        .ok()
                        .zip(crate::normal_completion::ReturnSources::new(machine).ok())
                        .and_then(|(inhabitation, sources)| {
                            sources
                                .is_uninhabited_return(&block.terminator, &inhabitation)
                                .ok()
                        })
                        .unwrap_or(false);
                        if !uninhabited {
                            *failure_detail = Some(
                                "descriptor structural return source type differs from declared result",
                            );
                            return None;
                        }
                        uninhabited_exit = true;
                    } else {
                        returns.push((position, DescriptorLocation::whole(*source)));
                    }
                }
                step.inputs
                    .push((Some(DescriptorLocation::whole(*source)), None));
                if !uninhabited_exit {
                    step.may_escape = true;
                    graph.normal_exits.push(position);
                }
            }
            Terminator::Crash { .. } | Terminator::EliminateEmpty { .. } => {}
            Terminator::ExternalCompletion {
                structural_arguments,
                ..
            }
            | Terminator::InvokeNoNormal {
                structural_arguments,
                ..
            } => {
                let call = if let Some(inputs) = block.terminator.module_invocation()
                    && inputs.required_contract.is_none()
                    && let Some(callee) = terminal_graph_machine(machines, inputs.callee)
                {
                    *failure_detail =
                        Some("descriptor terminal invocation does not match its callee header");
                    Some(graph.direct_invocation(
                        tracks_native_addresses,
                        machine,
                        position,
                        module,
                        callee,
                        slot_kind,
                        semantic_vocabulary::InvocationSite::InvokeNoNormal(
                            block.terminator.edge(),
                        ),
                        inputs,
                        None,
                        selector,
                    )?)
                } else {
                    None
                };
                if call.as_ref().is_none_or(|call| {
                    !call.arguments.iter().all(Option::is_some)
                        || matches!(
                            call.target,
                            DescriptorInvocationTarget::Public {
                                invalidates_contents: true,
                                ..
                            }
                        )
                }) {
                    // An absent result never proves that a call writes
                    // nothing. Unknown and public calls keep the same
                    // conservative invalidation until their owner serves them.
                    graph.unresolved_contents_writes.insert(position);
                }
                match call {
                    Some(call) => {
                        *failure_detail = Some(
                            "descriptor terminal invocation conflicts with an existing call at this site",
                        );
                        insert_invocation(&mut graph.calls, position, call)?;
                    }
                    None => {
                        graph.calls.insert(position, None);
                    }
                }
                for argument in structural_arguments {
                    if let Some(source) = location(&graph, argument.place, &argument.path, None) {
                        step.inputs.push((Some(source), None));
                    } else {
                        step.inputs
                            .push((Some(DescriptorLocation::whole(argument.place)), None));
                    }
                }
                step.may_escape = true;
            }
            _ => {
                graph.normal_exits.push(position);
            }
        }
        for (edge, actions) in block.terminator.cleanup_rosters() {
            for (action_ordinal, action) in actions.iter().enumerate() {
                if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                    let callee = crate::nominal_cleanup::owned_target(
                        module.types.structural_types.iter(),
                        module.machines.iter(),
                        cleanup,
                    )
                    .inspect_err(|reason| *failure_detail = Some(*reason))
                    .ok()?;
                    *failure_detail =
                        Some("descriptor terminal cleanup subject has no declared root type");
                    let root = *graph.place_types.get(&cleanup.subject.place)?;
                    *failure_detail =
                        Some("descriptor terminal cleanup subject has no exact projected type");
                    if crate::runtime_structural_path_tip(
                        module.types.structural_types.iter(),
                        root,
                        &cleanup.subject.path,
                    )?
                    .id != cleanup.structural_type
                    {
                        *failure_detail = Some(
                            "descriptor terminal cleanup subject type differs from its declared carrier",
                        );
                        return None;
                    }
                    *failure_detail =
                        Some("descriptor terminal cleanup action ordinal is out of range");
                    let action_ordinal = u32::try_from(action_ordinal).ok()?;
                    *failure_detail =
                        Some("descriptor terminal cleanup has no exact invocation correspondence");
                    let call = machine_invocation(
                        DescriptorInvocationOwner::Cleanup {
                            edge,
                            action_ordinal,
                        },
                        &module.types.structural_types,
                        slot_kind,
                        callee,
                        std::slice::from_ref(&cleanup.subject),
                        None,
                        std::iter::once(Some(root)),
                    )?;
                    // A known cleanup requires the same exact actual
                    // correspondence as a source call. An opaque frame
                    // cannot replace its retained executable effects.
                    if call.arguments.iter().any(Option::is_none)
                        || call.argument_contents.iter().any(Option::is_none)
                    {
                        *failure_detail = Some(
                            "descriptor terminal cleanup has unresolved actual backing or contents",
                        );
                        return None;
                    }
                    step.inputs.extend(
                        call.arguments
                            .iter()
                            .flatten()
                            .cloned()
                            .map(|input| (Some(input), None)),
                    );
                    *failure_detail = Some(
                        "descriptor terminal cleanup conflicts with an existing call at this site",
                    );
                    insert_invocation(&mut graph.calls, position, call)?;
                }
            }
        }
        // Selected-edge disposal is a real carrier disposition.
        // Keep its definitions apart from the destination roster:
        // every binding reads the old frontier before both are killed.
        let selected = block.terminator.successor_edges();
        if selected.len() != step.successors.len() {
            *failure_detail =
                Some("descriptor terminator successor count differs from reconstructed arrivals");
            return None;
        }
        for ((identity, target), edge) in selected.into_iter().zip(&mut step.successors) {
            *failure_successor = Some((identity, target));
            if edge.target != (target, 0) {
                *failure_detail = Some(
                    "descriptor terminator successor target differs from reconstructed arrival",
                );
                return None;
            }
            edge.edge = Some(identity);
            *failure_detail = Some("descriptor terminator successor has no exact cleanup roster");
            let (_, cleanup) = block
                .terminator
                .cleanup_rosters()
                .find(|(at, _)| *at == identity)?;
            for action in cleanup {
                *failure_detail =
                    Some("descriptor terminator cleanup has no exact disposal location");
                edge.definitions
                    .push(location(&graph, action.place(), action.path(), None)?);
            }
            edge.definitions.sort();
            edge.definitions.dedup();
            *failure_successor = None;
        }
        // The case test reads its tag. An argument on that same edge can still
        // expose the whole value, as can a terminal invocation or cleanup.
        for argument in block
            .terminator
            .successor_block_arguments()
            .into_iter()
            .flatten()
            .chain(
                block
                    .terminator
                    .declared_invocation()
                    .into_iter()
                    .flat_map(|(_, call)| call.structural_arguments),
            )
        {
            local_homes.observe(argument.place, None);
            private_tags.observe(
                argument.place,
                location(&graph, argument.place, &argument.path, None).as_ref(),
            );
        }
        for (_, actions) in block.terminator.cleanup_rosters() {
            for action in actions {
                if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action {
                    local_homes.observe(cleanup.subject.place, None);
                    private_tags.observe(
                        cleanup.subject.place,
                        location(&graph, cleanup.subject.place, &cleanup.subject.path, None)
                            .as_ref(),
                    );
                }
            }
        }
        if let Terminator::StructuralCase {
            source,
            path,
            cases,
        } = &block.terminator
        {
            *failure_detail = Some("descriptor case terminator has no checked subject projection");
            let subject = match location(&graph, *source, path, None) {
                Some(location) => DescriptorFlowSource::Location(location),
                None => {
                    DescriptorFlowSource::Contents(super::contents::descriptor_contents_query_with(
                        &module.types.structural_types,
                        *source,
                        *graph.place_types.get(source)?,
                        path,
                        None,
                        |value| scalar_expressions.expression(value),
                    )?)
                }
            };
            graph.case_successors.insert(
                position,
                cases
                    .iter()
                    .map(|case| {
                        (
                            DescriptorCasePredicate {
                                subject: subject.clone(),
                                case: case.case,
                            },
                            true,
                        )
                    })
                    .collect(),
            );
        }
        if let Terminator::Conditional { condition, .. } = &block.terminator
            && let Some(term) = scalar_expressions.expression(*condition)
        {
            graph.payload_edge_predicates.insert(
                position,
                [true, false]
                    .into_iter()
                    .map(|polarity| {
                        Some(semantic_vocabulary::Proposition::Equal(
                            ScalarTerm::Boolean(polarity),
                            term.clone(),
                        ))
                    })
                    .collect(),
            );
        }
        if graph.normal_exits.contains(&position) {
            for parameter in &machine.structural_parameters {
                if matches!(
                    parameter.access,
                    terminal_psi::exclusive_borrow_pair_pattern!()
                ) {
                    *failure_detail =
                        Some("descriptor normal exit has no complete borrowed parameter slots");
                    let inventory = slot_kind.inventory(
                        &module.types.structural_types,
                        parameter.place,
                        parameter.structural_type,
                    )?;
                    step.inputs
                        .extend(inventory.slots.into_iter().map(|input| (Some(input), None)));
                    for contents in inventory.unknown_contents {
                        if contents.kind != super::UnknownContentsKind::Value {
                            return None;
                        }
                        let mut carrier = contents.location;
                        if carrier.path.pop()? != DescriptorPathSegment::UnknownContents {
                            return None;
                        }
                        // Handback owes the intact unknown value. It
                        // does not resolve or end a hidden referent.
                        step.inputs.push((Some(carrier), None));
                    }
                }
            }
        }
        if graph.flow.insert(position, step).is_some() {
            *failure_detail =
                Some("descriptor terminator repeats an existing storage-flow position");
            return None;
        }
    }
    graph.private_storage.case_tags = private_tags.finish();
    graph.private_storage.unexposed_locals = local_homes
        .finish()
        .into_iter()
        .map(|location| location.root)
        .collect();
    graph.finish_index_literals()
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CapturedBacking {
    StorageAddress,
    DescriptorPayload,
    AccessInterpretation,
    ByteWindow,
}

pub(crate) fn captured_storage_source(
    types: &[StructuralTypeDeclaration],
    source: PlaceId,
    path: &[StructuralPathSegment],
    root_type: StructuralTypeId,
    position: DescriptorPosition,
) -> Option<(DescriptorLocation, Option<Projection>, CapturedBacking)> {
    let prefix_length = path
        .iter()
        .position(|segment| matches!(segment, StructuralPathSegment::RuntimeIndex { .. }))
        .unwrap_or(path.len());
    let location = descriptor_location(types, source, root_type, &path[..prefix_length], None)?;
    if prefix_length == path.len() {
        return Some((location, None, CapturedBacking::StorageAddress));
    }
    let prefix_type = descriptor_location_type(types, root_type, &location.path)?;
    let suffix = &path[prefix_length..];
    let prefix_shape = &find_structural_type(types, prefix_type)?.shape;
    let capture = if matches!(prefix_shape, StructuralTypeShape::ByteSequence(_)) {
        CapturedBacking::ByteWindow
    } else if plain_owned_shape(types.iter(), prefix_type) {
        CapturedBacking::StorageAddress
    } else if is_descriptor(types.iter(), prefix_type) {
        CapturedBacking::DescriptorPayload
    } else if crate::access::access_view_plans::is_access_projection_shape(types, prefix_type) {
        CapturedBacking::AccessInterpretation
    } else {
        return None;
    };
    if matches!(capture, CapturedBacking::ByteWindow)
        && suffix.iter().any(|segment| {
            !matches!(
                segment,
                StructuralPathSegment::RuntimeIndex { .. } | StructuralPathSegment::FixedIndex(_)
            )
        })
    {
        return None;
    }
    if crate::runtime_structural_path_tip(types.iter(), prefix_type, suffix).is_none()
        && crate::primitive_projection_type(types.iter(), prefix_type, suffix).is_none()
    {
        return None;
    }
    Some((
        location,
        Some(Projection::new(suffix).at(position)),
        capture,
    ))
}
impl DescriptorMachine {
    /// Bind a scalar actual using the cut where its address was exposed. Remaining scalar
    /// formals are carried to the enclosing caller until backing becomes known.
    pub fn native_address_actual<'a>(
        &self,
        types: &[StructuralTypeDeclaration],
        _position: DescriptorPosition,
        parameter: ValueId,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<NativeAddressActual> {
        Some(NativeAddressActual {
            parameter,
            exact,
            parameters,
            opaque,
            sources: sources
                .into_iter()
                .map(|(at, source)| self.native_observation(types, at, source))
                .collect::<Option<Vec<_>>>()?,
        })
    }

    fn native_observation(
        &self,
        types: &[StructuralTypeDeclaration],
        at: DescriptorPosition,
        source: &StructuralArgument,
    ) -> Option<NativeAddressObservation> {
        let root = *self.place_types.get(&source.place)?;
        let (location, projection, capture) =
            captured_storage_source(types, source.place, &source.path, root, at)?;
        Some(NativeAddressObservation {
            at,
            location,
            projection,
            storage_address: capture == CapturedBacking::StorageAddress,
            pointee: crate::runtime_structural_path_tip(types.iter(), root, &source.path)
                .map(|row| row.id),
        })
    }

    /// A known address follows the storage that produced it. A native address
    /// whose backing the caller asserts has its own formation identity.
    #[allow(clippy::too_many_arguments)]
    pub fn native_address_borrow<'a>(
        &mut self,
        types: &[StructuralTypeDeclaration],
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        operation: semantic_vocabulary::OperationId,
        result: &terminal_psi::StructuralOperationResult,
        sources: impl IntoIterator<Item = (DescriptorPosition, &'a StructuralArgument)>,
        exact: bool,
        parameters: Vec<ValueId>,
        opaque: bool,
    ) -> Option<()> {
        let destination = DescriptorLocation::whole(result.place);
        let StructuralTypeShape::Reference { referent, .. } =
            find_structural_type(types, result.structural_type)?.shape
        else {
            return None;
        };
        let mut known = false;
        let mut needs_native_formation = false;
        let mut reads = Vec::new();
        for (at, source) in sources {
            known = true;
            let mut observed = self.native_observation(types, at, source)?;
            let enclosing = !exact || observed.pointee != Some(referent);
            needs_native_formation |= enclosing;
            if enclosing {
                observed.projection = Some(
                    observed
                        .projection
                        .unwrap_or_else(|| Projection::new(&[]))
                        .into_native_enclosing_storage(),
                );
            }
            reads.push(observed);
        }
        if known {
            step.native_borrow = Some(Box::new((destination.clone(), reads)));
        }
        let origins = self.originations.entry(position).or_default();
        origins.retain(|(location, _)| location != &destination);
        if !known || opaque || needs_native_formation || !parameters.is_empty() {
            origins.push((
                destination,
                DescriptorCallOrigin::NativeAddress {
                    opaque,
                    exact_parameters: exact,
                    parameters,
                    machine: self.id,
                    operation,
                    place: result.place,
                    carrier: result.structural_type,
                    projection: Projection::new(&[]),
                },
            ));
        }
        Some(())
    }

    /// A mutability upgrade derives a new exclusive loan of the same referent.
    /// The receiver's reference retains its bound and its actual input provenance.
    pub fn mutability_upgrade(
        &mut self,
        types: &[StructuralTypeDeclaration],
        position: DescriptorPosition,
        step: &mut DescriptorFlowStep,
        source: &StructuralArgument,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Option<()> {
        let query = descriptor_contents_query(
            types,
            source.place,
            *self.place_types.get(&source.place)?,
            &source.path,
            None,
        )?;
        let source = query.observation();
        let destination = DescriptorLocation::whole(result.place);
        step.replace_value_inputs([source.clone()]);
        step.derivations.push((source.clone(), destination.clone()));
        if let Some(origins) = self.originations.get_mut(&position) {
            origins.retain(|(location, _)| location != &destination);
        }
        self.contents_queries
            .insert((position, source.clone(), destination.clone()), query);
        self.projections
            .insert((position, source, destination), Projection::upgraded());
        Some(())
    }
}

fn destination_root(kind: &OperationKind) -> Option<&PlaceId> {
    match kind {
        OperationKind::EstablishByteSequenceLiteral { destination, .. } => Some(destination),
        _ => None,
    }
}

fn mark_opaque_call_occupancy(
    place_types: &BTreeMap<PlaceId, StructuralTypeId>,
    unresolved_contents_writes: &mut BTreeSet<DescriptorPosition>,
    step: &mut DescriptorFlowStep,
    slot_kind: DescriptorSlotKind,
    types: &[StructuralTypeDeclaration],
    position: DescriptorPosition,
    actuals: &[StructuralArgument],
) -> Option<()> {
    step.may_escape = true;
    if actuals.iter().any(|actual| {
        place_types.get(&actual.place).is_none_or(|root_type| {
            slot_kind.may_write_indirect_contents(types, *root_type, actual)
        })
    }) {
        unresolved_contents_writes.insert(position);
    }
    for actual in actuals
        .iter()
        .filter(|actual| actual.access != StructuralAccess::SharedBorrow)
    {
        step.definitions.extend(slot_kind.slots(
            types,
            actual.place,
            *place_types.get(&actual.place)?,
        )?);
    }
    Some(())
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
            let sources = super::unchanged_stored_scalar_sources(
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
                    super::scalar_storage_writes(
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
    let target = super::selected_stored_effects_row(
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
