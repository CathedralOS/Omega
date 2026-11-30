/*
We adapt current abstract and optimization-unit function bodies into cohort
descriptor flow graphs (`DescriptorMachine`) for views, ordinary references,
and borrowed storage. By reconstructing place definitions, scalar payload reads
and writes, call guarantees, and escaped-invocation invalidations directly from
current operations rather than retained source summaries, we let optimization
and target-lowering consumers query returned descriptor origins and access
results after transformations have mutated the program.
*/

use abstract_operations::{AbstractOperation as O, StructuralCopyPath};
use optimization_unit::PsiOptimizationFunction;
use semantic_vocabulary::{MachineId, PlaceId, StructuralPlaceKind};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use terminal_psi::{
    BoundaryMachineDeclaration, StructuralAccess, StructuralArgument, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape,
};
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_lifetimes::{
    DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowSource, DescriptorFlowStep,
    DescriptorLocation, descriptor_location,
};
use terminal_semantics::descriptor_results::{
    self as kernel, DescriptorDefinition, DescriptorInvocationOwner, DescriptorMachine,
    DescriptorMachineSignature, DescriptorPlace, machine_invocation_for_signature,
    writable_descriptor_slots,
};

pub mod access_results;
pub(crate) mod scalar_expressions;
use crate::unit_validation::operation_contracts::structural_source_contract;
use abstract_operations::AbstractFunction;
use optimization_unit::OptimizationNode;
use optimization_unit::reconstruct_psi_optimization_function_seed;
use scalar_expressions::ScalarExpressions;
use semantic_vocabulary::BlockId;
use semantic_vocabulary::StructuralTypeId;
use semantic_vocabulary::ValueId;
use terminal_psi::TerminalDynamicDispatchCatalog;
use terminal_semantics::descriptor_lifetimes::canonical_descriptor_location;
use terminal_semantics::runtime_structural_path_tip;

pub fn abstract_reference_catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function AbstractFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    dynamic_dispatch: &TerminalDynamicDispatchCatalog,
    callables: &terminal_psi::TerminalCallableCatalog,
) -> Option<Vec<DescriptorMachine>> {
    abstract_graph_with_slots(
        functions,
        boundaries,
        types,
        dynamic_dispatch,
        callables,
        kernel::DescriptorSlotKind::References,
    )
}

fn abstract_graph_with_slots<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function AbstractFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    dynamic_dispatch: &TerminalDynamicDispatchCatalog,
    callables: &terminal_psi::TerminalCallableCatalog,
    slot_kind: kernel::DescriptorSlotKind,
) -> Option<Vec<DescriptorMachine>> {
    let raw_functions = functions.into_iter().collect::<Vec<_>>();
    let functions = if worker_budget::current_workers() > 1 && raw_functions.len() >= 2 {
        use rayon::prelude::*;
        raw_functions
            .par_iter()
            .map(|f| reconstruct_psi_optimization_function_seed(f))
            .collect::<Result<Vec<_>, _>>()
            .ok()?
    } else {
        raw_functions
            .into_iter()
            .map(reconstruct_psi_optimization_function_seed)
            .collect::<Result<Vec<_>, _>>()
            .ok()?
    };
    catalog_graph(
        functions.iter(),
        boundaries,
        types,
        dynamic_dispatch,
        callables,
        |_, node| Some(Cow::Borrowed(&node.operation)),
        slot_kind,
        |_, _| false,
    )
}

pub fn abstract_reference_catalog_graph_with_boundary_preservation<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function AbstractFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    dynamic_dispatch: &TerminalDynamicDispatchCatalog,
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    preserves_boundary: impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool + Sync,
) -> Option<Vec<DescriptorMachine>> {
    let raw_functions = functions.into_iter().collect::<Vec<_>>();
    let functions = if worker_budget::current_workers() > 1 && raw_functions.len() >= 2 {
        use rayon::prelude::*;
        raw_functions
            .par_iter()
            .map(|f| reconstruct_psi_optimization_function_seed(f))
            .collect::<Result<Vec<_>, _>>()
            .ok()?
    } else {
        raw_functions
            .into_iter()
            .map(reconstruct_psi_optimization_function_seed)
            .collect::<Result<Vec<_>, _>>()
            .ok()?
    };
    optimized_reference_catalog_graph_with_boundary_preservation(
        functions.iter(),
        boundaries,
        types,
        dynamic_dispatch,
        callables,
        operation,
        preserves_boundary,
    )
}

pub fn optimized_catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    dynamic_dispatch: &TerminalDynamicDispatchCatalog,
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
) -> Option<Vec<DescriptorMachine>> {
    catalog_graph(
        functions,
        boundaries,
        types,
        dynamic_dispatch,
        callables,
        operation,
        kernel::DescriptorSlotKind::Views,
        |_, _| false,
    )
}

pub fn optimized_reference_catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    dynamic_dispatch: &TerminalDynamicDispatchCatalog,
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
) -> Option<Vec<DescriptorMachine>> {
    optimized_reference_catalog_graph_with_boundary_preservation(
        functions,
        boundaries,
        types,
        dynamic_dispatch,
        callables,
        operation,
        |_, _| false,
    )
}

pub fn optimized_reference_catalog_graph_with_boundary_preservation<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    dynamic_dispatch: &TerminalDynamicDispatchCatalog,
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    preserves_boundary: impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool + Sync,
) -> Option<Vec<DescriptorMachine>> {
    catalog_graph(
        functions,
        boundaries,
        types,
        dynamic_dispatch,
        callables,
        operation,
        kernel::DescriptorSlotKind::References,
        preserves_boundary,
    )
}

fn catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    dynamic_dispatch: &TerminalDynamicDispatchCatalog,
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    slot_kind: kernel::DescriptorSlotKind,
    preserves_boundary: impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool + Sync,
) -> Option<Vec<DescriptorMachine>> {
    let functions = functions.into_iter().collect::<Vec<_>>();
    let boundaries = boundaries.into_iter().collect::<Vec<_>>();
    let mut identities = BTreeSet::new();
    for function in &functions {
        if !identities.insert(function.machine) {
            return None;
        }
    }
    let track_native_address_effects = functions.iter().any(|function| {
        function
            .block_nodes()
            .any(|node| matches!(node.operation, O::BorrowAt { .. }))
    });
    let parallel = worker_budget::current_workers() > 1 && functions.len() >= 2;
    let initial = if parallel {
        use rayon::prelude::*;
        functions
            .par_iter()
            .map(|function| {
                adapt(
                    types,
                    &boundaries,
                    dynamic_dispatch,
                    callables,
                    &functions,
                    function,
                    &operation,
                    slot_kind,
                    &preserves_boundary,
                    None,
                    track_native_address_effects,
                )
            })
            .collect::<Option<Vec<_>>>()?
    } else {
        functions
            .iter()
            .map(|function| {
                adapt(
                    types,
                    &boundaries,
                    dynamic_dispatch,
                    callables,
                    &functions,
                    function,
                    &operation,
                    slot_kind,
                    &preserves_boundary,
                    None,
                    track_native_address_effects,
                )
            })
            .collect::<Option<Vec<_>>>()?
    };
    let dynamic_indices: Vec<usize> = functions
        .iter()
        .enumerate()
        .filter_map(|(idx, function)| {
            function
                .block_nodes()
                .any(|node| {
                    operation(function, node).is_some_and(|op| {
                        matches!(
                            op.as_ref(),
                            O::CallStructural {
                                callee: abstract_operations::AbstractCallTarget::Dynamic { .. },
                                ..
                            }
                        )
                    })
                })
                .then_some(idx)
        })
        .collect();
    if dynamic_indices.is_empty() {
        return Some(initial);
    }
    let updated = if parallel && dynamic_indices.len() >= 2 {
        use rayon::prelude::*;
        dynamic_indices
            .par_iter()
            .map(|&idx| {
                adapt(
                    types,
                    &boundaries,
                    dynamic_dispatch,
                    callables,
                    &functions,
                    functions[idx],
                    &operation,
                    slot_kind,
                    &preserves_boundary,
                    Some(&initial),
                    track_native_address_effects,
                )
            })
            .collect::<Option<Vec<_>>>()?
    } else {
        dynamic_indices
            .iter()
            .map(|&idx| {
                adapt(
                    types,
                    &boundaries,
                    dynamic_dispatch,
                    callables,
                    &functions,
                    functions[idx],
                    &operation,
                    slot_kind,
                    &preserves_boundary,
                    Some(&initial),
                    track_native_address_effects,
                )
            })
            .collect::<Option<Vec<_>>>()?
    };
    let mut result = initial;
    for (idx, machine) in dynamic_indices.into_iter().zip(updated) {
        result[idx] = machine;
    }
    Some(result)
}

fn record_escaped_invocation(
    place_types: &BTreeMap<PlaceId, StructuralTypeId>,
    unresolved_contents_writes: &mut BTreeSet<(BlockId, u32)>,
    step: &mut DescriptorFlowStep,
    types: &[StructuralTypeDeclaration],
    structural_arguments: &[StructuralArgument],
    slot_kind: kernel::DescriptorSlotKind,
    position: (BlockId, u32),
) -> Option<()> {
    if structural_arguments.iter().any(|actual| {
        place_types.get(&actual.place).is_none_or(|root_type| {
            slot_kind.may_write_indirect_contents(types, *root_type, actual)
        })
    }) {
        unresolved_contents_writes.insert(position);
    }
    for actual in structural_arguments
        .iter()
        .filter(|actual| actual.access != StructuralAccess::SharedBorrow)
    {
        step.definitions.extend(writable_descriptor_slots(
            types,
            place_types,
            actual,
            slot_kind,
        )?);
    }
    Some(())
}

fn adapt(
    types: &[StructuralTypeDeclaration],
    boundaries: &[&BoundaryMachineDeclaration],
    dynamic_dispatch: &TerminalDynamicDispatchCatalog,
    callables: &terminal_psi::TerminalCallableCatalog,
    functions: &[&PsiOptimizationFunction],
    function: &PsiOptimizationFunction,
    operation_projection: &impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>,
    slot_kind: kernel::DescriptorSlotKind,
    preserves_boundary: &impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool,
    selector_graph: Option<&[DescriptorMachine]>,
    track_native_address_effects: bool,
) -> Option<DescriptorMachine> {
    let scalar_expressions = ScalarExpressions::new(function);
    let selector = |value| {
        kernel::entry_selector(scalar_expressions.expression(value)?, |id| {
            scalar_expressions.is_formal(id)
        })
    };
    let mut graph = DescriptorMachine {
        id: function.machine,
        entry: (function.entry, 0),
        returns: function
            .result
            .structural()
            .filter(|result| {
                slot_kind.tracks_returned_value(types, result.place, result.structural_type)
            })
            .map(|_| Vec::new()),
        places: Vec::new(),
        place_types: BTreeMap::new(),
        flow: BTreeMap::new(),
        case_constructors: BTreeMap::new(),
        case_successors: BTreeMap::new(),
        originations: BTreeMap::new(),
        projections: BTreeMap::new(),
        contents_queries: BTreeMap::new(),
        contents_transfers: BTreeMap::new(),
        payload_invalidations: BTreeMap::new(),
        payload_producers: BTreeMap::new(),
        payload_entry_predicates: function.verified_contract.as_ref().and_then(|contract| {
            Some((
                semantic_vocabulary::PropositionContext::from_value_types_and_places(
                    function
                        .parameters
                        .iter()
                        .map(|value| (value.value, value.scalar_type))
                        .chain(
                            contract
                                .erased_scalar_formals
                                .iter()
                                .map(|value| (value.id, value.scalar_type)),
                        ),
                    function
                        .structural_places
                        .iter()
                        .map(|place| (place.id, place.kind)),
                )
                .ok()?,
                contract.requires.clone(),
            ))
        }),
        scalar_payload_writes: BTreeMap::new(),
        scalar_payload_reads: BTreeMap::new(),
        unsigned_index_literals: Vec::new(),
        payload_scalar_definitions: BTreeMap::new(),
        payload_scalar_postconditions: BTreeMap::new(),
        payload_scalar_parameters: BTreeMap::new(),
        payload_edge_predicates: BTreeMap::new(),
        payload_scalar_bindings: BTreeMap::new(),
        private_storage: Default::default(),
        unresolved_contents_writes: BTreeSet::new(),
        storage_derivations: BTreeSet::new(),
        calls: BTreeMap::new(),
        normal_exits: Vec::new(),
    };
    let declaration = |place| {
        let mut matching = function
            .structural_places
            .iter()
            .filter(|row| row.id == place);
        let row = matching.next()?;
        matching.next().is_none().then_some(row)
    };
    for (position, parameter) in function.structural_parameters.iter().enumerate() {
        if declaration(parameter.place)?.kind
            != (StructuralPlaceKind::Parameter {
                position: parameter.position,
            })
        {
            return None;
        }
        if graph
            .place_types
            .insert(parameter.place, parameter.structural_type)
            .is_some()
        {
            return None;
        }
        graph.places.push(DescriptorPlace {
            producer: None,
            place: parameter.place,
            definition: DescriptorDefinition::Parameter {
                position,
                access: parameter.access,
                structural_type: parameter.structural_type,
            },
        });
    }
    for block in &function.blocks {
        graph.payload_scalar_parameters.insert(
            block.id,
            block.parameters.iter().map(|value| value.value).collect(),
        );
        for (position, parameter) in block.structural_parameters.iter().enumerate() {
            if declaration(parameter.place)?.kind
                != (StructuralPlaceKind::BlockParameter {
                    block: block.id,
                    position: u32::try_from(position).ok()?,
                })
            {
                return None;
            }
            if graph
                .place_types
                .insert(parameter.place, parameter.structural_type)
                .is_some()
            {
                return None;
            }
            graph.places.push(DescriptorPlace {
                producer: None,
                place: parameter.place,
                definition: DescriptorDefinition::Arrival {
                    access: parameter.access,
                },
            });
        }
        for node in &block.nodes {
            if let abstract_operations::byte_literal_establish_pair_pattern!(
                place,
                structural_type,
                ..
            ) = &node.operation
            {
                if declaration(place.id)? != place
                    || graph
                        .place_types
                        .insert(place.id, structural_type.id)
                        .is_some()
                {
                    return None;
                }
                graph.places.push(DescriptorPlace {
                    producer: None,
                    place: place.id,
                    definition: if matches!(node.operation, O::EstablishByteSequenceLiteral { .. })
                    {
                        DescriptorDefinition::Literal
                    } else {
                        DescriptorDefinition::Local
                    },
                });
            } else if let Some((producer, result)) = node.operation.structural_result() {
                if declaration(result.place)?.kind
                    != (StructuralPlaceKind::OperationResult {
                        producer,
                        structural_type: result.structural_type,
                    })
                    || graph
                        .place_types
                        .insert(result.place, result.structural_type)
                        .is_some()
                {
                    return None;
                }
                graph.places.push(DescriptorPlace {
                    producer: None,
                    place: result.place,
                    definition: DescriptorDefinition::Local,
                });
            }
        }
    }
    for place in &function.structural_places {
        if graph.place_types.contains_key(&place.id) {
            continue;
        }
        if let StructuralPlaceKind::TrivialAffineLocal {
            structural_type, ..
        } = place.kind
        {
            types.iter().find(|row| row.id == structural_type)?;
            graph.place_types.insert(place.id, structural_type);
            graph.places.push(DescriptorPlace {
                producer: None,
                place: place.id,
                definition: DescriptorDefinition::Local,
            });
        }
    }
    graph.places.sort_unstable_by_key(|row| row.place);
    let location = |graph: &DescriptorMachine, root, path: &[StructuralPathSegment], field| {
        descriptor_location(types, root, *graph.place_types.get(&root)?, path, field)
    };
    for block in &function.blocks {
        for (index, node) in block.nodes.iter().enumerate() {
            let position = (block.id, u32::try_from(index).ok()?);
            let selected = operation_projection(function, node)?;
            let operation = selected.as_ref();
            if let Some(guarantees) = scalar_call_guarantees(
                operation,
                &|identity| {
                    let mut matching = functions
                        .iter()
                        .copied()
                        .filter(|candidate| candidate.machine == identity);
                    let candidate = matching.next()?;
                    matching.next().is_none().then_some(candidate)
                },
                &|value| {
                    scalar_expressions
                        .expression(value)
                        .map(|term| term.scalar_type())
                },
            ) {
                graph
                    .payload_scalar_postconditions
                    .insert(position, guarantees);
            }
            let result = operation.structural_result().map(|(_, result)| result);
            let bind_address_arguments =
                |graph: &DescriptorMachine,
                 call: &mut kernel::DescriptorInvocation,
                 callee: &PsiOptimizationFunction,
                 actuals: &[semantic_vocabulary::ValueId]| {
                    if callee.parameters.len() != actuals.len() {
                        return None;
                    }
                    graph.bind_native_address_arguments(
                        call,
                        types,
                        position,
                        &callee.structural_parameters,
                        result,
                        callee
                            .parameters
                            .iter()
                            .map(|formal| formal.value)
                            .zip(actuals.iter().copied()),
                        |actual| scalar_expressions.native_address(functions, types, actual),
                        track_native_address_effects,
                    )
                };
            if let O::IntegerConstant {
                result,
                value: semantic_vocabulary::IntegerValue::Unsigned(value),
                ..
            } = operation
                && let Ok(index) = u64::try_from(*value)
            {
                graph.unsigned_index_literals.push((*result, index));
            }
            if !node.definitions.is_empty() {
                graph.payload_scalar_definitions.insert(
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
                && let Some(location) = location(&graph, *source, path, None)
            {
                graph
                    .scalar_payload_reads
                    .entry(position)
                    .or_default()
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
                    types,
                    *source,
                    *graph.place_types.get(source)?,
                    &path,
                ) {
                    graph
                        .scalar_payload_reads
                        .entry(position)
                        .or_default()
                        .push((
                            location,
                            semantic_vocabulary::ScalarTerm::value(
                                result.value,
                                result.scalar_type,
                            ),
                        ));
                }
            }
            let mut step = DescriptorFlowStep {
                inputs: crate::unit_validation::function_structure::operation_place_inputs(
                    operation,
                )
                .into_iter()
                .map(|place| (Some(DescriptorLocation::whole(place)), None))
                .collect(),
                ..Default::default()
            };
            // A saved callback retains its machine even when it has no scalar
            // expression. Record every stored value at its exact location.
            let mut record_scalar =
                |graph: &mut DescriptorMachine, destination: DescriptorLocation, source| {
                    step.scalar_value_stores.push((destination.clone(), source));
                    if let Some(value) = scalar_expressions.expression(source) {
                        graph
                            .scalar_payload_writes
                            .entry(position)
                            .or_default()
                            .push((destination, value));
                    }
                };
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
                && let Some(destination) = location(&graph, root, path, field)
            {
                record_scalar(&mut graph, destination, value);
            }
            if let Some(result) = result {
                graph.payload_producers.insert(position, result.place);
                let index = graph
                    .places
                    .binary_search_by_key(&result.place, |row| row.place)
                    .ok()?;
                if graph.places[index].producer.replace(position).is_some() {
                    return None;
                }
                let destination = DescriptorLocation::whole(result.place);
                step.definitions.push(destination.clone());
                if !kernel::is_descriptor(types.iter(), result.structural_type)
                    && !slot_kind.is_slot(types, result.structural_type)
                {
                    graph.originations.entry(position).or_default().push((
                        destination,
                        kernel::DescriptorCallOrigin::Argument {
                            source: result.place,
                            projection: Projection::new(&[]),
                        },
                    ));
                }
            }
            let payload_query = |root, path: &[StructuralPathSegment], field| {
                let mut query = kernel::descriptor_contents_query(
                    types,
                    root,
                    *graph.place_types.get(&root)?,
                    path,
                    field,
                )?;
                if field.is_none() {
                    let selected = runtime_structural_path_tip(
                        types.iter(),
                        *graph.place_types.get(&root)?,
                        path,
                    )?;
                    match selected.shape {
                        StructuralTypeShape::ElementView { element, .. } => {
                            query
                                .steps
                                .push(kernel::DescriptorContentsStep::any_element(element));
                        }
                        StructuralTypeShape::ByteSequence(_)
                            if kernel::is_descriptor(types.iter(), selected.id) =>
                        {
                            return None;
                        }
                        _ => {}
                    }
                }
                Some(query)
            };
            let mut payload_writes = Vec::new();
            match operation {
                O::WriteOnlyPrimitiveStore {
                    destination, path, ..
                } => {
                    payload_writes.push(payload_query(destination.place(), path, None));
                }
                O::StructuralScalarFieldStore {
                    destination,
                    path,
                    field,
                    ..
                } => {
                    payload_writes.push(payload_query(destination.place(), path, Some(*field)));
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
                    payload_writes.push(payload_query(*destination, path, Some(*field)));
                }
                O::StructuralByteViewFieldStore {
                    destination,
                    path,
                    field,
                    ..
                } => {
                    payload_writes.push(payload_query(*destination, path, *field));
                }
                O::ByteSequenceWrite { destination, .. }
                | O::ByteSequenceStore { destination, .. } => {
                    step.byte_write = Some(*destination);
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
                    payload_writes.push(payload_query(destination.place, &selected, None));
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
                            types.iter(),
                            *graph.place_types.get(&argument.place)?,
                            &argument.path,
                        );
                        let mutation = selected
                            .map(|selected| {
                                terminal_semantics::shared_mutation(types.iter(), selected.id, &[])
                            })
                            .unwrap_or(terminal_semantics::SharedMutation::Unbounded);
                        if mutation == terminal_semantics::SharedMutation::Unbounded {
                            payload_writes.push(None);
                        } else if argument.access != StructuralAccess::SharedBorrow
                            || mutation != terminal_semantics::SharedMutation::None
                        {
                            payload_writes.push(payload_query(
                                argument.place,
                                &argument.path,
                                None,
                            ));
                        }
                    }
                }
                O::AtomicEvent { event, .. } => {
                    if let Some(location) = event.location() {
                        payload_writes.push(payload_query(location.root, &location.path, None));
                    }
                }
                _ => {}
            }
            if !payload_writes.is_empty() {
                graph.payload_invalidations.insert(position, payload_writes);
            }
            match operation {
                O::DecomposeStructuralValue { subject, .. } => {
                    if subject.access != StructuralAccess::Owned
                        || subject.path.contains(&StructuralPathSegment::Referent)
                    {
                        return None;
                    }
                    step.replace_value_inputs([location(
                        &graph,
                        subject.place,
                        &subject.path,
                        None,
                    )?]);
                }
                O::ReleaseReference { source, path, .. } => {
                    let source = location(&graph, *source, path, None)?;
                    step.inputs = vec![(Some(source.clone()), None)];
                    step.definitions.push(source);
                }
                O::ByteSequenceLength { source, .. } | O::ElementViewLength { source, .. } => {
                    let query = kernel::descriptor_contents_query(
                        types,
                        source.place,
                        *graph.place_types.get(&source.place)?,
                        &source.path,
                        None,
                    )?;
                    step.inputs = vec![(Some(query.observation()), None)];
                }
                O::EstablishByteSequenceLiteral { place, .. } => {
                    graph.payload_producers.insert(position, place.id);
                    let destination = DescriptorLocation::whole(place.id);
                    step.definitions.push(destination.clone());
                    graph.originations.entry(position).or_default().push((
                        destination,
                        kernel::DescriptorCallOrigin::Literal {
                            machine: function.machine,
                            place: place.id,
                        },
                    ));
                }
                O::EstablishNativeCodeLayout { result, .. } if slot_kind.tracks_views() => {
                    let destination = kernel::native_code_layout_regions(types, result)?;
                    step.definitions.push(destination.clone());
                    graph.originations.entry(position).or_default().push((
                        destination,
                        kernel::DescriptorCallOrigin::Literal {
                            machine: function.machine,
                            place: result.place,
                        },
                    ));
                }
                O::EstablishZeroedStructural { result, .. } => {
                    for slot in slot_kind
                        .inventory(types, result.place, result.structural_type)?
                        .slots
                    {
                        graph
                            .originations
                            .entry(position)
                            .or_default()
                            .push((slot, kernel::DescriptorCallOrigin::Empty));
                    }
                }
                O::EstablishAccessReference {
                    psi_operation,
                    result,
                    correspondence,
                    ..
                } if slot_kind.tracks_references() => {
                    graph.originations.entry(position).or_default().push((
                        DescriptorLocation::whole(result.place),
                        kernel::DescriptorCallOrigin::AccessFormation {
                            machine: function.machine,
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
                    ..
                } if slot_kind.tracks_references() => {
                    let origin = scalar_expressions.native_address(functions, types, *address);
                    if origin.expired {
                        return None;
                    }
                    graph.native_address_borrow(
                        types,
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
                    if slot_kind != kernel::DescriptorSlotKind::AccessOrigins
                        && slot_kind.is_slot(types, result.structural_type) =>
                {
                    graph.mutability_upgrade(types, position, &mut step, source, result)?;
                }
                O::EstablishElementView { result, source, .. }
                | O::EstablishReference { result, source, .. } => {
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
                            function,
                            types.iter(),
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
                            types,
                            source.place,
                            *graph.place_types.get(&source.place)?,
                            path,
                        );
                    if let Some(alternatives) = alternatives {
                        for alternative in alternatives {
                            step.derivations.push((alternative, destination.clone()));
                        }
                    } else if let Some(source) = location(&graph, source.place, path, None) {
                        step.derivations.push((source.clone(), destination.clone()));
                        if slot_kind.tracks_references()
                            && matches!(operation, O::EstablishReference { .. })
                        {
                            graph.storage_derivations.insert((
                                position,
                                source.clone(),
                                destination.clone(),
                            ));
                        }
                        if let Some(projection) = projection {
                            graph
                                .projections
                                .insert((position, source, destination.clone()), projection);
                        }
                    } else {
                        step.may_escape = true;
                    }
                    if let Some(origins) = graph.originations.get_mut(&position) {
                        origins.retain(|(location, _)| location != &destination);
                    }
                }
                abstract_operations::element_view_or_byte_subslice_pattern!(
                    result,
                    source,
                    start,
                    end,
                    ..
                ) => {
                    let query = kernel::descriptor_contents_query(
                        types,
                        source.place,
                        *graph.place_types.get(&source.place)?,
                        &source.path,
                        None,
                    )?;
                    let source = query.observation();
                    step.inputs = vec![(Some(source.clone()), None)];
                    let destination = DescriptorLocation::whole(result.place);
                    step.derivations.push((source.clone(), destination.clone()));
                    graph
                        .contents_queries
                        .insert((position, source.clone(), destination.clone()), query);
                    graph.projections.insert(
                        (position, source, destination),
                        Projection::window(*start, *end, position),
                    );
                }
                O::StructuralLeafCopy { .. }
                | O::MoveStructuralValue { .. }
                | O::TransformContent { .. } => {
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
                        StructuralCopyPath::Ordinary(path) => location(&graph, *source, path, None),
                        StructuralCopyPath::Case(path) => canonical_descriptor_location(
                            types,
                            *source,
                            *graph.place_types.get(source)?,
                            path,
                        ),
                    };
                    if let Some(source) = location {
                        step.inputs = vec![(Some(source.clone()), None)];
                        step.derivations.push((source, destination.clone()));
                    } else if let (
                        O::StructuralLeafCopy { .. },
                        StructuralCopyPath::Ordinary(path),
                    ) = (&node.operation, path)
                    {
                        let query = kernel::descriptor_contents_query_with(
                            types,
                            *source,
                            *graph.place_types.get(source)?,
                            path,
                            None,
                            selector,
                        );
                        step.record_selected_copy(
                            types,
                            slot_kind,
                            position,
                            &mut graph.contents_queries,
                            (query, *graph.place_types.get(source)?),
                            (result.place, result.structural_type),
                        );
                    } else {
                        step.may_escape = true;
                    }
                    if (kernel::is_descriptor(types.iter(), result.structural_type)
                        || types.iter().any(|ty| {
                            ty.id == result.structural_type
                                && matches!(ty.shape, StructuralTypeShape::Reference { .. })
                        }))
                        && let Some(origins) = graph.originations.get_mut(&position)
                    {
                        origins.retain(|(location, _)| location != &destination);
                    }
                }
                abstract_operations::byte_len_or_field_read_pattern!(source, path, field, ..) => {
                    if let Some(source) = location(&graph, *source, path, Some(*field)) {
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
                    graph.contents_transfers.insert(
                        position,
                        kernel::descriptor_contents_transfers(
                            types,
                            slot_kind,
                            kernel::DescriptorContentsOperand {
                                root: source.place(),
                                root_type: *graph.place_types.get(&source.place())?,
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
                    if let Some(source) = location(&graph, source.place(), path, *field) {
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
                    let value_type = runtime_structural_path_tip(
                        types.iter(),
                        *graph.place_types.get(&value.place)?,
                        &value.path,
                    )?
                    .id;
                    graph.contents_transfers.insert(
                        position,
                        kernel::descriptor_contents_transfers(
                            types,
                            slot_kind,
                            kernel::DescriptorContentsOperand {
                                root: value.place,
                                root_type: *graph.place_types.get(&value.place)?,
                                path: &value.path,
                                field: None,
                            },
                            kernel::DescriptorContentsOperand {
                                root: destination.place(),
                                root_type: *graph.place_types.get(&destination.place())?,
                                path,
                                field: *field,
                            },
                            value_type,
                            false,
                            selector,
                        )?,
                    );
                    if let (Some(destination), Some(source)) = (
                        location(&graph, destination.place(), path, *field),
                        location(&graph, value.place, &value.path, None),
                    ) {
                        step.definitions.push(destination.clone());
                        step.derivations.push((source, destination.clone()));
                        if destination.path.is_empty()
                            && !kernel::is_descriptor(
                                types.iter(),
                                *graph.place_types.get(&destination.root)?,
                            )
                            && !slot_kind.is_slot(types, *graph.place_types.get(&destination.root)?)
                        {
                            graph.originations.entry(position).or_default().push((
                                destination.clone(),
                                kernel::DescriptorCallOrigin::Argument {
                                    source: destination.root,
                                    projection: Projection::new(&[]),
                                },
                            ));
                        }
                    } else {
                        step.definitions.extend(slot_kind.overwritten_slots(
                            types,
                            destination.place(),
                            *graph.place_types.get(&destination.place())?,
                            path,
                            *field,
                            graph.contents_transfers.get(&position)?,
                        )?);
                        step.may_escape = true;
                    }
                }
                O::StructuralByteViewFieldStore {
                    destination,
                    path,
                    field,
                    source,
                    ..
                } => {
                    let root_type = *graph.place_types.get(destination)?;
                    kernel::descriptor_leaf_store(
                        kernel::DescriptorStoreFlow {
                            position,
                            transfers: &mut graph.contents_transfers,
                            unresolved: &mut graph.unresolved_contents_writes,
                        },
                        &mut step,
                        types,
                        slot_kind,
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
                    let destination = location(&graph, result.place, &[], None)?;
                    record_scalar(&mut graph, destination, value.value);
                }
                O::PrimitiveLocalStore {
                    destination, value, ..
                } => {
                    let target = location(&graph, *destination, &[], None)?;
                    record_scalar(&mut graph, target, value.value);
                }
                O::EstablishScalarArray {
                    result, elements, ..
                } => {
                    for (ordinal, value) in elements.iter().enumerate() {
                        let path = terminal_semantics::scalar_array_leaf_path(
                            types.iter(),
                            result.structural_type,
                            u64::try_from(ordinal).ok()?,
                        )?;
                        let destination = location(&graph, result.place, &path, None)?;
                        record_scalar(&mut graph, destination, *value);
                    }
                }
                // An owned element sequence keeps its roster in read-only image storage,
                // like a byte literal, so its descriptor originates at this construction.
                // Target lowering refuses any construction whose roster has no constant
                // pool bytes, so no other backing reaches native code under this origin.
                O::EstablishStructuralArray { result, .. }
                    if types.iter().any(|row| {
                        row.id == result.structural_type
                            && matches!(
                                row.shape,
                                StructuralTypeShape::ElementView { access: None, .. }
                            )
                    }) =>
                {
                    let destination = DescriptorLocation::whole(result.place);
                    step.definitions.push(destination.clone());
                    graph.originations.entry(position).or_default().push((
                        destination,
                        kernel::DescriptorCallOrigin::Literal {
                            machine: function.machine,
                            place: result.place,
                        },
                    ));
                }
                O::EstablishStructuralArray {
                    result, elements, ..
                } => {
                    for (index, argument) in elements.iter().enumerate() {
                        let destination = location(
                            &graph,
                            result.place,
                            &[StructuralPathSegment::FixedIndex(index as u64)],
                            None,
                        )?;
                        if let Some(source) = location(&graph, argument.place, &argument.path, None)
                        {
                            step.derivations.push((source, destination));
                        } else {
                            step.may_escape = true;
                        }
                    }
                }
                abstract_operations::establish_record_or_case_pattern!(result, fields, ..) => {
                    if let O::EstablishCase { result_case, .. } = operation {
                        let shape = &types
                            .iter()
                            .find(|row| row.id == result.structural_type)?
                            .shape;
                        let cases = match shape {
                            StructuralTypeShape::Sum { cases }
                            | StructuralTypeShape::Mixed { cases, .. } => cases,
                            _ => return None,
                        };
                        if !cases.iter().any(|case| case.id == *result_case) {
                            return None;
                        }
                        for slot in slot_kind
                            .inventory(types, result.place, result.structural_type)?
                            .slots
                        {
                            if matches!(slot.path.first(), Some(terminal_semantics::descriptor_lifetimes::DescriptorPathSegment::Case(case)) if case != result_case)
                            {
                                graph
                                    .originations
                                    .entry(position)
                                    .or_default()
                                    .push((slot, kernel::DescriptorCallOrigin::Empty));
                            }
                        }
                    }
                    for (field_ordinal, field) in fields.iter().enumerate() {
                        let destination = match operation {
                            O::EstablishCase { result_case, .. } => {
                                let shape = &types
                                    .iter()
                                    .find(|row| row.id == result.structural_type)?
                                    .shape;
                                let path = terminal_psi::structural_case_initializer_path(
                                    shape,
                                    *result_case,
                                    field_ordinal,
                                    field.field,
                                )?;
                                location(&graph, result.place, &path, None)?
                            }
                            _ => location(&graph, result.place, &[], Some(field.field))?,
                        };
                        if let terminal_psi::RecordFieldValue::Scalar { value, .. } = &field.value {
                            record_scalar(&mut graph, destination.clone(), *value);
                        }
                        if let terminal_psi::RecordFieldValue::Structural(source) = &field.value {
                            if let Some(source) = location(&graph, source.place, &source.path, None)
                            {
                                step.derivations.push((source, destination));
                            } else {
                                step.may_escape = true;
                            }
                        }
                    }
                }
                O::CallStructural {
                    callee: abstract_operations::AbstractCallTarget::Callable { contract, .. },
                    structural_arguments,
                    ..
                } => {
                    let declared = terminal_semantics::references::callable_reference_result(
                        types,
                        callables.contract(*contract)?,
                    )
                    .ok()?;
                    let call = kernel::public_invocation(
                        node.operation.psi_operation()?,
                        types,
                        slot_kind,
                        &declared,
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
                            types,
                            &graph.place_types,
                            actual,
                            slot_kind,
                        )?);
                    }
                    if matches!(
                        call.target,
                        kernel::DescriptorInvocationTarget::Public {
                            invalidates_contents: true,
                            ..
                        }
                    ) {
                        graph.unresolved_contents_writes.insert(position);
                        step.may_escape = true;
                    }
                    kernel::insert_invocation(&mut graph.calls, position, call)?;
                }
                O::CallStructural {
                    callee:
                        abstract_operations::AbstractCallTarget::Dynamic {
                            selector,
                            interface,
                            slot,
                        },
                    arguments: scalar_actuals,
                    structural_arguments,
                    ..
                } => {
                    let effects_machine = selected_effects_machine(
                        dynamic_dispatch,
                        functions,
                        function,
                        types,
                        selector_graph,
                        operation_projection,
                        *selector,
                        *interface,
                        *slot,
                    );
                    let realizations =
                        kernel::public_realizations(dynamic_dispatch, *interface, *slot)?;
                    let slot = dynamic_dispatch
                        .interface(*interface)?
                        .slots
                        .get(usize::try_from(*slot).ok()?)?;
                    let mut call = kernel::public_invocation(
                        node.operation.psi_operation()?,
                        types,
                        slot_kind,
                        slot,
                        realizations.clone(),
                        structural_arguments,
                        result,
                        &graph.place_types,
                    )?;
                    let complete_contents = call.argument_contents.iter().all(Option::is_some);
                    let effects_machine = effects_machine.filter(|_| complete_contents);
                    if let Some(machine) = effects_machine {
                        let callee = functions
                            .iter()
                            .copied()
                            .find(|body| body.machine == machine)?;
                        bind_address_arguments(&graph, &mut call, callee, scalar_actuals)?;
                    }
                    if let kernel::DescriptorInvocationTarget::Public {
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
                                types,
                                &graph.place_types,
                                actual,
                                slot_kind,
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
                        graph.unresolved_contents_writes.insert(position);
                        step.may_escape = true;
                    }
                    kernel::insert_invocation(&mut graph.calls, position, call)?;
                }
                O::CallStructural { .. } | O::Call { .. }
                    if track_native_address_effects
                        || matches!(operation, O::CallStructural { .. }) =>
                {
                    let invocation = operation.module_invocation()?;
                    let scalar_actuals = invocation.arguments;
                    let structural_arguments = invocation.structural_arguments;
                    let mut matching = functions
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
                            types,
                            slot_kind,
                            DescriptorMachineSignature {
                                machine: callee.machine,
                                structural_parameters: &callee.structural_parameters,
                                result: callee.result.structural(),
                            },
                            structural_arguments,
                            result,
                            structural_arguments
                                .iter()
                                .map(|actual| graph.place_types.get(&actual.place).copied()),
                        )?;
                        bind_address_arguments(&graph, &mut call, callee, scalar_actuals)?;
                        call.scalar_arguments = kernel::descriptor_scalar_arguments(
                            callee
                                .parameters
                                .iter()
                                .map(|formal| (formal.value, formal.scalar_type)),
                            scalar_actuals,
                            selector,
                        );
                        let exact_arguments = call.arguments.iter().all(Option::is_some);
                        kernel::insert_invocation(&mut graph.calls, position, call)?;
                        if !exact_arguments {
                            step.may_escape = true;
                            record_escaped_invocation(
                                &graph.place_types,
                                &mut graph.unresolved_contents_writes,
                                &mut step,
                                types,
                                structural_arguments,
                                slot_kind,
                                position,
                            )?;
                        }
                    } else {
                        let declarations = types.iter().map(|ty| (ty.id, ty)).collect();
                        let mut closed_storage = BTreeMap::new();
                        let closed = result.is_none()
                            && invocation.claim_transfers.is_empty()
                            && structural_arguments.iter().all(|actual| {
                                actual.access == StructuralAccess::SharedBorrow
                                    || graph.place_types.get(&actual.place).is_some_and(|ty| {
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
                        record_escaped_invocation(
                            &graph.place_types,
                            &mut graph.unresolved_contents_writes,
                            &mut step,
                            types,
                            structural_arguments,
                            slot_kind,
                            position,
                        )?;
                    }
                }
                O::BoundaryCall {
                    boundary,
                    result,
                    structural_arguments,
                    completion_receipts,
                    ..
                } => {
                    if slot_kind == kernel::DescriptorSlotKind::References
                        && let abstract_operations::AbstractBoundaryResult::Structural(result) =
                            result
                        && let Some(declaration) = boundaries.iter().find(|row| row.id == *boundary)
                        && declaration.declaration.as_ref().is_some_and(|head| {
                            head.execution.placement_operation()
                                == Some(terminal_psi::TerminalAccessLifecycleOperation::View)
                        })
                        && let Some((path, carrier)) =
                            terminal_semantics::access_view_reference_slot(
                                types,
                                result.structural_type,
                            )
                    {
                        graph.originations.entry(position).or_default().push((
                            descriptor_location(
                                types,
                                result.place,
                                result.structural_type,
                                &path,
                                None,
                            )?,
                            kernel::DescriptorCallOrigin::AccessFormation {
                                machine: function.machine,
                                operation: operation.psi_operation()?,
                                place: result.place,
                                carrier,
                                projection: Projection::new(&[]),
                            },
                        ));
                    }
                    let mut declarations = boundaries
                        .iter()
                        .filter(|declaration| declaration.id == *boundary);
                    let preserved = match (declarations.next(), declarations.next()) {
                        (Some(declaration), None) => {
                            kernel::boundary_completion_preserves_descriptor_storage(
                                types.iter(),
                                declaration,
                                match result {
                                    abstract_operations::AbstractBoundaryResult::Unit => {
                                        kernel::BoundaryCompletionResult::Unit
                                    }
                                    abstract_operations::AbstractBoundaryResult::Scalar(result) => {
                                        kernel::BoundaryCompletionResult::Scalar(result.scalar_type)
                                    }
                                    abstract_operations::AbstractBoundaryResult::Structural(
                                        result,
                                    ) => kernel::BoundaryCompletionResult::Structural(
                                        result.structural_type,
                                    ),
                                },
                                !completion_receipts.is_empty(),
                                structural_arguments,
                                |place| graph.place_types.get(&place).copied(),
                            )
                        }
                        _ => false,
                    };
                    let preserved = preserved
                        || (slot_kind.tracks_references() && preserves_boundary(function, node));
                    if !preserved {
                        step.may_escape = true;
                        record_escaped_invocation(
                            &graph.place_types,
                            &mut graph.unresolved_contents_writes,
                            &mut step,
                            types,
                            structural_arguments,
                            slot_kind,
                            position,
                        )?;
                    }
                    let mut declarations = boundaries
                        .iter()
                        .filter(|declaration| declaration.id == *boundary);
                    if let (Some(declaration), None) = (declarations.next(), declarations.next())
                        && (!declaration.reference_outputs.is_empty()
                            || !declaration.result_reference_regions.is_empty())
                        && slot_kind != kernel::DescriptorSlotKind::AccessOrigins
                        && !(slot_kind == kernel::DescriptorSlotKind::References
                            && declaration.declaration.as_ref().is_some_and(|head| {
                                head.execution.placement_operation()
                                    == Some(terminal_psi::TerminalAccessLifecycleOperation::View)
                            }))
                    {
                        kernel::insert_invocation(
                            &mut graph.calls,
                            position,
                            kernel::provider_invocation(
                                node.operation.psi_operation()?,
                                types,
                                slot_kind,
                                declaration,
                                structural_arguments,
                                match result {
                                    abstract_operations::AbstractBoundaryResult::Structural(
                                        value,
                                    ) => Some(value),
                                    _ => None,
                                },
                                &graph.place_types,
                            )?,
                        )?;
                    }
                }
                O::InvokeNoNormal {
                    structural_arguments,
                    ..
                } => {
                    step.inputs.clear();
                    for argument in structural_arguments {
                        step.inputs.push((
                            Some(
                                location(&graph, argument.place, &argument.path, None)
                                    .unwrap_or_else(|| DescriptorLocation::whole(argument.place)),
                            ),
                            None,
                        ));
                    }
                    step.may_escape = true;
                }
                O::ReturnStructural { source, .. } => {
                    if let Some(returns) = &mut graph.returns {
                        if graph.place_types.get(source)
                            != Some(&function.result.structural()?.structural_type)
                        {
                            return None;
                        }
                        returns.push((position, DescriptorLocation::whole(*source)));
                    }
                    graph.normal_exits.push(position);
                    step.may_escape = true;
                }
                abstract_operations::return_or_return_unit_pattern!() => {
                    graph.normal_exits.push(position);
                }
                _ => {}
            }
            if matches!(
                operation,
                O::Call { .. }
                    | O::CallStructural { .. }
                    | O::BoundaryCall { .. }
                    | O::InvokeNoNormal { .. }
            ) && !graph.calls.contains_key(&position)
            {
                graph.calls.insert(position, None);
            }
            if let O::EstablishZeroedStructural { result, .. } = operation {
                graph.case_constructors.insert(
                    position,
                    kernel::zeroed_case_predicates(types, result.place, result.structural_type),
                );
            }
            if let O::EstablishCase {
                result,
                result_case,
                ..
            } = operation
            {
                graph.case_constructors.insert(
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
                let subject = match location(&graph, *source, path, None) {
                    Some(location) => DescriptorFlowSource::Location(location),
                    None => DescriptorFlowSource::Contents(kernel::descriptor_contents_query_with(
                        types,
                        *source,
                        *graph.place_types.get(source)?,
                        path,
                        None,
                        |value| scalar_expressions.expression(value),
                    )?),
                };
                let predicates = node
                    .successors
                    .iter()
                    .map(|edge| {
                        let mut matching = cases.iter().filter(|case| {
                            case.psi_edge == edge.psi_edge && case.target == edge.target
                        });
                        let case = matching.next()?;
                        matching.next().is_none().then_some((
                            kernel::DescriptorCasePredicate {
                                subject: subject.clone(),
                                case: case.case,
                            },
                            true,
                        ))
                    })
                    .collect::<Option<Vec<_>>>()?;
                graph.case_successors.insert(position, predicates);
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
            let cleanup_rosters: Vec<_> = if node.successors.is_empty() {
                if graph.normal_exits.contains(&position) {
                    operation.cleanup_rosters().collect()
                } else {
                    Vec::new()
                }
            } else {
                node.successors
                    .iter()
                    .map(|edge| (edge.psi_edge, edge.cleanup_actions.as_slice()))
                    .collect()
            };
            for (edge, actions) in cleanup_rosters {
                for (action_ordinal, action) in actions.iter().enumerate() {
                    let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    else {
                        continue;
                    };
                    let declaration = types.iter().find(|row| row.id == cleanup.structural_type)?;
                    let selection = declaration.nominal_cleanup.as_ref()?;
                    if selection.declaration.identity() != declaration.identity
                        || selection.cleanup_machine != cleanup.cleanup_machine
                        || cleanup.subject.access != StructuralAccess::Owned
                        || cleanup
                            .subject
                            .path
                            .contains(&StructuralPathSegment::Referent)
                        || cleanup
                            .claim_transfers
                            .iter()
                            .any(|transfer| transfer.argument_index != 0)
                    {
                        return None;
                    }
                    if runtime_structural_path_tip(
                        types.iter(),
                        *graph.place_types.get(&cleanup.subject.place)?,
                        &cleanup.subject.path,
                    )?
                    .id != cleanup.structural_type
                    {
                        return None;
                    }
                    let mut candidates = functions
                        .iter()
                        .copied()
                        .filter(|candidate| candidate.machine == cleanup.cleanup_machine);
                    let callee = candidates.next()?;
                    if candidates.next().is_some()
                        || !matches!(
                            callee.result,
                            abstract_operations::AbstractFunctionResult::Unit
                        )
                        || !callee.parameters.is_empty()
                    {
                        return None;
                    }
                    let [formal] = callee.structural_parameters.as_slice() else {
                        return None;
                    };
                    if formal.position != 0
                        || formal.structural_type != cleanup.structural_type
                        || formal.access != StructuralAccess::Owned
                        || formal.multiplicity
                            != terminal_semantics::plain_affine::declared_multiplicity(
                                declaration,
                                formal.access,
                            )
                    {
                        return None;
                    }
                    let call = machine_invocation_for_signature(
                        DescriptorInvocationOwner::Cleanup {
                            edge,
                            action_ordinal: u32::try_from(action_ordinal).ok()?,
                        },
                        types,
                        slot_kind,
                        DescriptorMachineSignature {
                            machine: callee.machine,
                            structural_parameters: &callee.structural_parameters,
                            result: callee.result.structural(),
                        },
                        std::slice::from_ref(&cleanup.subject),
                        None,
                        std::iter::once(graph.place_types.get(&cleanup.subject.place).copied()),
                    )?;
                    if call.arguments.iter().any(Option::is_none)
                        || call.argument_contents.iter().any(Option::is_none)
                    {
                        return None;
                    }
                    step.inputs.extend(
                        call.arguments
                            .iter()
                            .flatten()
                            .cloned()
                            .map(|input| (Some(input), None)),
                    );
                    kernel::insert_invocation(&mut graph.calls, position, call)?;
                }
            }
            if graph.normal_exits.contains(&position) {
                for parameter in &function.structural_parameters {
                    if matches!(
                        parameter.access,
                        terminal_psi::exclusive_borrow_pair_pattern!()
                    ) {
                        step.inputs.extend(
                            slot_kind
                                .slots(types, parameter.place, parameter.structural_type)?
                                .into_iter()
                                .map(|input| (Some(input), None)),
                        );
                    }
                }
            }
            if node.successors.is_empty() {
                if index + 1 < block.nodes.len() {
                    step.successors.push(DescriptorFlowEdge {
                        borrowed_header_ends: Box::default(),
                        edge: None,
                        effects: Vec::new(),
                        definitions: Vec::new(),
                        target: (block.id, position.1 + 1),
                        parameters: Vec::new(),
                        bindings: Vec::new(),
                    });
                }
            } else {
                for edge in &node.successors {
                    let mut matching = function
                        .blocks
                        .iter()
                        .filter(|block| block.id == edge.target);
                    let target = matching.next()?;
                    if matching.next().is_some()
                        || target.structural_parameters.len() != edge.structural_bindings.len()
                    {
                        return None;
                    }
                    let scalar_bindings = if let O::StructuralCase {
                        source,
                        path,
                        cases,
                        ..
                    } = operation
                    {
                        let mut matching = cases.iter().filter(|case| {
                            case.psi_edge == edge.psi_edge && case.target == edge.target
                        });
                        let case = matching.next()?;
                        if matching.next().is_some()
                            || !edge.bindings.is_empty()
                            || case.payloads.len() != target.parameters.len()
                        {
                            return None;
                        }
                        let fields = target
                            .parameters
                            .iter()
                            .map(|parameter| {
                                let mut matching = case
                                    .payloads
                                    .iter()
                                    .filter(|payload| payload.parameter == parameter.value);
                                let payload = matching.next()?;
                                (matching.next().is_none()
                                    && payload.scalar_type == parameter.scalar_type)
                                    .then_some(payload.field)
                            })
                            .collect::<Option<Vec<_>>>()?;
                        let captured = kernel::case_payload_scalar_types(
                            types,
                            *graph.place_types.get(source)?,
                            path,
                            case.case,
                            &fields,
                        )
                        .ok()?;
                        if captured
                            .iter()
                            .zip(&target.parameters)
                            .any(|(actual, parameter)| *actual != parameter.scalar_type)
                        {
                            return None;
                        }
                        Vec::new()
                    } else {
                        target
                            .parameters
                            .iter()
                            .map(|parameter| {
                                let binding = edge.binding(parameter.value)?;
                                let value = scalar_expressions.expression(binding.argument)?;
                                (value.scalar_type() == parameter.scalar_type)
                                    .then_some((parameter.value, value))
                            })
                            .collect::<Option<Vec<_>>>()?
                    };
                    graph
                        .payload_scalar_bindings
                        .entry(position)
                        .or_default()
                        .push(scalar_bindings);
                    let parameters = target
                        .structural_parameters
                        .iter()
                        .map(|parameter| DescriptorLocation::whole(parameter.place))
                        .collect::<Vec<_>>();
                    let mut bindings = Vec::new();
                    let mut definitions = Vec::new();
                    for parameter in &target.structural_parameters {
                        let mut matching = edge
                            .structural_bindings
                            .iter()
                            .filter(|binding| binding.parameter == parameter.place);
                        let binding = matching.next()?;
                        if matching.next().is_some() || binding.argument.access != parameter.access
                        {
                            return None;
                        }
                        let source = if let Some(source) =
                            location(&graph, binding.argument.place, &binding.argument.path, None)
                        {
                            DescriptorFlowSource::Location(source)
                        } else {
                            step.may_escape = true;
                            DescriptorFlowSource::from_query(
                                binding.argument.place,
                                kernel::descriptor_contents_query(
                                    types,
                                    binding.argument.place,
                                    *graph.place_types.get(&binding.argument.place)?,
                                    &binding.argument.path,
                                    None,
                                ),
                            )
                        };
                        step.inputs.push((Some(source.observation()), None));
                        if parameter.access == StructuralAccess::Owned
                            && parameter.multiplicity
                                != terminal_psi::StructuralMultiplicity::Unrestricted
                        {
                            definitions.push(source.observation());
                        }
                        bindings.push(DescriptorFlowBinding::new(
                            source,
                            DescriptorLocation::whole(parameter.place),
                            binding.argument.access,
                            parameter.access,
                        )?);
                    }
                    for action in &edge.cleanup_actions {
                        definitions.push(location(&graph, action.place(), action.path(), None)?);
                    }
                    step.successors.push(DescriptorFlowEdge {
                        borrowed_header_ends: Box::default(),
                        edge: Some(edge.psi_edge),
                        effects: Vec::new(),
                        definitions,
                        target: (edge.target, 0),
                        parameters,
                        bindings,
                    });
                }
            }
            if let O::Conditional { condition, .. } = operation
                && let Some(term) = scalar_expressions.expression(*condition)
            {
                graph.payload_edge_predicates.insert(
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
            if graph.flow.insert(position, step).is_some() {
                return None;
            }
        }
    }
    scalar_expressions.retain_case_conditions(types, &mut graph);
    graph.finish_index_literals()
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

#[cfg(test)]
mod owned_cleanup_graph_tests;
