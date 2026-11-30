/*
We adapt current abstract and optimization-unit function bodies into cohort
descriptor flow graphs (`DescriptorMachine`) for views, ordinary references,
and borrowed storage. By reconstructing place definitions, scalar payload reads
and writes, call guarantees, and escaped-invocation invalidations directly from
current operations rather than retained source summaries, we let optimization
and target-lowering consumers query returned descriptor origins and access
results after transformations have mutated the program.

- `operations`: per-node scalar observations, payload invalidations and structural operations.
- `calls`: callable, dynamic, module and boundary call adaptation plus dynamic effects selection.
- `control_and_cleanup`: case successors, cleanup rosters, exit handbacks and successor edges.
- `access_results`: access-origin graph queries.
- `scalar_expressions`: unit-level scalar expression reconstruction.
*/

use abstract_operations::{AbstractFunction, AbstractOperation as O, StructuralCopyPath};
use optimization_unit::{
    OptimizationNode, PsiOptimizationFunction, reconstruct_psi_optimization_function_seed,
};
use scalar_expressions::ScalarExpressions;
use semantic_vocabulary::{
    BlockId, MachineId, PlaceId, StructuralFieldId, StructuralPlaceKind, StructuralTypeId, ValueId,
};
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};
use terminal_psi::{
    BoundaryMachineDeclaration, StructuralAccess, StructuralArgument, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalDynamicDispatchCatalog,
};
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_lifetimes::{
    DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowSource, DescriptorFlowStep,
    DescriptorLocation, canonical_descriptor_location, descriptor_location,
};
use terminal_semantics::descriptor_results::{
    self as kernel, DescriptorDefinition, DescriptorInvocationOwner, DescriptorMachine,
    DescriptorMachineSignature, DescriptorPlace, machine_invocation_for_signature,
    writable_descriptor_slots,
};
use terminal_semantics::runtime_structural_path_tip;

pub mod access_results;
mod calls;
mod control_and_cleanup;
mod operations;
pub(crate) mod scalar_expressions;

pub(crate) use calls::{element_coordinates_preserved, scalar_call_guarantees};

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

#[allow(clippy::too_many_arguments)]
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

struct UnitFlowAdapter<'a, F, P> {
    types: &'a [StructuralTypeDeclaration],
    boundaries: &'a [&'a BoundaryMachineDeclaration],
    dynamic_dispatch: &'a TerminalDynamicDispatchCatalog,
    callables: &'a terminal_psi::TerminalCallableCatalog,
    functions: &'a [&'a PsiOptimizationFunction],
    function: &'a PsiOptimizationFunction,
    operation_projection: &'a F,
    slot_kind: kernel::DescriptorSlotKind,
    preserves_boundary: &'a P,
    selector_graph: Option<&'a [DescriptorMachine]>,
    track_native_address_effects: bool,
    scalar_expressions: ScalarExpressions<'a>,
    graph: DescriptorMachine,
}

impl<F, P> UnitFlowAdapter<'_, F, P> {
    fn selector(&self, value: ValueId) -> Option<semantic_vocabulary::ScalarTerm> {
        kernel::entry_selector(self.scalar_expressions.expression(value)?, |id| {
            self.scalar_expressions.is_formal(id)
        })
    }

    fn location(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<StructuralFieldId>,
    ) -> Option<DescriptorLocation> {
        descriptor_location(
            self.types,
            root,
            *self.graph.place_types.get(&root)?,
            path,
            field,
        )
    }
}

#[allow(clippy::too_many_arguments)]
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
    let mut adapter = UnitFlowAdapter {
        types,
        boundaries,
        dynamic_dispatch,
        callables,
        functions,
        function,
        operation_projection,
        slot_kind,
        preserves_boundary,
        selector_graph,
        track_native_address_effects,
        scalar_expressions,
        graph,
    };
    for block in &function.blocks {
        for (index, node) in block.nodes.iter().enumerate() {
            adapter.adapt_node(block, index, node)?;
        }
    }
    adapter
        .scalar_expressions
        .retain_case_conditions(types, &mut adapter.graph);
    adapter.graph.finish_index_literals()
}

#[cfg(test)]
mod owned_cleanup_graph_tests;
