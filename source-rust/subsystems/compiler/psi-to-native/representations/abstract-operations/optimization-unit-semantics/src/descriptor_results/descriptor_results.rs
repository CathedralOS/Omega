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
use terminal_psi::{
    BoundaryMachineDeclaration, StructuralAccess, StructuralArgument, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape,
};
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_lifetimes::{
    DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowSource, DescriptorFlowStep,
    DescriptorLocation, StructuralTypeIndex, canonical_descriptor_location, descriptor_location,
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
    callables: &terminal_psi::TerminalCallableCatalog,
) -> Option<Vec<DescriptorMachine>> {
    abstract_graph_with_slots(
        functions,
        boundaries,
        types,
        callables,
        kernel::DescriptorSlotKind::References,
    )
}

fn abstract_graph_with_slots<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function AbstractFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    slot_kind: kernel::DescriptorSlotKind,
) -> Option<Vec<DescriptorMachine>> {
    let raw_functions = functions.into_iter().collect::<Vec<_>>();
    let functions = if worker_budget::current_workers() > 1 && raw_functions.len() >= 2 {
        use worker_budget::prelude::*;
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
        use worker_budget::prelude::*;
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
        callables,
        operation,
        preserves_boundary,
    )
}

pub fn optimized_catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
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
        callables,
        operation,
        // Match DescriptorAnalysis::for_native_returned_views. A later
        // view may be drawn from an earlier call's returned reference.
        kernel::DescriptorSlotKind::BorrowedStorage,
        |_, _| false,
    )
}

pub fn optimized_reference_catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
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
        callables,
        operation,
        |_, _| false,
    )
}

pub fn optimized_reference_catalog_graph_with_boundary_preservation<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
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
    let functions_sorted = functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine);
    let sorted_functions: Vec<(MachineId, usize)> = if functions_sorted {
        Vec::new()
    } else {
        let mut entries: Vec<(MachineId, usize)> = functions
            .iter()
            .enumerate()
            .map(|(function_index, function)| (function.machine, function_index))
            .collect();
        entries.sort_unstable_by_key(|&(machine, _)| machine);
        if entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
        entries
    };
    let track_native_address_effects = functions.iter().any(|function| {
        function
            .block_nodes()
            .any(|node| matches!(node.operation, O::BorrowAt { .. }))
    });
    let type_index = StructuralTypeIndex::new(types);
    let parallel = worker_budget::current_workers() > 1 && functions.len() >= 2;
    let initial = if parallel {
        use worker_budget::prelude::*;
        functions
            .par_iter()
            .map(|function| {
                adapt(
                    types,
                    &type_index,
                    &boundaries,
                    callables,
                    &functions,
                    &sorted_functions,
                    function,
                    &operation,
                    slot_kind,
                    &preserves_boundary,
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
                    &type_index,
                    &boundaries,
                    callables,
                    &functions,
                    &sorted_functions,
                    function,
                    &operation,
                    slot_kind,
                    &preserves_boundary,
                    track_native_address_effects,
                )
            })
            .collect::<Option<Vec<_>>>()?
    };
    Some(initial)
}

#[inline]
pub(super) fn find_boundary_machine_ref<'b>(
    boundaries: &[&'b BoundaryMachineDeclaration],
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Option<&'b BoundaryMachineDeclaration> {
    if let Some(direct_index) = (boundary.get() as usize).checked_sub(1)
        && let Some(&row) = boundaries.get(direct_index)
        && row.id == boundary
    {
        return Some(row);
    }
    boundaries.iter().copied().find(|row| row.id == boundary)
}

struct UnitFlowAdapter<'a, F, P> {
    types: &'a [StructuralTypeDeclaration],
    type_index: &'a StructuralTypeIndex<'a>,
    boundaries: &'a [&'a BoundaryMachineDeclaration],
    callables: &'a terminal_psi::TerminalCallableCatalog,
    functions: &'a [&'a PsiOptimizationFunction],
    sorted_functions: &'a [(MachineId, usize)],
    function: &'a PsiOptimizationFunction,
    operation_projection: &'a F,
    slot_kind: kernel::DescriptorSlotKind,
    preserves_boundary: &'a P,
    track_native_address_effects: bool,
    scalar_expressions: ScalarExpressions<'a>,
    graph: DescriptorMachine,
}

impl<'a, F, P> UnitFlowAdapter<'a, F, P> {
    #[inline]
    fn find_function(&self, identity: MachineId) -> Option<&'a PsiOptimizationFunction> {
        if let Some(direct_index) = (identity.get() as usize).checked_sub(1)
            && let Some(&candidate) = self.functions.get(direct_index)
            && candidate.machine == identity
        {
            return Some(candidate);
        }
        if self.sorted_functions.is_empty() {
            self.functions
                .binary_search_by_key(&identity, |candidate| candidate.machine)
                .ok()
                .map(|position| self.functions[position])
        } else {
            self.sorted_functions
                .binary_search_by_key(&identity, |&(machine, _)| machine)
                .ok()
                .map(|position| self.functions[self.sorted_functions[position].1])
        }
    }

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
fn adapt<'a>(
    types: &'a [StructuralTypeDeclaration],
    type_index: &'a StructuralTypeIndex<'a>,
    boundaries: &[&BoundaryMachineDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    functions: &[&PsiOptimizationFunction],
    sorted_functions: &[(MachineId, usize)],
    function: &PsiOptimizationFunction,
    operation_projection: &impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>,
    slot_kind: kernel::DescriptorSlotKind,
    preserves_boundary: &impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool,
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
                slot_kind.tracks_returned_value_indexed(
                    type_index,
                    result.place,
                    result.structural_type,
                )
            })
            .map(|_| Vec::new()),
        places: Vec::new(),
        place_types: Default::default(),
        flow: Default::default(),
        case_constructors: Default::default(),
        zeroed_case_roots: Default::default(),
        case_successors: Default::default(),
        originations: Default::default(),
        projections: Default::default(),
        contents_queries: Default::default(),
        contents_transfers: Default::default(),
        payload_invalidations: Default::default(),
        payload_producers: Default::default(),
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
        scalar_payload_writes: Default::default(),
        scalar_payload_reads: Default::default(),
        unsigned_index_literals: Vec::new(),
        payload_scalar_definitions: Default::default(),
        payload_scalar_postconditions: Default::default(),
        payload_scalar_parameters: Default::default(),
        payload_edge_predicates: Default::default(),
        payload_scalar_bindings: Default::default(),
        private_storage: Default::default(),
        unresolved_contents_writes: Default::default(),
        storage_derivations: Default::default(),
        calls: Default::default(),
        indexed_call_storage: Default::default(),
        normal_exits: Vec::new(),
    };
    let places_sorted = function
        .structural_places
        .windows(2)
        .all(|pair| pair[0].id <= pair[1].id);
    let sorted_places: Vec<&terminal_psi::StructuralPlaceDeclaration> = if places_sorted {
        Vec::new()
    } else {
        let mut refs: Vec<_> = function.structural_places.iter().collect();
        refs.sort_unstable_by_key(|row| row.id);
        refs
    };
    let declaration = |place: PlaceId| -> Option<&terminal_psi::StructuralPlaceDeclaration> {
        let direct_index = place.get() as usize;
        if places_sorted {
            let slice = function.structural_places.as_slice();
            let pos = if slice.get(direct_index).is_some_and(|row| row.id == place) {
                direct_index
            } else {
                slice.binary_search_by_key(&place, |row| row.id).ok()?
            };
            let prev_dup = pos > 0 && slice[pos - 1].id == place;
            let next_dup = pos + 1 < slice.len() && slice[pos + 1].id == place;
            (!prev_dup && !next_dup).then_some(&slice[pos])
        } else {
            let pos = if sorted_places
                .get(direct_index)
                .is_some_and(|row| row.id == place)
            {
                direct_index
            } else {
                sorted_places
                    .binary_search_by_key(&place, |row| row.id)
                    .ok()?
            };
            let prev_dup = pos > 0 && sorted_places[pos - 1].id == place;
            let next_dup = pos + 1 < sorted_places.len() && sorted_places[pos + 1].id == place;
            (!prev_dup && !next_dup).then_some(sorted_places[pos])
        }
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
            type_index.find(structural_type)?;
            graph.place_types.insert(place.id, structural_type);
            graph.places.push(DescriptorPlace {
                producer: None,
                place: place.id,
                definition: DescriptorDefinition::Local,
            });
        }
    }
    if graph.places.len() > 1 && !graph.places.is_sorted_by_key(|row| row.place) {
        graph.places.sort_unstable_by_key(|row| row.place);
    }
    let mut adapter = UnitFlowAdapter {
        types,
        type_index,
        boundaries,
        callables,
        functions,
        sorted_functions,
        function,
        operation_projection,
        slot_kind,
        preserves_boundary,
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
