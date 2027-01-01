// We adapt current abstract and optimization-unit function bodies into cohort
// descriptor flow graphs (`DescriptorMachine`) for views, ordinary references,
// and borrowed storage. For each function we register every structural place
// (parameters, block arrivals, operation results, byte literals, and trivial
// affine locals), walk every node via `UnitFlowAdapter` to record scalar
// observations, payload invalidations, derivations, calls, cleanups, and
// successor edges, then finish by attaching forwarded case-membership
// conditions and index literals.
//
// - `operations`: per-node scalar observations, payload invalidations, and structural operations.
// - `calls`: callable, module, and boundary call adaptation plus scalar call guarantees.
// - `control_and_cleanup`: case successors, cleanup rosters, exit handbacks, and successor edges.
// - `access_results`: access-origin graph queries.
// - `scalar_expressions`: unit-level scalar expression and native-address reconstruction.

// We reconstruct every graph directly from current operations rather than from
// retained source summaries so target lowering and emission still get exact
// returned descriptor origins and access results after transformations mutate
// the unit. Owned-cleanup graph tests live in `owned_cleanup_graph_tests.rs`.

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
    DescriptorLocation, StructuralTypeIndex,
};
use terminal_semantics::descriptor_results::{
    self as kernel, DescriptorDefinition, DescriptorInvocationOwner, DescriptorMachine,
    DescriptorMachineSignature, DescriptorPlace, machine_invocation_for_signature_indexed,
    writable_descriptor_slots_indexed,
};
use terminal_semantics::runtime_structural_path_tip;

/// Drop per-machine flow tables across `Workers`.
pub fn release_reference_graph<Workers: optimization_unit::function_ranges::FunctionRanges>(
    mut graph: Vec<DescriptorMachine>,
) {
    if Workers::workers() <= 1 || graph.len() <= 1 {
        drop(graph);
        return;
    }
    clear_flow::<Workers>(&mut graph, false);
}

fn clear_flow<Workers: optimization_unit::function_ranges::FunctionRanges>(
    graph: &mut [DescriptorMachine],
    retain_places: bool,
) {
    // A single large body can own more allocated flow rows than hundreds
    // of small bodies. Divide teardown by the retained flow rather than by
    // machine count, leaving the graph in place until all borrowers finish.
    let ranges = optimization_unit::function_ranges::instruction_ranges(
        graph.iter().map(|machine| machine.flow.len().max(1)),
        Workers::workers(),
    );
    let mut remaining = graph;
    let mut chunks = Vec::with_capacity(ranges.len());
    for (range, _) in ranges {
        let (chunk, tail) = remaining.split_at_mut(range.len());
        chunks.push(chunk);
        remaining = tail;
    }
    let _ =
        optimization_unit::function_ranges::ordered::<Workers, _, _>(chunks.into_iter(), |chunk| {
            for machine in chunk {
                let mut vacant = empty_descriptor_machine(machine.id, machine.entry, 0);
                if retain_places {
                    vacant.places = std::mem::take(&mut machine.places);
                    vacant.place_types = std::mem::take(&mut machine.place_types);
                    for place in &mut vacant.places {
                        place.producer = None;
                    }
                }
                *machine = vacant;
            }
        });
}

pub mod access_results;
mod calls;
mod control_and_cleanup;
mod indexed_queries;
mod operations;
pub(crate) mod scalar_expressions;

struct CohortAdaptation<'a> {
    views: Option<NativeViewGraph<'a, 'a>>,
    slot_kind: kernel::DescriptorSlotKind,
    retain_scalar_reachability: bool,
    compact_flow: bool,
    known_native_address_effects: Option<bool>,
}

impl CohortAdaptation<'_> {
    fn references() -> Self {
        Self {
            views: None,
            slot_kind: kernel::DescriptorSlotKind::References,
            retain_scalar_reachability: true,
            compact_flow: false,
            known_native_address_effects: None,
        }
    }

    fn borrowed_storage(known_native_address_effects: Option<bool>) -> Self {
        Self {
            // Match DescriptorAnalysis::for_native_returned_views. A later
            // view may be drawn from an earlier call's returned reference.
            // Returned-view queries never run payload scalar reachability.
            views: None,
            slot_kind: kernel::DescriptorSlotKind::BorrowedStorage,
            retain_scalar_reachability: false,
            compact_flow: true,
            known_native_address_effects,
        }
    }
}

pub fn abstract_reference_catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function AbstractFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
) -> Option<Vec<DescriptorMachine>> {
    let raw_functions = functions.into_iter().collect::<Vec<_>>();
    let functions = raw_functions
        .into_iter()
        .map(reconstruct_psi_optimization_function_seed)
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    let (machines, _, _) = adapt_catalog_cohort::<optimization_unit::function_ranges::SingleRange>(
        functions.iter(),
        boundaries,
        &DescriptorTypes::new(types),
        callables,
        |_, node| Some(Cow::Borrowed(node.operation)),
        |_, _| false,
        CohortAdaptation::references(),
    )?;
    Some(machines)
}

/// One structural inventory for demand scanning and both native flow projections.
pub struct DescriptorTypes<'a> {
    types: &'a [StructuralTypeDeclaration],
    index: StructuralTypeIndex<'a>,
}

/// Keep the exact input rows so only the same immutable functions can reuse
/// validated places. The two demand closures can differ.
pub struct NativeViewGraph<'function, 'a> {
    functions: Box<[&'function PsiOptimizationFunction]>,
    machines: Box<[DescriptorMachine]>,
    types: &'a [StructuralTypeDeclaration],
}

impl NativeViewGraph<'_, '_> {
    pub fn release<Workers: optimization_unit::function_ranges::FunctionRanges>(self) {
        release_reference_graph::<Workers>(self.machines.into_vec());
    }

    pub fn machines(&self) -> &[DescriptorMachine] {
        &self.machines
    }
}

impl<'a> DescriptorTypes<'a> {
    pub fn new(types: &'a [StructuralTypeDeclaration]) -> Self {
        Self {
            types,
            index: StructuralTypeIndex::new(types),
        }
    }

    pub fn index(&self) -> &StructuralTypeIndex<'a> {
        &self.index
    }
}

/// Build the borrowed-storage descriptor graph across `Workers`. Callers that
/// already scanned for `BorrowAt` may pass `Some(track_native_address_effects)`
/// to skip a redundant whole-unit scan.
pub fn optimized_catalog_graph<
    'function,
    'boundary,
    Workers: optimization_unit::function_ranges::FunctionRanges,
>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    known_native_address_effects: Option<bool>,
) -> Option<Vec<DescriptorMachine>> {
    DescriptorTypes::new(types)
        .views::<Workers>(
            functions,
            boundaries,
            callables,
            operation,
            known_native_address_effects,
        )
        .map(|graph| graph.machines.into_vec())
}

impl<'types> DescriptorTypes<'types> {
    pub fn views<
        'function,
        'boundary,
        Workers: optimization_unit::function_ranges::FunctionRanges,
    >(
        &self,
        functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
        boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
        callables: &terminal_psi::TerminalCallableCatalog,
        operation: impl for<'node> Fn(
            &PsiOptimizationFunction,
            &'node OptimizationNode,
        ) -> Option<Cow<'node, O>>
        + Sync,
        known_native_address_effects: Option<bool>,
    ) -> Option<NativeViewGraph<'function, 'types>> {
        let functions = functions.into_iter().collect::<Box<[_]>>();
        let (machines, _, _) = adapt_catalog_cohort::<Workers>(
            functions.iter().copied(),
            boundaries,
            self,
            callables,
            operation,
            |_, _| false,
            CohortAdaptation::borrowed_storage(known_native_address_effects),
        )?;
        Some(NativeViewGraph {
            functions,
            machines: machines.into_boxed_slice(),
            types: self.types,
        })
    }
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
    let (machines, _, _) = adapt_catalog_cohort::<optimization_unit::function_ranges::SingleRange>(
        functions,
        boundaries,
        &DescriptorTypes::new(types),
        callables,
        operation,
        |_, _| false,
        CohortAdaptation::references(),
    )?;
    Some(machines)
}

/// Tracks whether each adapted `DescriptorMachine` had a custom `operation_projection`
/// replacement or custom `preserves_boundary` hit so unmodified entries can be moved
/// straight into downstream reference-slot passes without re-adapting the full unit.
pub struct ReusableReferenceGraph {
    pub machines: Box<[DescriptorMachine]>,
    pub boundary_adjusted: Box<[bool]>,
    pub has_native_address_effects: bool,
}

impl ReusableReferenceGraph {
    pub fn into_machines(self) -> Vec<DescriptorMachine> {
        self.machines.into_vec()
    }
}

pub fn optimized_reference_catalog_graph_tracked<
    'function,
    'boundary,
    Workers: optimization_unit::function_ranges::FunctionRanges,
>(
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
    known_native_address_effects: Option<bool>,
) -> Option<ReusableReferenceGraph> {
    DescriptorTypes::new(types).references::<Workers>(
        functions,
        boundaries,
        callables,
        operation,
        preserves_boundary,
        known_native_address_effects,
        None,
    )
}

impl DescriptorTypes<'_> {
    pub fn references<
        'function,
        'boundary,
        Workers: optimization_unit::function_ranges::FunctionRanges,
    >(
        &self,
        functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
        boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
        callables: &terminal_psi::TerminalCallableCatalog,
        operation: impl for<'node> Fn(
            &PsiOptimizationFunction,
            &'node OptimizationNode,
        ) -> Option<Cow<'node, O>>
        + Sync,
        preserves_boundary: impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool + Sync,
        known_native_address_effects: Option<bool>,
        views: Option<NativeViewGraph<'_, '_>>,
    ) -> Option<ReusableReferenceGraph> {
        let (machines, boundary_adjusted, has_native_address_effects) =
            adapt_catalog_cohort::<Workers>(
                functions,
                boundaries,
                self,
                callables,
                operation,
                preserves_boundary,
                CohortAdaptation {
                    known_native_address_effects,
                    views,
                    ..CohortAdaptation::references()
                },
            )?;
        Some(ReusableReferenceGraph {
            machines: machines.into_boxed_slice(),
            boundary_adjusted: boundary_adjusted.into_boxed_slice(),
            has_native_address_effects,
        })
    }
}

struct PreparedCohortIndex<'function, 'boundary> {
    functions: Vec<&'function PsiOptimizationFunction>,
    boundaries: Vec<&'boundary BoundaryMachineDeclaration>,
    boundaries_strictly_sorted: bool,
    sorted_boundaries: Vec<(semantic_vocabulary::BoundaryMachineId, usize)>,
    sorted_functions: Vec<(MachineId, usize)>,
    track_native_address_effects: bool,
}

impl<'function, 'boundary> PreparedCohortIndex<'function, 'boundary> {
    fn build(
        functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
        boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
        known_native_address_effects: Option<bool>,
    ) -> Option<Self> {
        let functions = functions.into_iter().collect::<Vec<_>>();
        let boundaries = boundaries.into_iter().collect::<Vec<_>>();
        let boundaries_strictly_sorted = boundaries.windows(2).all(|pair| pair[0].id < pair[1].id);
        let sorted_boundaries: Vec<(semantic_vocabulary::BoundaryMachineId, usize)> =
            if boundaries_strictly_sorted {
                Vec::new()
            } else {
                let mut entries: Vec<_> = boundaries
                    .iter()
                    .enumerate()
                    .map(|(boundary_index, declaration)| (declaration.id, boundary_index))
                    .collect();
                entries.sort_unstable_by_key(|&(id, _)| id);
                entries
            };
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
        let track_native_address_effects = match known_native_address_effects {
            Some(known) => known,
            None => functions.iter().any(|function| {
                function
                    .operations()
                    .any(|operation| matches!(operation, O::BorrowAt { .. }))
            }),
        };
        Some(Self {
            functions,
            boundaries,
            boundaries_strictly_sorted,
            sorted_boundaries,
            sorted_functions,
            track_native_address_effects,
        })
    }
}

fn function_ranges(
    functions: &[&PsiOptimizationFunction],
    partition_count: usize,
) -> Vec<(std::ops::Range<usize>, usize)> {
    optimization_unit::function_ranges::instruction_ranges(
        functions
            .iter()
            .map(|function| function.operation_count().max(1)),
        partition_count,
    )
}

// Neighboring functions can have similar operation counts but very different
// storage and projection costs. Spread contiguous ranges over the fixed worker
// lanes and restore their order when publishing the graph.
fn striped_ranges<T>(mut ranges: Vec<(T, usize)>, workers: usize) -> Vec<T> {
    for (ordinal, (_, lane)) in ranges.iter_mut().enumerate() {
        *lane = ordinal % workers;
    }
    ranges.sort_by_key(|(_, lane)| *lane);
    ranges.into_iter().map(|(range, _)| range).collect()
}

#[test]
fn stripe_descriptor_ranges_across_uneven_worker_lanes() {
    let ranges = [
        (0..5, 50),
        (5..6, 50),
        (6..9, 50),
        (9..10, 48),
        (10..11, 47),
    ];
    assert_eq!(
        striped_ranges(ranges.to_vec(), 3),
        [0..5, 9..10, 5..6, 10..11, 6..9]
    );
    assert_eq!(
        striped_ranges(ranges.to_vec(), 1),
        ranges.map(|(range, _)| range)
    );
    assert!(striped_ranges::<()>(Vec::new(), 1).is_empty());
}

fn adapt_catalog_cohort<
    'function,
    'boundary,
    Workers: optimization_unit::function_ranges::FunctionRanges,
>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    catalog: &DescriptorTypes<'_>,
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    preserves_boundary: impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool + Sync,
    adaptation: CohortAdaptation<'_>,
) -> Option<(Vec<DescriptorMachine>, Vec<bool>, bool)> {
    let CohortAdaptation {
        views,
        slot_kind,
        retain_scalar_reachability,
        compact_flow,
        known_native_address_effects,
    } = adaptation;
    let prepared = PreparedCohortIndex::build(functions, boundaries, known_native_address_effects)?;
    let workers = Workers::workers().max(1);
    let ranges = function_ranges(&prepared.functions, workers.saturating_mul(4));
    // Reuse the allocation as well as the validated places when both
    // closures cover the same functions. For different closures, transfer
    // only rows belonging to the exact same immutable function and types.
    let functions = &prepared.functions;
    let mut registered = vec![false; functions.len()];
    let vacant = |function: &&PsiOptimizationFunction| {
        empty_descriptor_machine(function.machine, (function.entry, 0), 0)
    };
    let mut machines = if let Some(mut previous) = views
        && std::ptr::eq(previous.types, catalog.types)
    {
        clear_flow::<Workers>(&mut previous.machines, true);
        let prior = previous.machines.into_vec();
        if previous.functions.len() == functions.len()
            && previous
                .functions
                .iter()
                .zip(functions)
                .all(|(left, right)| std::ptr::eq(*left, *right))
        {
            registered.fill(true);
            prior
        } else {
            let mut rows = previous.functions.iter().copied().zip(prior).peekable();
            functions
                .iter()
                .zip(&mut registered)
                .map(|(function, reused)| {
                    while rows
                        .peek()
                        .is_some_and(|(prior, _)| prior.machine < function.machine)
                    {
                        rows.next();
                    }
                    if let Some((_, row)) =
                        rows.next_if(|(prior, _)| std::ptr::eq(*prior, *function))
                    {
                        *reused = true;
                        row
                    } else {
                        vacant(function)
                    }
                })
                .collect()
        }
    } else {
        functions.iter().map(vacant).collect()
    };
    let mut adjusted = vec![false; functions.len()];
    let mut remaining = machines.as_mut_slice();
    let mut flags = adjusted.as_mut_slice();
    let mut chunks = Vec::with_capacity(ranges.len());
    for (range, weight) in ranges {
        let (rows, tail) = remaining.split_at_mut(range.len());
        remaining = tail;
        let (markers, tail) = flags.split_at_mut(range.len());
        flags = tail;
        chunks.push(((range, rows, markers), weight));
    }
    let parts = optimization_unit::function_ranges::ordered::<Workers, _, _>(
        striped_ranges(chunks, workers).into_iter(),
        |(range, rows, markers)| {
            for (index, (row, marker)) in range.zip(rows.iter_mut().zip(markers)) {
                let function = functions[index];
                let (machine, boundary_adjusted) = adapt(
                    catalog.types,
                    &catalog.index,
                    &prepared.boundaries,
                    prepared.boundaries_strictly_sorted,
                    &prepared.sorted_boundaries,
                    callables,
                    &prepared.functions,
                    &prepared.sorted_functions,
                    function,
                    &operation,
                    slot_kind,
                    retain_scalar_reachability,
                    compact_flow,
                    &preserves_boundary,
                    prepared.track_native_address_effects,
                    registered[index].then_some(&mut *row),
                )?;
                *row = machine;
                *marker = boundary_adjusted;
            }
            Some(())
        },
    );
    parts.into_iter().collect::<Option<()>>()?;
    Some((machines, adjusted, prepared.track_native_address_effects))
}

// Share the cohort indexes, but only materialize one storage flow at a time
// in each projection worker. Compact flows can release their storage as soon
// as the caller has checked the corresponding invocation operands.
pub(super) struct CallableReferenceFlows<'a> {
    prepared: PreparedCohortIndex<'a, 'a>,
    type_index: StructuralTypeIndex<'a>,
    types: &'a [StructuralTypeDeclaration],
    callables: &'a terminal_psi::TerminalCallableCatalog,
    full_required: Box<[bool]>,
    ranges: Box<[(std::ops::Range<usize>, usize)]>,
}

pub(super) struct CallableRange<'a> {
    pub(super) indices: std::ops::Range<usize>,
    reused: Box<[Option<&'a mut DescriptorMachine>]>,
}

impl<'a> CallableReferenceFlows<'a> {
    pub(super) fn prepare<Workers: optimization_unit::function_ranges::FunctionRanges>(
        functions: &'a [PsiOptimizationFunction],
        boundaries: &'a [BoundaryMachineDeclaration],
        types: &'a [StructuralTypeDeclaration],
        callables: &'a terminal_psi::TerminalCallableCatalog,
    ) -> Option<Self> {
        let prepared = PreparedCohortIndex::build(functions, boundaries, None)?;
        let ranges = function_ranges(&prepared.functions, Workers::workers());
        let full_required = compute_callable_full_flow_requirements::<Workers>(
            &prepared, types, callables, &ranges,
        );
        Some(Self {
            prepared,
            type_index: StructuralTypeIndex::new(types),
            types,
            callables,
            full_required: full_required.into_boxed_slice(),
            ranges: ranges.into_boxed_slice(),
        })
    }

    pub(super) fn type_index(&self) -> &StructuralTypeIndex<'a> {
        &self.type_index
    }

    pub(super) fn ranges<'graph>(
        &self,
        reusable: Option<&'graph mut ReusableReferenceGraph>,
        invalidated_machines: &[MachineId],
    ) -> Vec<CallableRange<'graph>> {
        let prepared = &self.prepared;
        let reusable = reusable.filter(|graph| {
            graph.has_native_address_effects == prepared.track_native_address_effects
                && graph.machines.len() == graph.boundary_adjusted.len()
                && invalidated_machines
                    .windows(2)
                    .all(|pair| pair[0] < pair[1])
        });
        // Each function has a unique identity. Transfer one exclusive borrow
        // per eligible producer row before workers run, even when the producer
        // and consumer enumerate machines in different orders.
        let mut by_machine = Vec::new();
        if let Some(graph) = reusable {
            by_machine.extend(
                graph
                    .machines
                    .iter_mut()
                    .zip(&graph.boundary_adjusted)
                    .map(|(row, &adjusted)| (row.id, (!adjusted).then_some(row))),
            );
            if !by_machine.is_sorted_by_key(|row| row.0) {
                by_machine.sort_unstable_by_key(|row| row.0);
            }
        }
        self.ranges
            .iter()
            .cloned()
            .map(|(indices, _)| {
                let reused = if by_machine.is_empty() {
                    Box::default()
                } else {
                    prepared.functions[indices.clone()]
                        .iter()
                        .map(|function| {
                            if invalidated_machines
                                .binary_search(&function.machine)
                                .is_ok()
                            {
                                return None;
                            }
                            let position = by_machine
                                .binary_search_by_key(&function.machine, |row| row.0)
                                .ok()?;
                            by_machine[position].1.take()
                        })
                        .collect()
                };
                CallableRange { indices, reused }
            })
            .collect()
    }

    pub(super) fn rows(
        &self,
        range: CallableRange<'_>,
    ) -> impl ExactSizeIterator<Item = Option<CallableFlow>> {
        let prepared = &self.prepared;
        let mut reused = range.reused.into_vec().into_iter();
        range.indices.map(move |index| {
            let reused_row = reused.next().flatten();
            let function = prepared.functions[index];
            if !self.full_required[index] {
                return Some(CallableFlow {
                    graph: callable_actual_places(function),
                    minimal: true,
                    retain_storage: false,
                });
            }
            if let Some(row) = reused_row {
                let vacant = empty_descriptor_machine(row.id, row.entry, 0);
                // Reusing the admission graph supplies actual-place types. It
                // does not change which functions need storage flow after
                // projection. Release the same rows as a fresh projection.
                return Some(CallableFlow {
                    graph: std::mem::replace(row, vacant),
                    minimal: false,
                    retain_storage: true,
                });
            }
            adapt(
                self.types,
                &self.type_index,
                &prepared.boundaries,
                prepared.boundaries_strictly_sorted,
                &prepared.sorted_boundaries,
                self.callables,
                &prepared.functions,
                &prepared.sorted_functions,
                function,
                &|_, node| Some(Cow::Borrowed(node.operation)),
                kernel::DescriptorSlotKind::References,
                true,
                false,
                &|_, _| false,
                prepared.track_native_address_effects,
                None,
            )
            .map(|(graph, minimal)| CallableFlow {
                graph,
                minimal,
                retain_storage: true,
            })
        })
    }
}

/// Keep full input checks for a reused admission graph even when its
/// descriptor storage can be retired before callable reachability.
pub(super) struct CallableFlow {
    pub(super) graph: DescriptorMachine,
    pub(super) minimal: bool,
    pub(super) retain_storage: bool,
}

struct CallableBearingTypes<'a> {
    dense: bool,
    sorted_slots: &'a [(StructuralTypeId, usize)],
    marked: &'a [bool],
}

impl CallableBearingTypes<'_> {
    fn slot_of(&self, id: StructuralTypeId) -> Option<usize> {
        if self.dense {
            let slot_index = (id.get() as usize).checked_sub(1)?;
            return (slot_index < self.marked.len()).then_some(slot_index);
        }
        self.sorted_slots
            .binary_search_by_key(&id, |&(candidate, _)| candidate)
            .ok()
            .map(|position| self.sorted_slots[position].1)
    }

    #[inline]
    fn contains(&self, id: StructuralTypeId) -> bool {
        !self.slot_of(id).is_some_and(|slot| !self.marked[slot])
    }
}

fn field_type_is_callable_bearing(
    field_type: &terminal_psi::StructuralFieldType,
    callable_bearing: &CallableBearingTypes<'_>,
) -> bool {
    use semantic_vocabulary::ScalarType;
    use terminal_psi::StructuralFieldType;
    match field_type {
        StructuralFieldType::Scalar(ScalarType::Callable(_))
        | StructuralFieldType::Atomic(ScalarType::Callable(_)) => true,
        StructuralFieldType::Erased {
            scalar: Some(ScalarType::Callable(_)),
            ..
        } => true,
        StructuralFieldType::Structural(id) => callable_bearing.contains(*id),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Erased { .. } => false,
    }
}

fn compute_callable_bearing_types(
    types: &[StructuralTypeDeclaration],
    has_contracts: bool,
) -> (bool, Vec<(StructuralTypeId, usize)>, Vec<bool>) {
    let dense = types
        .iter()
        .enumerate()
        .all(|(type_index, decl)| decl.id.get() == (type_index as u64) + 1);
    let sorted_slots: Vec<(StructuralTypeId, usize)> = if dense {
        Vec::new()
    } else {
        let mut entries: Vec<_> = types
            .iter()
            .enumerate()
            .map(|(type_index, decl)| (decl.id, type_index))
            .collect();
        entries.sort_unstable_by_key(|&(id, _)| id);
        entries
    };
    let mut marked = vec![false; types.len()];
    let mut changed = true;
    while changed {
        changed = false;
        for (slot, decl) in types.iter().enumerate() {
            if marked[slot] {
                continue;
            }
            let view = CallableBearingTypes {
                dense,
                sorted_slots: &sorted_slots,
                marked: &marked,
            };
            let bearing = match &decl.shape {
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::TypeParameter => has_contracts,
                StructuralTypeShape::PrimitiveScalar(scalar) => {
                    matches!(scalar, semantic_vocabulary::ScalarType::Callable(_))
                }
                StructuralTypeShape::ByteSequence(_) | StructuralTypeShape::AtomicCell(_) => false,
                StructuralTypeShape::Reference { referent, .. } => view.contains(*referent),
                StructuralTypeShape::ElementView { element, .. }
                | StructuralTypeShape::FixedArray { element, .. } => view.contains(*element),
                StructuralTypeShape::Record { fields, .. } => fields
                    .iter()
                    .any(|field| field_type_is_callable_bearing(&field.field_type, &view)),
                StructuralTypeShape::Sum { cases } => cases.iter().any(|case| {
                    case.fields
                        .iter()
                        .any(|field| field_type_is_callable_bearing(&field.field_type, &view))
                }),
                StructuralTypeShape::Mixed { fields, cases }
                | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                    fields
                        .iter()
                        .any(|field| field_type_is_callable_bearing(&field.field_type, &view))
                        || cases.iter().any(|case| {
                            case.fields.iter().any(|field| {
                                field_type_is_callable_bearing(&field.field_type, &view)
                            })
                        })
                }
            };
            if bearing {
                marked[slot] = true;
                changed = true;
            }
        }
    }
    (dense, sorted_slots, marked)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CallableFlowRequirement {
    Minimal,
    LocalFull,
    TransitiveFull,
}

fn find_function_index(
    functions: &[&PsiOptimizationFunction],
    functions_sorted: bool,
    sorted_functions: &[(MachineId, usize)],
    target: MachineId,
) -> Option<usize> {
    if functions_sorted {
        if let Some(slot) = usize::try_from(target.get())
            .ok()
            .and_then(|raw| raw.checked_sub(1))
            && functions
                .get(slot)
                .is_some_and(|function| function.machine == target)
        {
            return Some(slot);
        }
        return functions
            .binary_search_by_key(&target, |function| function.machine)
            .ok();
    }
    sorted_functions
        .binary_search_by_key(&target, |&(id, _)| id)
        .ok()
        .map(|position| sorted_functions[position].1)
}

/// Computes which functions in a callable-projection cohort require full
/// descriptor adaptation rather than the minimal control-only flow.
///
/// Any function participating in callable semantics may trigger
/// `DescriptorDataflow::prepare_states` during storage-source or invalidation
/// queries, which summarizes every transitive `Machine` callee recorded in
/// `graph.calls`. Those transitive callees must therefore also retain full
/// descriptor flows instead of being collapsed to empty/control-only skeletons.
fn compute_callable_full_flow_requirements<
    Workers: optimization_unit::function_ranges::FunctionRanges,
>(
    prepared: &PreparedCohortIndex<'_, '_>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    ranges: &[(std::ops::Range<usize>, usize)],
) -> Vec<bool> {
    let functions = prepared.functions.as_slice();
    let sorted_functions = prepared.sorted_functions.as_slice();
    let functions_sorted = sorted_functions.is_empty();
    let track_native_address_effects = prepared.track_native_address_effects;
    let has_contracts = !callables.contracts.is_empty();
    let (dense, sorted_slots, marked) = compute_callable_bearing_types(types, has_contracts);
    let callable_bearing = CallableBearingTypes {
        dense,
        sorted_slots: &sorted_slots,
        marked: &marked,
    };
    let track_callees = has_contracts;
    let mut full_required = vec![false; functions.len()];
    let mut expanded = if track_callees {
        vec![false; functions.len()]
    } else {
        Vec::new()
    };
    let mut worklist = Vec::new();
    // Only classification is independent. Preserve the original root order
    // and walk transitive callees once after all classifications complete.
    let mut requirements = vec![CallableFlowRequirement::Minimal; functions.len()];
    let mut remaining = requirements.as_mut_slice();
    let mut chunks = Vec::with_capacity(ranges.len());
    for (indices, _) in ranges {
        let (chunk, tail) = remaining.split_at_mut(indices.len());
        remaining = tail;
        chunks.push((&functions[indices.clone()], chunk));
    }
    let completed = Workers::map(chunks, |(local_functions, chunk)| {
        for (function, requirement) in local_functions.iter().zip(chunk) {
            *requirement =
                classify_callable_flow_requirement(function, &callable_bearing, has_contracts);
        }
    });
    assert_eq!(
        completed.len(),
        ranges.len(),
        "callable classification omitted a range"
    );
    for (index, requirement) in requirements.into_iter().enumerate() {
        match requirement {
            CallableFlowRequirement::Minimal => {}
            CallableFlowRequirement::LocalFull => {
                full_required[index] = true;
            }
            CallableFlowRequirement::TransitiveFull => {
                full_required[index] = true;
                if track_callees {
                    expanded[index] = true;
                    worklist.push(index);
                }
            }
        }
    }
    while let Some(caller_index) = worklist.pop() {
        let caller = functions[caller_index];
        let mut mark_callee = |callee: MachineId| {
            if let Some(callee_index) =
                find_function_index(functions, functions_sorted, sorted_functions, callee)
            {
                full_required[callee_index] = true;
                if !expanded[callee_index] {
                    expanded[callee_index] = true;
                    worklist.push(callee_index);
                }
            }
        };
        for block in &caller.blocks {
            for node in block.nodes() {
                if let O::CallStructural {
                    callee: abstract_operations::AbstractCallTarget::Machine(callee),
                    structural_arguments,
                    claim_transfers,
                    result,
                    ..
                } = node.operation
                    && (track_native_address_effects
                        || !structural_arguments.is_empty()
                        || !claim_transfers.is_empty()
                        || !matches!(
                            result,
                            abstract_operations::AbstractStructuralCallResult::Scalar(_)
                        ))
                {
                    mark_callee(*callee);
                }
                for (_, actions) in node.operation.cleanup_rosters() {
                    for action in actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                        {
                            mark_callee(cleanup.cleanup_machine);
                        }
                    }
                }
                for edge in &node.successors {
                    for action in &edge.cleanup_actions {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                        {
                            mark_callee(cleanup.cleanup_machine);
                        }
                    }
                }
            }
        }
    }
    full_required
}

fn classify_callable_flow_requirement(
    function: &PsiOptimizationFunction,
    callable_bearing: &CallableBearingTypes<'_>,
    has_contracts: bool,
) -> CallableFlowRequirement {
    use semantic_vocabulary::ScalarType;
    if function
        .parameters
        .iter()
        .any(|param| matches!(param.scalar_type, ScalarType::Callable(_)))
    {
        return CallableFlowRequirement::TransitiveFull;
    }
    if function
        .result
        .scalar()
        .is_some_and(|res| matches!(res.scalar_type, ScalarType::Callable(_)))
    {
        return CallableFlowRequirement::TransitiveFull;
    }
    if function
        .structural_parameters
        .iter()
        .any(|param| callable_bearing.contains(param.structural_type))
    {
        return CallableFlowRequirement::TransitiveFull;
    }
    if function
        .result
        .structural()
        .is_some_and(|res| callable_bearing.contains(res.structural_type))
    {
        return CallableFlowRequirement::TransitiveFull;
    }
    for place in function.structural_places.iter() {
        match place.kind {
            StructuralPlaceKind::OperationResult {
                structural_type, ..
            }
            | StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            }
            | StructuralPlaceKind::TrivialAffineLocal {
                structural_type, ..
            } if callable_bearing.contains(structural_type) => {
                return CallableFlowRequirement::TransitiveFull;
            }
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. }
            | StructuralPlaceKind::ProviderAttachment { .. } => {}
        }
    }
    let mut has_conditional = false;
    let mut has_bool_const = false;
    for block in &function.blocks {
        if block
            .parameters
            .iter()
            .any(|param| matches!(param.scalar_type, ScalarType::Callable(_)))
        {
            return CallableFlowRequirement::TransitiveFull;
        }
        if block
            .structural_parameters
            .iter()
            .any(|param| callable_bearing.contains(param.structural_type))
        {
            return CallableFlowRequirement::TransitiveFull;
        }
        for node in block.nodes() {
            if node
                .definitions
                .iter()
                .any(|def| matches!(def.scalar_type, ScalarType::Callable(_)))
            {
                return CallableFlowRequirement::TransitiveFull;
            }
            match node.operation {
                O::Conditional { .. } => has_conditional = true,
                O::BooleanConstant { .. } => has_bool_const = true,
                O::SelectMachine { .. } => return CallableFlowRequirement::TransitiveFull,
                O::BoundaryCall { .. }
                | O::ExternalCompletion { .. }
                | O::InvokeNoNormal { .. } => {
                    if has_contracts {
                        return CallableFlowRequirement::TransitiveFull;
                    }
                }
                O::CallStructural {
                    callee: abstract_operations::AbstractCallTarget::Callable { .. },
                    ..
                } => return CallableFlowRequirement::TransitiveFull,
                O::StructuralScalarFieldStore {
                    opened_callable: Some(_),
                    ..
                } => return CallableFlowRequirement::TransitiveFull,
                O::StructuralScalarFieldStore { value, .. }
                    if matches!(value.scalar_type, ScalarType::Callable(_)) =>
                {
                    return CallableFlowRequirement::TransitiveFull;
                }
                O::PrimitiveScalarRead {
                    storage_scalar: ScalarType::Callable(_),
                    ..
                } => {
                    return CallableFlowRequirement::TransitiveFull;
                }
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
                | O::PortWrite { .. }
                | O::RegisterAccess { .. }
                | O::IntegerConstant { .. }
                | O::WideIntegerConstant { .. }
                | O::IeeeFloatConstant { .. }
                | O::FloatResultPolicy { .. }
                | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                | O::IeeeFloatCompare { .. }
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
                | O::ScalarSelect { .. }
                | O::ScalarClassify { .. }
                | O::ScalarDeclassify { .. }
                | O::IntegerBitwiseAnd { .. }
                | O::IntegerBitwiseOr { .. }
                | O::IntegerBitwiseXor { .. }
                | O::IntegerShift { .. }
                | O::IntegerArithmetic { .. }
                | O::TrappingInteger { .. }
                | O::Jump { .. }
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
                | O::Crash { .. }
                | O::PrivilegeExit { .. }
                | O::CallStructural {
                    callee: abstract_operations::AbstractCallTarget::Machine(_),
                    ..
                }
                | O::StructuralScalarFieldStore {
                    opened_callable: None,
                    ..
                }
                | O::PrimitiveScalarRead { .. } => {}
            }
            for (_, actions) in node.operation.cleanup_rosters() {
                if actions.iter().any(|action| {
                    matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                    )
                }) {
                    return CallableFlowRequirement::TransitiveFull;
                }
            }
            for edge in &node.successors {
                if edge.cleanup_actions.iter().any(|action| {
                    matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                    )
                }) {
                    return CallableFlowRequirement::TransitiveFull;
                }
            }
        }
    }
    if has_conditional && has_bool_const {
        // Fall back to full adapt only when a constant boolean may prune a dead call edge.
        let mut const_bools = Vec::new();
        for def_block in &function.blocks {
            for def_node in def_block.nodes() {
                if let O::BooleanConstant { result, .. } = def_node.operation {
                    const_bools.push(*result);
                }
            }
        }
        const_bools.sort_unstable();
        for check_block in &function.blocks {
            for check_node in check_block.nodes() {
                if let O::Conditional { condition, .. } = check_node.operation
                    && const_bools.binary_search(condition).is_ok()
                {
                    return CallableFlowRequirement::LocalFull;
                }
            }
        }
    }
    CallableFlowRequirement::Minimal
}

fn empty_descriptor_machine(
    id: MachineId,
    entry: (BlockId, u32),
    places_capacity: usize,
) -> DescriptorMachine {
    DescriptorMachine {
        id,
        entry,
        returns: None,
        places: Vec::with_capacity(places_capacity),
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
        payload_entry_predicates: None,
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
    }
}

// Only structural actuals need temporary place types. There are no owned
// cleanup invocations or callable payloads on this path.
fn callable_actual_places(function: &PsiOptimizationFunction) -> DescriptorMachine {
    let mut graph = empty_descriptor_machine(function.machine, (function.entry, 0), 0);
    if !function.block_nodes().any(|node| {
        matches!(
            node.operation,
            O::CallStructural {
                structural_arguments,
                ..
            } | O::BoundaryCall {
                structural_arguments,
                ..
            } | O::ExternalCompletion {
                structural_arguments,
                ..
            } | O::InvokeNoNormal {
                structural_arguments,
                ..
            } if !structural_arguments.is_empty()
        )
    }) {
        return graph;
    }
    for parameter in function.structural_parameters.iter() {
        graph
            .place_types
            .insert(parameter.place, parameter.structural_type);
    }
    for block in &function.blocks {
        for parameter in &block.structural_parameters {
            graph
                .place_types
                .insert(parameter.place, parameter.structural_type);
        }
        for node in block.nodes() {
            if let abstract_operations::byte_literal_establish_pair_pattern!(
                place,
                structural_type,
                ..
            ) = node.operation
            {
                graph.place_types.insert(place.id, structural_type.id);
            } else if let Some((_, result)) = node.operation.structural_result() {
                graph
                    .place_types
                    .insert(result.place, result.structural_type);
            }
        }
    }
    for place in function.structural_places.iter() {
        if let StructuralPlaceKind::TrivialAffineLocal {
            structural_type, ..
        } = place.kind
            && !graph.place_types.contains_key(&place.id)
        {
            graph.place_types.insert(place.id, structural_type);
        }
    }
    graph
}

// Reachability still checks dead calls, predicate feasibility and cleanup
// successor ordinals. Keep the original positions of calls and all edges
// carrying a predicate or scalar substitution. Only contract fallthroughs
// that have no effect on the backward propagation of branch conditions.
pub(super) fn invocation_control_flow(
    function: &PsiOptimizationFunction,
    flow: DescriptorMachine,
    sites: &mut [(BlockId, u32)],
    has_cleanup_successor: bool,
) -> Option<DescriptorMachine> {
    let mut graph = empty_descriptor_machine(flow.id, flow.entry, 0);
    if sites.is_empty() {
        return Some(graph);
    }
    if !sites.is_sorted() {
        sites.sort_unstable();
    }
    let empty_ends: std::sync::Arc<[PlaceId]> = std::sync::Arc::from([]);
    let predicated = !flow.payload_edge_predicates.is_empty();
    if !predicated && !has_cleanup_successor {
        // Without edge predicates or cleanup successor checks, reachability of
        // every invocation depends only on block-level reachability from entry.
        // Fall back to the per-operation builder if any interior node has
        // outgoing successors (which splits fallthrough within a block).
        let blocks = &function.blocks;
        let has_interior_successors = blocks.iter().any(|block| {
            let count = block.metadata.len();
            count > 1
                && block.metadata[..count - 1]
                    .iter()
                    .any(|node| !node.successors.is_empty())
        });
        if !has_interior_successors {
            let block_count = blocks.len();
            let blocks_strictly_sorted = blocks.windows(2).all(|pair| pair[0].id < pair[1].id);
            let sorted_blocks: Vec<(BlockId, usize)> = if blocks_strictly_sorted {
                Vec::new()
            } else {
                let mut rows: Vec<_> = blocks
                    .iter()
                    .enumerate()
                    .map(|(index, block)| (block.id, index))
                    .collect();
                rows.sort_unstable_by_key(|&(id, _)| id);
                rows
            };
            let lookup_block = |target: BlockId| -> Option<usize> {
                let direct = target.get() as usize;
                if let Some(block) = blocks.get(direct)
                    && block.id == target
                {
                    return Some(direct);
                }
                if let Some(direct_minus_one) = direct.checked_sub(1)
                    && let Some(block) = blocks.get(direct_minus_one)
                    && block.id == target
                {
                    return Some(direct_minus_one);
                }
                if blocks_strictly_sorted {
                    blocks.binary_search_by_key(&target, |block| block.id).ok()
                } else {
                    sorted_blocks
                        .binary_search_by_key(&target, |&(id, _)| id)
                        .ok()
                        .map(|position| sorted_blocks[position].1)
                }
            };
            let mut reachable = vec![false; block_count];
            let entry_valid = if let Some(entry_idx) = lookup_block(flow.entry.0)
                && !blocks[entry_idx].operations().is_empty()
            {
                reachable[entry_idx] = true;
                let mut stack = Vec::with_capacity(block_count.min(32));
                stack.push(entry_idx);
                while let Some(block_idx) = stack.pop() {
                    if let Some(last) = blocks[block_idx].metadata.last() {
                        for edge in &last.successors {
                            if let Some(target_idx) = lookup_block(edge.target)
                                && !reachable[target_idx]
                                && !blocks[target_idx].operations().is_empty()
                            {
                                reachable[target_idx] = true;
                                stack.push(target_idx);
                            }
                        }
                    }
                }
                true
            } else {
                false
            };
            let mut entry_edges = Vec::new();
            let mut previous: Option<(BlockId, u32)> = None;
            for &site in sites.iter() {
                if previous == Some(site) {
                    continue;
                }
                previous = Some(site);
                let Some(block_idx) = lookup_block(site.0) else {
                    continue;
                };
                if (site.1 as usize) >= blocks[block_idx].operations().len() {
                    continue;
                }
                if site == flow.entry {
                    continue;
                }
                if reachable[block_idx] {
                    entry_edges.push(control_edge(None, site, &empty_ends));
                }
                graph.flow.insert(site, DescriptorFlowStep::default());
            }
            if entry_valid {
                graph.flow.insert(
                    flow.entry,
                    DescriptorFlowStep {
                        successors: entry_edges,
                        ..Default::default()
                    },
                );
            }
            return Some(graph);
        }
    }
    if predicated {
        graph.payload_edge_predicates = flow.payload_edge_predicates;
        graph.payload_scalar_bindings = flow.payload_scalar_bindings;
        graph.payload_scalar_parameters = flow.payload_scalar_parameters;
        graph.payload_scalar_definitions = flow.payload_scalar_definitions;
    }
    for block in &function.blocks {
        let mut start = (block.id, 0);
        // Several invocations may have the same owning operation. A cursor
        // over this block's sites visits each once, even with owned cleanups.
        let mut cursor = sites.partition_point(|&(id, _)| id < block.id);
        for (index, node) in block.metadata.iter().enumerate() {
            let position = (block.id, u32::try_from(index).ok()?);
            let invocation = sites.get(cursor) == Some(&position);
            while sites.get(cursor) == Some(&position) {
                cursor += 1;
            }
            if start != position
                && (invocation
                    || predicated
                        && (!node.successors.is_empty()
                            || graph.payload_scalar_definitions.contains_key(&position)
                            || graph.payload_edge_predicates.contains_key(&position)))
            {
                graph.flow.insert(
                    start,
                    DescriptorFlowStep {
                        successors: vec![control_edge(None, position, &empty_ends)],
                        ..Default::default()
                    },
                );
                start = position;
            }
            if !node.successors.is_empty() || index + 1 == block.operations().len() {
                graph.flow.insert(
                    start,
                    DescriptorFlowStep {
                        successors: node
                            .successors
                            .iter()
                            .map(|edge| {
                                control_edge(Some(edge.psi_edge), (edge.target, 0), &empty_ends)
                            })
                            .collect(),
                        ..Default::default()
                    },
                );
                if index + 1 < block.operations().len() {
                    start = (block.id, position.1.checked_add(1)?);
                }
            }
        }
    }
    Some(graph)
}

fn control_edge(
    edge: Option<semantic_vocabulary::EdgeId>,
    target: (BlockId, u32),
    empty_ends: &std::sync::Arc<[PlaceId]>,
) -> DescriptorFlowEdge {
    DescriptorFlowEdge {
        borrowed_header_ends: std::sync::Arc::clone(empty_ends),
        edge,
        effects: Vec::new(),
        definitions: Vec::new(),
        target,
        parameters: Vec::new(),
        bindings: Vec::new(),
    }
}

// :DenseIdFastPath
// IDs are usually dense and 1-based, so we probe `id - 1` before falling back
// to linear or binary search; this keeps common lookups at one bounds-checked
// array load instead of O(log N) comparisons.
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

#[inline]
fn find_unique_sorted<'items, K: Copy + Ord, T>(
    items: &'items [T],
    strictly_sorted: bool,
    sorted_index: &[(K, usize)],
    key: K,
    one_based_raw_id: u64,
    item_key: impl Fn(&T) -> K,
) -> Option<&'items T> {
    if strictly_sorted {
        if let Some(direct_index) = (one_based_raw_id as usize).checked_sub(1)
            && let Some(item) = items.get(direct_index)
            && item_key(item) == key
        {
            return Some(item);
        }
        return items
            .binary_search_by_key(&key, item_key)
            .ok()
            .map(|position| &items[position]);
    }
    let position = sorted_index
        .binary_search_by_key(&key, |&(candidate, _)| candidate)
        .ok()?;
    let prev_dup = position > 0 && sorted_index[position - 1].0 == key;
    let next_dup = position + 1 < sorted_index.len() && sorted_index[position + 1].0 == key;
    (!prev_dup && !next_dup).then_some(&items[sorted_index[position].1])
}

#[inline]
fn find_unique_place_in_slice<T: std::borrow::Borrow<terminal_psi::StructuralPlaceDeclaration>>(
    slice: &[T],
    place: PlaceId,
) -> Option<&terminal_psi::StructuralPlaceDeclaration> {
    let direct_index = place.get() as usize;
    let position = if slice
        .get(direct_index)
        .is_some_and(|row| row.borrow().id == place)
    {
        direct_index
    } else {
        slice
            .binary_search_by_key(&place, |row| row.borrow().id)
            .ok()?
    };
    let prev_dup = position > 0 && slice[position - 1].borrow().id == place;
    let next_dup = position + 1 < slice.len() && slice[position + 1].borrow().id == place;
    (!prev_dup && !next_dup).then_some(slice[position].borrow())
}

struct UnitFlowAdapter<'a, F, P> {
    types: &'a [StructuralTypeDeclaration],
    type_index: &'a StructuralTypeIndex<'a>,
    boundaries: &'a [&'a BoundaryMachineDeclaration],
    boundaries_strictly_sorted: bool,
    sorted_boundaries: &'a [(semantic_vocabulary::BoundaryMachineId, usize)],
    callables: &'a terminal_psi::TerminalCallableCatalog,
    functions: &'a [&'a PsiOptimizationFunction],
    sorted_functions: &'a [(MachineId, usize)], // Empty when `functions` is already strictly sorted by `MachineId`.
    function: &'a PsiOptimizationFunction,
    blocks_strictly_sorted: bool,
    sorted_blocks: &'a [(BlockId, usize)],
    operation_projection: &'a F, // Projects each `OptimizationNode` to the `AbstractOperation` view being analyzed.
    slot_kind: kernel::DescriptorSlotKind,
    retain_scalar_reachability: bool, // Populate scalar definitions/parameters/bindings needed by payload reachability.
    compact_flow: bool,               // Contract interior inert straight-line fallthrough steps.
    preserves_boundary: &'a P, // Caller hook for boundary calls known to preserve descriptor storage.
    boundary_adjusted: bool, // True if `operation_projection` returned `Cow::Owned` or `preserves_boundary` returned `true`.
    track_native_address_effects: bool, // Enabled only when at least one function in the cohort contains `BorrowAt`.
    // All native descriptor edges in one function carry the same empty roster.
    empty_header_ends: std::sync::Arc<[PlaceId]>,
    has_case_membership: bool,
    has_conditional: bool,
    flow_rows: Vec<((BlockId, u32), DescriptorFlowStep)>,
    scalar_expressions: ScalarExpressions<'a>,
    graph: DescriptorMachine,
}

impl<'a, F, P> UnitFlowAdapter<'a, F, P> {
    // :DenseIdFastPath
    #[inline]
    pub(super) fn find_function(&self, identity: MachineId) -> Option<&'a PsiOptimizationFunction> {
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

    // :DenseIdFastPath
    #[inline]
    pub(super) fn find_unique_boundary(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<&'a BoundaryMachineDeclaration> {
        find_unique_sorted(
            self.boundaries,
            self.boundaries_strictly_sorted,
            self.sorted_boundaries,
            boundary,
            boundary.get(),
            |row| row.id,
        )
        .copied()
    }

    // :DenseIdFastPath
    #[inline]
    pub(super) fn find_unique_block(
        &self,
        block_id: BlockId,
    ) -> Option<&'a optimization_unit::OptimizationBlock> {
        find_unique_sorted(
            &self.function.blocks,
            self.blocks_strictly_sorted,
            self.sorted_blocks,
            block_id,
            block_id.get(),
            |block| block.id,
        )
    }

    fn selector(&self, value: ValueId) -> Option<semantic_vocabulary::ScalarTerm> {
        self.scalar_expressions.entry_selector(value)
    }

    fn location(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<StructuralFieldId>,
    ) -> Option<DescriptorLocation> {
        self.type_index
            .descriptor_location(root, *self.graph.place_types.get(&root)?, path, field)
    }
}

fn register_places(
    function: &PsiOptimizationFunction,
    type_index: &StructuralTypeIndex<'_>,
) -> Option<DescriptorMachine> {
    let mut graph = empty_descriptor_machine(
        function.machine,
        (function.entry, 0),
        function.structural_places.len(),
    );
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
        if places_sorted {
            find_unique_place_in_slice(function.structural_places.as_ref(), place)
        } else {
            find_unique_place_in_slice(sorted_places.as_slice(), place)
        }
    };
    let mut place_type_rows: Vec<(PlaceId, StructuralTypeId)> =
        Vec::with_capacity(function.structural_places.len());
    for (position, parameter) in function.structural_parameters.iter().enumerate() {
        if declaration(parameter.place)?.kind
            != (StructuralPlaceKind::Parameter {
                position: parameter.position,
            })
        {
            return None;
        }
        place_type_rows.push((parameter.place, parameter.structural_type));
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
        for (position, parameter) in block.structural_parameters.iter().enumerate() {
            if declaration(parameter.place)?.kind
                != (StructuralPlaceKind::BlockParameter {
                    block: block.id,
                    position: u32::try_from(position).ok()?,
                })
            {
                return None;
            }
            place_type_rows.push((parameter.place, parameter.structural_type));
            graph.places.push(DescriptorPlace {
                producer: None,
                place: parameter.place,
                definition: DescriptorDefinition::Arrival {
                    access: parameter.access,
                },
            });
        }
        for node in block.nodes() {
            if let abstract_operations::byte_literal_establish_pair_pattern!(
                place,
                structural_type,
                ..
            ) = node.operation
            {
                if declaration(place.id)? != place {
                    return None;
                }
                place_type_rows.push((place.id, structural_type.id));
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
                {
                    return None;
                }
                place_type_rows.push((result.place, result.structural_type));
                graph.places.push(DescriptorPlace {
                    producer: None,
                    place: result.place,
                    definition: DescriptorDefinition::Local,
                });
            }
        }
    }
    if place_type_rows.len() > 1 {
        if !place_type_rows.is_sorted_by_key(|row| row.0) {
            place_type_rows.sort_unstable_by_key(|row| row.0);
        }
        if place_type_rows
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0)
        {
            return None;
        }
    }
    graph.place_types = place_type_rows.into_iter().collect();
    for place in function.structural_places.iter() {
        if let StructuralPlaceKind::TrivialAffineLocal {
            structural_type, ..
        } = place.kind
            && !graph.place_types.contains_key(&place.id)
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
    Some(graph)
}

fn adapt<'a>(
    types: &'a [StructuralTypeDeclaration],
    type_index: &'a StructuralTypeIndex<'a>,
    boundaries: &[&BoundaryMachineDeclaration],
    boundaries_strictly_sorted: bool,
    sorted_boundaries: &[(semantic_vocabulary::BoundaryMachineId, usize)],
    callables: &terminal_psi::TerminalCallableCatalog,
    functions: &[&PsiOptimizationFunction],
    sorted_functions: &[(MachineId, usize)],
    function: &PsiOptimizationFunction,
    operation_projection: &impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>,
    slot_kind: kernel::DescriptorSlotKind,
    retain_scalar_reachability: bool,
    compact_flow: bool,
    preserves_boundary: &impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool,
    track_native_address_effects: bool,
    reused: Option<&mut DescriptorMachine>,
) -> Option<(DescriptorMachine, bool)> {
    let scalar_expressions = ScalarExpressions::new(function);
    let mut graph = if let Some(row) = reused {
        std::mem::replace(
            row,
            empty_descriptor_machine(function.machine, (function.entry, 0), 0),
        )
    } else {
        register_places(function, type_index)?
    };
    graph.returns = function
        .result
        .structural()
        .filter(|result| {
            slot_kind.tracks_returned_value_indexed(
                type_index,
                result.place,
                result.structural_type,
            )
        })
        .map(|_| Vec::new());
    let mut total_nodes = 0usize;
    for block in &function.blocks {
        total_nodes += block.operations().len();
        if retain_scalar_reachability && !block.parameters.is_empty() {
            graph.payload_scalar_parameters.insert(
                block.id,
                block.parameters.iter().map(|value| value.value).collect(),
            );
        }
    }
    let blocks_strictly_sorted = function
        .blocks
        .windows(2)
        .all(|pair| pair[0].id < pair[1].id);
    let sorted_blocks: Vec<(BlockId, usize)> = if blocks_strictly_sorted {
        Vec::new()
    } else {
        let mut entries: Vec<_> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(block_index, block)| (block.id, block_index))
            .collect();
        entries.sort_unstable_by_key(|&(id, _)| id);
        entries
    };
    let mut adapter = UnitFlowAdapter {
        types,
        type_index,
        boundaries,
        boundaries_strictly_sorted,
        sorted_boundaries,
        callables,
        functions,
        sorted_functions,
        function,
        blocks_strictly_sorted,
        sorted_blocks: &sorted_blocks,
        operation_projection,
        slot_kind,
        retain_scalar_reachability,
        compact_flow,
        preserves_boundary,
        boundary_adjusted: false,
        track_native_address_effects,
        empty_header_ends: std::sync::Arc::from([]),
        has_case_membership: false,
        has_conditional: false,
        flow_rows: Vec::with_capacity(if compact_flow {
            total_nodes.min(function.blocks.len().saturating_mul(4))
        } else {
            total_nodes
        }),
        scalar_expressions,
        graph,
    };
    for block in &function.blocks {
        for (index, node) in block.nodes().enumerate() {
            adapter.adapt_node(block, index, &node)?;
        }
    }
    if !blocks_strictly_sorted && adapter.flow_rows.len() > 1 {
        adapter.flow_rows.sort_unstable_by_key(|row| row.0);
        if adapter
            .flow_rows
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0)
        {
            return None;
        }
    }
    adapter.graph.flow = adapter.flow_rows.into_iter().collect();
    if adapter.has_case_membership && adapter.has_conditional {
        adapter.scalar_expressions.retain_case_conditions(
            types,
            &mut adapter.graph,
            adapter.compact_flow,
        );
    }
    let graph = adapter.graph.finish_index_literals()?;
    Some((graph, adapter.boundary_adjusted))
}

#[cfg(test)]
mod owned_cleanup_graph_tests;
