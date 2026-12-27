//! Seal reference writes, observations, access results and native roots on the admitted unit.
use abstract_operations::{AbstractFunction, AbstractOperation, StructuralTypeCatalog};
use semantic_vocabulary::{BoundaryMachineId, MachineId, PlaceId, StructuralTypeId};
use std::borrow::Cow;
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralPathSegment, StructuralTypeShape,
    structural_access_covers as access_covers,
};
use terminal_semantics::descriptor_lifetimes::StructuralTypeIndex;
use terminal_semantics::descriptor_lifetimes::descriptor_path;
use terminal_semantics::descriptor_results::{
    DescriptorAnalysis, DescriptorSlotKind, DescriptorStoredOrigin,
};
use terminal_semantics::descriptor_results::{FlatIdMap, FlatIdSet};

#[derive(Debug, PartialEq, Eq)]
pub struct Effect {
    pub destinations: Vec<StructuralArgument>,
    pub sources: Vec<Source>,
}
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Source {
    Incoming(StructuralArgument),
    Backing(StructuralArgument),
    Provider(target_vocabulary::TargetReferenceOrigin),
    Native {
        machine: MachineId,
        operation: semantic_vocabulary::OperationId,
        carrier: StructuralTypeId,
    },
}

#[derive(Default, Debug)]
pub struct StoredEffects {
    pub native_roots: FlatIdMap<
        (MachineId, semantic_vocabulary::OperationId),
        Vec<target_vocabulary::TargetReferenceOrigin>,
    >, // Precomputed `BorrowAt` origins keyed by (machine, psi_operation).
    pub machines: FlatIdMap<MachineId, Result<Vec<Effect>, &'static str>>, // Per-callee stored-reference write summaries.
    provider_outputs: FlatIdMap<(BoundaryMachineId, u32), (StructuralTypeId, StructuralAccess)>, // Foreign boundary reference output contracts.
    pub observations:
        FlatIdMap<MachineId, terminal_semantics::descriptor_results::DescriptorSourceObservations>, // Per-machine checked observation snapshots.
    pub access_results: FlatIdMap<
        MachineId,
        Option<Vec<optimization_unit_semantics::descriptor_results::access_results::ResultSlot>>,
    >, // Per-machine access-view return-slot summaries.
}
pub type StoredEffectCatalog = std::sync::Arc<StoredEffects>;

impl StoredEffects {
    pub fn provider_origin<Dependency>(
        &self,
        provider: &terminal_semantics::descriptor_results::DescriptorProviderOrigin<Dependency>,
    ) -> Option<target_vocabulary::TargetReferenceOrigin> {
        if provider.invocations.is_empty()
            || !provider.projection.exact
            || provider.projection.indirect
            || provider.projection.window.is_some()
            || provider.projection.captured_at.is_some()
        {
            return None;
        }
        let output = provider.output.stored_output()?;
        let (referent, access) = *self.provider_outputs.get(&(provider.boundary, output))?;
        Some(target_vocabulary::TargetReferenceOrigin {
            base: target_vocabulary::TargetReferenceOriginBase::Provider {
                boundary: provider.boundary,
                output,
                invocations: provider
                    .invocations
                    .iter()
                    .map(|site| (site.machine, site.owner))
                    .collect(),
                referent,
                access,
            },
            path: provider
                .projection
                .path
                .iter()
                .cloned()
                .map(terminal_psi::ReferenceOriginProjection::Exact)
                .collect(),
            extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
        })
    }
}

/// Read the newly formed loan from the normal descriptor graph. Its origins
/// already reflect the instruction that exposed each address, including
/// temporary references that have since been released or replaced.
fn native_root(
    types: &Types<'_>,
    graph: &terminal_semantics::descriptor_results::DescriptorMachine,
    effects: &StoredEffects,
    result: PlaceId,
    source: terminal_semantics::descriptor_results::DescriptorSourceOrigin,
) -> Option<target_vocabulary::TargetReferenceOrigin> {
    use target_vocabulary::{TargetReferenceOrigin, TargetReferenceOriginBase as Base};
    use terminal_semantics::descriptor_lifetimes::descriptor_path;
    use terminal_semantics::descriptor_results::{
        DescriptorCallOrigin as Origin, DescriptorSourceOrigin as Source,
    };
    let incoming = |slot: &terminal_semantics::descriptor_lifetimes::DescriptorLocation| {
        Some(Base::IncomingContents {
            root: slot.root,
            slot: descriptor_path(
                types.catalog,
                *graph.place_types.get(&slot.root)?,
                &slot.path,
            )?
            .into(),
        })
    };
    let (base, projection) = match source {
        Source::Backing(Origin::Argument { source, projection }) => {
            (Base::Storage { root: source }, projection)
        }
        Source::Backing(Origin::NativeAddress {
            machine,
            operation,
            projection,
            ..
        }) => (Base::NativeAddress { machine, operation }, projection),
        Source::Backing(Origin::Invocation {
            carrier_type,
            projection,
        }) => (
            Base::Invocation {
                root: result,
                carrier_type,
            },
            projection,
        ),
        Source::IncomingSlot(slot) => (
            incoming(&slot)?,
            terminal_semantics::storage::borrowed_storage::Projection::new(&[]),
        ),
        Source::IncomingContents { query, projection } => {
            (incoming(&query.exact_location()?)?, projection)
        }
        Source::Provider(provider) => return effects.provider_origin(&provider),
        Source::OwnerBacking(_) | Source::Backing(_) => return None,
    };
    let path = projection.captured_storage_path();
    let extent = if path.is_some() && !projection.is_native_enclosing_storage() {
        semantic_vocabulary::ReferenceOriginExtent::Projected
    } else {
        semantic_vocabulary::ReferenceOriginExtent::WithinRegion
    };
    let path = path
        .unwrap_or(projection.path)
        .into_iter()
        .map(|step| {
            if step.runtime_index().is_some() {
                terminal_psi::ReferenceOriginProjection::Element
            } else {
                terminal_psi::ReferenceOriginProjection::Exact(step)
            }
        })
        .collect();
    Some(TargetReferenceOrigin { base, path, extent })
}

// The place labels returned locations, but only the type and access determine
// whether any of them can be written. Keep that decision local to this catalog.
#[derive(Default)]
struct WritableReferences {
    owned: Option<bool>,
    mutable: Option<bool>,
    write_only: Option<bool>,
}

pub fn writable_candidates<'plan>(
    functions: impl Iterator<Item = &'plan AbstractFunction>,
    types: &[terminal_psi::StructuralTypeDeclaration],
) -> Vec<&'plan AbstractFunction> {
    indexed_candidates(functions, types, &StructuralTypeIndex::new(types))
}

fn indexed_candidates<'plan>(
    functions: impl Iterator<Item = &'plan AbstractFunction>,
    types: &[terminal_psi::StructuralTypeDeclaration],
    index: &StructuralTypeIndex<'_>,
) -> Vec<&'plan AbstractFunction> {
    let mut decisions: FlatIdMap<_, _> = types
        .iter()
        .map(|declaration| (declaration.id, WritableReferences::default()))
        .collect();
    functions
        .filter(|function| {
            function.structural_parameters.iter().any(|parameter| {
                let structural_type = parameter.structural_type;
                let Some(row) = decisions.get_mut(&structural_type) else {
                    // Shared borrows cannot write. A missing type for any other
                    // access must remain a candidate for validation.
                    return parameter.access != StructuralAccess::SharedBorrow;
                };
                let decision = match parameter.access {
                    StructuralAccess::Owned => &mut row.owned,
                    StructuralAccess::MutableBorrow => &mut row.mutable,
                    StructuralAccess::WriteOnlyBorrow => &mut row.write_only,
                    StructuralAccess::SharedBorrow => return false,
                };
                *decision.get_or_insert_with(|| {
                    // The indexed inventory walks the same reachable paths. Only
                    // a known empty inventory can bypass the permission check.
                    let references = DescriptorSlotKind::References;
                    if references
                        .inventory_indexed(index, parameter.place, structural_type)
                        .is_some_and(|inventory| {
                            inventory.slots.is_empty() && inventory.unknown_contents.is_empty()
                        })
                    {
                        return false;
                    }
                    references
                        .writable_slots(types, parameter.place, structural_type, parameter.access)
                        .is_none_or(|slots| !slots.is_empty())
                })
            })
        })
        .collect()
}

fn trace_origin(machine: MachineId, origin: &DescriptorStoredOrigin) {
    match origin {
        DescriptorStoredOrigin::IncomingSlot { position, path } => eprintln!(
            "CHECKSITE stored-reference-origin machine={machine:?} kind=incoming-slot parameter={position} path={path:?}"
        ),
        DescriptorStoredOrigin::Parameter {
            position,
            projection,
        } => eprintln!(
            "CHECKSITE stored-reference-origin machine={machine:?} kind=parameter parameter={position} projection={projection:?}"
        ),
        DescriptorStoredOrigin::IncomingContents {
            position,
            steps,
            projection,
        } => eprintln!(
            "CHECKSITE stored-reference-origin machine={machine:?} kind=incoming-contents parameter={position} steps={steps:?} projection={projection:?}"
        ),
        DescriptorStoredOrigin::Invocation {
            carrier_type,
            projection,
        } => eprintln!(
            "CHECKSITE stored-reference-origin machine={machine:?} kind=invocation carrier={carrier_type:?} projection={projection:?}"
        ),
        DescriptorStoredOrigin::NativeAddress {
            machine: owner,
            operation,
            place,
            ..
        } => eprintln!(
            "CHECKSITE stored-reference-origin machine={machine:?} kind=native-address owner={owner:?} operation={operation:?} place={place:?}"
        ),
        DescriptorStoredOrigin::AccessFormation {
            machine: owner,
            operation,
            place,
            carrier,
            projection,
        } => eprintln!(
            "CHECKSITE stored-reference-origin machine={machine:?} kind=access-formation owner={owner:?} operation={operation:?} place={place:?} carrier={carrier:?} projection={projection:?}"
        ),
        DescriptorStoredOrigin::Provider(provider) => eprintln!(
            "CHECKSITE stored-reference-origin machine={machine:?} kind=provider boundary={:?} output={:?} invocations={:?} projection={:?} lifetime_dependencies={}",
            provider.boundary,
            provider.output,
            provider.invocations,
            provider.projection,
            provider.lifetime_dependencies.len()
        ),
        DescriptorStoredOrigin::Literal {
            machine: owner,
            place,
        } => eprintln!(
            "CHECKSITE stored-reference-origin machine={machine:?} kind=literal owner={owner:?} place={place:?}"
        ),
        DescriptorStoredOrigin::Empty => {
            eprintln!("CHECKSITE stored-reference-origin machine={machine:?} kind=empty")
        }
        DescriptorStoredOrigin::Carried { .. } => {
            eprintln!("CHECKSITE stored-reference-origin machine={machine:?} kind=carried")
        }
        DescriptorStoredOrigin::OwnerBacking(_) => eprintln!(
            "CHECKSITE stored-reference-origin machine={machine:?} kind=loan-held-by-activation"
        ),
        DescriptorStoredOrigin::ProducedContents(_) => eprintln!(
            "CHECKSITE stored-reference-origin machine={machine:?} kind=opaque-call-result"
        ),
    }
}

fn type_may_contain_reference(types: &Types<'_>, structural_type: StructuralTypeId) -> bool {
    types.index.find(structural_type).is_none() || types.index.contains_reference(structural_type)
}

fn function_reference_demand(
    header: &AbstractFunction,
    unit_function: &optimization_unit::PsiOptimizationFunction,
    types: &Types<'_>,
) -> (bool, bool) {
    let mut needs_observations = header
        .structural_parameters
        .iter()
        .any(|parameter| type_may_contain_reference(types, parameter.structural_type))
        || unit_function
            .blocks
            .iter()
            .flat_map(|block| block.structural_parameters.iter())
            .any(|parameter| type_may_contain_reference(types, parameter.structural_type));
    let mut has_borrow_at = false;
    for operation in unit_function.operations() {
        if matches!(operation, AbstractOperation::BorrowAt { .. }) {
            has_borrow_at = true;
            needs_observations = true;
        } else if !needs_observations
            && operation.structural_result().is_some_and(|(_, result)| {
                type_may_contain_reference(types, result.structural_type)
            })
        {
            needs_observations = true;
        }
        if has_borrow_at && needs_observations {
            break;
        }
    }
    (needs_observations, has_borrow_at)
}

struct Types<'a> {
    catalog: &'a StructuralTypeCatalog,
    index: StructuralTypeIndex<'a>,
}

fn leaf_type(
    types: &Types<'_>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    terminal_semantics::runtime_structural_path_tip(types.catalog.iter(), root, path)
        .map(|declaration| declaration.id)
        .or_else(|| {
            terminal_semantics::primitive_projection_declaration(types.catalog.iter(), root, path)
        })
}

#[inline]
fn find_plan_function(
    functions: &[AbstractFunction],
    sorted: bool,
    machine: MachineId,
) -> Option<&AbstractFunction> {
    if let Some(slot) = (machine.get() as usize).checked_sub(1)
        && let Some(candidate) = functions.get(slot)
        && candidate.machine == machine
    {
        return Some(candidate);
    }
    if sorted {
        return functions
            .binary_search_by_key(&machine, |function| function.machine)
            .ok()
            .map(|position| &functions[position]);
    }
    functions
        .iter()
        .find(|function| function.machine == machine)
}

#[inline]
fn find_unit_function(
    functions: &[optimization_unit::PsiOptimizationFunction],
    sorted: bool,
    machine: MachineId,
) -> Option<&optimization_unit::PsiOptimizationFunction> {
    if let Some(slot) = (machine.get() as usize).checked_sub(1)
        && let Some(candidate) = functions.get(slot)
        && candidate.machine == machine
    {
        return Some(candidate);
    }
    if sorted {
        return functions
            .binary_search_by_key(&machine, |function| function.machine)
            .ok()
            .map(|position| &functions[position]);
    }
    functions
        .iter()
        .find(|function| function.machine == machine)
}

pub(super) fn catalog<Workers: optimization_unit::function_ranges::FunctionRanges>(
    input: &crate::VerifiedPsiOptimizationInput,
    unit: &optimization_unit::PsiOptimizationUnit,
    calls: &crate::native_calls::NativeCalls,
    call_graph: &crate::native_calls::DescriptorCallGraph,
) -> (
    StoredEffectCatalog,
    Option<optimization_unit_semantics::descriptor_results::ReusableReferenceGraph>,
) {
    let plan = &input.plan;
    let types = &Types {
        catalog: &plan.structural_types,
        index: StructuralTypeIndex::new(&plan.structural_types),
    };
    let boundaries = &plan.boundary_machines;
    let callables = &plan.callables;
    let plan_functions = plan.functions.as_slice();
    let unit_functions = &unit.functions[..];
    let plan_sorted = plan_functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine);
    let unit_sorted = unit_functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine);
    let aligned_functions = plan_functions.len() == unit_functions.len()
        && plan_functions
            .iter()
            .zip(unit_functions.iter())
            .all(|(plan_fn, unit_fn)| plan_fn.machine == unit_fn.machine);
    let foreign = |boundary| {
        input
            .boundary_calls
            .supply(boundary)
            .and_then(|supply| supply.foreign.as_deref())
    };
    let trace_check_sites = std::env::var_os("OMEGA_COMPILER_CHECK_SITES").is_some();
    let has_access_views = !types.catalog.access_views().is_empty();
    let candidates = indexed_candidates(plan_functions.iter(), types.catalog, &types.index);
    let demand_parts = optimization_unit::function_ranges::map_ranges::<Workers, _>(
        plan_functions.len(),
        |range| {
            let mut local_obs = Vec::new();
            let mut local_borrow = Vec::new();
            for position in range {
                let function = &plan_functions[position];
                let unit_function = if aligned_functions {
                    &unit_functions[position]
                } else {
                    let Some(found) =
                        find_unit_function(unit_functions, unit_sorted, function.machine)
                    else {
                        continue;
                    };
                    found
                };
                let (needs_observations, has_borrow_at) =
                    function_reference_demand(function, unit_function, types);
                if needs_observations {
                    local_obs.push(function.machine);
                }
                if has_borrow_at {
                    local_borrow.push(function.machine);
                }
            }
            (local_obs, local_borrow)
        },
    );
    let mut observations_needed = FlatIdSet::new();
    let mut borrow_at_machines = FlatIdSet::new();
    for (local_obs, local_borrow) in demand_parts {
        for machine in local_obs {
            observations_needed.insert(machine);
        }
        for machine in local_borrow {
            borrow_at_machines.insert(machine);
        }
    }
    let mut effects = StoredEffects {
        native_roots: FlatIdMap::new(),
        provider_outputs: FlatIdMap::new(),
        observations: FlatIdMap::new(),
        access_results: FlatIdMap::new(),
        machines: candidates
            .iter()
            .map(|function| {
                (
                    function.machine,
                    Err("stored-reference catalog graph could not be reconstructed"),
                )
            })
            .collect(),
    };
    for boundary in boundaries {
        if foreign(boundary.id).is_none() {
            continue;
        }
        for (position, output) in boundary.reference_outputs.iter().enumerate() {
            let root = match output.destination {
                terminal_psi::BoundaryReferenceDestination::Parameter(position) => boundary
                    .structural_parameters
                    .get(position as usize)
                    .map(|parameter| parameter.structural_type),
            };
            let Some(StructuralTypeShape::Reference { referent, access }) = root
                .and_then(|root| leaf_type(types, root, &output.path))
                .and_then(|carrier| {
                    types
                        .index
                        .find(carrier)
                        .map(|declaration| &declaration.shape)
                })
            else {
                continue;
            };
            if *access == output.access
                && let Ok(position) = u32::try_from(position)
            {
                effects
                    .provider_outputs
                    .insert((boundary.id, position), (*referent, *access));
            }
        }
    }
    // Skip descriptor graph reconstruction and dataflow when no machine can
    // carry writable reference slots, reference observations, native borrows,
    // or access-view results.
    if candidates.is_empty()
        && !has_access_views
        && observations_needed.is_empty()
        && borrow_at_machines.is_empty()
    {
        return (std::sync::Arc::new(effects), None);
    }
    let mut boundary_occurrences: FlatIdMap<BoundaryMachineId, u8> = FlatIdMap::new();
    for boundary in boundaries {
        let count = boundary_occurrences
            .get(&boundary.id)
            .copied()
            .unwrap_or(0)
            .saturating_add(1);
        boundary_occurrences.insert(boundary.id, count);
    }
    let borrowed_layouts = input.borrowed_storage.layouts().layouts();
    let borrowed_layouts_sorted = borrowed_layouts
        .windows(2)
        .all(|pair| pair[0].structural_type < pair[1].structural_type);
    let mut preserved_boundaries: FlatIdMap<
        BoundaryMachineId,
        &terminal_psi::BoundaryMachineDeclaration,
    > = FlatIdMap::new();
    for boundary in boundaries {
        if boundary_occurrences.get(&boundary.id).copied() != Some(1) {
            continue;
        }
        let Some(binding) = foreign(boundary.id) else {
            continue;
        };
        if crate::descriptor_input::descriptor_input_guard_with_closed_scalars(
            boundary,
            binding,
            types.catalog,
            |buffer| {
                if borrowed_layouts_sorted {
                    borrowed_layouts
                        .binary_search_by_key(&buffer, |layout| layout.structural_type)
                        .ok()
                        .map(|position| &borrowed_layouts[position])
                } else {
                    borrowed_layouts
                        .iter()
                        .find(|layout| layout.structural_type == buffer)
                }
            },
            |scalar| {
                input
                    .context
                    .closed_module()
                    .closed_types()
                    .scalar(scalar)
                    .ok()
            },
        )
        .is_ok_and(|guard| guard.is_some())
        {
            preserved_boundaries.insert(boundary.id, boundary);
        }
    }
    let scoped_functions = if !has_access_views && borrow_at_machines.is_empty() {
        call_graph.reachable_functions(
            unit,
            observations_needed
                .iter()
                .copied()
                .chain(candidates.iter().map(|function| function.machine)),
        )
    } else {
        None
    };
    use optimization_unit_semantics::descriptor_results::optimized_reference_catalog_graph_tracked;
    let preserves_boundary =
        |function: &optimization_unit::PsiOptimizationFunction,
         node: &optimization_unit::OptimizationNode| {
            let AbstractOperation::BoundaryCall {
                psi_operation,
                boundary,
                arguments,
                structural_arguments,
                completion_claim_sources,
                completion_receipts,
                ..
            } = &node.operation
            else {
                return false;
            };
            if calls
                .checked_body(function.machine, *psi_operation, *boundary)
                .is_some()
                || !completion_claim_sources.is_empty()
                || !completion_receipts.is_empty()
            {
                return false;
            }
            let Some(&declaration) = preserved_boundaries.get(boundary) else {
                return false;
            };
            arguments.len() == declaration.scalar_parameters.len()
                && structural_arguments.len() == declaration.structural_parameters.len()
                && structural_arguments
                    .iter()
                    .zip(&declaration.structural_parameters)
                    .all(|(actual, formal)| actual.access == formal.access)
        };
    let known_native_address_effects = if borrow_at_machines.is_empty() {
        Some(false)
    } else {
        Some(true)
    };
    let Some(reusable_graph) = (match scoped_functions.as_deref() {
        Some(subset) => optimized_reference_catalog_graph_tracked::<Workers>(
            subset.iter().copied(),
            boundaries,
            types.catalog,
            callables,
            |function, node| {
                if let AbstractOperation::BoundaryCall {
                    psi_operation,
                    boundary,
                    ..
                } = &node.operation
                    && let Some(callee) =
                        calls.checked_body(function.machine, *psi_operation, *boundary)
                {
                    return crate::checked_call(
                        &node.operation,
                        find_plan_function(plan_functions, plan_sorted, callee)?,
                    )
                    .map(Cow::Owned);
                }
                Some(Cow::Borrowed(&node.operation))
            },
            preserves_boundary,
            known_native_address_effects,
        ),
        None => optimized_reference_catalog_graph_tracked::<Workers>(
            unit.functions.iter(),
            boundaries,
            types.catalog,
            callables,
            |function, node| {
                if let AbstractOperation::BoundaryCall {
                    psi_operation,
                    boundary,
                    ..
                } = &node.operation
                    && let Some(callee) =
                        calls.checked_body(function.machine, *psi_operation, *boundary)
                {
                    return crate::checked_call(
                        &node.operation,
                        find_plan_function(plan_functions, plan_sorted, callee)?,
                    )
                    .map(Cow::Owned);
                }
                Some(Cow::Borrowed(&node.operation))
            },
            preserves_boundary,
            known_native_address_effects,
        ),
    }) else {
        if trace_check_sites {
            eprintln!("CHECKSITE stored-reference-catalog phase=graph result=unresolved");
        }
        return (std::sync::Arc::new(effects), None);
    };
    let graph = reusable_graph.machines.as_ref();
    if !has_access_views && scoped_functions.is_some() {
        for function in unit.functions.iter() {
            effects.access_results.insert(function.machine, None);
        }
    }

    let mut analysis = DescriptorAnalysis::with_reference_slots(types.catalog, graph);
    for machine in graph {
        if borrow_at_machines.contains(&machine.id)
            && let Some(unit_function) = find_unit_function(unit_functions, unit_sorted, machine.id)
        {
            for block in &unit_function.blocks {
                for (index, node) in block.nodes.iter().enumerate() {
                    let AbstractOperation::BorrowAt {
                        psi_operation,
                        result,
                        ..
                    } = &node.operation
                    else {
                        continue;
                    };
                    let Some(next) = u32::try_from(index)
                        .ok()
                        .and_then(|index| index.checked_add(1))
                    else {
                        continue;
                    };
                    let location =
                        terminal_semantics::descriptor_lifetimes::DescriptorLocation::whole(
                            result.place,
                        );
                    let origins = analysis
                        .symbolic_source_origins(machine.id, (block.id, next), &location)
                        .and_then(|origins| {
                            origins
                                .into_iter()
                                .map(|origin| {
                                    native_root(types, machine, &effects, result.place, origin)
                                })
                                .collect::<Option<Vec<_>>>()
                        });
                    if let Some(mut origins) = origins.filter(|origins| !origins.is_empty()) {
                        if origins.len() > 1 {
                            origins.sort_unstable();
                            origins.dedup();
                        }
                        effects
                            .native_roots
                            .insert((machine.id, *psi_operation), origins);
                    }
                }
            }
        }
        if observations_needed.contains(&machine.id) {
            effects
                .observations
                .insert(machine.id, analysis.source_observations(machine.id));
        }
        let result = if has_access_views {
            find_plan_function(plan_functions, plan_sorted, machine.id).and_then(|function| {
                let result = function.result.structural()?;
                optimization_unit_semantics::descriptor_results::access_results::summarize(
                    types.catalog,
                    boundaries,
                    &function.structural_parameters,
                    result.structural_type,
                    &analysis.result_slots(machine.id)?,
                    |machine, operation| {
                        find_unit_function(unit_functions, unit_sorted, machine)?
                            .operations()
                            .find(|candidate| candidate.psi_operation() == Some(operation))
                    },
                )
            })
        } else {
            None
        };
        effects.access_results.insert(machine.id, result);
    }
    for function in candidates {
        let summary = analysis
        .stored_effects(function.machine)
        .ok_or("callee stored-reference body replay is unresolved or invalidates contents")
        .and_then(|rows| {
        if trace_check_sites {
            eprintln!("CHECKSITE stored-reference-catalog machine={:?} phase=replay rows={}", function.machine, rows.len());
        }
        rows.into_iter()
            .map(|row| {
                if trace_check_sites {
                    eprintln!("CHECKSITE stored-reference-effect machine={:?} parameter={} steps={:?} origins={}", function.machine, row.parameter, row.steps, row.origins.len());
                }
                let parameter = function.structural_parameters.get(row.parameter)
                    .ok_or("stored-reference destination parameter is unavailable")?;
                let destinations = row.writable_paths(
                    types.catalog, parameter.place, parameter.structural_type, parameter.access,
                ).ok_or("stored-reference destination has no finite set of writable slots")?
                    .iter().map(|path| {
                        Ok(StructuralArgument {
                            place: parameter.place,
                            path: descriptor_path(types.catalog, parameter.structural_type, path)
                                .ok_or("stored-reference destination path has no typed storage")?,
                            access: parameter.access,
                        })
                    }).collect::<Result<Vec<_>, &'static str>>()?;
                let representative = destinations.first().ok_or("stored-reference write has no destination")?;
                let mut sources = Vec::with_capacity(row.origins.len());
                for origin in row.origins {
                    if trace_check_sites {
                        trace_origin(function.machine, &origin);
                    }
                    if let Some((position, path)) = origin.captured_entry_slot() {
                        let parameter = function.structural_parameters.get(position)
                            .ok_or("stored-reference incoming parameter is unavailable")?;
                        sources.push(Source::Incoming(StructuralArgument {
                            place: parameter.place,
                            path: descriptor_path(
                                types.catalog,
                                parameter.structural_type,
                                &path,
                            ).ok_or("stored-reference incoming path has no typed storage")?,
                            access: parameter.access,
                        }));
                        continue;
                    }
                    match origin {
                        DescriptorStoredOrigin::Parameter {
                            position,
                            projection,
                        } => {
                            if !projection.exact
                                || projection.indirect
                                || projection.window.is_some()
                                || projection.captured_at.is_some()
                            {
                                return Err("stored-reference parameter projection is not direct current storage");
                            }
                            let source = function.structural_parameters.get(position)
                                .ok_or("stored-reference backing parameter is unavailable")?;
                            let carrier =
                                leaf_type(types, parameter.structural_type, &representative.path)
                                    .ok_or("stored-reference destination carrier type is unavailable")?;
                            let StructuralTypeShape::Reference { access, .. } =
                                types.index.find(carrier).ok_or("stored-reference destination carrier declaration is unavailable")?.shape
                            else {
                                return Err("stored-reference destination carrier is not a reference");
                            };
                            if !access_covers(source.access, access) {
                                return Err("stored-reference backing parameter access is insufficient");
                            }
                            sources.push(Source::Backing(StructuralArgument {
                                place: source.place,
                                path: projection.path,
                                access,
                            }));
                        }
                        DescriptorStoredOrigin::Empty => {}
                        DescriptorStoredOrigin::Provider(provider) => {
                            sources.push(Source::Provider(effects.provider_origin(&provider)
                                .ok_or("stored-reference provider origin is unresolved")?));
                        }
                        DescriptorStoredOrigin::Invocation { .. } => return Err("stored-reference invocation origin has no physical metadata conversion"),
                        DescriptorStoredOrigin::IncomingSlot { .. }
                        | DescriptorStoredOrigin::IncomingContents { .. } => return Err("stored-reference captured incoming contents have no physical metadata conversion"),
                        DescriptorStoredOrigin::OwnerBacking(_) => {
                            return Err("stored reference selects a loan inside an incoming activation");
                        }
                        DescriptorStoredOrigin::ProducedContents(_) => return Err("a generic call result has no concrete reference origin"),
                        DescriptorStoredOrigin::Literal { .. } => return Err("stored-reference literal origin has no physical metadata conversion"),
                        DescriptorStoredOrigin::NativeAddress { machine, operation, carrier, projection, .. } => {
                            if !projection.path.is_empty() || projection.window.is_some() || projection.indirect {
                                return Err("stored native reference has an unresolved projection");
                            }
                            sources.push(Source::Native { machine, operation, carrier });
                        }
                        DescriptorStoredOrigin::AccessFormation { .. } => return Err("stored-reference access formation has no physical metadata conversion"),
                        DescriptorStoredOrigin::Carried { .. } => return Err("stored-reference carried sequence roster has no physical metadata conversion"),
                    }
                }
                if sources.len() > 1 {
                    sources.sort();
                    sources.dedup();
                }
                Ok(Effect {
                    destinations,
                    sources,
                })
            })
            .collect()
    });
        if let Err(reason) = &summary
            && trace_check_sites
        {
            eprintln!(
                "CHECKSITE stored-reference-catalog machine={:?} result=unresolved reason={reason}",
                function.machine
            );
        }
        effects.machines.insert(function.machine, summary);
    }
    drop(analysis);
    (std::sync::Arc::new(effects), Some(reusable_graph))
}

// Compare immutable snapshots by their storage and origins.
impl PartialEq for StoredEffects {
    fn eq(&self, other: &Self) -> bool {
        self.machines == other.machines
            && self.native_roots == other.native_roots
            && self.provider_outputs == other.provider_outputs
            && self.access_results == other.access_results
            && self.observations.len() == other.observations.len()
            && self.observations.iter().all(|(machine, positions)| {
                other.observations.get(machine).is_some_and(|rows| {
                    positions.len() == rows.len()
                        && positions.iter().all(|(position, slots)| {
                            rows.get(position).is_some_and(|values| {
                                slots.len() == values.len()
                                    && slots.iter().all(|(slot, observation)| {
                                        values.get(slot).is_some_and(|value| {
                                            observation.storage == value.storage
                                                && observation.origins == value.origins
                                        })
                                    })
                            })
                        })
                })
            })
    }
}
impl Eq for StoredEffects {}
