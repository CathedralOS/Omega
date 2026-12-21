// Precomputes the unit-wide `StoredEffectCatalog` (native borrow roots,
// storage observations, access-view return summaries, and callee
// stored-reference effects) and stages/commits those effects around calls.

use super::*;
use crate::target_lowering::dense_id_map::DenseIdMap;
use abstract_operations::call_source;
use semantic_vocabulary::{BoundaryMachineId, MachineId};
use std::borrow::Cow;
use terminal_semantics::descriptor_lifetimes::descriptor_path;
use terminal_semantics::descriptor_results::{
    DescriptorAnalysis, DescriptorSlotKind, DescriptorStoredOrigin,
};

type Location = (PlaceId, Vec<StructuralPathSegment>);
struct Effect {
    destinations: Vec<StructuralArgument>,
    sources: Vec<Source>,
}
#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Source {
    Incoming(StructuralArgument),
    Backing(StructuralArgument),
    Provider(target_operations::TargetReferenceOrigin),
    Native {
        machine: MachineId,
        operation: semantic_vocabulary::OperationId,
        carrier: StructuralTypeId,
    },
}

#[cfg_attr(test, derive(Default))]
pub(crate) struct StoredEffects {
    pub(super) native_roots: SortedMap<
        (MachineId, semantic_vocabulary::OperationId),
        Vec<target_operations::TargetReferenceOrigin>,
    >, // Precomputed `BorrowAt` origins keyed by (machine, psi_operation).
    machines: DenseIdMap<MachineId, Result<Vec<Effect>, &'static str>>, // Per-callee stored-reference write summaries.
    provider_outputs: SortedMap<(BoundaryMachineId, u32), (StructuralTypeId, StructuralAccess)>, // Foreign boundary reference output contracts.
    pub(crate) observations:
        DenseIdMap<MachineId, terminal_semantics::descriptor_results::DescriptorSourceObservations>, // Per-machine checked observation snapshots.
    pub(crate) access_results: DenseIdMap<
        MachineId,
        Option<Vec<optimization_unit_semantics::descriptor_results::access_results::ResultSlot>>,
    >, // Per-machine access-view return-slot summaries.
}
pub(crate) type StoredEffectCatalog = std::sync::Arc<StoredEffects>;

impl StoredEffects {
    pub(crate) fn provider_origin<Dependency>(
        &self,
        provider: &terminal_semantics::descriptor_results::DescriptorProviderOrigin<Dependency>,
    ) -> Option<target_operations::TargetReferenceOrigin> {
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
        Some(target_operations::TargetReferenceOrigin {
            base: target_operations::TargetReferenceOriginBase::Provider {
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
    types: &StructuralTypeLookup<'_>,
    graph: &terminal_semantics::descriptor_results::DescriptorMachine,
    effects: &StoredEffects,
    result: PlaceId,
    source: terminal_semantics::descriptor_results::DescriptorSourceOrigin,
) -> Option<target_operations::TargetReferenceOrigin> {
    use target_operations::{TargetReferenceOrigin, TargetReferenceOriginBase as Base};
    use terminal_semantics::descriptor_lifetimes::descriptor_path;
    use terminal_semantics::descriptor_results::{
        DescriptorCallOrigin as Origin, DescriptorSourceOrigin as Source,
    };
    let incoming = |slot: &terminal_semantics::descriptor_lifetimes::DescriptorLocation| {
        Some(Base::IncomingContents {
            root: slot.root,
            slot: descriptor_path(
                types.catalog(),
                *graph.place_types.get(&slot.root)?,
                &slot.path,
            )?,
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

#[cfg(test)]
mod tests;

// The place labels returned locations, but only the type and access determine
// whether any of them can be written. Keep that decision local to this catalog.
#[derive(Default)]
struct WritableReferences {
    owned: Option<bool>,
    mutable: Option<bool>,
    write_only: Option<bool>,
}

fn writable_candidates<'plan>(
    functions: impl Iterator<Item = &'plan AbstractFunction>,
    types: &[terminal_psi::StructuralTypeDeclaration],
) -> Vec<&'plan AbstractFunction> {
    use terminal_semantics::descriptor_lifetimes::StructuralTypeIndex;

    let index = StructuralTypeIndex::new(types);
    let mut decisions: DenseIdMap<_, _> = types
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
                        .inventory_indexed(&index, parameter.place, structural_type)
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

fn type_may_contain_reference(
    types: &StructuralTypeLookup<'_>,
    structural_type: StructuralTypeId,
) -> bool {
    types.get(structural_type).is_none() || types.contains_reference(structural_type)
}

fn function_reference_demand(
    function: &AbstractFunction,
    types: &StructuralTypeLookup<'_>,
) -> (bool, bool) {
    let mut needs_observations = function
        .structural_parameters
        .iter()
        .any(|parameter| type_may_contain_reference(types, parameter.structural_type))
        || function
            .block_structural_parameters()
            .any(|parameter| type_may_contain_reference(types, parameter.structural_type));
    let mut has_borrow_at = false;
    for operation in function.operations() {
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

pub(crate) fn catalog(
    unit: &optimization_unit::PsiOptimizationUnit,
    functions: &DenseIdMap<MachineId, &AbstractFunction>,
    boundaries: &[terminal_psi::BoundaryMachineDeclaration],
    types: &StructuralTypeLookup<'_>,
    callables: &terminal_psi::TerminalCallableCatalog,
    selected_calls: &crate::target_lowering::selected_boundary_calls::SelectedCallsByCall,
    settlements: &DenseIdMap<BoundaryMachineId, target_operations::BoundarySettlementBinding>,
) -> StoredEffectCatalog {
    let trace_check_sites = std::env::var_os("OMEGA_COMPILER_CHECK_SITES").is_some();
    let has_access_views = !types.catalog().access_views().is_empty();
    let candidates = writable_candidates(functions.values().copied(), types.catalog());
    let mut observations_needed = crate::target_lowering::dense_id_map::DenseIdSet::new();
    let mut borrow_at_machines = crate::target_lowering::dense_id_map::DenseIdSet::new();
    for &function in functions.values() {
        let (needs_observations, has_borrow_at) = function_reference_demand(function, types);
        if needs_observations {
            observations_needed.insert(function.machine);
        }
        if has_borrow_at {
            borrow_at_machines.insert(function.machine);
        }
    }
    let mut effects = StoredEffects {
        native_roots: SortedMap::new(),
        provider_outputs: SortedMap::new(),
        observations: DenseIdMap::new(),
        access_results: DenseIdMap::new(),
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
        if !settlements.get(&boundary.id).is_some_and(|settlement| {
            matches!(
                settlement.realization,
                target_operations::BoundarySettlementRealization::NormalizedForeignCall(_)
            )
        }) {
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
                .and_then(|carrier| types.get(carrier).map(|declaration| &declaration.shape))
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
        return std::sync::Arc::new(effects);
    }
    let mut boundary_occurrences: DenseIdMap<BoundaryMachineId, u8> = DenseIdMap::new();
    for boundary in boundaries {
        let count = boundary_occurrences
            .get(&boundary.id)
            .copied()
            .unwrap_or(0)
            .saturating_add(1);
        boundary_occurrences.insert(boundary.id, count);
    }
    let mut preserved_boundaries: DenseIdMap<
        BoundaryMachineId,
        &terminal_psi::BoundaryMachineDeclaration,
    > = DenseIdMap::new();
    for boundary in boundaries {
        if boundary_occurrences.get(&boundary.id).copied() != Some(1) {
            continue;
        }
        let Some(settlement) = settlements.get(&boundary.id) else {
            continue;
        };
        let target_operations::BoundarySettlementRealization::NormalizedForeignCall(binding) =
            &settlement.realization
        else {
            continue;
        };
        if crate::descriptor_input::descriptor_input_guard_with_closed_scalars(
            boundary,
            binding,
            types.catalog(),
            |buffer| types.borrowed_layout(buffer),
            |scalar| types.closed_scalar(scalar),
        )
        .is_ok_and(|guard| guard.is_some())
        {
            preserved_boundaries.insert(boundary.id, boundary);
        }
    }
    let Some(graph) =
    optimization_unit_semantics::descriptor_results::optimized_reference_catalog_graph_with_boundary_preservation(
        unit.functions.iter(),
        boundaries,
        types.catalog(),
        callables,
        |function, node| {
            if let AbstractOperation::BoundaryCall { psi_operation, boundary, .. } = &node.operation
                && let Some(selected) = selected_calls.get(&(function.machine, (*psi_operation).into(), *boundary))
            {
                return super::super::selected_boundary_calls::resolve(&node.operation, selected, functions.get(&selected.callee).copied())
                    .ok().map(|(operation, _)| Cow::Owned(operation));
            }
            Some(Cow::Borrowed(&node.operation))
        },
        |function, node| {
            let AbstractOperation::BoundaryCall {
                psi_operation, boundary, arguments, structural_arguments,
                completion_claim_sources, completion_receipts, ..
            } = &node.operation else { return false; };
            if selected_calls.contains_key(&(function.machine, (*psi_operation).into(), *boundary))
                || !completion_claim_sources.is_empty() || !completion_receipts.is_empty()
            {
                return false;
            }
            let Some(&declaration) = preserved_boundaries.get(boundary) else {
                return false;
            };
            arguments.len() == declaration.scalar_parameters.len()
                && structural_arguments.len() == declaration.structural_parameters.len()
                && structural_arguments.iter().zip(&declaration.structural_parameters)
                    .all(|(actual, formal)| actual.access == formal.access)
        },
    )
else {
    if trace_check_sites {
        eprintln!("CHECKSITE stored-reference-catalog phase=graph result=unresolved");
    }
    return std::sync::Arc::new(effects);
};
    let mut analysis = DescriptorAnalysis::with_reference_slots(types.catalog(), &graph);
    for machine in &graph {
        if borrow_at_machines.contains(&machine.id)
            && let Some(function) = functions.get(&machine.id)
        {
            for block in &function.blocks {
                for (index, operation) in block.operations.iter().enumerate() {
                    let AbstractOperation::BorrowAt {
                        psi_operation,
                        result,
                        ..
                    } = operation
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
                        .symbolic_source_origins(machine.id, (block.block, next), &location)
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
            functions.get(&machine.id).and_then(|function| {
                let result = function.result.structural()?;
                optimization_unit_semantics::descriptor_results::access_results::summarize(
                    types.catalog(),
                    boundaries,
                    &function.structural_parameters,
                    result.structural_type,
                    &analysis.result_slots(machine.id)?,
                    |machine, operation| {
                        functions
                            .get(&machine)?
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
                    types.catalog(), parameter.place, parameter.structural_type, parameter.access,
                ).ok_or("stored-reference destination has no finite set of writable slots")?
                    .iter().map(|path| {
                        Ok(StructuralArgument {
                            place: parameter.place,
                            path: descriptor_path(types.catalog(), parameter.structural_type, path)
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
                                types.catalog(),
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
                                types.get(carrier).ok_or("stored-reference destination carrier declaration is unavailable")?.shape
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
    // No summary borrows the descriptor graph. Release its per-machine flow
    // tables on the same worker budget that built them.
    drop(analysis);
    if worker_budget::current_workers() > 1 && graph.len() >= 2 {
        use worker_budget::prelude::*;
        graph.into_par_iter().for_each(drop);
    }
    std::sync::Arc::new(effects)
}

pub(crate) struct Staged {
    replacements: Vec<(Location, Option<ReferenceStorage>)>, // `None` removes the slot; `Some` replaces its live leaf.
}

pub(crate) fn stage(
    function: &AbstractFunction,
    operation: semantic_vocabulary::OperationId,
    callee: Option<&AbstractFunction>,
    types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions,
    arguments: &[StructuralArgument],
) -> Result<Staged, LoweringError> {
    let invalid = |reason| LoweringError::StoredReferenceCall {
        caller: function.machine,
        callee: callee.map(|callee| callee.machine),
        operation,
        reason,
    };
    let mut staged = Staged {
        replacements: Vec::new(),
    };
    let Some(callee) = callee else {
        if arguments.iter().any(|argument| {
            source_contract(function, live, argument.place)
                .and_then(|ty| leaf_type(types, ty, &argument.path))
                .is_some_and(|ty| {
                    DescriptorSlotKind::References
                        .writable_slots(types.catalog(), argument.place, ty, argument.access)
                        .is_none_or(|slots| !slots.is_empty())
                })
        }) {
            return Err(invalid(
                "dynamic call has no stored-reference effect summary",
            ));
        }
        return Ok(staged);
    };
    let Some(effects) = live.stored_reference_effects.machines.get(&callee.machine) else {
        return Ok(staged);
    };
    let effects = effects.as_ref().map_err(|reason| invalid(*reason))?;
    if effects.is_empty() {
        return Ok(staged);
    }
    let actual = |formal: &StructuralArgument| {
        let argument = call_source(&callee.structural_parameters, arguments, formal)
            .ok_or_else(|| invalid("effect formal has no corresponding actual argument"))?;
        window_storage(function, types, live, argument.place, &argument.path)
    };
    let mut destinations = Vec::new();
    for (effect, formal) in effects.iter().flat_map(|effect| {
        effect
            .destinations
            .iter()
            .map(move |formal| (effect, formal))
    }) {
        let destination = actual(formal)?;
        if destinations.contains(&destination) {
            return Err(invalid(
                "stored-reference effects overlap at one destination",
            ));
        }
        destinations.push(destination.clone());
        let carrier_type = source_contract(function, live, destination.0)
            .and_then(|ty| leaf_type(types, ty, &destination.1))
            .ok_or_else(|| invalid("destination has no structural carrier type"))?;
        let referent = referent(types, carrier_type)
            .ok_or_else(|| invalid("destination carrier is not a reference"))?;
        let StructuralTypeShape::Reference {
            access: requested, ..
        } = types
            .get(carrier_type)
            .ok_or_else(|| invalid("destination reference type is unavailable"))?
            .shape
        else {
            return Err(invalid("destination carrier is not a reference"));
        };
        let mut candidates = Vec::new();
        for source in &effect.sources {
            let mut leaf = match source {
                Source::Incoming(formal) => {
                    let position = terminal_psi::structural_parameter_position(
                        &callee.structural_parameters,
                        formal.place,
                    )
                    .ok_or_else(|| invalid("incoming source has no declared parameter"))?;
                    let parameter = &callee.structural_parameters[position];
                    let supplied = arguments
                        .get(position)
                        .ok_or_else(|| invalid("incoming source has no actual argument"))?;
                    let mut path = formal.path.clone();
                    path.push(StructuralPathSegment::Referent);
                    if !access_covers(supplied.access, formal.access)
                        || !structural_storage_queries::address_joins::loan_access_permitted(
                            types.declarations(),
                            parameter.structural_type,
                            &path,
                            formal.access,
                            requested,
                        )
                    {
                        return Err(invalid(
                            "incoming reference exceeds its original access ceiling",
                        ));
                    }
                    let source = actual(formal)?;
                    let Some(leaf) = live.references.get(&source) else {
                        if source
                            .1
                            .iter()
                            .any(|segment| matches!(segment, StructuralPathSegment::Case(_)))
                        {
                            continue;
                        }
                        return Err(invalid("incoming reference slot has no live provenance"));
                    };
                    leaf.clone()
                }
                Source::Backing(formal) => {
                    let source = call_source(&callee.structural_parameters, arguments, formal)
                        .ok_or_else(|| {
                            invalid("backing formal has no corresponding actual argument")
                        })?;
                    if reference_source_type(function, live, types, &source) != Some(referent) {
                        return Err(invalid(
                            "backing argument does not have the destination referent type",
                        ));
                    }
                    ReferenceStorage {
                        root: normalized_source(function, live, types, &source)?,
                        carrier_type,
                        referent,
                        placed: super::access_source(function, live, types, &source),
                    }
                }
                Source::Native {
                    machine,
                    operation,
                    carrier,
                } => {
                    let inner = super::referent(types, *carrier)
                        .ok_or_else(|| invalid("stored native borrow has no referent"))?;
                    ReferenceStorage {
                        root: ReferenceRoot::Alternatives(vec![
                            target_operations::TargetReferenceOrigin {
                                base: target_operations::TargetReferenceOriginBase::NativeAddress {
                                    machine: *machine,
                                    operation: *operation,
                                },
                                path: Vec::new(),
                                extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                            },
                        ]),
                        carrier_type: *carrier,
                        referent: inner,
                        placed: None,
                    }
                }
                Source::Provider(origin) => {
                    let mut origin = origin.clone();
                    let target_operations::TargetReferenceOriginBase::Provider {
                        referent: promised,
                        access,
                        invocations,
                        ..
                    } = &mut origin.base
                    else {
                        return Err(invalid("provider output has no admitted origin"));
                    };
                    let projected = origin
                        .path
                        .iter()
                        .map(|segment| match segment {
                            terminal_psi::ReferenceOriginProjection::Exact(segment) => {
                                Some(segment.clone())
                            }
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                        .ok_or_else(|| {
                            invalid("provider output has unresolved referent projection")
                        })?;
                    if leaf_type(types, *promised, &projected) != Some(referent)
                        || !access_covers(*access, requested)
                    {
                        return Err(invalid(
                            "provider promise does not cover the destination reference",
                        ));
                    }
                    invocations.insert(
                        0,
                        (
                            function.machine,
                            terminal_psi::InvocationOwner::Operation(operation),
                        ),
                    );
                    ReferenceStorage {
                        root: ReferenceRoot::Alternatives(vec![origin]),
                        carrier_type,
                        referent,
                        placed: None,
                    }
                }
            };
            let StructuralTypeShape::Reference {
                referent: source_referent,
                access: source_access,
            } = types
                .get(leaf.carrier_type)
                .ok_or_else(|| invalid("source reference type is unavailable"))?
                .shape
            else {
                return Err(invalid("source carrier is not a reference"));
            };
            if leaf.referent != referent
                || source_referent != referent
                || !access_covers(source_access, requested)
            {
                return Err(invalid("source and destination reference types disagree"));
            }
            leaf.carrier_type = carrier_type;
            candidates.push(leaf);
        }
        // When a single effect may write to one of multiple destinations, any
        // given slot is only conditionally overwritten and may still hold its
        // pre-call reference after the call returns.
        if effect.destinations.len() > 1 {
            if candidates.is_empty() {
                return Err(invalid("a selected write has no replacement reference"));
            }
            let previous = live.references.get(&destination).ok_or_else(|| {
                invalid("a selected write has no previous reference at a possible destination")
            })?;
            if previous.carrier_type != carrier_type || previous.referent != referent {
                return Err(invalid(
                    "a selected write changes the destination reference type",
                ));
            }
            candidates.push(previous.clone());
        }
        let replacement = if candidates.is_empty() {
            None
        } else {
            Some(combine_alternatives(function, candidates)?)
        };
        staged.replacements.push((destination, replacement));
    }
    Ok(staged)
}

pub(crate) fn commit(live: &mut LiveDefinitions, staged: Staged) {
    for (destination, replacement) in staged.replacements {
        if let Some(leaf) = replacement {
            live.references.insert(destination, leaf);
        } else {
            live.references.remove(&destination);
        }
    }
}
