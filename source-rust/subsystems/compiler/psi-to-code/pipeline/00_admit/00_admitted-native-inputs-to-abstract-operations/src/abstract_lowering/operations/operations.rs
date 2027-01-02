// Mechanism:
// We lower a selected `ClosedTerminalModule` into a source-free
// `AbstractOperationPlan` via `lower_selected_module`. Before lowering any
// machine, we fail closed on unclosed scalar conditions, a missing entry
// machine, missing admitted target placements for native lifecycles, invalid
// owned sequence bounds, or malformed package sites. We then filter to the
// machines in `scope` (or all machines when unscoped), snapshot
// `ProvedValueRanges`, and lower each machine through `machine::lower_machine`
// — splitting contiguous machine ranges across scoped workers when multiple machines and
// workers are available. When requested, we run intra-function counted-loop
// fusion per machine, cross-machine tail-chained loop fusion across functions,
// and loop-header length hoisting, then assemble the `StructuralTypeCatalog`,
// filtered boundary machines, and provider candidates into the final plan.
//
// Scope boundary:
// We only lower the IR and run target-neutral abstract-operation cleanups
// (adjacency folding, loop fusion, length hoisting). Provider admission,
// behavior-exclusion verification, and executable entry custody live in the
// sibling `admit_providers` and `entry_receiver` modules.
use abstract_operations::AbstractOperationPlan;
mod error;
type StructuralLiteral<'a> = (
    &'a terminal_psi::StructuralPlaceDeclaration,
    u32,
    semantic_vocabulary::StructuralTypeId,
);
type LoweredAffineLocal = (
    semantic_vocabulary::OperationId,
    terminal_psi::StructuralPlaceDeclaration,
    terminal_psi::StructuralTypeDeclaration,
);

/// Flat sorted lookup table for a machine's scalar value types together with
/// once-per-machine canonical ordering/uniqueness facts gathered in the same
/// single pass over `machine` so storage and terminator lowering stay O(1)/O(log N).
#[derive(Default)]
pub(crate) struct ValueTypeTable {
    // Sorted by `ValueId` with last-write-wins deduplication; `get` probes
    // `id - 1` in O(1) for dense 1-based IDs before falling back to binary search.
    rows: Vec<(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ScalarType,
    )>,
    executable_scalar_ids: Vec<semantic_vocabulary::ValueId>,
    structural_source_places: Vec<semantic_vocabulary::PlaceId>,
    block_param_places: Vec<semantic_vocabulary::PlaceId>,
    byte_sequence_establishments: Vec<(semantic_vocabulary::PlaceId, usize, usize)>,
    operations_strictly_increasing: bool,
    places_strictly_increasing: bool,
    executable_scalars_unique: bool,
    structural_sources_unique: bool,
    block_param_places_unique: bool,
}

impl ValueTypeTable {
    pub(crate) fn reset(&mut self, machine: &terminal_psi::TerminalMachine) {
        self.rows.clear();
        self.executable_scalar_ids.clear();
        self.structural_source_places.clear();
        self.block_param_places.clear();
        self.byte_sequence_establishments.clear();

        if let Some(result) = machine.result.scalar() {
            self.rows.push((result.id, result.scalar_type));
        }

        let mut prev_executable_scalar: Option<semantic_vocabulary::ValueId> = None;
        let mut executable_scalars_ordered = true;
        let mut record_executable_scalar = |value: &terminal_psi::ValueDeclaration| {
            self.rows.push((value.id, value.scalar_type));
            if executable_scalars_ordered
                && prev_executable_scalar.is_some_and(|previous| previous >= value.id)
            {
                executable_scalars_ordered = false;
            }
            prev_executable_scalar = Some(value.id);
            self.executable_scalar_ids.push(value.id);
        };

        for parameter in &machine.parameters {
            record_executable_scalar(parameter);
        }

        for parameter in &machine.structural_parameters {
            self.structural_source_places.push(parameter.place);
        }

        let mut prev_op_id: Option<semantic_vocabulary::OperationId> = None;
        let mut operations_strictly_increasing = true;
        for (block_index, block) in machine.blocks.iter().enumerate() {
            for parameter in &block.parameters {
                record_executable_scalar(parameter);
            }
            for parameter in &block.structural_parameters {
                self.block_param_places.push(parameter.place);
                self.structural_source_places.push(parameter.place);
            }
            for (operation_index, operation) in block.operations.iter().enumerate() {
                if operations_strictly_increasing
                    && prev_op_id.is_some_and(|previous| previous >= operation.id)
                {
                    operations_strictly_increasing = false;
                }
                prev_op_id = Some(operation.id);
                if let Some(scalar) = operation.result.scalar_ref() {
                    record_executable_scalar(scalar);
                } else if let Some(structural) = operation.result.structural() {
                    self.structural_source_places.push(structural.place);
                } else if let terminal_psi::OperationKind::EstablishByteSequenceLiteral {
                    destination,
                    ..
                } = &operation.kind
                {
                    self.byte_sequence_establishments.push((
                        *destination,
                        block_index,
                        operation_index,
                    ));
                }
            }
        }

        let rows = &mut self.rows;
        if rows.len() > 1 && !rows.windows(2).all(|window| window[0].0 < window[1].0) {
            rows.sort_by_key(|(id, _)| *id);
            let mut write = 0;
            for read in 0..rows.len() {
                if write > 0 && rows[write - 1].0 == rows[read].0 {
                    rows[write - 1] = rows[read];
                } else {
                    rows[write] = rows[read];
                    write += 1;
                }
            }
            rows.truncate(write);
        }

        self.executable_scalars_unique = if executable_scalars_ordered {
            true
        } else {
            self.executable_scalar_ids.sort_unstable();
            self.executable_scalar_ids
                .windows(2)
                .all(|pair| pair[0] != pair[1])
        };

        self.places_strictly_increasing = machine
            .structural_places
            .windows(2)
            .all(|pair| pair[0].id < pair[1].id);

        self.block_param_places_unique = if self.block_param_places.len() <= 1
            || self
                .block_param_places
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            true
        } else {
            self.block_param_places.sort_unstable();
            self.block_param_places
                .windows(2)
                .all(|pair| pair[0] != pair[1])
        };

        self.structural_sources_unique = if self.structural_source_places.len() <= 1
            || self
                .structural_source_places
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            true
        } else {
            self.structural_source_places.sort_unstable();
            self.structural_source_places
                .windows(2)
                .all(|pair| pair[0] != pair[1])
        };

        self.operations_strictly_increasing = operations_strictly_increasing;
    }

    #[inline]
    pub(crate) fn operations_strictly_increasing(&self) -> bool {
        self.operations_strictly_increasing
    }

    #[inline]
    pub(crate) fn places_strictly_increasing(&self) -> bool {
        self.places_strictly_increasing
    }

    #[inline]
    pub(crate) fn block_param_places_unique(&self) -> bool {
        self.block_param_places_unique
    }

    #[inline]
    pub(crate) fn can_fast_validate_return_structural(&self) -> bool {
        self.operations_strictly_increasing
            && self.places_strictly_increasing
            && self.executable_scalars_unique
            && self.structural_sources_unique
    }

    #[inline]
    pub(crate) fn byte_sequence_establishments(
        &self,
    ) -> &[(semantic_vocabulary::PlaceId, usize, usize)] {
        &self.byte_sequence_establishments
    }

    #[inline]
    pub(crate) fn get(
        &self,
        id: &semantic_vocabulary::ValueId,
    ) -> Option<&semantic_vocabulary::ScalarType> {
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && let Some((candidate, scalar_type)) = self.rows.get(slot)
            && candidate == id
        {
            return Some(scalar_type);
        }
        self.rows
            .binary_search_by_key(id, |(candidate, _)| *candidate)
            .ok()
            .map(|position| &self.rows[position].1)
    }
}

fn structural_result(
    operation: &terminal_psi::Operation,
    invalid: fn(semantic_vocabulary::OperationId) -> LoweringError,
) -> Result<terminal_psi::StructuralOperationResult, LoweringError> {
    let result = operation.result.structural().cloned();
    result.ok_or(invalid(operation.id))
}

mod assembly_adjacency;
mod loop_fusion;
mod loop_lengths;
mod scalars;
mod storage;

#[path = "machine/machine.rs"]
mod machine;

pub use error::LoweringError;

use machine::lower_machine;
pub(crate) fn lower_selected_module<Workers: optimization_core::function_ranges::FunctionRanges>(
    closed: &terminal_codec::ClosedTerminalModule,
    entry: semantic_vocabulary::MachineId,
    structural_types: Vec<terminal_psi::StructuralTypeDeclaration>,
    scope: Option<&target_bound_program::TargetBoundReach>,
    scalar_applications: Option<&psi_scalar_applications::ScalarApplicationValues>,
    layouts: Option<&psi_target_layouts::AdmittedTargetLayouts>,
    fuse_loops: bool,
    hoist_loop_lengths: bool,
) -> Result<AbstractOperationPlan, LoweringError> {
    let module = closed.module();
    if !module.scalars.scalar_applications.conditions.is_empty() && scalar_applications.is_none() {
        return Err(LoweringError::UnclosedScalarConditions);
    }
    if !module.machine(entry).is_some() {
        return Err(LoweringError::VerifiedEntryMachineMissing(entry));
    }
    if layouts.is_none()
        && module
            .access
            .access_lifecycle_plans
            .iter()
            .any(|plan| plan.target.is_some())
    {
        return Err(LoweringError::SemanticIdentity(
            terminal_codec::CodecError::MalformedStructuralFoundation(
                "native lifecycle requires an admitted target placement selection",
            ),
        ));
    }
    let lifecycles = layouts.map_or(module.access.access_lifecycle_plans.as_slice(), |layouts| {
        layouts.resolved_lifecycles()
    });
    for boundary in module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|boundary| scope.is_some_and(|scope| scope.contains_boundary(boundary.id)))
    {
        if boundary
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.execution.placement_operation())
            .is_some()
            && !lifecycles.iter().any(|plan| plan.boundary == boundary.id)
        {
            return Err(LoweringError::SemanticIdentity(
                terminal_codec::CodecError::MalformedStructuralFoundation(
                    "native lifecycle has no admitted target placement",
                ),
            ));
        }
    }
    let owned_sequence_bounds = match scope {
        Some(scope) => scope.owned_sequence_bounds().to_vec(),
        None => target_bound_program::TargetBoundReach::full_module_owned_sequence_bounds(module)
            .map_err(|reason| {
            LoweringError::SemanticIdentity(
                terminal_codec::CodecError::MalformedStructuralFoundation(reason),
            )
        })?,
    };
    let hydrated_machines: Vec<terminal_psi::TerminalMachine> = if !module.wave_bodies.is_empty() {
        module
            .machines
            .iter()
            .enumerate()
            .filter(
                |(_, machine)| !matches!(scope, Some(scope) if !scope.contains_machine(machine.id)),
            )
            .map(|(slot, machine)| {
                if let Some((slab, span)) = module.machine_body(slot) {
                    let mut hydrated = machine.clone();
                    hydrated.blocks = slab.materialize_blocks(span).into();
                    hydrated
                } else {
                    machine.clone()
                }
            })
            .collect()
    } else {
        Vec::new()
    };
    let mut machines: Vec<&terminal_psi::TerminalMachine> = if !hydrated_machines.is_empty() {
        hydrated_machines.iter().collect()
    } else {
        module
            .machines
            .iter()
            .filter(|machine| !matches!(scope, Some(scope) if !scope.contains_machine(machine.id)))
            .collect()
    };
    // Order the admitted references before partitioning so operations and
    // value ranges share the same sparse MachineId roster.
    if !machines.is_sorted_by_key(|machine| machine.id) {
        machines.sort_unstable_by_key(|machine| machine.id);
    }
    if machines.windows(2).any(|pair| pair[0].id == pair[1].id) {
        return Err(LoweringError::SemanticIdentity(
            terminal_codec::CodecError::MalformedStructuralFoundation("duplicate admitted machine"),
        ));
    }
    let worker_count = Workers::workers();
    let ranges: Vec<std::ops::Range<usize>> = if worker_count <= 1 || machines.len() <= 1 {
        std::iter::once(0..machines.len()).collect()
    } else {
        optimization_core::function_ranges::instruction_ranges(
            machines.iter().map(|machine| {
                machine
                    .blocks
                    .iter()
                    .map(|block| block.operations.len())
                    .sum::<usize>()
                    .max(1)
            }),
            worker_count.saturating_mul(4),
        )
        .into_iter()
        .map(|(range, _)| range)
        .collect()
    };
    // The alias walk uses a non-Sync cycle detector. Discover sparse
    // accesses in parallel and give one owner all containment queries.
    // Each worker consumes the results (including errors) at the original site.
    let live_blocks_per_machine: Vec<Option<native_execution_scope::live_blocks::LiveBlocks>> =
        machines
            .iter()
            .map(|machine| {
                scope.map(|scope| {
                    native_execution_scope::live_blocks::LiveBlocks::compute(
                        scope.target_context().target(),
                        machine,
                    )
                })
            })
            .collect();
    let prepare_atomics = || {
        let accesses = optimization_core::function_ranges::ordered::<Workers, _, _>(
            ranges.iter().cloned(),
            |range| {
                let mut accesses = Vec::new();
                for (offset, &machine) in machines[range.clone()].iter().enumerate() {
                    let live = live_blocks_per_machine[range.start + offset].as_ref();
                    for (block_index, block) in machine.blocks.iter().enumerate() {
                        if live.is_some_and(|live| !live.reachable[block_index]) {
                            continue;
                        }
                        for operation in &block.operations {
                            if matches!(
                                operation.kind,
                                terminal_psi::OperationKind::AtomicAccess { .. }
                            ) {
                                accesses.push((machine, operation));
                            }
                        }
                    }
                }
                accesses
            },
        );
        let storage_types = abstract_operations::atomic::AtomicStorageTypes::new(&structural_types);
        accesses
            .into_iter()
            .map(|chunk| {
                chunk
                    .into_iter()
                    .map(|(machine, operation)| {
                        (
                            machine.id,
                            operation.id,
                            storage::atomic_events::lower(operation, machine, &storage_types),
                        )
                    })
                    .collect::<Vec<_>>()
                    .into_iter()
            })
            .collect::<Vec<_>>()
    };
    let compute_packages = || {
        terminal_semantics::packages::check_package_sites(module).map_err(|reason| {
            LoweringError::SemanticIdentity(
                terminal_codec::CodecError::MalformedStructuralFoundation(reason),
            )
        })
    };
    let compute_tables = || {
        Workers::join(
            || abstract_operations::PlaceTypeClassificationTable::new(&structural_types),
            || {
                terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
                    &structural_types,
                )
            },
        )
    };
    let ((packages, (place_type_table, type_index)), events) = Workers::join(
        || Workers::join(compute_packages, compute_tables),
        prepare_atomics,
    );
    let packages = packages?;
    let inhabitation = std::sync::OnceLock::new();
    let lower = |(range, mut atomics): (
        std::ops::Range<usize>,
        storage::atomic_events::PreparedEvents,
    )| {
        let chunk = &machines[range.clone()];
        // Reuse worker-local slabs and tables from offset zero across machines.
        let mut values = ValueTypeTable::default();
        let mut machine_scratch = machine::MachineLoweringScratch::default();
        let mut functions = Vec::with_capacity(chunk.len());
        for (offset, &machine) in chunk.iter().enumerate() {
            values.reset(machine);
            let live = live_blocks_per_machine[range.start + offset].as_ref();
            let mut function = lower_machine(
                module,
                machine,
                live,
                &structural_types,
                &type_index,
                &mut atomics,
                &place_type_table,
                &inhabitation,
                scalar_applications,
                &packages,
                &values,
                &mut machine_scratch,
            )?;
            if fuse_loops && !machine.assembly_verbatim {
                loop_fusion::fuse_adjacent_counted_loops(&mut function);
            }
            functions.push(function);
        }
        assert_eq!(atomics.len(), 0, "unconsumed atomic accesses");
        Ok::<_, LoweringError>(functions)
    };
    let lower_all = || -> Result<Vec<abstract_operations::AbstractFunction>, LoweringError> {
        let parts = optimization_core::function_ranges::ordered::<Workers, _, _>(
            ranges.into_iter().zip(events),
            lower,
        );
        let mut parts = parts.into_iter();
        let mut combined = parts.next().expect("machine ranges include the caller")?;
        combined.reserve_exact(machines.len() - combined.len());
        for part in parts {
            combined.extend(part?);
        }
        Ok(combined)
    };
    // `proved_value_ranges` is only attached to the final `AbstractOperationPlan`
    // and never read during lowering; overlap it with machine lowering.
    let (functions, proved_value_ranges) = Workers::join(lower_all, || {
        abstract_operations::ProvedValueRanges::from_machine_chunks(
            optimization_core::function_ranges::map_ranges::<Workers, _>(machines.len(), |range| {
                abstract_operations::ProvedValueRanges::machine_chunk(
                    machines[range].iter().copied(),
                )
            }),
        )
    });
    let mut functions = functions?;
    let mut verbatim_machines: Vec<semantic_vocabulary::MachineId> = machines
        .iter()
        .filter(|machine| machine.assembly_verbatim)
        .map(|machine| machine.id)
        .collect();
    if verbatim_machines.len() > 1 && !verbatim_machines.is_sorted() {
        verbatim_machines.sort_unstable();
    }
    if fuse_loops {
        let mut exposed_machines: Vec<semantic_vocabulary::MachineId> = module
            .interfaces
            .provider_candidates
            .iter()
            .enumerate()
            .filter(|(position, _)| {
                !matches!(scope,Some(scope) if !scope.contains_candidate_position(*position))
            })
            .map(|(_, candidate)| candidate.candidate)
            .collect();
        exposed_machines.extend(
            module
                .execution
                .callables
                .descriptors
                .iter()
                .map(|descriptor| descriptor.machine),
        );
        exposed_machines.extend_from_slice(&verbatim_machines);
        loop_fusion::fuse_tail_chained_loop_machines::<Workers>(
            &mut functions,
            entry,
            &exposed_machines,
        );
    }
    if hoist_loop_lengths {
        let verbatim_machines = &verbatim_machines;
        let _ = optimization_core::function_ranges::map_chunks_mut::<Workers, _, _>(
            &mut functions,
            |chunk| {
                chunk.iter_mut().for_each(|function| {
                    if verbatim_machines.binary_search(&function.machine).is_err() {
                        loop_lengths::hoist(function);
                    }
                });
            },
        );
    }
    Ok(AbstractOperationPlan {
        psi: closed.identity(),
        entry,
        structural_types: abstract_operations::StructuralTypeCatalog::new(
            structural_types,
            module.types.structural_referents.clone(),
        )
        .with_access_views(module.access.access_view_plans.clone())
        .with_access_view_inputs(module.access.access_view_inputs.clone())
        .with_access_lifecycles(lifecycles.to_vec())
        .map_err(LoweringError::SemanticIdentity)?
        .with_quotients(module.types.quotients.clone())
        .map_err(LoweringError::SemanticIdentity)?
        .with_owned_sequence_bounds(owned_sequence_bounds)
        .with_execution_owners(
            scope.map_or_else(Vec::new, |scope| scope.execution_owners().to_vec()),
        )
        .with_package_witnesses(&module.execution.packages),
        boundary_machines: module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| !matches!(scope,Some(scope) if !scope.contains_boundary(boundary.id)))
            .cloned()
            .collect(),
        provider_candidates: module
            .interfaces
            .provider_candidates
            .iter()
            .enumerate()
            .filter(|(position, _)| {
                !matches!(scope,Some(scope) if !scope.contains_candidate_position(*position))
            })
            .map(|(_, candidate)| candidate.clone())
            .collect(),
        callables: module.execution.callables.clone(),
        identities: module.identities.clone(),
        functions,
        proved_value_ranges,
    })
}
