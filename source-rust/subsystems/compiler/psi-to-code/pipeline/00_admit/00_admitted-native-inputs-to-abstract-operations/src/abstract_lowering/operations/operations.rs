// Mechanism:
// We lower a selected `ClosedTerminalModule` into a source-free
// `AbstractOperationPlan` via `lower_selected_module`. Before lowering any
// machine, we fail closed on unclosed scalar conditions, a missing entry
// machine, missing admitted target placements for native lifecycles, invalid
// owned sequence bounds, or malformed package sites. We then filter to the
// machines in `scope` (or all machines when unscoped), snapshot
// `ProvedValueRanges`, and lower each machine through `machine::lower_machine`
// — fanning out across `worker_budget` workers when multiple machines and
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
use worker_budget::prelude::*;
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

/// Flat sorted lookup table for a machine's scalar value types.
pub(crate) struct ValueTypeTable {
    // Sorted by `ValueId` with last-write-wins deduplication; `get` probes
    // `id - 1` in O(1) for dense 1-based IDs before falling back to binary search.
    rows: Vec<(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::ScalarType,
    )>,
}

impl ValueTypeTable {
    pub(crate) fn from_rows(
        mut rows: Vec<(
            semantic_vocabulary::ValueId,
            semantic_vocabulary::ScalarType,
        )>,
    ) -> Self {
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
        Self { rows }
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

/// Flat sorted lookup table for a machine's blocks by `BlockId`.
pub(crate) struct BlockTable<'a> {
    // Sorted by `BlockId`; `get` probes `id - 1` in O(1) for dense 1-based IDs
    // before falling back to binary search.
    rows: Vec<(semantic_vocabulary::BlockId, &'a terminal_psi::Block)>,
}

impl<'a> BlockTable<'a> {
    pub(crate) fn from_blocks(blocks: &'a [terminal_psi::Block]) -> Self {
        let mut rows: Vec<_> = blocks.iter().map(|block| (block.id, block)).collect();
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
        Self { rows }
    }

    #[inline]
    pub(crate) fn get(
        &self,
        id: &semantic_vocabulary::BlockId,
    ) -> Option<&&'a terminal_psi::Block> {
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && let Some((candidate, block)) = self.rows.get(slot)
            && candidate == id
        {
            return Some(block);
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
pub(crate) fn lower_selected_module(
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
    let packages = terminal_semantics::packages::check_package_sites(module).map_err(|reason| {
        LoweringError::SemanticIdentity(terminal_codec::CodecError::MalformedStructuralFoundation(
            reason,
        ))
    })?;
    let machines: Vec<_> = module
        .machines
        .iter()
        .filter(|machine| scope.is_none_or(|scope| scope.contains_machine(machine.id)))
        .collect();
    let proved_value_ranges =
        abstract_operations::ProvedValueRanges::from_machines(machines.iter().copied());
    let inhabitation = std::sync::OnceLock::new();
    let lower = |machine: &terminal_psi::TerminalMachine| {
        let mut function = lower_machine(
            module,
            machine,
            &structural_types,
            &inhabitation,
            scalar_applications,
            &packages,
        )?;
        if fuse_loops {
            loop_fusion::fuse_adjacent_counted_loops(&mut function);
        }
        Ok(function)
    };
    let mut functions = if machines.len() > 1 && worker_budget::current_workers() > 1 {
        let rows: Vec<_> = machines.into_par_iter().map(lower).collect();
        rows.into_iter().collect::<Result<Vec<_>, _>>()?
    } else {
        machines
            .into_iter()
            .map(lower)
            .collect::<Result<Vec<_>, _>>()?
    };
    if fuse_loops {
        let mut exposed_machines: Vec<semantic_vocabulary::MachineId> = module
            .interfaces
            .provider_candidates
            .iter()
            .enumerate()
            .filter(|(position, _)| {
                scope.is_none_or(|scope| scope.contains_candidate_position(*position))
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
        loop_fusion::fuse_tail_chained_loop_machines(&mut functions, entry, &exposed_machines);
    }
    if hoist_loop_lengths {
        if functions.len() > 1 && worker_budget::current_workers() > 1 {
            functions.par_iter_mut().for_each(loop_lengths::hoist);
        } else {
            functions.iter_mut().for_each(loop_lengths::hoist);
        }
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
        .with_execution_owners(scope.map_or_else(Vec::new, |s| s.execution_owners().to_vec()))
        .with_package_witnesses(&module.execution.packages),
        boundary_machines: module
            .interfaces
            .boundary_machines
            .iter()
            .filter(|boundary| scope.is_none_or(|scope| scope.contains_boundary(boundary.id)))
            .cloned()
            .collect(),
        provider_candidates: module
            .interfaces
            .provider_candidates
            .iter()
            .enumerate()
            .filter(|(position, _)| {
                scope.is_none_or(|scope| scope.contains_candidate_position(*position))
            })
            .map(|(_, candidate)| candidate.clone())
            .collect(),
        callables: module.execution.callables.clone(),
        identities: module.identities.clone(),
        functions,
        proved_value_ranges,
    })
}
