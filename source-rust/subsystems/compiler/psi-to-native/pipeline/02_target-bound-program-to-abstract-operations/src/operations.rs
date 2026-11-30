/*
  Module, machine, terminator, call, and effect lowering from `TerminalModule`
  into `AbstractOperationPlan` (`lower_selected_module`,
  `LoweringError`).

  Consumes the selected native execution scope, scalar applications, and target
  layouts, traverses each reachable machine's blocks in order, and dispatches
  every operation and terminator into source-free abstract operations while
  retaining canonical Terminal identity.
*/
use abstract_operations::AbstractOperationPlan;
use rayon::prelude::*;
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

fn structural_result(
    operation: &terminal_psi::Operation,
    invalid: fn(semantic_vocabulary::OperationId) -> LoweringError,
) -> Result<terminal_psi::StructuralOperationResult, LoweringError> {
    let result = operation.result.structural().cloned();
    result.ok_or(invalid(operation.id))
}

mod assembly_adjacency;
mod scalars;
mod storage;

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
    let lower = |machine: &terminal_psi::TerminalMachine| {
        lower_machine(
            module,
            machine,
            &structural_types,
            scalar_applications,
            &packages,
        )
    };
    let functions = if machines.len() > 1 && worker_budget::current_workers() > 1 {
        let rows: Vec<_> = machines.into_par_iter().map(lower).collect();
        rows.into_iter().collect::<Result<Vec<_>, _>>()?
    } else {
        machines
            .into_iter()
            .map(lower)
            .collect::<Result<Vec<_>, _>>()?
    };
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
        dynamic_dispatch: module.execution.dynamic_dispatch.clone(),
        identities: module.identities.clone(),
        functions,
    })
}
