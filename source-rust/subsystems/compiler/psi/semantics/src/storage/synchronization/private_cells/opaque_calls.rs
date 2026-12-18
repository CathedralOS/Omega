// Models the normal return of an opaque provider call by invalidating borrowed
// arguments and wiring pending-provider result lifetimes while preserving disjoint cells.

use super::activation::Bindings;
use super::storage::{Location, Storage, Stored};

use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use terminal_psi::{
    BoundaryDeclarationRole, BoundaryLifetimeDependency, BoundaryMachineDeclaration,
    CheckedBoundaryExecution, ModuleInvocationInputs, Operation, OperationResult,
    TargetMachineCallable, TerminalModule,
};

fn returns_without_escaping_loans(
    module: &TerminalModule,
    row: &BoundaryMachineDeclaration,
    operation: &Operation,
    call: &ModuleInvocationInputs<'_, TargetMachineCallable>,
) -> bool {
    row.role == BoundaryDeclarationRole::Callable
        && row
            .declaration
            .as_ref()
            .is_some_and(|contract| contract.execution == CheckedBoundaryExecution::Provider)
        && call.required_contract.is_none()
        && call.arguments.len() == row.scalar_parameters.len()
        && call.structural_arguments.len() == row.structural_parameters.len()
        && row.reference_outputs.is_empty()
        && row.program_local_root_introductions.is_empty()
        && row.published_synchronous_entries.is_empty()
        && match &operation.result {
            OperationResult::Unit | OperationResult::Scalar(_) => true,
            OperationResult::Structural(result) => {
                (result.is_unrestricted_plain() || result.is_affine_plain())
                    && row.result_reference_regions.is_empty()
                    && module
                        .structural_type(result.structural_type)
                        .is_some_and(|ty| ty.no_code_affine_cleanup && !ty.owns_linear_claim)
                    && !terminal_psi::structural_type_has_borrowed_storage_by(
                        |id| module.structural_type(id),
                        result.structural_type,
                    )
            }
        }
}

pub(super) fn returns_without_new_authority(
    module: &TerminalModule,
    row: &BoundaryMachineDeclaration,
    operation: &Operation,
    call: &ModuleInvocationInputs<'_, TargetMachineCallable>,
) -> bool {
    returns_without_escaping_loans(module, row, operation, call)
        && row.fixed_service_reach.is_empty()
        && row.published_service_ceiling.is_empty()
}

pub(super) enum NormalReturn {
    MayBlock,   // Return is possible, but preconditions, crashes, or blocking may prevent it.
    Guaranteed, // Unconditional, non-blocking, crash-free normal return.
    UnknownServiceEffects, // Reaches other services, so all prior storage facts must be forgotten.
}

fn returns_pending_borrowed_result(
    module: &TerminalModule,
    row: &BoundaryMachineDeclaration,
    operation: &Operation,
    call: &ModuleInvocationInputs<'_, TargetMachineCallable>,
) -> bool {
    row.role == BoundaryDeclarationRole::Callable
        && row
            .declaration
            .as_ref()
            .is_some_and(|contract| contract.execution == CheckedBoundaryExecution::Provider)
        && call.required_contract.is_none()
        && call.arguments.len() == row.scalar_parameters.len()
        && call.structural_arguments.len() == row.structural_parameters.len()
        && row.reference_outputs.is_empty()
        && row.program_local_root_introductions.is_empty()
        && row.published_synchronous_entries.is_empty()
        && row.result_lifetimes.as_deref().is_some_and(|groups| {
            !groups.is_empty()
                && groups
                    .iter()
                    .all(|group| !group.inputs.is_empty() && !group.results.is_empty())
        })
        && matches!(
            &operation.result,
            OperationResult::Structural(result)
                if (result.is_unrestricted_plain() || result.is_affine_plain())
                    && module
                        .structural_type(result.structural_type)
                        .is_some_and(|ty| !ty.owns_linear_claim)
        )
}

pub(super) fn bind_pending_result(
    row: &BoundaryMachineDeclaration,
    call: &ModuleInvocationInputs<'_, TargetMachineCallable>,
    bindings: &Bindings,
    memory: &mut Storage,
) -> Option<Location> {
    let groups = row.result_lifetimes.as_deref()?;
    let root = memory.allocate(Stored::Unknown);
    let choice_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).ok()?);
    for group in groups {
        let mut sources = Vec::with_capacity(group.inputs.len());
        for dependency in &group.inputs {
            let location = match dependency {
                BoundaryLifetimeDependency::Referent {
                    argument_index,
                    access,
                } => {
                    let actual = call.structural_arguments.get(*argument_index as usize)?;
                    if actual.access != *access {
                        return None;
                    }
                    memory.locate(bindings, actual.place, &actual.path)?
                }
                BoundaryLifetimeDependency::Stored {
                    argument_index,
                    path,
                    access,
                } => {
                    let actual = call.structural_arguments.get(*argument_index as usize)?;
                    if actual.access != *access {
                        return None;
                    }
                    let base = memory.locate(bindings, actual.place, &actual.path)?;
                    memory.project(base, path)?
                }
            };
            sources.push(location);
        }
        for result_path in &group.results {
            let target = if sources.len() == 1 {
                sources[0].clone()
            } else {
                // Mint a pending-provider tag so each candidate home carries the
                // exact choice condition until a concrete provider is installed.
                let choice = memory.observation(choice_type, true);
                Location::choice_by_provider(choice, &sources)?
            };
            let descriptor = memory.project(root.clone(), result_path)?;
            memory.set(&descriptor, Stored::Reference(target));
        }
    }
    Some(root)
}

pub(super) fn normal_return(
    module: &TerminalModule,
    row: &BoundaryMachineDeclaration,
    operation: &Operation,
    call: &ModuleInvocationInputs<'_, TargetMachineCallable>,
    bindings: &Bindings,
    memory: &mut Storage,
    pending_provider: bool,
) -> Option<NormalReturn> {
    // Before provider selection, writes through these actual loans await
    // the installed provider even when its contract reaches another service.
    // The closed receipt must still judge that service composition.
    if !returns_without_escaping_loans(module, row, operation, call)
        && !(pending_provider && returns_pending_borrowed_result(module, row, operation, call))
    {
        return None;
    }
    let unknown_effects = !pending_provider
        && (!row.fixed_service_reach.is_empty() || !row.published_service_ceiling.is_empty());
    let contract = row.declaration.as_ref()?;
    let mut loans = Vec::new();
    for (formal, actual) in row
        .structural_parameters
        .iter()
        .zip(call.structural_arguments)
    {
        if formal.access != actual.access
            || terminal_psi::structural_type_has_borrowed_storage_by(
                |id| module.structural_type(id),
                formal.structural_type,
            )
        {
            return None;
        }
        if !unknown_effects && formal.access != terminal_psi::StructuralAccess::Owned {
            loans.push(memory.locate(bindings, actual.place, &actual.path)?);
        }
    }
    if unknown_effects {
        return Some(NormalReturn::UnknownServiceEffects);
    }
    for loan in loans {
        memory.set(
            &loan,
            if pending_provider {
                Stored::PENDING_PROVIDER
            } else {
                Stored::Unknown
            },
        );
    }
    Some(
        if row.unconditional_termination
            && row.scalar_requires.is_empty()
            && row.requires.is_empty()
            && row.scalar_domain_requirements.is_empty()
            && row.crash_routes.is_empty()
            && !contract.source.published_may_suspend
            && !contract.source.published_may_block
        {
            NormalReturn::Guaranteed
        } else {
            NormalReturn::MayBlock
        },
    )
}
