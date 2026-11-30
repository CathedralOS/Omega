use super::CallbackTerminalOperations;
use calling_conventions::BoundaryCallingApplication;
use calling_conventions::ExternalBindingRow;
use provider_correspondence::callbacks::NativeCallbackPlacement;
use semantic_vocabulary::{MachineId, OperationId};
use terminal_psi::TerminalModule;

#[derive(Clone, Copy)]
pub struct CallbackRegistrarOccurrence {
    pub placement_index: usize,
    pub registrar_machine: MachineId,
    pub terminal_operation: OperationId,
}

pub fn settle_callback_registrar_imports(
    terminal_module: &TerminalModule,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    callback_placements: &[NativeCallbackPlacement],
    callback_occurrences: impl Iterator<Item = CallbackRegistrarOccurrence> + Clone,
    calling_applications: &[BoundaryCallingApplication],
    external_binding_rows: &[ExternalBindingRow],
) -> Result<Vec<ExternalBindingRow>, String> {
    let mut rows = external_binding_rows.to_vec();
    if callback_occurrences.clone().next().is_none() {
        return Ok(rows);
    }
    let operations = CallbackTerminalOperations::new(
        callback_occurrences
            .clone()
            .map(|occurrence| (occurrence.registrar_machine, occurrence.terminal_operation)),
        terminal_module.machines.iter().flat_map(|machine| {
            machine
                .operations()
                .map(move |operation| (machine.id, operation))
        }),
    );
    let declarations = terminal_module
        .interfaces
        .boundary_machines
        .iter()
        .map(|declaration| {
            (
                declaration.id,
                terminal_module
                    .identities
                    .text(declaration.identity)
                    .unwrap_or_default(),
            )
        })
        .collect::<std::collections::BTreeMap<_, _>>();

    for occurrence in callback_occurrences {
        let placement = callback_placements
            .get(occurrence.placement_index)
            .ok_or_else(|| {
                "callback registrar import closure names an absent retained placement".to_owned()
            })?;
        let materialization = placement.private_materialization.as_ref().ok_or_else(|| {
            "callback registrar import closure requires one private materialization".to_owned()
        })?;
        let operation = operations.find((occurrence.registrar_machine, occurrence.terminal_operation)).map_err(|count| {
        format!(
            "callback registrar import closure resolves Terminal operation {} to {count} operations",
            occurrence.terminal_operation.get(),
        )
    })?;
        let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = &operation.kind else {
            return Err(
                "callback registrar import closure names a non-boundary Terminal operation"
                    .to_owned(),
            );
        };
        let requirement = declarations.get(boundary).copied().ok_or_else(|| {
            "callback registrar import closure names an absent Terminal boundary".to_owned()
        })?;
        let selected_requirement = selected.selected_requirement_identity(requirement);
        let calling_boundary = *boundary;
        let abi = terminal_module.calling_abi_identity(calling_boundary)?;

        let matching_realizations = calling_applications
            .iter()
            .filter(|realization| {
                realization.abi == abi
                    && realization.callback_context_closed
                    && realization == &&materialization.registrar_application
            })
            .collect::<Vec<_>>();
        let [_] = matching_realizations.as_slice() else {
            return Err(format!(
                "callback registrar `{requirement}` rejoins {} exact target-closed calling-plan realizations",
                matching_realizations.len(),
            ));
        };
        let mut matching_rows = rows
            .iter_mut()
            .filter(|row| {
                row.requirement_identity == selected_requirement
                    && matches!(
                        row.binding,
                        calling_conventions::ExternalBindingKind::Import { .. }
                    )
            })
            .collect::<Vec<_>>();
        if matching_rows.is_empty() {
            continue;
        }
        let [row] = matching_rows.as_mut_slice() else {
            return Err(format!(
                "callback registrar `{requirement}` rejoins {} retained external import rows",
                matching_rows.len(),
            ));
        };
        let mut applications = row
            .calling_applications
            .iter_mut()
            .filter(|application| application.abi == abi);
        let (Some(application), None) = (applications.next(), applications.next()) else {
            return Err("callback registrar external row lost its exact ABI application".into());
        };
        *application = materialization.registrar_application.clone();
    }

    Ok(rows)
}
