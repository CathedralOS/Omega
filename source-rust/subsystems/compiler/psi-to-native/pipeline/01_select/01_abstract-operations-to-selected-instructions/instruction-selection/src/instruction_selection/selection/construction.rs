pub(crate) use super::scalar_graph;
pub(crate) use crate::input::BoundExecutionPlan;
pub(crate) use crate::instruction_selection::selection::model::SelectedInstructionError;
pub(crate) use selected_instructions::{SelectedInstructionPlan, SelectedSelectionConstraints};

pub(crate) use crate::instruction_selection::selection::constraints::require_key_rows;

pub(crate) fn build_plan(
    legalized: &BoundExecutionPlan<'_>,
    constraints: &SelectedSelectionConstraints,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
) -> Result<SelectedInstructionPlan, SelectedInstructionError> {
    let target = legalized.plan();
    if target.target != environment.target() {
        return Err(SelectedInstructionError::custody());
    }
    let catalog = environment.constraints();
    require_key_rows(&constraints.keys, catalog)?;
    let native_geometry = crate::instruction_selection::native_geometry::NativeGeometries::new(
        target
            .scalar_functions
            .iter()
            .map(|source| source.native_layout_inputs()),
        target.target,
    )
    .map_err(|_| SelectedInstructionError::custody())?;
    let backings_index = super::foreign_scalar_backings::ForeignScalarBackingsIndex::new(
        target,
        legalized.callable_invocations(),
    )?;
    let external_entries = collect_external_entry_machines(legalized);
    let mut functions =
        if worker_budget::current_workers() > 1 && target.scalar_functions.len() >= 2 {
            use worker_budget::prelude::*;
            target
                .scalar_functions
                .par_iter()
                .enumerate()
                .map_init(
                    || {
                        crate::instruction_selection::native_geometry::NativeGeometries::new(
                            target
                                .scalar_functions
                                .iter()
                                .map(|source| source.native_layout_inputs()),
                            target.target,
                        )
                        .expect("native geometries already validated")
                    },
                    |geometries, (index, source)| {
                        let backings =
                            super::foreign_scalar_backings::ForeignScalarBackings::with_index(
                                std::sync::Arc::clone(&backings_index),
                                geometries,
                            );
                        let (declarations, inputs) = source.native_layout_inputs();
                        let normalize_entry_integers = external_entries
                            .as_ref()
                            .is_none_or(|entries| entries.binary_search(&source.machine).is_ok());
                        scalar_graph::build_with_environment(
                            index,
                            source,
                            geometries
                                .get(declarations, inputs)
                                .ok_or_else(SelectedInstructionError::custody)?,
                            constraints,
                            environment,
                            &backings,
                            legalized,
                            normalize_entry_integers,
                        )
                    },
                )
                .collect::<Result<Vec<_>, _>>()?
        } else {
            let backings = super::foreign_scalar_backings::ForeignScalarBackings::with_index(
                backings_index,
                &native_geometry,
            );
            target
                .scalar_functions
                .iter()
                .enumerate()
                .map(|(index, source)| {
                    let (declarations, inputs) = source.native_layout_inputs();
                    let normalize_entry_integers = external_entries
                        .as_ref()
                        .is_none_or(|entries| entries.binary_search(&source.machine).is_ok());
                    scalar_graph::build_with_environment(
                        index,
                        source,
                        native_geometry
                            .get(declarations, inputs)
                            .ok_or_else(SelectedInstructionError::custody)?,
                        constraints,
                        environment,
                        &backings,
                        legalized,
                        normalize_entry_integers,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?
        };
    functions.sort_unstable_by_key(|function| function.machine);
    Ok(SelectedInstructionPlan {
        contracts: std::sync::Arc::new(
            selected_instructions::SelectedProgramContracts::new(
                target.borrowed_storage_layouts.clone(),
                target.profile,
                std::sync::Arc::clone(&target.function_abis),
                target.publication.clone(),
                target.execution.clone(),
            )
            .map_err(SelectedInstructionError::custody_because)?
            .with_opportunistic_vector_registers(legalized.allow_opportunistic_vector_registers)
            .with_proved_value_ranges(target.proved_value_ranges.clone()),
        ),
        psi: target.psi,
        work_schedule: target.work_schedule,
        target: target.target,
        entry: target.entry,
        functions: functions.into(),
    })
}

/// Collect machines that can be entered from outside a direct internal Omega
/// call (the program entry, independent entries, indirect callable targets,
/// installed handlers, or address-taken machines). Returns `None` when
/// execution facts are absent so callers stay conservative.
fn collect_external_entry_machines(
    legalized: &BoundExecutionPlan<'_>,
) -> Option<Vec<semantic_vocabulary::MachineId>> {
    use legalized_operations::LegalizedScalarInstructionKind;
    use terminal_psi::execution::callable_reach::ReachedCallableTarget;

    let target = legalized.plan();
    let execution = target.execution.as_ref()?;
    let mut entries = Vec::new();
    entries.push(target.entry);
    entries.push(execution.roots().entry);
    let record_summary =
        |summary: &terminal_psi::execution::callable_reach::ReachableCallableInvocations,
         entries: &mut Vec<semantic_vocabulary::MachineId>| {
            entries.extend(summary.roots.iter().copied());
            for invocation in &summary.invocations {
                if !matches!(invocation.target, ReachedCallableTarget::Declaration(_)) {
                    entries.extend(invocation.selected_machines.iter().copied());
                }
            }
        };
    record_summary(execution.callable_invocations(), &mut entries);
    for (entry, summary) in execution.entry_callable_invocations() {
        entries.push(*entry);
        record_summary(summary, &mut entries);
    }
    record_summary(legalized.callable_invocations(), &mut entries);
    let installations = legalized.installations();
    if let Some(entry) = installations.installed_entry {
        entries.push(entry.machine);
    }
    for installation in &installations.installations {
        entries.push(installation.machine);
        entries.push(installation.validator);
    }
    for entry in &installations.entries {
        entries.push(entry.machine);
        entries.push(entry.callback.machine);
    }
    for &(machine, _) in &target.installation_operations {
        entries.push(machine);
    }
    for function in &target.scalar_functions {
        for block in &function.blocks {
            for instruction in &block.instructions {
                match instruction.kind {
                    LegalizedScalarInstructionKind::MachineAddress { machine }
                    | LegalizedScalarInstructionKind::EstablishNativeCodeLayout {
                        machine, ..
                    } => {
                        entries.push(machine);
                    }
                    _ => {}
                }
            }
        }
    }
    entries.sort_unstable();
    entries.dedup();
    Some(entries)
}
