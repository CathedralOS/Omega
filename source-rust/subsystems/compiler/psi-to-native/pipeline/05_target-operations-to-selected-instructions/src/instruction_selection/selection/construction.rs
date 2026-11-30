pub(crate) use crate::input::BoundExecutionPlan;
pub(crate) use crate::instruction_selection::selection::model::SelectedInstructionError;
pub(in crate::instruction_selection) use crate::instruction_selection::selection_scalar_graph as scalar_graph;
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
    let backings = super::foreign_scalar_backings::ForeignScalarBackings::new(
        target,
        &native_geometry,
        legalized.callable_invocations(),
    )?;
    let mut functions = target
        .scalar_functions
        .iter()
        .enumerate()
        .map(|(index, source)| {
            let (declarations, inputs) = source.native_layout_inputs();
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
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    functions.sort_by_key(|function| function.machine);
    Ok(SelectedInstructionPlan {
        contracts: std::sync::Arc::new(
            selected_instructions::SelectedProgramContracts::new(
                target.borrowed_storage_layouts.clone(),
                target.profile,
                std::sync::Arc::clone(&target.function_abis),
                target.publication.clone(),
                target.execution.clone(),
            )
            .map_err(SelectedInstructionError::custody_because)?,
        ),
        psi: target.psi,
        work_schedule: target.work_schedule,
        target: target.target,
        entry: target.entry,
        functions: functions.into(),
    })
}
