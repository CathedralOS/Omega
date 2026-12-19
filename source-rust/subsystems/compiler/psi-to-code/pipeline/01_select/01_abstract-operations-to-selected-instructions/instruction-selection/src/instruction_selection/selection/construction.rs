// Anchor for assembling a `SelectedInstructionPlan` from a `BoundExecutionPlan`.
// We validate the target environment and baseline constraint keys, build
// shared native geometries and foreign-scalar backing indices, lower every
// legalized scalar function into a `SelectedFunctionBundle` (in parallel via
// `worker_budget` when multiple workers and functions are available), sort the
// resulting bundles by `machine` for deterministic order, and run
// `caller_ranges::refine` to narrow closed direct-call parameter ranges before
// packaging the final `SelectedInstructionPlan`.
//
// Each worker thread constructs its own `NativeGeometries` in `map_init` so
// per-function selection runs without cross-thread contention on geometry
// caches, while `ForeignScalarBackingsIndex` is shared read-only via `Arc`.

// Scope boundary: `collect_external_entry_machines` marks the program entry,
// installation handlers, callbacks, and address-taken machines as external
// entries so `base_contracts` enforces entry integer normalization on them and
// `caller_ranges::refine` never assumes closed direct-call visibility for them.

pub(crate) use super::scalar_graph;
pub(crate) use crate::input::BoundExecutionPlan;
pub(crate) use crate::instruction_selection::selection::model::SelectedInstructionError;
pub(crate) use selected_instructions::{SelectedInstructionPlan, SelectedSelectionConstraints};

pub(crate) use crate::instruction_selection::selection::constraints::require_key_rows;

mod caller_ranges;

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
    let base_contracts = selected_instructions::SelectedProgramContracts::new(
        target.borrowed_storage_layouts.clone(),
        target.profile,
        std::sync::Arc::clone(&target.function_abis),
        target.publication.clone(),
        target.execution.clone(),
    )
    .map_err(SelectedInstructionError::custody_because)?
    .with_opportunistic_vector_registers(legalized.allow_opportunistic_vector_registers)
    .with_x86_deployment_features(legalized.x86_deployment_features)
    .with_auto_vectorization(legalized.allow_auto_vectorize)
    .with_proved_value_ranges(target.proved_value_ranges.clone())
    .with_entry_exclusions(external_entries, legalized.callable_invocations());
    let mut bundles = if worker_budget::current_workers() > 1 && target.scalar_functions.len() >= 2
    {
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
                    let normalize_entry_integers =
                        base_contracts.requires_entry_integer_normalization(source.machine);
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
                let normalize_entry_integers =
                    base_contracts.requires_entry_integer_normalization(source.machine);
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
    bundles.sort_unstable_by_key(|bundle| bundle.function.machine);
    caller_ranges::refine(&mut bundles, &base_contracts, legalized, environment);
    let mut selected_value_ranges = Vec::new();
    let mut functions = Vec::with_capacity(bundles.len());
    for bundle in bundles {
        if let Some(ranges) = bundle.transport.selected_value_ranges {
            selected_value_ranges.push((bundle.function.machine, ranges));
        }
        functions.push(bundle.function);
    }
    let contracts =
        std::sync::Arc::new(base_contracts.with_selected_value_ranges(selected_value_ranges));
    Ok(SelectedInstructionPlan {
        contracts,
        psi: target.psi,
        work_schedule: target.work_schedule,
        target: target.target,
        entry: target.entry,
        functions: functions.into(),
    })
}

/// Selection also excludes installation handlers and address-taken machines
/// from the direct-call convention. The contracts add execution roots.
fn collect_external_entry_machines(
    legalized: &BoundExecutionPlan<'_>,
) -> Vec<semantic_vocabulary::MachineId> {
    use legalized_operations::LegalizedScalarInstructionKind;
    let target = legalized.plan();
    let mut entries = vec![target.entry];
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
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
                )]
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
    entries
}
