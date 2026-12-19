// Role: locates and validates the unique `ProgramStorageEntry` intrinsic boundary call for a UEFI storage-application program entry.

use super::ValidatedNativeProgramEntrySettlement;
use crate::SelectedProgramEntryCall;
use build_providers::plans::ProviderBinding;
use native_intrinsics::CompilerIntrinsicExecutionIdentity;

/// Settles the `ProgramEntry` call native admission selected for
/// `artifact`, or `None` when no selected provider row carries the
/// program's storage entry.
pub fn bind_selected_program_entry_call(
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    entry: &ValidatedNativeProgramEntrySettlement,
    selection: &build_providers::selections::SelectedProviderPlanFacts,
    intrinsic_executions: &[Vec<Option<CompilerIntrinsicExecutionIdentity>>],
) -> Result<Option<SelectedProgramEntryCall>, String> {
    let plans = selection.plans();
    if plans.len() != intrinsic_executions.len() {
        return Err("semantic-entry transport has misaligned provider plan custody".into());
    }
    let module = artifact.semantic_module();
    let mut entry_rows = Vec::new();
    for (plan, executions) in plans.iter().zip(intrinsic_executions) {
        if plan.rows.len() != executions.len() {
            return Err(format!(
                "semantic-entry transport has misaligned intrinsic rows for `{}`",
                plan.name,
            ));
        }
        for (row, execution) in plan.rows.iter().zip(executions) {
            if *execution != Some(CompilerIntrinsicExecutionIdentity::ProgramStorageEntry) {
                continue;
            }
            if !matches!(row.binding, ProviderBinding::CompilerIntrinsic { .. }) {
                return Err("semantic-entry transport has no selected intrinsic binding".into());
            }
            let requirement = plan.identities.text(row.requirement_identity);
            entry_rows.push((plan, requirement));
        }
    }
    if entry_rows.is_empty() {
        return Ok(None);
    }
    let mut selected = None;
    for boundary_id in module.blocks().flat_map(|block| {
        block
            .operations
            .iter()
            .filter_map(|operation| {
                if let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = &operation.kind
                {
                    Some(*boundary)
                } else {
                    None
                }
            })
            .chain(
                if let terminal_psi::Terminator::ExternalCompletion { boundary, .. } =
                    &block.terminator
                {
                    Some(*boundary)
                } else {
                    None
                },
            )
    }) {
        if selected.is_some_and(|(_, _, previous_boundary)| previous_boundary == boundary_id) {
            continue;
        }
        let boundary = module
            .boundary_machine(boundary_id)
            .ok_or("semantic-entry occurrence names an absent Terminal requirement")?;
        let requirement = module
            .identities
            .text(boundary.identity)
            .filter(|identity| !identity.is_empty())
            .ok_or("semantic-entry occurrence has no exact requirement identity")?;
        let selected_requirement = selection.selected_requirement_identity(requirement);
        let mut matching_rows = entry_rows
            .iter()
            .copied()
            .filter(|(plan, row_requirement)| {
                selected_requirement == *row_requirement
                    && selection.selected_row_matches_requirement(
                        requirement,
                        row_requirement,
                        plan.report_fingerprint(),
                    )
            });
        let Some((plan, row_requirement)) = matching_rows.next() else {
            continue;
        };
        if matching_rows.next().is_some() {
            return Err("semantic-entry transport has competing selected provider rows".into());
        }
        if let Some((_, _, previous_boundary)) = selected
            && previous_boundary != boundary_id
        {
            return Err("semantic-entry transport has competing selected bindings".into());
        }
        selected = Some((plan, row_requirement, boundary_id));
    }
    let Some((plan, requirement, boundary_id)) = selected else {
        return Ok(None);
    };
    let boundary = module
        .boundary_machine(boundary_id)
        .ok_or("semantic-entry transport lost its Terminal requirement")?;
    let application = entry
        .semantic_calling_application()
        .ok_or("semantic-entry transport has no selected calling application")?;
    if entry.checked_entry().terminal_psi_identity() != artifact.manifest().semantic()
        || entry.source().target_slot().owner != target::TargetProfile::UefiX64
        || entry.target() != entry.source().target_slot().owner.native_target()
        || entry.physical_adapter().is_none()
        || entry.source().target_slot().schema
            != target::ProgramEntrySchema::ProgramStorageApplication
        || application.requirement_identity != requirement
        || module.calling_abi_identity(boundary_id)? != application.abi
        || !boundary.scalar_parameters.is_empty()
        || boundary.structural_parameters.len() != 2
        || boundary.result != terminal_psi::BoundaryMachineResult::Unit
    {
        return Err("semantic-entry transport does not join the exact selected artifact, requirement and entry shape".into());
    }
    let selections = psi_target_layouts::terminal_target_context(
        artifact.view(),
        entry.source().target_slot().owner.target_name(),
    );
    let callee = selections
        .entry(
            artifact.view().identity(),
            module,
            terminal_psi::TargetMachineCallable::Machine(entry.checked_entry().terminal_entry()),
        )
        .map_err(|reason| format!("semantic-entry target selection: {reason}"))?;
    terminal_semantics::validate_empty_erased_invocation_inputs(module, callee)?;
    Ok(Some(SelectedProgramEntryCall::settled(
        boundary.id,
        entry.checked_entry().clone(),
        callee,
        plan.identity_digest(),
    )))
}
