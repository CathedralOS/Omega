// Role: validates provider-plan intrinsic alignment for program-entry settlement.

use super::ValidatedNativeProgramEntrySettlement;
use crate::SelectedProgramEntryCall;
use native_intrinsics::CompilerIntrinsicExecutionIdentity;

/// Validates provider plan alignment for program-entry settlement.
/// Program storage entry is no longer supplied via a compiler intrinsic, so
/// this returns `Ok(None)` once plan/row alignment is verified.
pub fn bind_selected_program_entry_call(
    _artifact: &terminal_codec::CanonicalTerminalArtifact,
    _entry: &ValidatedNativeProgramEntrySettlement,
    selection: &build_providers::selections::SelectedProviderPlanFacts,
    intrinsic_executions: &[Vec<Option<CompilerIntrinsicExecutionIdentity>>],
) -> Result<Option<SelectedProgramEntryCall>, String> {
    let plans = selection.plans();
    if plans.len() != intrinsic_executions.len() {
        return Err("semantic-entry transport has misaligned provider plan custody".into());
    }
    for (plan, executions) in plans.iter().zip(intrinsic_executions) {
        if plan.rows.len() != executions.len() {
            return Err(format!(
                "semantic-entry transport has misaligned intrinsic rows for `{}`",
                plan.name,
            ));
        }
    }
    Ok(None)
}
