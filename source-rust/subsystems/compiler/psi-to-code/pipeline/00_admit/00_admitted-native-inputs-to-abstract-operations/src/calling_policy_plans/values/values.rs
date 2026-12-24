//! Input and result shapes for an executed native calling policy.

// Support module for `calling_policy_plans`: thin projection helpers converting `BuildTimeValue` signatures into `TerminalStructuralContents` and reading policy results back as `BuildTimeValue`, plus direct zero-allocation sparse-input and walker-decode fast paths.

mod direct_projection;

use build_model::values::BuildTimeValue;
use semantic_vocabulary::StructuralTypeId;
use terminal_interpreter::{TerminalInstance, TerminalProgram, TerminalStructuralContents};

pub(super) use direct_projection::{decode_direct_accepted_plan, encode_sparse_signature};

pub(super) fn signature_contents(
    program: &TerminalProgram<'_>,
    structural_type: StructuralTypeId,
    signature: &BuildTimeValue,
) -> Result<TerminalStructuralContents, String> {
    build_time_evaluation::projection::input_contents(program, 0, structural_type, signature)
}

pub(super) fn plan_value(
    instance: &TerminalInstance<'_, '_>,
    structural_type: StructuralTypeId,
) -> Result<BuildTimeValue, String> {
    build_time_evaluation::projection::result_value(instance, structural_type, &[])
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
