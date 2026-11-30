use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::SelectedInstructionId;

use super::super::admission::{
    Admission, ShadowRefusals, ShadowVictim, admit_shadowed_compare, canonical_compare_operands,
};
use super::RedundantCompareError;
use crate::selected_rewrites::ValidatedSelectedAnalysis;

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    compare: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<Admission<'source>, RedundantCompareError> {
    admit_shadowed_compare(
        source,
        function_index,
        compare,
        environment,
        budget,
        ShadowRefusals {
            source: RedundantCompareError::SourceMismatch,
            unsupported_instruction: RedundantCompareError::UnsupportedInstruction,
            constraint: RedundantCompareError::ConstraintMismatch,
            unsupported_use: RedundantCompareError::UnsupportedUse,
            overflow: RedundantCompareError::IdentityOverflow,
            budget: RedundantCompareError::WorkBudgetExceeded,
        },
        |instruction| {
            canonical_compare_operands(instruction).map(|registers| ShadowVictim {
                registers,
                read: (),
            })
        },
        |_function, victim_instruction, victim, event, audited| {
            let Some(site_registers) = canonical_compare_operands(event) else {
                return false;
            };
            if event.kind != victim_instruction.kind || site_registers != victim.registers {
                return false;
            }
            audited.extend(site_registers.iter().copied());
            true
        },
        |cone| Ok(cone.per_unit_base),
    )
}
