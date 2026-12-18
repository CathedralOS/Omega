// We elide trailing x86-64 unconditional jumps targeting the immediately
// following block, clearing their bytes while preserving their control-edge evidence.
use machine_code::layout::relaxation_policy::{
    OptimizedX86BranchRelaxationError as Error, X86BranchRelaxationWorkAxis as Axis,
};
use machine_code::{EncodedControlIndex, ResolvedBranchEvidence, ResolvedSelectedFunctionLayout};
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};

pub(super) fn elide(
    functions: &mut [ResolvedSelectedFunctionLayout],
    controls: &[EncodedControlIndex],
    budget: OptimizationWorkBudget,
) -> Result<OptimizationWorkUsage, Error> {
    if functions.len() != controls.len() {
        return Err(Error::ArtifactMismatch);
    }
    let mut usage = OptimizationWorkUsage {
        iterations: 1,
        ..Default::default()
    };
    for (function, controls) in functions.iter_mut().zip(controls) {
        let previous = usage.commits;
        for i in 1..function.blocks.len() {
            usage.rule_evaluations += 1;
            if usage.rule_evaluations > budget.rule_evaluations() {
                return Err(Error::BudgetExceeded(Axis::RuleEvaluations));
            }
            let next = function.blocks[i].block;
            let Some(row) = function.blocks[i - 1].instructions.last_mut() else {
                continue;
            };
            let Some(ResolvedBranchEvidence::Jump(jump)) = row.branch.as_deref() else {
                continue;
            };
            if row.bytes.is_empty() || jump.target_block != next {
                continue;
            }
            usage.candidates += 1;
            if usage.candidates > budget.candidates() {
                return Err(Error::BudgetExceeded(Axis::Candidates));
            }
            let form = controls
                .get(row.instruction)
                .and_then(|forms| forms.matching(row.alternative, row.bytes.len()))
                .ok_or(Error::MalformedBranch(row.instruction))?;
            // In dense layout a jump to the immediately following block must
            // have zero displacement from its own end; anything else signals
            // stale offsets before elision.
            if jump.byte_displacement != 0
                || form.footprint.encoded != jump.decoded_effects
                || form.read_target(&row.bytes, row.offset, target::Architecture::X86_64)
                    != Some(jump.target_offset)
            {
                return Err(Error::MalformedBranch(row.instruction));
            }
            usage.commits += 1;
            if usage.commits > budget.commits() {
                return Err(Error::BudgetExceeded(Axis::Commits));
            }
            row.bytes.clear();
        }
        if usage.commits != previous {
            super::x86_branch_relaxation::reflow_production_functions(
                std::slice::from_mut(function),
                std::slice::from_ref(controls),
            )?;
        }
    }
    Ok(usage)
}
