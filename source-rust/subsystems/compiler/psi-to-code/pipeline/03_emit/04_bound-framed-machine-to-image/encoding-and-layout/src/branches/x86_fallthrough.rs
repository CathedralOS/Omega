// We elide trailing x86-64 unconditional jumps targeting the immediately
// following block, clearing their bytes while preserving their control-edge evidence.
use crate::x86_branch_relaxation::{charge, charge_count, reflow_production_function};
use machine_code::layout::relaxation_policy::{
    OptimizedX86BranchRelaxationError as Error, X86BranchRelaxationWorkAxis as Axis,
};
use machine_code::{EncodedControlIndex, ResolvedBranchEvidence, ResolvedSelectedFunctionLayout};
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use selected_instructions::SelectedBlockId;

fn elide_one_function(
    function: &mut ResolvedSelectedFunctionLayout,
    controls: &EncodedControlIndex,
    budget: OptimizationWorkBudget,
    offsets: &mut Vec<(SelectedBlockId, u64)>,
) -> Result<OptimizationWorkUsage, Error> {
    let mut usage = OptimizationWorkUsage::default();
    for i in 1..function.blocks.len() {
        charge(
            &mut usage.rule_evaluations,
            budget.rule_evaluations(),
            Axis::RuleEvaluations,
        )?;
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
        charge(&mut usage.candidates, budget.candidates(), Axis::Candidates)?;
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
        charge(&mut usage.commits, budget.commits(), Axis::Commits)?;
        row.bytes.clear();
    }
    if usage.commits != 0 {
        reflow_production_function(function, controls, offsets)?;
    }
    Ok(usage)
}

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
    let per_function = if worker_budget::current_workers() > 1 && functions.len() >= 2 {
        use worker_budget::prelude::*;
        functions
            .par_iter_mut()
            .zip(controls.par_iter())
            .map_init(Vec::new, |offsets, (function, controls)| {
                elide_one_function(function, controls, budget, offsets)
            })
            .collect::<Result<Vec<_>, _>>()?
    } else {
        let mut offsets = Vec::new();
        functions
            .iter_mut()
            .zip(controls)
            .map(|(function, controls)| {
                elide_one_function(function, controls, budget, &mut offsets)
            })
            .collect::<Result<Vec<_>, _>>()?
    };
    for part in per_function {
        charge_count(
            &mut usage.rule_evaluations,
            part.rule_evaluations,
            budget.rule_evaluations(),
            Axis::RuleEvaluations,
        )?;
        charge_count(
            &mut usage.candidates,
            part.candidates,
            budget.candidates(),
            Axis::Candidates,
        )?;
        charge_count(
            &mut usage.commits,
            part.commits,
            budget.commits(),
            Axis::Commits,
        )?;
    }
    Ok(usage)
}
