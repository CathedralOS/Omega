// We relax x86-64 conditional branches from 6-byte near forms (`0f 8x disp32`)
// to 2-byte short forms (`7x disp8`) using the exact byte templates issued by
// `control_encoding` and indexed in `EncodedControlIndex`. Each sweep scans
// every conditional branch, checks whether its prospective `rel8` displacement
// fits in `i8` after accounting for its own 4-byte shrink, commits every
// eligible branch in a single batch, and reflows only the functions that
// changed so block offsets and all jump/conditional displacements stay dense
// and consistent. We repeat until a sweep commits nothing, verifying on every
// iteration that total function bytes dropped by exactly `4 * commits`.
//
// We intentionally scope this module to x86-64 conditional branch shortening
// and layout reflow. Unconditional fallthrough jump elision lives in
// `x86_fallthrough.rs`, relay-block jump threading lives in `jump_threading.rs`,
// and AArch64 conditional widening lives in the AArch64 layout path.
//
// Independent replay and transition validation live in
// `encoding_admission::layout::relaxation`; unit tests covering relaxation
// sweeps, reflow, jump threading, and fallthrough elision live in `tests.rs`.

#[cfg(test)]
use machine_code::layout::relaxation_policy::ensure_x86_target;
use machine_code::layout::relaxation_policy::{
    OptimizedX86BranchRelaxationError, X86BranchFormError, X86BranchRelaxationWorkAxis,
    validate_roots,
};
use machine_code::layout::{X86BranchRelaxationAudit, X86BranchRelaxationRecord};
use std::sync::Arc;

use machine_code::layout::evidence::relaxation_identity::{
    RevisionRoots, artifact_identity, revision_identity,
};
pub use machine_code::layout::evidence::{
    X86BranchRelaxationAction, X86BranchRelaxationAttempt, X86BranchRelaxationAttemptOutcome,
    X86BranchRelaxationPolicy, X86BranchRelaxationRevisionIdentity,
};
use machine_code::{
    EncodedControlIndex, ResolvedBranchEvidence, ResolvedConditionalBranchEvidence,
    ResolvedConditionalBranchPredicate, ResolvedMachineLayout, ResolvedSelectedFormRow,
    ResolvedSelectedFunctionLayout,
};
use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};
use register_model::ValidatedPhysicalRegisterModel;
use selected_instructions::{MachineAlternativeFamily, SelectedBlockId, SelectedInstructionId};

const SHORT_WIDTH: usize = 2;
const NEAR_WIDTH: usize = 6;
const SHORT_FORM_SAVED_BYTES: u64 = (NEAR_WIDTH - SHORT_WIDTH) as u64;

macro_rules! charge_axis {
    ($usage:ident, $budget:ident, $axis:ident, $variant:ident) => {
        charge(
            &mut $usage.$axis,
            $budget.$axis(),
            X86BranchRelaxationWorkAxis::$variant,
        )?
    };
}

#[derive(Default)]
struct SweepHistory {
    attempts: Vec<X86BranchRelaxationAttempt>, // Recorded branch inspection outcomes.
    actions: Vec<X86BranchRelaxationAction>,   // Recorded near-to-short branch rewrites.
}

struct SweptBranch {
    function_index: usize,    // Index of the function containing the branch.
    block_index: usize,       // Index of the block containing the branch.
    instruction_index: usize, // Index of the branch row within its block.
    displacement: i64,        // Prospective short-form displacement measured before batch reflow.
}

pub(crate) fn stage_optimized_x86_branch_relaxation_owned(
    physical: &ValidatedPhysicalRegisterModel,
    mut source: Arc<ResolvedMachineLayout>,
    controls: &[EncodedControlIndex],
    budget: OptimizationWorkBudget,
) -> Result<X86BranchRelaxationRecord, OptimizedX86BranchRelaxationError> {
    validate_roots(&source, physical)?;
    let roots = RevisionRoots {
        target: source.target(),
    };
    let layout_mut = Arc::make_mut(&mut source);
    let usage = relax_branches(roots, &mut layout_mut.functions, controls, budget, None)?;
    let machine = layout_mut.machine().clone();
    let pre_layout = layout_mut.pre_layout().clone();
    let target = layout_mut.target();
    let policy = X86BranchRelaxationPolicy::X86RelaxConditionalBranchesToRel8;
    Ok(X86BranchRelaxationRecord {
        machine,
        pre_layout,
        target,
        policy,
        budget,
        usage,
        audit: None,
        layout: source,
    })
}

pub(crate) fn stage_optimized_x86_branch_relaxation(
    physical: &ValidatedPhysicalRegisterModel,
    source: &ResolvedMachineLayout,
    controls: &[EncodedControlIndex],
    budget: OptimizationWorkBudget,
    audit_requested: bool,
) -> Result<X86BranchRelaxationRecord, OptimizedX86BranchRelaxationError> {
    validate_roots(source, physical)?;
    let roots = RevisionRoots {
        target: source.target(),
    };
    let mut history = audit_requested.then(SweepHistory::default);
    let mut functions = source.functions().to_vec();
    let usage = relax_branches(roots, &mut functions, controls, budget, history.as_mut())?;
    let policy = X86BranchRelaxationPolicy::X86RelaxConditionalBranchesToRel8;
    let audit = history.map(|history| {
        let output_revision = revision_identity(roots, &functions);
        let identity = artifact_identity(
            roots,
            policy,
            budget,
            usage,
            output_revision,
            &history.attempts,
            &history.actions,
            &functions,
        );
        std::sync::Arc::new(X86BranchRelaxationAudit {
            output_revision,
            identity,
            attempts: history.attempts,
            actions: history.actions,
        })
    });
    Ok(X86BranchRelaxationRecord {
        machine: source.machine().clone(),
        pre_layout: source.pre_layout().clone(),
        target: source.target(),
        policy,
        budget,
        usage,
        audit,
        layout: Arc::new(ResolvedMachineLayout {
            machine: source.machine().clone(),
            selected: source.selected.clone(),
            pre_layout: source.pre_layout().clone(),
            target: source.target(),
            policy: source.policy,
            functions,
        }),
    })
}

fn conditional_evidence(
    row: &ResolvedSelectedFormRow,
) -> Result<&ResolvedConditionalBranchEvidence, OptimizedX86BranchRelaxationError> {
    row.branch
        .as_deref()
        .and_then(ResolvedBranchEvidence::as_conditional)
        .ok_or(OptimizedX86BranchRelaxationError::MalformedBranch(
            row.instruction,
        ))
}

fn malformed(instruction: SelectedInstructionId) -> OptimizedX86BranchRelaxationError {
    OptimizedX86BranchRelaxationError::MalformedBranch(instruction)
}

#[derive(Clone, Copy)]
enum BlockOffsets<'a> {
    Direct(&'a [machine_code::ResolvedSelectedBlockLayout]), // Used when blocks are already sorted by `SelectedBlockId`, avoiding a scratch sort.
    Sorted(&'a [(SelectedBlockId, u64)]), // Scratch `(id, offset)` table sorted by `SelectedBlockId` for permuted layouts.
}

impl BlockOffsets<'_> {
    fn lookup(self, target: SelectedBlockId) -> Result<u64, OptimizedX86BranchRelaxationError> {
        match self {
            Self::Direct(blocks) => lookup_sorted_block_offset(blocks, target),
            Self::Sorted(offsets) => lookup_block_offset(offsets, target),
        }
    }
}

#[cfg(test)]
fn inspect_production_branch(
    function: &ResolvedSelectedFunctionLayout,
    block_index: usize,
    instruction_index: usize,
    controls: &EncodedControlIndex,
) -> Result<(X86BranchRelaxationAttemptOutcome, Option<i64>), OptimizedX86BranchRelaxationError> {
    let mut block_offsets = Vec::new();
    let offsets = if function.blocks.is_sorted_by_key(|block| block.block) {
        BlockOffsets::Direct(&function.blocks)
    } else {
        collect_block_offsets(function, &mut block_offsets);
        BlockOffsets::Sorted(&block_offsets)
    };
    inspect_production_branch_with_offsets(
        function,
        offsets,
        block_index,
        instruction_index,
        controls,
    )
}

fn inspect_production_branch_with_offsets(
    function: &ResolvedSelectedFunctionLayout,
    block_offsets: BlockOffsets<'_>,
    block_index: usize,
    instruction_index: usize,
    controls: &EncodedControlIndex,
) -> Result<(X86BranchRelaxationAttemptOutcome, Option<i64>), OptimizedX86BranchRelaxationError> {
    let row = &function.blocks[block_index].instructions[instruction_index];
    let branch = conditional_evidence(row)?;
    let near = near_width(row.bytes.len()).ok_or_else(|| malformed(row.instruction))?;
    let family = match branch.predicate {
        ResolvedConditionalBranchPredicate::NonZeroV1 => {
            MachineAlternativeFamily::ConditionalBranchNonZero
        }
        ResolvedConditionalBranchPredicate::ZeroV1 => {
            MachineAlternativeFamily::ConditionalBranchZero
        }
        ResolvedConditionalBranchPredicate::U64LessThanV1 => {
            MachineAlternativeFamily::ConditionalBranchU64LessThan
        }
        ResolvedConditionalBranchPredicate::I64LessThanV1 => {
            MachineAlternativeFamily::ConditionalBranchI64LessThan
        }
        ResolvedConditionalBranchPredicate::U64GreaterOrEqualV1 => {
            MachineAlternativeFamily::ConditionalBranchU64GreaterOrEqual
        }
        ResolvedConditionalBranchPredicate::I64GreaterOrEqualV1 => {
            MachineAlternativeFamily::ConditionalBranchI64GreaterOrEqual
        }
        ResolvedConditionalBranchPredicate::U64LessOrEqualV1 => {
            MachineAlternativeFamily::ConditionalBranchU64LessOrEqual
        }
        ResolvedConditionalBranchPredicate::U64GreaterThanV1 => {
            MachineAlternativeFamily::ConditionalBranchU64GreaterThan
        }
        ResolvedConditionalBranchPredicate::BranchIfNonZeroI64V1
        | ResolvedConditionalBranchPredicate::BranchIfZeroI64V1 => {
            return Err(OptimizedX86BranchRelaxationError::X86_64(
                X86BranchFormError::AlternativeMismatch,
            ));
        }
    };
    let invalid = OptimizedX86BranchRelaxationError::X86_64;
    let template = controls
        .get(row.instruction)
        .and_then(|forms| forms.matching(row.alternative, row.bytes.len()))
        .filter(|form| form.alternative.family == family)
        .ok_or_else(|| invalid(X86BranchFormError::AlternativeMismatch))?;
    let (field, prefix, disp_width) = if near {
        (machine_code::BranchDisplacementField::Relative32, 2, 4)
    } else {
        (machine_code::BranchDisplacementField::Relative8, 1, 1)
    };
    if (near && i32::try_from(branch.byte_displacement).is_err())
        || (!near && i8::try_from(branch.byte_displacement).is_err())
    {
        return Err(invalid(if near {
            X86BranchFormError::BranchDisplacementOutsideI32
        } else {
            X86BranchFormError::BranchDisplacementOutsideI8
        }));
    }
    if template.field != field
        || template.field_offset as usize != prefix
        || template.reference_offset as usize != row.bytes.len()
        || template.bytes[prefix..].iter().any(|byte| *byte != 0)
        || row.bytes[..prefix] != template.bytes[..prefix]
    {
        return Err(invalid(X86BranchFormError::MalformedEncoding));
    }
    if row.bytes[prefix..] != branch.byte_displacement.to_le_bytes()[..disp_width] {
        return Err(invalid(X86BranchFormError::EncodedFormMismatch));
    }
    if template.footprint.encoded != *branch.decoded_effects
        || template.footprint.register_reads.as_slice() != branch.decoded_register_reads.as_ref()
    {
        return Err(OptimizedX86BranchRelaxationError::BranchEffectsMismatch(
            row.instruction,
        ));
    }
    if !near {
        return Ok((X86BranchRelaxationAttemptOutcome::AlreadyShort, None));
    }
    let displacement = prospective_short_displacement(block_offsets, row, branch.when_taken_block)?;
    if i8::try_from(displacement).is_ok() {
        Ok((
            X86BranchRelaxationAttemptOutcome::SelectedForRelaxation,
            Some(displacement),
        ))
    } else {
        Ok((
            X86BranchRelaxationAttemptOutcome::NearDisplacementOutsideI8,
            None,
        ))
    }
}

// Shrinking this branch from 6 to 2 bytes shifts every later block 4 bytes
// closer while leaving earlier blocks where they are. Either way, x86-64
// measures `rel8` from the end of the 2-byte instruction (`row.offset + 2`).
fn prospective_short_displacement(
    block_offsets: BlockOffsets<'_>,
    row: &ResolvedSelectedFormRow,
    target: SelectedBlockId,
) -> Result<i64, OptimizedX86BranchRelaxationError> {
    let target_offset = block_offsets.lookup(target)?;
    let shifted_target = if target_offset > row.offset {
        target_offset
            .checked_sub(4)
            .ok_or(OptimizedX86BranchRelaxationError::OffsetOverflow)?
    } else {
        target_offset
    };
    checked_delta(shifted_target, advance(row.offset, SHORT_WIDTH)?)
}

fn collect_block_offsets(
    function: &ResolvedSelectedFunctionLayout,
    out: &mut Vec<(SelectedBlockId, u64)>,
) {
    out.clear();
    out.reserve(function.blocks.len());
    for block in &function.blocks {
        out.push((block.block, block.offset));
    }
    if !out.is_sorted_by_key(|row| row.0) {
        out.sort_unstable_by_key(|row| row.0);
    }
}

fn lookup_sorted_block_offset(
    blocks: &[machine_code::ResolvedSelectedBlockLayout],
    target: SelectedBlockId,
) -> Result<u64, OptimizedX86BranchRelaxationError> {
    if let Some(block) = blocks.get(target.0 as usize)
        && block.block == target
    {
        return Ok(block.offset);
    }
    blocks
        .binary_search_by_key(&target, |block| block.block)
        .map(|index| blocks[index].offset)
        .map_err(|_| OptimizedX86BranchRelaxationError::MissingTargetBlock(target))
}

fn lookup_block_offset(
    offsets: &[(SelectedBlockId, u64)],
    target: SelectedBlockId,
) -> Result<u64, OptimizedX86BranchRelaxationError> {
    if let Some(&(id, offset)) = offsets.get(target.0 as usize)
        && id == target
    {
        return Ok(offset);
    }
    offsets
        .binary_search_by_key(&target, |row| row.0)
        .map(|index| offsets[index].1)
        .map_err(|_| OptimizedX86BranchRelaxationError::MissingTargetBlock(target))
}

const fn near_width(bytes: usize) -> Option<bool> {
    match bytes {
        SHORT_WIDTH => Some(false),
        NEAR_WIDTH => Some(true),
        _ => None,
    }
}

fn scan_function_branches(
    function_index: usize,
    function: &ResolvedSelectedFunctionLayout,
    controls: &EncodedControlIndex,
    block_offsets: &mut Vec<(SelectedBlockId, u64)>,
) -> Result<(u64, Vec<SweptBranch>), OptimizedX86BranchRelaxationError> {
    let mut rule_evaluations = 0_u64;
    let mut swept = Vec::new();
    let mut blocks_sorted: Option<bool> = None;
    for (block_index, block) in function.blocks.iter().enumerate() {
        for (instruction_index, row) in block.instructions.iter().enumerate() {
            let Some(_branch) = row
                .branch
                .as_deref()
                .and_then(ResolvedBranchEvidence::as_conditional)
            else {
                continue;
            };
            let sorted = *blocks_sorted.get_or_insert_with(|| {
                let sorted = function.blocks.is_sorted_by_key(|entry| entry.block);
                if !sorted {
                    collect_block_offsets(function, block_offsets);
                }
                sorted
            });
            let offsets = if sorted {
                BlockOffsets::Direct(&function.blocks)
            } else {
                BlockOffsets::Sorted(block_offsets)
            };
            rule_evaluations = rule_evaluations.checked_add(1).ok_or(
                OptimizedX86BranchRelaxationError::BudgetExceeded(
                    X86BranchRelaxationWorkAxis::RuleEvaluations,
                ),
            )?;
            let (outcome, short_displacement) = inspect_production_branch_with_offsets(
                function,
                offsets,
                block_index,
                instruction_index,
                controls,
            )?;
            if outcome == X86BranchRelaxationAttemptOutcome::SelectedForRelaxation {
                let displacement = short_displacement.ok_or_else(|| malformed(row.instruction))?;
                swept.push(SweptBranch {
                    function_index,
                    block_index,
                    instruction_index,
                    displacement,
                });
            }
        }
    }
    Ok((rule_evaluations, swept))
}

fn relax_branches(
    roots: RevisionRoots,
    functions: &mut [ResolvedSelectedFunctionLayout],
    controls: &[EncodedControlIndex],
    budget: OptimizationWorkBudget,
    mut history: Option<&mut SweepHistory>,
) -> Result<OptimizationWorkUsage, OptimizedX86BranchRelaxationError> {
    if functions.len() != controls.len() {
        return Err(OptimizedX86BranchRelaxationError::ArtifactMismatch);
    }
    let mut usage = OptimizationWorkUsage::default();
    if history.is_none() {
        return relax_branches_fast(functions, controls, budget, &mut usage);
    }
    let mut block_offsets = Vec::new();
    let mut swept: Vec<SweptBranch> = Vec::new();
    loop {
        charge_axis!(usage, budget, iterations, Iterations);
        let iteration = usage.iterations;
        let mut audit = history
            .as_deref_mut()
            .map(|history| (history, revision_identity(roots, functions)));
        let previous_bytes = total_bytes(functions)?;
        swept.clear();
        for (function_index, function) in functions.iter().enumerate() {
            let mut blocks_sorted: Option<bool> = None;
            for (block_index, block) in function.blocks.iter().enumerate() {
                for (instruction_index, row) in block.instructions.iter().enumerate() {
                    let Some(branch) = row
                        .branch
                        .as_deref()
                        .and_then(ResolvedBranchEvidence::as_conditional)
                    else {
                        continue;
                    };
                    let sorted = *blocks_sorted.get_or_insert_with(|| {
                        let sorted = function.blocks.is_sorted_by_key(|entry| entry.block);
                        if !sorted {
                            collect_block_offsets(function, &mut block_offsets);
                        }
                        sorted
                    });
                    let offsets = if sorted {
                        BlockOffsets::Direct(&function.blocks)
                    } else {
                        BlockOffsets::Sorted(&block_offsets)
                    };
                    charge_axis!(usage, budget, rule_evaluations, RuleEvaluations);
                    let (outcome, short_displacement) = inspect_production_branch_with_offsets(
                        &functions[function_index],
                        offsets,
                        block_index,
                        instruction_index,
                        &controls[function_index],
                    )?;
                    if let Some((history, input)) = &mut audit {
                        history.attempts.push(X86BranchRelaxationAttempt {
                            iteration,
                            input: *input,
                            instruction: row.instruction,
                            offset: row.offset,
                            byte_displacement: branch.byte_displacement,
                            encoded_bytes: u8::try_from(row.bytes.len())
                                .map_err(|_| OptimizedX86BranchRelaxationError::OffsetOverflow)?,
                            outcome,
                        });
                    }
                    if outcome == X86BranchRelaxationAttemptOutcome::SelectedForRelaxation {
                        charge_axis!(usage, budget, candidates, Candidates);
                        charge_axis!(usage, budget, validation_steps, ValidationSteps);
                        let displacement =
                            short_displacement.ok_or_else(|| malformed(row.instruction))?;
                        swept.push(SweptBranch {
                            function_index,
                            block_index,
                            instruction_index,
                            displacement,
                        });
                    }
                }
            }
        }
        if swept.is_empty() {
            break;
        }
        let mut old_rows = if audit.is_some() {
            Vec::with_capacity(swept.len())
        } else {
            Vec::new()
        };
        for branch in &swept {
            charge_axis!(usage, budget, commits, Commits);
            let row = &mut functions[branch.function_index].blocks[branch.block_index].instructions
                [branch.instruction_index];
            if audit.is_some() {
                old_rows.push(row.clone());
            }
            commit_short_form(row, branch.displacement, &controls[branch.function_index])?;
        }
        let mut last_reflowed = None;
        for branch in &swept {
            if last_reflowed != Some(branch.function_index) {
                reflow_production_function(
                    &mut functions[branch.function_index],
                    &controls[branch.function_index],
                    &mut block_offsets,
                )?;
                last_reflowed = Some(branch.function_index);
            }
        }
        let expected_saving = u64::try_from(swept.len())
            .ok()
            .and_then(|count| count.checked_mul(SHORT_FORM_SAVED_BYTES))
            .ok_or(OptimizedX86BranchRelaxationError::OffsetOverflow)?;
        let current_bytes = total_bytes(functions)?;
        if previous_bytes.checked_sub(current_bytes) != Some(expected_saving) {
            return Err(OptimizedX86BranchRelaxationError::NonDecreasingByteMeasure);
        }
        if let Some((history, input)) = audit {
            let output = revision_identity(roots, functions);
            for (branch, old) in swept.iter().zip(old_rows) {
                history.actions.push(relaxation_action(
                    functions, branch, old, iteration, input, output,
                )?);
            }
        }
    }
    Ok(usage)
}

#[derive(Debug, Default, Clone)]
pub(crate) struct RelaxationFunctionStats {
    pub cond_branch_count: u64,
    pub per_iter_commits: Vec<u64>,
}

/// Relax one function to fixed point in isolation, returning exact per-iteration
/// commit counts so `finalize_relaxation_budget` reproduces whole-program
/// `relax_branches_fast` work usage and budget enforcement identically.
pub(crate) fn relax_one_function(
    function: &mut ResolvedSelectedFunctionLayout,
    controls: &EncodedControlIndex,
    budget: OptimizationWorkBudget,
    block_offsets: &mut Vec<(SelectedBlockId, u64)>,
) -> Result<RelaxationFunctionStats, OptimizedX86BranchRelaxationError> {
    let mut stats = RelaxationFunctionStats::default();
    let mut previous_bytes = function.byte_count;
    let mut iteration = 0u64;
    loop {
        iteration =
            iteration
                .checked_add(1)
                .ok_or(OptimizedX86BranchRelaxationError::BudgetExceeded(
                    X86BranchRelaxationWorkAxis::Iterations,
                ))?;
        if iteration > budget.iterations() {
            return Err(OptimizedX86BranchRelaxationError::BudgetExceeded(
                X86BranchRelaxationWorkAxis::Iterations,
            ));
        }
        let (rule_evals, swept) = scan_function_branches(0, function, controls, block_offsets)?;
        if iteration == 1 {
            stats.cond_branch_count = rule_evals;
        }
        if swept.is_empty() {
            break;
        }
        let count = u64::try_from(swept.len())
            .map_err(|_| OptimizedX86BranchRelaxationError::OffsetOverflow)?;
        for branch in &swept {
            let row =
                &mut function.blocks[branch.block_index].instructions[branch.instruction_index];
            commit_short_form(row, branch.displacement, controls)?;
        }
        reflow_production_function(function, controls, block_offsets)?;
        let expected_saving = count
            .checked_mul(SHORT_FORM_SAVED_BYTES)
            .ok_or(OptimizedX86BranchRelaxationError::OffsetOverflow)?;
        if previous_bytes.checked_sub(function.byte_count) != Some(expected_saving) {
            return Err(OptimizedX86BranchRelaxationError::NonDecreasingByteMeasure);
        }
        previous_bytes = function.byte_count;
        stats.per_iter_commits.push(count);
    }
    Ok(stats)
}

/// Aggregate per-function relaxation stats into exact whole-program
/// `OptimizationWorkUsage`, enforcing every work axis against `budget`.
pub(crate) fn finalize_relaxation_budget(
    stats: &[RelaxationFunctionStats],
    budget: OptimizationWorkBudget,
) -> Result<OptimizationWorkUsage, OptimizedX86BranchRelaxationError> {
    let mut usage = OptimizationWorkUsage::default();
    let max_commit_iters = stats
        .iter()
        .map(|entry| entry.per_iter_commits.len())
        .max()
        .unwrap_or(0);
    for iter_index in 0..=max_commit_iters {
        charge_axis!(usage, budget, iterations, Iterations);
        let mut total_swept = 0u64;
        for entry in stats {
            charge_count(
                &mut usage.rule_evaluations,
                entry.cond_branch_count,
                budget.rule_evaluations(),
                X86BranchRelaxationWorkAxis::RuleEvaluations,
            )?;
            if let Some(&count) = entry.per_iter_commits.get(iter_index)
                && count > 0
            {
                charge_count(
                    &mut usage.candidates,
                    count,
                    budget.candidates(),
                    X86BranchRelaxationWorkAxis::Candidates,
                )?;
                charge_count(
                    &mut usage.validation_steps,
                    count,
                    budget.validation_steps(),
                    X86BranchRelaxationWorkAxis::ValidationSteps,
                )?;
                total_swept = total_swept
                    .checked_add(count)
                    .ok_or(OptimizedX86BranchRelaxationError::OffsetOverflow)?;
            }
        }
        if total_swept == 0 {
            break;
        }
        charge_count(
            &mut usage.commits,
            total_swept,
            budget.commits(),
            X86BranchRelaxationWorkAxis::Commits,
        )?;
    }
    Ok(usage)
}

fn relax_branches_fast(
    functions: &mut [ResolvedSelectedFunctionLayout],
    controls: &[EncodedControlIndex],
    budget: OptimizationWorkBudget,
    usage: &mut OptimizationWorkUsage,
) -> Result<OptimizationWorkUsage, OptimizedX86BranchRelaxationError> {
    let mut cond_branch_counts = vec![0_u64; functions.len()];
    let mut active_functions = vec![true; functions.len()];
    let mut block_offsets = Vec::new();
    let mut previous_bytes = total_bytes(functions)?;
    loop {
        charge_axis!(usage, budget, iterations, Iterations);
        let iteration = usage.iterations;
        let scan_results = {
            let mut results = Vec::with_capacity(functions.len());
            for (function_index, function) in functions.iter().enumerate() {
                if !active_functions[function_index] {
                    results.push((cond_branch_counts[function_index], Vec::new()));
                    continue;
                }
                results.push(scan_function_branches(
                    function_index,
                    function,
                    &controls[function_index],
                    &mut block_offsets,
                )?);
            }
            results
        };
        let mut total_swept = 0_u64;
        for (function_index, (rule_evals, fn_swept)) in scan_results.iter().enumerate() {
            if iteration == 1 {
                cond_branch_counts[function_index] = *rule_evals;
            }
            charge_count(
                &mut usage.rule_evaluations,
                *rule_evals,
                budget.rule_evaluations(),
                X86BranchRelaxationWorkAxis::RuleEvaluations,
            )?;
            let count = u64::try_from(fn_swept.len())
                .map_err(|_| OptimizedX86BranchRelaxationError::OffsetOverflow)?;
            if count > 0 {
                charge_count(
                    &mut usage.candidates,
                    count,
                    budget.candidates(),
                    X86BranchRelaxationWorkAxis::Candidates,
                )?;
                charge_count(
                    &mut usage.validation_steps,
                    count,
                    budget.validation_steps(),
                    X86BranchRelaxationWorkAxis::ValidationSteps,
                )?;
                total_swept = total_swept
                    .checked_add(count)
                    .ok_or(OptimizedX86BranchRelaxationError::OffsetOverflow)?;
                active_functions[function_index] = true;
            } else {
                active_functions[function_index] = false;
            }
        }
        if total_swept == 0 {
            break;
        }
        charge_count(
            &mut usage.commits,
            total_swept,
            budget.commits(),
            X86BranchRelaxationWorkAxis::Commits,
        )?;
        {
            for (function_index, (_, fn_swept)) in scan_results.into_iter().enumerate() {
                if fn_swept.is_empty() {
                    continue;
                }
                let function = &mut functions[function_index];
                let fn_controls = &controls[function_index];
                for branch in &fn_swept {
                    let row = &mut function.blocks[branch.block_index].instructions
                        [branch.instruction_index];
                    commit_short_form(row, branch.displacement, fn_controls)?;
                }
                reflow_production_function(function, fn_controls, &mut block_offsets)?;
            }
        }
        let expected_saving = total_swept
            .checked_mul(SHORT_FORM_SAVED_BYTES)
            .ok_or(OptimizedX86BranchRelaxationError::OffsetOverflow)?;
        let current_bytes = total_bytes(functions)?;
        if previous_bytes.checked_sub(current_bytes) != Some(expected_saving) {
            return Err(OptimizedX86BranchRelaxationError::NonDecreasingByteMeasure);
        }
        previous_bytes = current_bytes;
    }
    Ok(*usage)
}

fn commit_short_form(
    row: &mut ResolvedSelectedFormRow,
    displacement: i64,
    controls: &EncodedControlIndex,
) -> Result<(), OptimizedX86BranchRelaxationError> {
    let evidence = conditional_evidence(row)?;
    let template = controls
        .get(row.instruction)
        .and_then(|forms| forms.shortened.as_ref())
        .filter(|form| {
            form.alternative.family == row.alternative.family
                && form.bytes.len() == SHORT_WIDTH
                && form.field == machine_code::BranchDisplacementField::Relative8
                && form.field_offset == 1
                && form.reference_offset == SHORT_WIDTH as u32
        })
        .ok_or_else(|| malformed(row.instruction))?;
    if template.footprint.encoded != *evidence.decoded_effects
        || template.footprint.register_reads.as_slice() != evidence.decoded_register_reads.as_ref()
    {
        return Err(OptimizedX86BranchRelaxationError::BranchEffectsMismatch(
            row.instruction,
        ));
    }
    // `template.patch` expects the delta from `row.offset` and subtracts
    // `template.reference_offset` (`SHORT_WIDTH`), while `displacement` was
    // measured from the end of the 2-byte instruction.
    let displacement = displacement
        .checked_add(SHORT_WIDTH as i64)
        .ok_or(OptimizedX86BranchRelaxationError::OffsetOverflow)?;
    row.alternative = template.alternative;
    row.bytes = template
        .patch(displacement)
        .map_err(|_| malformed(row.instruction))?
        .into();
    Ok(())
}

fn relaxation_action(
    functions: &[ResolvedSelectedFunctionLayout],
    branch: &SweptBranch,
    old: ResolvedSelectedFormRow,
    iteration: u64,
    input: X86BranchRelaxationRevisionIdentity,
    output: X86BranchRelaxationRevisionIdentity,
) -> Result<X86BranchRelaxationAction, OptimizedX86BranchRelaxationError> {
    let new = &functions[branch.function_index].blocks[branch.block_index].instructions
        [branch.instruction_index];
    let old_displacement = conditional_evidence(&old)?.byte_displacement;
    let new_displacement = conditional_evidence(new)?.byte_displacement;
    Ok(X86BranchRelaxationAction {
        iteration,
        input,
        output,
        instruction: old.instruction,
        old_offset: old.offset,
        new_offset: new.offset,
        old_displacement,
        new_displacement,
        old_bytes: old.bytes.to_vec(),
        new_bytes: new.bytes.to_vec(),
    })
}

#[cfg(test)]
pub(super) fn reflow_production_functions(
    functions: &mut [ResolvedSelectedFunctionLayout],
    controls: &[EncodedControlIndex],
) -> Result<(), OptimizedX86BranchRelaxationError> {
    if functions.len() != controls.len() {
        return Err(OptimizedX86BranchRelaxationError::ArtifactMismatch);
    }
    let mut offsets = Vec::new();
    for (function, controls) in functions.iter_mut().zip(controls) {
        reflow_production_function(function, controls, &mut offsets)?;
    }
    Ok(())
}

pub(super) fn reflow_production_function(
    function: &mut ResolvedSelectedFunctionLayout,
    controls: &EncodedControlIndex,
    offsets: &mut Vec<(SelectedBlockId, u64)>,
) -> Result<(), OptimizedX86BranchRelaxationError> {
    enum BranchTargets {
        Jump(SelectedBlockId),
        Conditional {
            taken: SelectedBlockId,
            fallthrough: SelectedBlockId,
        },
    }

    let blocks_sorted = assign_dense_offsets(function, offsets)?;
    for block_index in 0..function.blocks.len() {
        for row_index in 0..function.blocks[block_index].instructions.len() {
            let targets = {
                let row = &function.blocks[block_index].instructions[row_index];
                let Some(branch) = row.branch.as_deref() else {
                    continue;
                };
                match branch {
                    ResolvedBranchEvidence::Jump(jump) => BranchTargets::Jump(jump.target_block),
                    ResolvedBranchEvidence::Conditional(branch) => BranchTargets::Conditional {
                        taken: branch.when_taken_block,
                        fallthrough: branch.when_fallthrough_block,
                    },
                }
            };
            let block_offsets = if blocks_sorted {
                BlockOffsets::Direct(&function.blocks)
            } else {
                BlockOffsets::Sorted(offsets)
            };
            match targets {
                BranchTargets::Jump(target_block) => {
                    let target = block_offsets.lookup(target_block)?;
                    let row = &mut function.blocks[block_index].instructions[row_index];
                    let Some(ResolvedBranchEvidence::Jump(jump)) =
                        row.branch.as_mut().map(std::sync::Arc::make_mut)
                    else {
                        return Err(malformed(row.instruction));
                    };
                    let end = advance(row.offset, row.bytes.len())?;
                    let displacement = checked_delta(target, end)?;
                    if row.bytes.is_empty() {
                        if displacement != 0 {
                            return Err(
                                OptimizedX86BranchRelaxationError::BranchFallthroughMismatch(
                                    row.instruction,
                                ),
                            );
                        }
                        jump.target_offset = target;
                        jump.byte_displacement = 0;
                        continue;
                    }
                    let template = controls
                        .get(row.instruction)
                        .and_then(|forms| forms.matching(row.alternative, row.bytes.len()))
                        .ok_or_else(|| malformed(row.instruction))?;
                    if row.bytes.len() != 5 || template.footprint.encoded != *jump.decoded_effects {
                        return Err(malformed(row.instruction));
                    }
                    jump.target_offset = target;
                    jump.byte_displacement = displacement;
                    row.bytes = template
                        .patch(checked_delta(target, row.offset)?)
                        .map_err(|_| malformed(row.instruction))?
                        .into();
                }
                BranchTargets::Conditional { taken, fallthrough } => {
                    let taken_offset = block_offsets.lookup(taken)?;
                    let fallthrough_offset = block_offsets.lookup(fallthrough)?;
                    let row = &mut function.blocks[block_index].instructions[row_index];
                    let Some(ResolvedBranchEvidence::Conditional(branch)) =
                        row.branch.as_mut().map(std::sync::Arc::make_mut)
                    else {
                        return Err(malformed(row.instruction));
                    };
                    rewrite_branch_offsets(
                        branch,
                        row.offset,
                        row.bytes.len(),
                        taken_offset,
                        fallthrough_offset,
                        row.instruction,
                    )?;
                    let template = controls
                        .get(row.instruction)
                        .and_then(|forms| forms.matching(row.alternative, row.bytes.len()))
                        .ok_or_else(|| malformed(row.instruction))?;
                    if template.footprint.encoded != *branch.decoded_effects {
                        return Err(OptimizedX86BranchRelaxationError::BranchEffectsMismatch(
                            row.instruction,
                        ));
                    }
                    row.bytes = template
                        .patch(checked_delta(branch.when_taken_offset, row.offset)?)
                        .map_err(|_| malformed(row.instruction))?
                        .into();
                }
            }
        }
    }
    Ok(())
}

fn assign_dense_offsets(
    function: &mut ResolvedSelectedFunctionLayout,
    offsets: &mut Vec<(SelectedBlockId, u64)>,
) -> Result<bool, OptimizedX86BranchRelaxationError> {
    let mut offset = 0_u64;
    let mut blocks_sorted = true;
    let mut prev_block: Option<SelectedBlockId> = None;
    for block in &mut function.blocks {
        if let Some(prev) = prev_block
            && block.block < prev
        {
            blocks_sorted = false;
        }
        prev_block = Some(block.block);
        block.offset = offset;
        let start = offset;
        for row in &mut block.instructions {
            row.offset = offset;
            offset = advance(offset, row.bytes.len())?;
        }
        block.byte_count = offset - start;
    }
    function.byte_count = offset;
    if !blocks_sorted {
        offsets.clear();
        offsets.reserve(function.blocks.len());
        for block in &function.blocks {
            offsets.push((block.block, block.offset));
        }
        offsets.sort_unstable_by_key(|row| row.0);
    }
    Ok(blocks_sorted)
}

fn rewrite_branch_offsets(
    branch: &mut ResolvedConditionalBranchEvidence,
    instruction_offset: u64,
    instruction_size: usize,
    taken: u64,
    fallthrough: u64,
    instruction: SelectedInstructionId,
) -> Result<(), OptimizedX86BranchRelaxationError> {
    let end = advance(instruction_offset, instruction_size)?;
    if fallthrough != end {
        return Err(OptimizedX86BranchRelaxationError::BranchFallthroughMismatch(instruction));
    }
    branch.when_taken_offset = taken;
    branch.when_fallthrough_offset = fallthrough;
    branch.byte_displacement = checked_delta(taken, end)?;
    Ok(())
}

fn total_bytes(
    functions: &[ResolvedSelectedFunctionLayout],
) -> Result<u64, OptimizedX86BranchRelaxationError> {
    functions.iter().try_fold(0_u64, |total, function| {
        total
            .checked_add(function.byte_count)
            .ok_or(OptimizedX86BranchRelaxationError::OffsetOverflow)
    })
}

pub(super) fn charge(
    usage: &mut u64,
    limit: u64,
    axis: X86BranchRelaxationWorkAxis,
) -> Result<(), OptimizedX86BranchRelaxationError> {
    charge_count(usage, 1, limit, axis)
}

pub(super) fn charge_count(
    usage: &mut u64,
    amount: u64,
    limit: u64,
    axis: X86BranchRelaxationWorkAxis,
) -> Result<(), OptimizedX86BranchRelaxationError> {
    *usage = usage
        .checked_add(amount)
        .ok_or(OptimizedX86BranchRelaxationError::BudgetExceeded(axis))?;
    if *usage > limit {
        return Err(OptimizedX86BranchRelaxationError::BudgetExceeded(axis));
    }
    Ok(())
}

fn checked_delta(target: u64, base: u64) -> Result<i64, OptimizedX86BranchRelaxationError> {
    i64::try_from(i128::from(target) - i128::from(base))
        .map_err(|_| OptimizedX86BranchRelaxationError::OffsetOverflow)
}

fn advance(offset: u64, bytes: usize) -> Result<u64, OptimizedX86BranchRelaxationError> {
    let width =
        u64::try_from(bytes).map_err(|_| OptimizedX86BranchRelaxationError::OffsetOverflow)?;
    offset
        .checked_add(width)
        .ok_or(OptimizedX86BranchRelaxationError::OffsetOverflow)
}

#[cfg(test)]
mod tests;
