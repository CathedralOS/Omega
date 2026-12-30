// We run post-allocation machine optimizations over each function's physical
// rows as soon as it is lowered, rewriting instructions onto ISA-declared
// `OptimizationSelected` forms when their extra defined or clobbered physical
// register units are proved dead.

use optimization_core::{
    Optimization, OptimizationExecutionPhase, OptimizationSelectionIdentity,
    OptimizationSelections, OptimizationWorkBudget, OptimizationWorkUsage,
};
use post_allocation_machine::{
    InstructionUnitEffects, MachineInstructions, MachineRowsBuilder, PostAllocationMachineFunction,
    PostAllocationMachineInstruction,
};
use register_model::{RegisterUnitId, RegisterUnitList};
#[cfg(test)]
use selected_instructions::FunctionMachineEffects;
use selected_instructions::{
    MachineAlternative, MachineAlternativeApplicability, MachineAlternativeKey, SelectedFunction,
    SelectedInstructionId, SelectedInstructionKind, terminator_successors,
};
use semantic_vocabulary::IntegerValue;
use target::Architecture;

/// The build's selected rules, resolved once before any function is lowered.
/// A rule reads and rewrites one function at a time, so each runs while that
/// function's machine effects are still in hand.
pub(crate) struct DeclaredFormRules {
    complete_selection: OptimizationSelectionIdentity,
    phase_selections: OptimizationSelectionIdentity,
    executors: Box<[RuleExecutor]>, // In selection order.
}

/// A freshly lowered instruction some selected rule may rewrite.
pub(crate) struct FormCandidate {
    pub(crate) block: usize,
    pub(crate) instruction: usize,
    pub(crate) alternatives: std::sync::Arc<[std::sync::Arc<MachineAlternative>]>,
}

/// What every selected rule did to one function, in selection order.
pub(crate) type FunctionRuleRun = (
    Vec<PostAllocationMachineRuleExecution>,
    OptimizationWorkUsage,
);

impl DeclaredFormRules {
    pub(crate) fn resolve(
        selections: &OptimizationSelections,
        architecture: Architecture,
    ) -> Result<Self, PostAllocationMachineOptimizationError> {
        let projection =
            selections.project_phase(OptimizationExecutionPhase::PostAllocationMachine);
        let executors = projection
            .selections()
            .as_slice()
            .iter()
            .copied()
            .map(|optimization| {
                let rule = executor(optimization)
                    .ok_or(PostAllocationMachineOptimizationError::NoExecutor { optimization })?;
                if architecture != rule.required_architecture {
                    return Err(PostAllocationMachineOptimizationError::TargetMismatch {
                        optimization,
                        required: rule.required_architecture,
                        actual: architecture,
                    });
                }
                Ok(rule)
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            complete_selection: projection.complete_selection(),
            phase_selections: projection.selections().identity(),
            executors,
        })
    }

    /// Return whether any selected rule may rewrite an instruction with `kind`.
    #[inline]
    pub(crate) fn admits(&self, kind: SelectedInstructionKind) -> bool {
        self.executors.iter().any(|rule| (rule.admits)(kind))
    }

    pub(crate) const fn complete_selection(&self) -> OptimizationSelectionIdentity {
        self.complete_selection
    }

    pub(crate) const fn phase_selections(&self) -> OptimizationSelectionIdentity {
        self.phase_selections
    }

    /// Apply every selected rule to one freshly lowered function using only the
    /// candidate instructions recorded during streaming lowering.
    pub(crate) fn run_with_candidates(
        &self,
        function_index: usize,
        selected: &SelectedFunction,
        rows: &mut MachineRowsBuilder,
        candidates: &[FormCandidate],
    ) -> Result<FunctionRuleRun, PostAllocationMachineOptimizationError> {
        let mut usage = OptimizationWorkUsage::default();
        if self.executors.is_empty() {
            return Ok((Vec::new(), usage));
        }
        if candidates.is_empty() {
            let executions = self
                .executors
                .iter()
                .map(|rule| PostAllocationMachineRuleExecution {
                    optimization: rule.optimization,
                    candidates: 0,
                    actions: Vec::new(),
                })
                .collect();
            return Ok((executions, usage));
        }
        let successors = function_successors(function_index, selected)?;
        let executions = self
            .executors
            .iter()
            .map(|rule| {
                rewrite_declared_forms_for_candidates(
                    rule.optimization,
                    function_index,
                    selected,
                    rows,
                    candidates,
                    &successors,
                    &mut usage,
                    rule.admits,
                )
            })
            .collect::<Result<_, _>>()?;
        Ok((executions, usage))
    }

    /// Join the per-function runs, in roster order, and hold their total work
    /// to the budget for the whole program.
    pub(crate) fn finish(
        &self,
        instruction_count: u64,
        runs: Vec<FunctionRuleRun>,
        budget: OptimizationWorkBudget,
    ) -> Result<PostAllocationMachineOptimizationRun, PostAllocationMachineOptimizationError> {
        let mut usage = OptimizationWorkUsage {
            iterations: 1,
            rule_evaluations: self.executors.len() as u64,
            ..OptimizationWorkUsage::default()
        };
        let mut executions: Vec<_> = self
            .executors
            .iter()
            .map(|rule| PostAllocationMachineRuleExecution {
                optimization: rule.optimization,
                candidates: 0,
                actions: Vec::new(),
            })
            .collect();
        for (function_executions, function_usage) in runs {
            usage.candidates = usage.candidates.saturating_add(function_usage.candidates);
            usage.validation_steps = usage
                .validation_steps
                .saturating_add(function_usage.validation_steps);
            usage.commits = usage.commits.saturating_add(function_usage.commits);
            for (total, execution) in executions.iter_mut().zip(function_executions) {
                total.candidates = total.candidates.saturating_add(execution.candidates);
                total.actions.extend(execution.actions);
            }
        }
        // Every budget axis is nonzero, so an iteration with no rule always fits.
        if !self.executors.is_empty() && !usage.within(budget.for_extent(instruction_count)) {
            return Err(PostAllocationMachineOptimizationError::BudgetExhausted {
                phase: OptimizationExecutionPhase::PostAllocationMachine,
            });
        }
        Ok(PostAllocationMachineOptimizationRun {
            complete_selection: self.complete_selection,
            phase_selections: self.phase_selections,
            executions,
            usage,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PostAllocationMachineOptimizationRun {
    complete_selection: OptimizationSelectionIdentity, // Identity of the complete build selection.
    phase_selections: OptimizationSelectionIdentity, // Identity of the executed post-allocation projection.
    executions: Vec<PostAllocationMachineRuleExecution>,
    usage: OptimizationWorkUsage,
}

impl PostAllocationMachineOptimizationRun {
    pub const fn phase(&self) -> OptimizationExecutionPhase {
        OptimizationExecutionPhase::PostAllocationMachine
    }

    copied_accessors! {
        complete_selection: OptimizationSelectionIdentity,
        phase_selections: OptimizationSelectionIdentity,
        usage: OptimizationWorkUsage,
    }

    pub fn executions(&self) -> &[PostAllocationMachineRuleExecution] {
        &self.executions
    }

    pub fn action_count(&self) -> usize {
        self.executions
            .iter()
            .map(|execution| execution.actions.len())
            .sum()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PostAllocationMachineRuleExecution {
    optimization: Optimization,
    candidates: u64,
    actions: Vec<PostAllocationMachineAction>,
}

impl PostAllocationMachineRuleExecution {
    copied_accessors! {
        optimization: Optimization,
        candidates: u64,
    }

    pub fn actions(&self) -> &[PostAllocationMachineAction] {
        &self.actions
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PostAllocationMachineAction {
    pub function: usize,
    pub block: usize,
    pub instruction: SelectedInstructionId,
    pub baseline: MachineAlternativeKey,
    pub selected: MachineAlternativeKey,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PostAllocationMachineOptimizationError {
    NoExecutor {
        optimization: Optimization,
    },
    TargetMismatch {
        optimization: Optimization,
        required: Architecture,
        actual: Architecture,
    },
    RosterMismatch {
        function: usize,
        block: usize,
    },
    MissingDeclaredForm {
        optimization: Optimization,
        function: usize,
        instruction: u32,
    },
    BudgetExhausted {
        phase: OptimizationExecutionPhase,
    },
    CountOverflow,
}

stage_error_display!(
    PostAllocationMachineOptimizationError,
    "post-allocation machine optimization failed"
);

/// Flat CSR successor block indices for one function (2 allocations instead of `block_count + 1`).
struct FunctionSuccessors {
    offsets: Vec<u32>,
    targets: Vec<u32>,
}

impl FunctionSuccessors {
    fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    fn get(&self, block: usize) -> Option<&[u32]> {
        let start = *self.offsets.get(block)? as usize;
        let end = *self.offsets.get(block + 1)? as usize;
        self.targets.get(start..end)
    }

    #[cfg(test)]
    fn from_slices(lists: &[&[usize]]) -> Self {
        let mut offsets = Vec::with_capacity(lists.len() + 1);
        let total: usize = lists.iter().map(|succs| succs.len()).sum();
        let mut targets = Vec::with_capacity(total);
        for succs in lists {
            offsets.push(targets.len() as u32);
            targets.extend(succs.iter().map(|&succ| succ as u32));
        }
        offsets.push(targets.len() as u32);
        Self { offsets, targets }
    }
}

struct RuleExecutor {
    optimization: Optimization,
    required_architecture: Architecture,
    admits: fn(SelectedInstructionKind) -> bool, // Instructions the rule may rewrite.
}

fn executor(optimization: Optimization) -> Option<RuleExecutor> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "post-allocation rule dispatcher over full 75+ variant Optimization catalog"
    )]
    match optimization {
        Optimization::X86SelectXorZeroI64Materialization => Some(RuleExecutor {
            optimization,
            required_architecture: Architecture::X86_64,
            admits: materializes_exact_zero,
        }),
        _ => None,
    }
}

fn materializes_exact_zero(kind: SelectedInstructionKind) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 595+ variant SelectedInstructionKind ISA catalog"
    )]
    match kind {
        SelectedInstructionKind::MaterializeI64 { value } => match value.into_integer_value() {
            IntegerValue::Signed(value) => value == 0,
            IntegerValue::Unsigned(value) => value == 0,
        },
        _ => false,
    }
}

fn function_successors(
    function_index: usize,
    function: &SelectedFunction,
) -> Result<FunctionSuccessors, PostAllocationMachineOptimizationError> {
    let mut offsets = Vec::with_capacity(function.blocks.len() + 1);
    let mut targets = Vec::with_capacity(function.blocks.len() * 2);
    for (block_index, block) in function.blocks.iter().enumerate() {
        offsets.push(targets.len() as u32);
        for successor in terminator_successors(&block.terminator) {
            let target = function.block_index(successor.block).ok_or(
                PostAllocationMachineOptimizationError::RosterMismatch {
                    function: function_index,
                    block: block_index,
                },
            )?;
            targets.push(target as u32);
        }
    }
    offsets.push(targets.len() as u32);
    Ok(FunctionSuccessors { offsets, targets })
}

fn rewrite_declared_forms_for_candidates(
    optimization: Optimization,
    function_index: usize,
    selected: &SelectedFunction,
    rows: &mut MachineRowsBuilder,
    candidate_rows: &[FormCandidate],
    successors: &FunctionSuccessors,
    usage: &mut OptimizationWorkUsage,
    admits: fn(SelectedInstructionKind) -> bool,
) -> Result<PostAllocationMachineRuleExecution, PostAllocationMachineOptimizationError> {
    let mut candidates = 0_u64;
    let mut actions = Vec::new();
    let block_count = rows.current_function().blocks.len();
    if selected.blocks.len() != block_count || successors.len() != block_count {
        return Err(PostAllocationMachineOptimizationError::RosterMismatch {
            function: function_index,
            block: 0,
        });
    }
    let mut table: Option<(Vec<RegisterUnitId>, UnitLivenessTable)> = None;
    let mut extra = Vec::new();
    for candidate in candidate_rows {
        let FormCandidate {
            block: block_index,
            instruction: index,
            ref alternatives,
        } = *candidate;
        let sel_block = &selected.blocks[block_index];
        let sel_instruction = if index < sel_block.instructions.len() {
            &sel_block.instructions[index]
        } else {
            selected_instructions::terminator_instruction(&sel_block.terminator)
        };
        if !admits(sel_instruction.kind) {
            continue;
        }
        let function = rows.current_function();
        let block_instruction_count = function.blocks.at(block_index).instructions.len();
        candidates = candidates.saturating_add(1);
        usage.candidates = usage.candidates.saturating_add(1);
        let form = declared_form(optimization, alternatives).ok_or(
            PostAllocationMachineOptimizationError::MissingDeclaredForm {
                optimization,
                function: function_index,
                instruction: sel_instruction.id.0,
            },
        )?;
        let instruction = function.blocks.at(block_index).instructions.at(index);
        if instruction.alternative.key == form.key {
            continue;
        }
        fill_extra_units(&instruction, form, &mut extra);
        let (live, scanned) = if extra.is_empty() {
            (false, (block_instruction_count - index - 1) as u64)
        } else {
            if table.as_ref().is_none_or(|(units, _)| *units != extra) {
                table = Some((
                    extra.clone(),
                    UnitLivenessTable::compute(function, successors, &extra),
                ));
            }
            table
                .as_ref()
                .map(|(_, table)| {
                    table.live_after(function, successors, block_index, index, &extra)
                })
                .expect("the table was built for these units above")
        };
        usage.validation_steps = usage.validation_steps.saturating_add(scanned);
        if live {
            continue;
        }
        let baseline_family = instruction.alternative.key.family;
        actions.push(PostAllocationMachineAction {
            function: function_index,
            block: block_index,
            instruction: instruction.instruction,
            baseline: instruction.alternative.key,
            selected: form.key,
        });
        let units = units_under_form(&instruction, form);
        rows.rewrite_form(block_index, index, form, units)
            .map_err(|_| PostAllocationMachineOptimizationError::CountOverflow)?;
        if !form.encoded.implicit_unit_uses.is_empty()
            || may_preserve_clobbers_family(baseline_family)
                != may_preserve_clobbers_family(form.key.family)
        {
            table = None;
        }
        usage.commits = usage.commits.saturating_add(1);
    }
    Ok(PostAllocationMachineRuleExecution {
        optimization,
        candidates,
        actions,
    })
}

#[cfg(test)]
fn rewrite_declared_forms(
    optimization: Optimization,
    function_index: usize,
    rows: &mut MachineRowsBuilder,
    effect_function: &FunctionMachineEffects,
    successors: &FunctionSuccessors,
    usage: &mut OptimizationWorkUsage,
    admits: fn(SelectedInstructionKind) -> bool,
) -> Result<PostAllocationMachineRuleExecution, PostAllocationMachineOptimizationError> {
    let mut candidates = 0_u64;
    let mut actions = Vec::new();
    let function = rows.current_function();
    let block_count = function.blocks.len();
    if effect_function.machine != function.machine
        || effect_function.blocks.len() != function.blocks.len()
        || successors.len() != function.blocks.len()
    {
        return Err(PostAllocationMachineOptimizationError::RosterMismatch {
            function: function_index,
            block: 0,
        });
    }
    let mut table: Option<(Vec<RegisterUnitId>, UnitLivenessTable)> = None;
    let mut extra = Vec::new();
    for (block_index, effect_block) in effect_function.blocks.iter().enumerate().take(block_count) {
        let block = rows.current_function().blocks.at(block_index);
        if effect_block.block != block.block
            || effect_block.instructions.len() != block.instructions.len()
        {
            return Err(PostAllocationMachineOptimizationError::RosterMismatch {
                function: function_index,
                block: block_index,
            });
        }
        let block_instruction_count = block.instructions.len();
        for (index, effects) in effect_block
            .instructions
            .iter()
            .enumerate()
            .take(block_instruction_count)
        {
            let function = rows.current_function();
            if !admits(effects.kind) {
                continue;
            }
            candidates = candidates.saturating_add(1);
            usage.candidates = usage.candidates.saturating_add(1);
            let form = declared_form(optimization, &effects.alternatives).ok_or(
                PostAllocationMachineOptimizationError::MissingDeclaredForm {
                    optimization,
                    function: function_index,
                    instruction: effects.instruction.0,
                },
            )?;
            let instruction = function.blocks.at(block_index).instructions.at(index);
            if instruction.alternative.key == form.key {
                continue;
            }
            fill_extra_units(&instruction, form, &mut extra);
            let (live, scanned) = if extra.is_empty() {
                // No extra units are added, so liveness is immediately false
                // without building or displacing a table for non-empty units.
                (false, (block_instruction_count - index - 1) as u64)
            } else {
                // The added units depend on what the instruction already
                // writes, so a table built for another candidate's units
                // cannot answer for this one.
                if table.as_ref().is_none_or(|(units, _)| *units != extra) {
                    table = Some((
                        extra.clone(),
                        UnitLivenessTable::compute(function, successors, &extra),
                    ));
                }
                table
                    .as_ref()
                    .map(|(_, table)| {
                        table.live_after(function, successors, block_index, index, &extra)
                    })
                    .expect("the table was built for these units above")
            };
            usage.validation_steps = usage.validation_steps.saturating_add(scanned);
            if live {
                continue;
            }
            let baseline_family = instruction.alternative.key.family;
            actions.push(PostAllocationMachineAction {
                function: function_index,
                block: block_index,
                instruction: instruction.instruction,
                baseline: instruction.alternative.key,
                selected: form.key,
            });
            let units = units_under_form(&instruction, form);
            rows.rewrite_form(block_index, index, form, units)
                .map_err(|_| PostAllocationMachineOptimizationError::CountOverflow)?;
            // Adding clobbers alone can only shorten liveness, so the
            // cached table stays conservatively sound unless the rewrite
            // adds implicit uses or flips whether clobbers count as kills.
            if !form.encoded.implicit_unit_uses.is_empty()
                || may_preserve_clobbers_family(baseline_family)
                    != may_preserve_clobbers_family(form.key.family)
            {
                table = None;
            }
            usage.commits = usage.commits.saturating_add(1);
        }
    }
    Ok(PostAllocationMachineRuleExecution {
        optimization,
        candidates,
        actions,
    })
}

fn declared_form(
    optimization: Optimization,
    alternatives: &[std::sync::Arc<MachineAlternative>],
) -> Option<&std::sync::Arc<MachineAlternative>> {
    alternatives.iter().find(|alternative| {
        alternative.applicability
            == MachineAlternativeApplicability::OptimizationSelected { optimization }
    })
}

fn fill_extra_units(
    instruction: &PostAllocationMachineInstruction<'_>,
    form: &MachineAlternative,
    extra: &mut Vec<RegisterUnitId>,
) {
    extra.clear();
    extra.extend(
        form.encoded
            .implicit_unit_defs
            .iter()
            .chain(&form.encoded.implicit_unit_clobbers)
            .copied()
            .filter(|unit| {
                !(instruction.unit_defs.contains(unit) || instruction.unit_clobbers.contains(unit))
            }),
    );
    if extra.len() > 1 {
        if !extra.is_sorted() {
            extra.sort_unstable();
        }
        extra.dedup();
    }
}

/// The instruction's unit effects once it takes `form`: the form's implicit
/// sets, and the previous totals widened by them.
fn units_under_form(
    instruction: &PostAllocationMachineInstruction<'_>,
    form: &MachineAlternative,
) -> InstructionUnitEffects {
    let sorted =
        |units: &[RegisterUnitId]| RegisterUnitList::from_sorted_dedup(units.iter().copied());
    let widened = |total: RegisterUnitList, implicit: &[RegisterUnitId]| {
        RegisterUnitList::from_sorted_dedup(total.into_iter().chain(implicit.iter().copied()))
    };
    let encoded = &form.encoded;
    InstructionUnitEffects {
        implicit_uses: sorted(&encoded.implicit_unit_uses),
        implicit_defs: sorted(&encoded.implicit_unit_defs),
        implicit_clobbers: sorted(&encoded.implicit_unit_clobbers),
        uses: widened(instruction.unit_uses, &encoded.implicit_unit_uses),
        defs: widened(instruction.unit_defs, &encoded.implicit_unit_defs),
        clobbers: widened(instruction.unit_clobbers, &encoded.implicit_unit_clobbers),
    }
}

struct UnitLivenessTable {
    live_in: Vec<bool>, // Indexed by block; true if any watched unit is live on entry.
    suffix_offsets: Vec<u32>, // CSR start index into `suffix_effects` per block (len = blocks + 1).
    suffix_effects: Vec<BlockEffect>, // Flat CSR: per block and instruction index `i`, the effect of `instructions[i + 1..]`.
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BlockEffect {
    Reads,       // Some instruction reads a unit of the set before the set is rewritten.
    Kills,       // Every unit of the set is rewritten before any is read.
    Transparent, // The block neither reads nor fully rewrites the set.
}

impl UnitLivenessTable {
    fn compute(
        function: PostAllocationMachineFunction<'_>,
        successors: &FunctionSuccessors,
        units: &[RegisterUnitId],
    ) -> Self {
        let block_count = function.blocks.len();
        if units.is_empty() {
            return Self {
                live_in: vec![false; block_count],
                suffix_offsets: Vec::new(),
                suffix_effects: Vec::new(),
            };
        }
        let total_instructions: usize = function
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum();
        let mut effects = Vec::with_capacity(block_count);
        let mut suffix_offsets = Vec::with_capacity(block_count + 1);
        let mut suffix_effects = vec![BlockEffect::Transparent; total_instructions];
        let mut live_in = vec![false; block_count];
        let mut worklist: Vec<u32> = Vec::new();
        let mut has_transparent = false;
        let mut cursor = 0_usize;
        for (block_index, block) in function.blocks.iter().enumerate() {
            suffix_offsets.push(cursor as u32);
            let instruction_count = block.instructions.len();
            let block_eff = fill_block_and_suffix_effects(
                block.instructions,
                units,
                &mut suffix_effects[cursor..cursor + instruction_count],
            );
            cursor += instruction_count;
            match block_eff {
                BlockEffect::Reads => {
                    live_in[block_index] = true;
                    worklist.push(block_index as u32);
                }
                BlockEffect::Transparent => {
                    has_transparent = true;
                }
                BlockEffect::Kills => {}
            }
            effects.push(block_eff);
        }
        suffix_offsets.push(cursor as u32);
        if has_transparent && !worklist.is_empty() {
            // Flat CSR of transparent predecessors: reuse `pred_counts` as write cursor.
            let mut pred_counts = vec![0_u32; block_count];
            for (block_index, &effect) in effects.iter().enumerate() {
                if effect == BlockEffect::Transparent
                    && let Some(succs) = successors.get(block_index)
                {
                    for &succ in succs {
                        if let Some(count) = pred_counts.get_mut(succ as usize) {
                            *count += 1;
                        }
                    }
                }
            }
            let mut pred_offsets = Vec::with_capacity(block_count + 1);
            let mut total_preds = 0_u32;
            for &count in &pred_counts {
                pred_offsets.push(total_preds);
                total_preds += count;
            }
            pred_offsets.push(total_preds);
            if total_preds > 0 {
                let mut pred_blocks = vec![0_u32; total_preds as usize];
                pred_counts.copy_from_slice(&pred_offsets[..block_count]);
                for (block_index, &effect) in effects.iter().enumerate() {
                    if effect == BlockEffect::Transparent
                        && let Some(succs) = successors.get(block_index)
                    {
                        for &succ in succs {
                            if let Some(slot) = pred_counts.get_mut(succ as usize) {
                                pred_blocks[*slot as usize] = block_index as u32;
                                *slot += 1;
                            }
                        }
                    }
                }
                while let Some(node_u32) = worklist.pop() {
                    let node = node_u32 as usize;
                    let start = pred_offsets[node] as usize;
                    let end = pred_offsets[node + 1] as usize;
                    for &pred_u32 in &pred_blocks[start..end] {
                        let pred = pred_u32 as usize;
                        if !live_in[pred] {
                            live_in[pred] = true;
                            worklist.push(pred_u32);
                        }
                    }
                }
            }
        }
        Self {
            live_in,
            suffix_offsets,
            suffix_effects,
        }
    }

    fn live_after(
        &self,
        function: PostAllocationMachineFunction<'_>,
        successors: &FunctionSuccessors,
        block: usize,
        index: usize,
        units: &[RegisterUnitId],
    ) -> (bool, u64) {
        let instructions = function.blocks.at(block).instructions.from(index + 1);
        let scanned = instructions.len() as u64;
        if units.is_empty() {
            return (false, scanned);
        }
        let effect = self
            .suffix_offsets
            .get(block)
            .and_then(|&start| {
                let end = *self.suffix_offsets.get(block + 1)?;
                self.suffix_effects
                    .get(start as usize..end as usize)?
                    .get(index)
                    .copied()
            })
            .unwrap_or_else(|| block_effect(instructions, units));
        match effect {
            BlockEffect::Reads => (true, scanned),
            BlockEffect::Kills => (false, scanned),
            BlockEffect::Transparent => (
                successors.get(block).is_none_or(|successors| {
                    successors.iter().any(|&successor| {
                        matches!(self.live_in.get(successor as usize), None | Some(true))
                    })
                }),
                scanned,
            ),
        }
    }
}

fn fill_block_and_suffix_effects(
    instructions: MachineInstructions<'_>,
    units: &[RegisterUnitId],
    suffixes: &mut [BlockEffect],
) -> BlockEffect {
    let mut running = BlockEffect::Transparent;
    for index in (0..instructions.len()).rev() {
        suffixes[index] = running;
        let instruction = &instructions.at(index);
        if reads_any(instruction, units) {
            running = BlockEffect::Reads;
        } else if rewrites_every(instruction, units) {
            running = BlockEffect::Kills;
        }
    }
    running
}

fn block_effect(instructions: MachineInstructions<'_>, units: &[RegisterUnitId]) -> BlockEffect {
    for instruction in instructions {
        if reads_any(&instruction, units) {
            return BlockEffect::Reads;
        }
        if rewrites_every(&instruction, units) {
            return BlockEffect::Kills;
        }
    }
    BlockEffect::Transparent
}

fn reads_any(instruction: &PostAllocationMachineInstruction<'_>, units: &[RegisterUnitId]) -> bool {
    units.iter().any(|unit| {
        instruction.unit_uses.contains(unit) || instruction.implicit_unit_uses.contains(unit)
    })
}

fn may_preserve_clobbers_family(family: selected_instructions::MachineAlternativeFamily) -> bool {
    // FrameAddress and Load*/Store*Frame/Store64 only clobber condition_flags on the
    // rare dynamic stack-alignment path (`alignment > 16`); on ordinary frames
    // they emit `lea` / `mov [rsp+disp]` and preserve live flags (which
    // `#10393` relies on when rematerializing `FrameAddress` across live
    // flags). Direct internal calls (`CallUnit`, `CallScalar`, `CallAggregate`)
    // similarly retain conservative full-ABI clobber sets even when IPRA keeps
    // registers live across a callee that never writes them. Never treat their
    // conservative clobber sets as must-kills.
    matches!(
        family,
        selected_instructions::MachineAlternativeFamily::FrameAddress
            | selected_instructions::MachineAlternativeFamily::CallUnit
            | selected_instructions::MachineAlternativeFamily::CallScalar
            | selected_instructions::MachineAlternativeFamily::CallAggregate
            | selected_instructions::MachineAlternativeFamily::Load8Frame
            | selected_instructions::MachineAlternativeFamily::Load16Frame
            | selected_instructions::MachineAlternativeFamily::Load32Frame
            | selected_instructions::MachineAlternativeFamily::Load64Frame
            | selected_instructions::MachineAlternativeFamily::Store8Frame
            | selected_instructions::MachineAlternativeFamily::Store16Frame
            | selected_instructions::MachineAlternativeFamily::Store32Frame
            | selected_instructions::MachineAlternativeFamily::Store64
            | selected_instructions::MachineAlternativeFamily::PackedLoad256Frame
            | selected_instructions::MachineAlternativeFamily::PackedLoad512Frame
            | selected_instructions::MachineAlternativeFamily::PackedLoad128Frame
            | selected_instructions::MachineAlternativeFamily::PackedStore256Frame
            | selected_instructions::MachineAlternativeFamily::PackedStore512Frame
            | selected_instructions::MachineAlternativeFamily::PackedStore128Frame
            | selected_instructions::MachineAlternativeFamily::PackedLoad128FramePair
            | selected_instructions::MachineAlternativeFamily::PackedStore128FramePair
            | selected_instructions::MachineAlternativeFamily::LoadFloat64Frame
            | selected_instructions::MachineAlternativeFamily::StoreFloat64Frame
    )
}

fn rewrites_every(
    instruction: &PostAllocationMachineInstruction<'_>,
    units: &[RegisterUnitId],
) -> bool {
    let may_preserve_clobbers = may_preserve_clobbers_family(instruction.alternative.key.family);
    !units.is_empty()
        && units.iter().all(|unit| {
            instruction.unit_defs.contains(unit)
                || instruction.implicit_unit_defs.contains(unit)
                || (!may_preserve_clobbers
                    && (instruction.unit_clobbers.contains(unit)
                        || instruction.implicit_unit_clobbers.contains(unit)))
        })
}

#[cfg(test)]
mod tests {
    use optimization_core::{Optimization, OptimizationWorkUsage};
    use post_allocation_machine::editable::{EditableBlock, EditableFunction, EditableInstruction};
    use post_allocation_machine::{MachineRows, MachineRowsBuilder, PhysicalOperandFootprint};
    use register_model::{
        RegisterClassId, RegisterConstraintFamily, RegisterConstraintKey, RegisterOperandAccess,
        RegisterUnitId, RegisterViewId,
    };
    use selected_instructions::{
        BlockMachineEffects, FunctionMachineEffects, InstructionMachineEffects, MachineAlternative,
        MachineAlternativeApplicability, MachineAlternativeFamily, MachineAlternativeKey,
        MachineBarrier, MachineCallEffect, MachineCleanupEffect, MachineEncodedEffects,
        MachineLatencyKnowledge, MachineMemoryEffect, MachineSizeKnowledge, MachineTrapBehavior,
        SelectedBlockId, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, VirtualRegisterId,
    };
    use semantic_vocabulary::MachineId;

    use super::{
        PostAllocationMachineOptimizationError, PostAllocationMachineRuleExecution,
        UnitLivenessTable, executor, rewrite_declared_forms,
    };

    const RULE: Optimization = Optimization::X86SelectXorZeroI64Materialization;
    const FLAGS: RegisterUnitId = RegisterUnitId(99);
    const DESTINATION_VIEW: RegisterViewId = RegisterViewId(7);
    const DESTINATION_UNIT: RegisterUnitId = RegisterUnitId(7);

    fn baseline_materialization() -> MachineAlternative {
        MachineAlternative {
            key: MachineAlternativeKey {
                family: MachineAlternativeFamily::MaterializeI64,
                variant: 0,
            },
            applicability: MachineAlternativeApplicability::Always,
            size: MachineSizeKnowledge::ExactBytes(10),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded: MachineEncodedEffects::fallthrough_v1(vec![], vec![0]),
        }
    }

    fn xor_zero_form() -> MachineAlternative {
        let mut encoded = MachineEncodedEffects::fallthrough_v1(vec![], vec![0]);
        encoded.implicit_unit_clobbers = vec![FLAGS];
        MachineAlternative {
            key: MachineAlternativeKey {
                family: MachineAlternativeFamily::MaterializeI64,
                variant: 1,
            },
            applicability: MachineAlternativeApplicability::OptimizationSelected {
                optimization: RULE,
            },
            size: MachineSizeKnowledge::ExactBytes(3),
            latency: MachineLatencyKnowledge::StableBaselineUnavailable,
            encoded,
        }
    }

    fn instruction(
        id: u32,
        uses: &[RegisterUnitId],
        defs: &[RegisterUnitId],
    ) -> EditableInstruction {
        EditableInstruction {
            instruction: SelectedInstructionId(id),
            alternative: std::sync::Arc::new(baseline_materialization()),
            operands: vec![PhysicalOperandFootprint {
                operand: 0,
                virtual_register: VirtualRegisterId(id),
                class: RegisterClassId(0),
                view: DESTINATION_VIEW,
                access: RegisterOperandAccess::Def,
                storage_units: register_model::RegisterUnitList::from([DESTINATION_UNIT]),
                read_units: register_model::RegisterUnitList::new(),
                write_units: register_model::RegisterUnitList::from([DESTINATION_UNIT]),
                write_semantics: None,
            }],
            address: None,
            implicit_unit_uses: register_model::RegisterUnitList::from_slice(uses),
            implicit_unit_defs: register_model::RegisterUnitList::from_slice(defs),
            implicit_unit_clobbers: register_model::RegisterUnitList::new(),
            unit_uses: register_model::RegisterUnitList::from_slice(uses),
            unit_defs: register_model::RegisterUnitList::from_slice(defs),
            unit_clobbers: register_model::RegisterUnitList::new(),
        }
    }

    fn effects(
        id: u32,
        kind: SelectedInstructionKind,
        declared: bool,
    ) -> InstructionMachineEffects {
        let mut alternatives = vec![std::sync::Arc::new(baseline_materialization())];
        if declared {
            alternatives.push(std::sync::Arc::new(xor_zero_form()));
        }
        InstructionMachineEffects {
            instruction: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey {
                family: RegisterConstraintFamily::Instruction,
                variant: 0,
            },
            unit_uses: register_model::RegisterUnitList::new(),
            unit_defs: register_model::RegisterUnitList::new(),
            unit_clobbers: register_model::RegisterUnitList::new(),
            memory: MachineMemoryEffect::NoneV1,
            trap: MachineTrapBehavior::NeverV1,
            barrier: MachineBarrier::None,
            call: MachineCallEffect::NoneV1,
            cleanup: MachineCleanupEffect::NoneV1,
            provenance: SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![],
                    values: vec![],
                    edges: vec![],
                    obligations: vec![],
                    work: vec![],
                },
            ),
            alternatives: std::sync::Arc::from(alternatives),
        }
    }

    fn zero() -> SelectedInstructionKind {
        SelectedInstructionKind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::signed(0),
        }
    }

    fn seven() -> SelectedInstructionKind {
        SelectedInstructionKind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::unsigned(7),
        }
    }

    fn roster(
        blocks: Vec<(Vec<EditableInstruction>, Vec<InstructionMachineEffects>)>,
    ) -> (EditableFunction, FunctionMachineEffects) {
        let machine = MachineId::new(1).unwrap();
        let mut function = EditableFunction {
            machine,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            blocks: vec![],
        };
        let mut effect_function = FunctionMachineEffects {
            machine,
            blocks: vec![],
        };
        for (index, (instructions, rows)) in blocks.into_iter().enumerate() {
            function.blocks.push(EditableBlock {
                block: SelectedBlockId(index as u32),
                instructions,
            });
            effect_function.blocks.push(BlockMachineEffects {
                block: SelectedBlockId(index as u32),
                instructions: rows,
            });
        }
        (function, effect_function)
    }

    fn admits_zero(kind: SelectedInstructionKind) -> bool {
        matches!(
            kind,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::SIGNED_ZERO
                    | selected_instructions::SelectedInt64Immediate::UNSIGNED_ZERO
            }
        )
    }

    fn run(
        function: EditableFunction,
        effect_function: FunctionMachineEffects,
        successors: &[&[usize]],
    ) -> (
        Result<PostAllocationMachineRuleExecution, PostAllocationMachineOptimizationError>,
        EditableFunction,
        OptimizationWorkUsage,
    ) {
        let mut rows = MachineRowsBuilder::from_editable(&[function]);
        let mut usage = OptimizationWorkUsage::default();
        let successors = super::FunctionSuccessors::from_slices(successors);
        let result = rewrite_declared_forms(
            RULE,
            0,
            &mut rows,
            &effect_function,
            &successors,
            &mut usage,
            admits_zero,
        );
        let function = rows.finish().to_editable().remove(0);
        (result, function, usage)
    }

    #[test]
    fn zero_materialization_with_dead_flags_takes_the_declared_form() {
        let (function, rows) = roster(vec![(
            vec![instruction(1, &[], &[]), instruction(2, &[], &[])],
            vec![effects(1, zero(), true), effects(2, seven(), true)],
        )]);
        let (result, function, usage) = run(function, rows, &[&[]]);
        let execution = result.unwrap();
        assert_eq!(execution.candidates(), 1);
        assert_eq!(execution.actions().len(), 1);
        assert_eq!(execution.actions()[0].instruction, SelectedInstructionId(1));
        assert_eq!(execution.actions()[0].selected.variant, 1);
        let rewritten = &function.blocks[0].instructions[0];
        assert_eq!(*rewritten.alternative, xor_zero_form());
        assert_eq!(rewritten.unit_clobbers, vec![FLAGS]);
        assert_eq!(rewritten.implicit_unit_clobbers, vec![FLAGS]);
        assert_eq!(
            function.blocks[0].instructions[1].alternative.key.variant,
            0
        );
        assert_eq!(usage.candidates, 1);
        assert_eq!(usage.commits, 1);
    }

    #[test]
    fn a_later_flag_reader_in_the_block_keeps_the_baseline() {
        let (function, rows) = roster(vec![(
            vec![instruction(1, &[], &[]), instruction(2, &[FLAGS], &[])],
            vec![effects(1, zero(), true), effects(2, seven(), true)],
        )]);
        let (result, function, usage) = run(function, rows, &[&[]]);
        let execution = result.unwrap();
        assert_eq!(execution.candidates(), 1);
        assert!(execution.actions().is_empty());
        assert_eq!(
            function.blocks[0].instructions[0].alternative.key.variant,
            0
        );
        assert_eq!(usage.commits, 0);
        assert_eq!(usage.validation_steps, 1);
    }

    #[test]
    fn a_flag_definition_before_the_reader_frees_the_candidate() {
        let (function, rows) = roster(vec![(
            vec![
                instruction(1, &[], &[]),
                instruction(2, &[], &[FLAGS]),
                instruction(3, &[FLAGS], &[]),
            ],
            vec![
                effects(1, zero(), true),
                effects(2, seven(), true),
                effects(3, seven(), true),
            ],
        )]);
        let (result, _, _) = run(function, rows, &[&[]]);
        assert_eq!(result.unwrap().actions().len(), 1);
    }

    #[test]
    fn flags_live_into_a_successor_block_keep_the_baseline() {
        let (function, rows) = roster(vec![
            (
                vec![instruction(1, &[], &[]), instruction(2, &[], &[])],
                vec![effects(1, zero(), true), effects(2, seven(), false)],
            ),
            (
                vec![instruction(3, &[FLAGS], &[])],
                vec![effects(3, seven(), false)],
            ),
        ]);
        let (result, _, _) = run(function, rows, &[&[1], &[]]);
        assert!(result.unwrap().actions().is_empty());
    }

    #[test]
    fn flags_dead_through_a_loop_back_edge_take_the_declared_form() {
        let (function, rows) = roster(vec![
            (
                vec![instruction(1, &[], &[]), instruction(2, &[], &[])],
                vec![effects(1, zero(), true), effects(2, seven(), false)],
            ),
            (
                vec![
                    instruction(3, &[], &[FLAGS]),
                    instruction(4, &[FLAGS], &[]),
                    instruction(5, &[FLAGS], &[]),
                ],
                vec![
                    effects(3, seven(), false),
                    effects(4, seven(), false),
                    effects(5, seven(), false),
                ],
            ),
            (
                vec![instruction(6, &[], &[])],
                vec![effects(6, seven(), false)],
            ),
        ]);
        let (result, _, _) = run(function, rows, &[&[1], &[0, 2], &[]]);
        assert_eq!(result.unwrap().actions().len(), 1);
    }

    // The first candidate already writes the flags, so its declared form adds
    // no units; the second adds the flags, which a later instruction reads.
    // Each candidate must be judged by liveness of its own added units.
    #[test]
    fn each_candidate_is_judged_by_the_units_its_own_form_adds() {
        let (function, rows) = roster(vec![(
            vec![
                instruction(1, &[], &[FLAGS]),
                instruction(2, &[], &[]),
                instruction(3, &[FLAGS], &[]),
            ],
            vec![
                effects(1, zero(), true),
                effects(2, zero(), true),
                effects(3, seven(), true),
            ],
        )]);
        let (result, function, usage) = run(function, rows, &[&[]]);
        let execution = result.unwrap();
        assert_eq!(execution.candidates(), 2);
        assert_eq!(execution.actions().len(), 1);
        assert_eq!(execution.actions()[0].instruction, SelectedInstructionId(1));
        assert_eq!(
            function.blocks[0].instructions[1].alternative.key.variant,
            0
        );
        assert_eq!(usage.commits, 1);
    }

    #[test]
    fn a_candidate_without_a_declared_form_rejects_by_rule_and_site() {
        let (function, rows) = roster(vec![(
            vec![instruction(1, &[], &[])],
            vec![effects(1, zero(), false)],
        )]);
        let (result, _, _) = run(function, rows, &[&[]]);
        assert_eq!(
            result,
            Err(
                PostAllocationMachineOptimizationError::MissingDeclaredForm {
                    optimization: RULE,
                    function: 0,
                    instruction: 1,
                }
            )
        );
    }

    #[test]
    fn an_already_selected_form_is_not_rewritten_again() {
        let (mut function, rows) = roster(vec![(
            vec![instruction(1, &[], &[])],
            vec![effects(1, zero(), true)],
        )]);
        function.blocks[0].instructions[0].alternative = std::sync::Arc::new(xor_zero_form());
        let (result, _, usage) = run(function, rows, &[&[]]);
        let execution = result.unwrap();
        assert_eq!(execution.candidates(), 1);
        assert!(execution.actions().is_empty());
        assert_eq!(usage.commits, 0);
    }

    #[test]
    fn unit_liveness_reads_block_locally_then_through_successors() {
        let (function, _) = roster(vec![
            (
                vec![instruction(1, &[], &[]), instruction(2, &[], &[FLAGS])],
                vec![],
            ),
            (vec![instruction(3, &[FLAGS], &[])], vec![]),
        ]);
        let successors = super::FunctionSuccessors::from_slices(&[&[1], &[]]);
        let rows = MachineRows::from_editable(&[function]);
        let function = rows.functions().at(0);
        let table = UnitLivenessTable::compute(function, &successors, &[FLAGS]);
        assert!(!table.live_after(function, &successors, 0, 0, &[FLAGS]).0);
        assert!(table.live_after(function, &successors, 0, 1, &[FLAGS]).0);
        assert!(!table.live_after(function, &successors, 1, 0, &[FLAGS]).0);

        // Fail closed when queried against a truncated successor table for a transparent suffix.
        let truncated = super::FunctionSuccessors::from_slices(&[]);
        assert!(table.live_after(function, &truncated, 0, 1, &[FLAGS]).0);
    }

    #[test]
    fn frame_address_does_not_kill_live_condition_flags() {
        let mut frame_address = instruction(2, &[], &[]);
        frame_address.unit_clobbers = vec![FLAGS].into();
        let mut alt = (*frame_address.alternative).clone();
        alt.key.family = selected_instructions::MachineAlternativeFamily::FrameAddress;
        frame_address.alternative = std::sync::Arc::new(alt);
        let (function, rows) = roster(vec![(
            vec![
                instruction(1, &[], &[]),
                frame_address,
                instruction(3, &[FLAGS], &[]),
            ],
            vec![
                effects(1, zero(), true),
                effects(2, seven(), false),
                effects(3, seven(), false),
            ],
        )]);
        let (result, function, _) = run(function, rows, &[&[]]);
        let execution = result.unwrap();
        assert!(
            execution.actions().is_empty(),
            "FrameAddress conservatively declares FLAGS clobber for >2GiB frames, \
             so it must not be treated as killing live FLAGS before a branch"
        );
        assert_eq!(
            function.blocks[0].instructions[0].alternative.key.variant,
            0
        );
    }

    #[test]
    fn store64_frame_does_not_kill_live_condition_flags() {
        let mut store64 = instruction(2, &[], &[]);
        store64.unit_clobbers = vec![FLAGS].into();
        let mut alt = (*store64.alternative).clone();
        alt.key.family = selected_instructions::MachineAlternativeFamily::Store64;
        store64.alternative = std::sync::Arc::new(alt);
        let (function, rows) = roster(vec![(
            vec![
                instruction(1, &[], &[]),
                store64,
                instruction(3, &[FLAGS], &[]),
            ],
            vec![
                effects(1, zero(), true),
                effects(2, seven(), false),
                effects(3, seven(), false),
            ],
        )]);
        let (result, function, _) = run(function, rows, &[&[]]);
        let execution = result.unwrap();
        assert!(
            execution.actions().is_empty(),
            "Store64 conservatively declares FLAGS clobber on the dynamic-alignment path, \
             so it must not be treated as killing live FLAGS before a branch"
        );
        assert_eq!(
            function.blocks[0].instructions[0].alternative.key.variant,
            0
        );

        // Positive twin: an ordinary clobbering instruction genuinely kills FLAGS and permits xor-zero.
        let mut killer = instruction(2, &[], &[]);
        killer.unit_clobbers = vec![FLAGS].into();
        let (pos_fn, pos_rows) = roster(vec![(
            vec![
                instruction(1, &[], &[]),
                killer,
                instruction(3, &[FLAGS], &[]),
            ],
            vec![
                effects(1, zero(), true),
                effects(2, seven(), false),
                effects(3, seven(), false),
            ],
        )]);
        let (pos_res, pos_fn, _) = run(pos_fn, pos_rows, &[&[]]);
        let pos_exec = pos_res.unwrap();
        assert_eq!(pos_exec.actions().len(), 1);
        assert_eq!(pos_fn.blocks[0].instructions[0].alternative.key.variant, 1);
    }

    #[test]
    fn direct_internal_call_clobbers_do_not_kill_liveness_across_call() {
        for call_family in [
            MachineAlternativeFamily::CallUnit,
            MachineAlternativeFamily::CallScalar,
            MachineAlternativeFamily::CallAggregate,
        ] {
            let mut call_inst = instruction(2, &[], &[]);
            call_inst.unit_clobbers = vec![FLAGS].into();
            let mut call_alt = (*call_inst.alternative).clone();
            call_alt.key.family = call_family;
            call_inst.alternative = std::sync::Arc::new(call_alt);
            let (function, rows) = roster(vec![(
                vec![
                    instruction(1, &[], &[]),
                    call_inst,
                    instruction(3, &[FLAGS], &[]),
                ],
                vec![
                    effects(1, zero(), true),
                    effects(2, seven(), false),
                    effects(3, seven(), false),
                ],
            )]);
            let (result, updated_function, _) = run(function, rows, &[&[]]);
            let execution = result.unwrap();
            assert!(
                execution.actions().is_empty(),
                "direct internal call family {call_family:?} retains conservative ABI clobbers \
                 even when IPRA preserves units across the call, so it must not kill liveness"
            );
            assert_eq!(
                updated_function.blocks[0].instructions[0]
                    .alternative
                    .key
                    .variant,
                0
            );
        }
    }

    #[test]
    fn empty_extra_candidate_preserves_liveness_judgment_for_neighbors() {
        let (function, rows) = roster(vec![(
            vec![
                instruction(1, &[], &[]),
                instruction(2, &[], &[FLAGS]),
                instruction(3, &[], &[]),
                instruction(4, &[FLAGS], &[]),
            ],
            vec![
                effects(1, zero(), true),
                effects(2, zero(), true),
                effects(3, zero(), true),
                effects(4, seven(), false),
            ],
        )]);
        let (result, function, usage) = run(function, rows, &[&[]]);
        let execution = result.unwrap();
        assert_eq!(execution.candidates(), 3);
        assert_eq!(execution.actions().len(), 2);
        assert_eq!(execution.actions()[0].instruction, SelectedInstructionId(1));
        assert_eq!(execution.actions()[1].instruction, SelectedInstructionId(2));
        assert_eq!(
            function.blocks[0].instructions[2].alternative.key.variant,
            0
        );
        assert_eq!(usage.commits, 2);
    }

    #[test]
    fn the_rule_table_executes_only_rules_it_names() {
        assert!(executor(RULE).is_some());
        for opt in Optimization::ALL {
            if opt != RULE {
                assert!(executor(opt).is_none(), "{opt:?}");
            }
        }
    }
}
