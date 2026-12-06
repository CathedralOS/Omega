use crate::selected_rewrites::rewrites::operand_probes::effect_declaration;
use std::collections::BTreeSet;

use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterUnitId};
use selected_instructions::{
    PreparedMachineEffectCatalog, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedSuccessor, SelectedTerminator,
    terminator_instruction,
};

use super::ConstantBranchError;
use super::pair::{
    TERMINATOR_PAIR_RULES, TerminatorPairRule, declared_consumer, declared_producers,
    terminator_pair_for,
};
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::analyses::machine_effects::machine_semantic_kind;
use crate::selected_rewrites::rewrites::block_edges::function_at;
use crate::selected_rewrites::rewrites::condition_state::{
    ConditionStateError, adjacency, backward_cone, entry_index, instruction_at, reaching_event,
    resolved_operands,
};

impl From<ConditionStateError> for ConstantBranchError {
    fn from(error: ConditionStateError) -> Self {
        match error {
            ConditionStateError::Use => ConstantBranchError::UnsupportedUse,
            ConditionStateError::Producer => ConstantBranchError::UnsupportedProducer,
            ConditionStateError::Literal => ConstantBranchError::UnsupportedLiteral,
        }
    }
}

pub(crate) struct Admission<'source> {
    pub block_index: usize,
    pub branch_id: SelectedInstructionId,
    pub provenance: SelectedInstructionProvenance,
    pub successor: SelectedSuccessor,
    pub row: &'source RegisterInstructionConstraint,
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    branch: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    effect_catalog: &PreparedMachineEffectCatalog,
    budget: OptimizationWorkBudget,
) -> Result<Admission<'source>, ConstantBranchError> {
    let plan = source.selected_plan();
    if plan.target != environment.target() {
        return Err(ConstantBranchError::SourceMismatch);
    }
    let catalog = effect_catalog.catalog();
    if catalog.target != plan.target
        || catalog.register_constraints != environment.constraints().identity()
        || catalog.selected_keys != environment.selected_keys()
    {
        return Err(ConstantBranchError::EffectSurfaceMismatch);
    }
    let function = function_at(plan, function_index, ConstantBranchError::SourceMismatch)?;
    let block_index = function
        .blocks
        .iter()
        .position(|block| terminator_instruction(&block.terminator).id == branch)
        .ok_or(ConstantBranchError::SourceMismatch)?;
    let block = &function.blocks[block_index];
    let branch_instruction = terminator_instruction(&block.terminator);
    let consumer_kind = machine_semantic_kind(branch_instruction.kind);
    let candidate_rules: Vec<&TerminatorPairRule> = TERMINATOR_PAIR_RULES
        .iter()
        .filter(|rule| rule.consumer() == consumer_kind)
        .collect();
    if !declared_consumer(branch_instruction.kind)
        || !candidate_rules
            .iter()
            .any(|rule| rule.matches_terminator(&block.terminator))
        || !branch_instruction.operands.is_empty()
        || branch_instruction.implicit_uses.is_empty()
    {
        return Err(ConstantBranchError::UnsupportedInstruction);
    }
    let keys = environment.selected_keys();
    let mut flag_universe = BTreeSet::new();
    for producer_kind in declared_producers() {
        let key = keys
            .for_semantic(producer_kind)
            .ok_or(ConstantBranchError::ConstraintMismatch)?;
        flag_universe.extend(
            environment
                .constraint(key)
                .ok_or(ConstantBranchError::ConstraintMismatch)?
                .implicit_defs
                .iter()
                .copied(),
        );
    }
    let jump_key = keys
        .for_semantic(candidate_rules[0].rewritten())
        .ok_or(ConstantBranchError::ConstraintMismatch)?;
    let jump_row = environment
        .constraint(jump_key)
        .ok_or(ConstantBranchError::ConstraintMismatch)?;
    let jump_surface: BTreeSet<RegisterUnitId> = jump_row
        .implicit_uses
        .iter()
        .chain(jump_row.implicit_defs.iter())
        .chain(jump_row.clobbers.iter())
        .copied()
        .collect();
    if !jump_row.operands.is_empty()
        || BTreeSet::from_iter(jump_row.implicit_defs.iter().copied())
            != BTreeSet::from_iter(branch_instruction.implicit_defs.iter().copied())
        || BTreeSet::from_iter(jump_row.clobbers.iter().copied())
            != BTreeSet::from_iter(branch_instruction.clobbers.iter().copied())
    {
        return Err(ConstantBranchError::ConstraintMismatch);
    }
    let (successors, predecessors) = adjacency(function);
    let entry = entry_index(function).ok_or(ConstantBranchError::SourceMismatch)?;
    let cone = backward_cone(&predecessors, block_index);
    let read_position = block.instructions.len();
    let mut flag_uses = Vec::new();
    let mut plain_uses = Vec::new();
    let mut compare_site = None;
    for unit in &branch_instruction.implicit_uses {
        if !flag_universe.contains(unit) {
            if !jump_surface.contains(unit) {
                return Err(ConstantBranchError::UnsupportedUse);
            }
            plain_uses.push(*unit);
            continue;
        }
        flag_uses.push(*unit);
        let event = reaching_event(
            function,
            entry,
            &successors,
            &cone,
            block_index,
            read_position,
            *unit,
        )?;
        if compare_site.is_some_and(|site| site != event) {
            return Err(ConstantBranchError::UnsupportedUse);
        }
        compare_site = Some(event);
    }
    if flag_uses.is_empty() {
        return Err(ConstantBranchError::UnsupportedInstruction);
    }
    let compare_site = compare_site.ok_or(ConstantBranchError::UnsupportedUse)?;
    let compare_instruction = instruction_at(function, compare_site);
    if flag_uses
        .iter()
        .any(|unit| !compare_instruction.implicit_defs.contains(unit))
    {
        return Err(ConstantBranchError::UnsupportedUse);
    }
    let rule = terminator_pair_for(
        machine_semantic_kind(compare_instruction.kind),
        consumer_kind,
    )
    .ok_or(ConstantBranchError::UnsupportedProducer)?;
    if !rule.matches_producer(compare_instruction.kind) {
        return Err(ConstantBranchError::UnsupportedProducer);
    }
    if !rule.admits_unit_flow(&flag_uses, &plain_uses, branch_instruction, jump_row) {
        return Err(ConstantBranchError::UnsupportedUse);
    }
    let (left, right) =
        resolved_operands(function, compare_instruction, rule.operand_resolution())?;
    let successor = rule
        .decided_successor(&block.terminator, left, right)
        .ok_or(ConstantBranchError::UnsupportedInstruction)?
        .clone();
    let consumer_declaration =
        effect_declaration(effect_catalog, consumer_kind, branch_instruction.constraint)
            .ok_or(ConstantBranchError::EffectSurfaceMismatch)?;
    let rewritten_declaration = effect_declaration(effect_catalog, rule.rewritten(), jump_row.key)
        .ok_or(ConstantBranchError::EffectSurfaceMismatch)?;
    if !rule.admits_declarations(consumer_declaration, rewritten_declaration) {
        return Err(ConstantBranchError::EffectSurfaceMismatch);
    }
    let steps = crate::selected_rewrites::rewrites::constant_fold_steps(
        plan,
        function,
        &successors,
        branch_instruction.implicit_uses.len(),
        flag_universe.len(),
        jump_surface.len(),
        compare_instruction.implicit_defs.len(),
        || ConstantBranchError::IdentityOverflow,
    )?;
    crate::selected_rewrites::rewrites::charge_steps(
        steps,
        budget,
        || ConstantBranchError::IdentityOverflow,
        || ConstantBranchError::WorkBudgetExceeded,
    )?;
    Ok(Admission {
        block_index,
        branch_id: branch,
        provenance: branch_instruction.provenance.clone(),
        successor,
        row: jump_row,
    })
}

pub(crate) fn rewritten(admitted: &Admission<'_>) -> SelectedTerminator {
    SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: admitted.branch_id,
            kind: SelectedInstructionKind::Jump,
            constraint: admitted.row.key,
            operands: Vec::new(),
            implicit_uses: admitted.row.implicit_uses.clone(),
            implicit_defs: admitted.row.implicit_defs.clone(),
            clobbers: admitted.row.clobbers.clone(),
            provenance: admitted.provenance.clone(),
        },
        successor: admitted.successor.clone(),
    }
}
