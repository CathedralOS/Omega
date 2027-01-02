// Support module for `constant_branch`: finds the unique reaching compare for a
// conditional branch terminator, validates `Jump` constraints and effect
// declarations, resolves the taken successor, and emits `SelectedTerminator::Jump`.
use crate::selected_rewrites::rewrites::operand_probes::effect_declaration;

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterUnitId};
use selected_instructions::{
    PreparedMachineEffectCatalog, SelectI64Condition, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedSuccessor, SelectedTerminator,
    terminator_instruction,
};

use super::pair::{
    TERMINATOR_PAIR_RULES, declared_consumer, declared_producers, terminator_pair_for,
};
use super::{Comparison, ConstantBranchError};
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::analyses::machine_effects::machine_semantic_kind;
use crate::selected_rewrites::rewrites::block_edges::function_at;
use crate::selected_rewrites::rewrites::condition_state::{
    BlockAdjacency, ConditionStateError, ConditionWork, adjacency_and_cone, entry_index,
    instruction_at, reaching_event, resolved_operands, same_block_reaching_event,
};
use crate::selected_rewrites::successors::terminator_successors;

impl From<ConditionStateError> for ConstantBranchError {
    fn from(error: ConditionStateError) -> Self {
        match error {
            ConditionStateError::Use => ConstantBranchError::UnsupportedUse,
            ConditionStateError::Producer => ConstantBranchError::UnsupportedProducer,
            ConditionStateError::Literal => ConstantBranchError::UnsupportedLiteral,
            ConditionStateError::Overflow => ConstantBranchError::IdentityOverflow,
            ConditionStateError::Budget => ConstantBranchError::WorkBudgetExceeded,
        }
    }
}

pub(crate) struct Admission<'source> {
    pub block_index: usize, // Block whose conditional terminator is being folded.
    pub branch_id: SelectedInstructionId, // Original terminator instruction ID preserved on the `Jump`.
    pub provenance: SelectedInstructionProvenance, // Provenance copied verbatim onto the replacement `Jump`.
    pub successor: SelectedSuccessor, // Chosen branch target carried into `SelectedTerminator::Jump`.
    pub row: &'source RegisterInstructionConstraint, // Target constraint row for `SelectedInstructionKind::Jump`.
}

fn same_unit_set(left: &[RegisterUnitId], right: &[RegisterUnitId]) -> bool {
    left.iter().all(|unit| right.contains(unit)) && right.iter().all(|unit| left.contains(unit))
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    branch: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    effect_catalog: &PreparedMachineEffectCatalog,
    work: &mut ConditionWork,
) -> Result<Admission<'source>, ConstantBranchError> {
    work.charge(
        1,
        || ConstantBranchError::IdentityOverflow,
        || ConstantBranchError::WorkBudgetExceeded,
    )?;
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
    if function.payloads.has_secret_registers() || function.has_explicit_aarch64_timing_ops() {
        return Err(ConstantBranchError::UnsupportedInstruction);
    }
    let block_index = function
        .blocks
        .iter()
        .position(|block| terminator_instruction(&block.terminator).id == branch)
        .ok_or(ConstantBranchError::SourceMismatch)?;
    let block = &function.blocks[block_index];
    let branch_instruction = terminator_instruction(&block.terminator);
    let consumer_kind = machine_semantic_kind(branch_instruction.kind);
    let Some(matched_rule) = TERMINATOR_PAIR_RULES.iter().find(|rule| {
        rule.consumer() == consumer_kind && rule.matches_terminator(&block.terminator)
    }) else {
        return Err(ConstantBranchError::UnsupportedInstruction);
    };
    if !declared_consumer(branch_instruction.kind)
        || !branch_instruction.operands.is_empty()
        || branch_instruction.implicit_uses.is_empty()
    {
        return Err(ConstantBranchError::UnsupportedInstruction);
    }
    let keys = environment.selected_keys();
    let mut flag_universe: Vec<RegisterUnitId> = Vec::new();
    for producer_kind in declared_producers() {
        let key = keys
            .for_semantic(producer_kind)
            .ok_or(ConstantBranchError::ConstraintMismatch)?;
        for &unit in &environment
            .constraint(key)
            .ok_or(ConstantBranchError::ConstraintMismatch)?
            .implicit_defs
        {
            if !flag_universe.contains(&unit) {
                flag_universe.push(unit);
            }
        }
    }
    let jump_key = keys
        .for_semantic(matched_rule.rewritten())
        .ok_or(ConstantBranchError::ConstraintMismatch)?;
    let jump_row = environment
        .constraint(jump_key)
        .ok_or(ConstantBranchError::ConstraintMismatch)?;
    let mut jump_surface: Vec<RegisterUnitId> = Vec::new();
    for &unit in jump_row
        .implicit_uses
        .iter()
        .chain(jump_row.implicit_defs.iter())
        .chain(jump_row.clobbers.iter())
    {
        if !jump_surface.contains(&unit) {
            jump_surface.push(unit);
        }
    }
    if !jump_row.operands.is_empty()
        || !same_unit_set(&jump_row.implicit_defs, &branch_instruction.implicit_defs)
        || !same_unit_set(&jump_row.clobbers, &branch_instruction.clobbers)
    {
        return Err(ConstantBranchError::ConstraintMismatch);
    }
    let entry = entry_index(function).ok_or(ConstantBranchError::SourceMismatch)?;
    let mut cfg_and_cone: Option<(BlockAdjacency, Vec<bool>)> = None;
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
        let event = if let Some(site) =
            same_block_reaching_event(function, block_index, read_position, *unit, work)?
        {
            site
        } else {
            if cfg_and_cone.is_none() {
                cfg_and_cone = Some(adjacency_and_cone(function, block_index, work)?);
            }
            let (graph, cone) = cfg_and_cone.as_ref().expect("cfg_and_cone initialized");
            reaching_event(function, entry, graph, cone, block_index, *unit, work)?
        };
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
    let condition = SelectI64Condition::from_conditional_branch(branch_instruction.kind)
        .ok_or(ConstantBranchError::UnsupportedInstruction)?;
    // A reaching comparison may be in a predecessor. Only its own block's
    // facts describe the operands at the point where the flags were set.
    let decision = plan
        .contracts
        .selected_value_ranges(function.machine)
        .and_then(|ranges| {
            Comparison::at_block(
                function,
                function.blocks[compare_site.0].id,
                compare_instruction,
                ranges,
            )
        })
        .and_then(|comparison| comparison.decides(condition));
    let taken = if let Some(taken) = decision {
        taken
    } else {
        let (left, right) = resolved_operands(
            function,
            compare_instruction,
            rule.operand_resolution(),
            work,
        )?;
        Comparison::literal(left, right)
            .decides(condition)
            .ok_or(ConstantBranchError::UnsupportedInstruction)?
    };
    // Selected conditional successors are ordered [predicate true, predicate false].
    let successor = terminator_successors(&block.terminator)
        .get(usize::from(!taken))
        .copied()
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
    let commit_steps = crate::selected_rewrites::rewrites::function_scan(function)
        .ok_or(ConstantBranchError::IdentityOverflow)?;
    work.charge(
        commit_steps,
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
            operands: Default::default(),
            implicit_uses: (admitted.row.implicit_uses.as_slice()).into(),
            implicit_defs: (admitted.row.implicit_defs.as_slice()).into(),
            clobbers: (admitted.row.clobbers.as_slice()).into(),
            provenance: admitted.provenance.clone(),
        },
        successor: admitted.successor.clone(),
    }
}
