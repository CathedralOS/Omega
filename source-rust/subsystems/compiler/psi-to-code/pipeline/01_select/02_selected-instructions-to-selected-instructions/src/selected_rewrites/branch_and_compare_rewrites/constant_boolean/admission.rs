// Support module for `constant_boolean`: finds the unique reaching compare for
// a `MaterializeBoolean*` instruction, validates constraints and effect
// declarations, evaluates the constant predicate, and builds `MaterializeI64`.
use crate::selected_rewrites::rewrites::operand_probes::effect_declaration;

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess, RegisterUnitId};
use selected_instructions::{
    MachineSemanticKind, PreparedMachineEffectCatalog, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand, VirtualRegisterId,
};
use semantic_vocabulary::IntegerValue;

use super::ConstantBooleanError;
use super::pair::{
    CONDITION_MATERIALIZATION_RULES, condition_materialization_for, declared_consumer,
    declared_producers,
};
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::analyses::machine_effects::machine_semantic_kind;
use crate::selected_rewrites::rewrites::block_edges::{function_at, member_position};
use crate::selected_rewrites::rewrites::condition_state::{
    BlockAdjacency, ConditionStateError, ConditionWork, adjacency_and_cone, entry_index,
    instruction_at, reaching_event, resolved_operands, same_block_reaching_event,
};

impl From<ConditionStateError> for ConstantBooleanError {
    fn from(error: ConditionStateError) -> Self {
        match error {
            ConditionStateError::Use => ConstantBooleanError::UnsupportedUse,
            ConditionStateError::Producer => ConstantBooleanError::UnsupportedProducer,
            ConditionStateError::Literal => ConstantBooleanError::UnsupportedLiteral,
            ConditionStateError::Overflow => ConstantBooleanError::IdentityOverflow,
            ConditionStateError::Budget => ConstantBooleanError::WorkBudgetExceeded,
        }
    }
}

pub(crate) struct Admission<'source> {
    pub block_index: usize, // Block containing the materialization instruction.
    pub materialization_index: usize, // Index of the materialization within `block_index`.
    pub materialization_id: SelectedInstructionId, // Original instruction ID preserved on the `MaterializeI64`.
    pub provenance: SelectedInstructionProvenance, // Provenance copied verbatim onto the replacement.
    pub operand: SelectedOperand, // Single `Def` operand receiving the folded `0` or `1` integer.
    pub value: IntegerValue,      // Evaluated constant (`0` or `1`) from the reaching compare.
    pub row: &'source RegisterInstructionConstraint, // Target constraint row for `MaterializeI64`.
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    materialization: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    effect_catalog: &PreparedMachineEffectCatalog,
    work: &mut ConditionWork,
) -> Result<Admission<'source>, ConstantBooleanError> {
    work.charge(
        1,
        || ConstantBooleanError::IdentityOverflow,
        || ConstantBooleanError::WorkBudgetExceeded,
    )?;
    let plan = source.selected_plan();
    if plan.target != environment.target() {
        return Err(ConstantBooleanError::SourceMismatch);
    }
    let catalog = effect_catalog.catalog();
    if catalog.target != plan.target
        || catalog.register_constraints != environment.constraints().identity()
        || catalog.selected_keys != environment.selected_keys()
    {
        return Err(ConstantBooleanError::EffectSurfaceMismatch);
    }
    let function = function_at(plan, function_index, ConstantBooleanError::SourceMismatch)?;
    if function.payloads.has_secret_registers() || function.has_explicit_aarch64_timing_ops() {
        return Err(ConstantBooleanError::UnsupportedInstruction);
    }
    let (block_index, materialization_index) =
        member_position(function, materialization).ok_or(ConstantBooleanError::SourceMismatch)?;
    let materialization_instruction =
        &function.blocks[block_index].instructions[materialization_index];
    let consumer_kind = machine_semantic_kind(materialization_instruction.kind);
    if !declared_consumer(materialization_instruction.kind)
        || materialization_instruction.operands.len() != 1
        || materialization_instruction.implicit_uses.is_empty()
        || !materialization_instruction.implicit_defs.is_empty()
        || !materialization_instruction.clobbers.is_empty()
    {
        return Err(ConstantBooleanError::UnsupportedInstruction);
    }
    let operand = &materialization_instruction.operands[0];
    if operand.operand != 0
        || operand.access != RegisterOperandAccess::Def
        || operand.fixed_view.is_some()
        || operand.tied_to.is_some()
        || operand.early_clobber
    {
        return Err(ConstantBooleanError::UnsupportedInstruction);
    }
    let result: VirtualRegisterId = operand.virtual_register;
    let result_register = function
        .virtual_register(result)
        .ok_or(ConstantBooleanError::UnsupportedUse)?;
    let keys = environment.selected_keys();
    let consumer_row = environment
        .constraint(materialization_instruction.constraint)
        .ok_or(ConstantBooleanError::ConstraintMismatch)?;
    if !(consumer_row.operands.len() == 1
        && consumer_row.operands[0].operand == 0
        && consumer_row.operands[0].access == RegisterOperandAccess::Def)
    {
        return Err(ConstantBooleanError::ConstraintMismatch);
    }
    let rewritten_key = keys
        .for_semantic(MachineSemanticKind::MaterializeI64)
        .ok_or(ConstantBooleanError::ConstraintMismatch)?;
    let rewritten_row = environment
        .constraint(rewritten_key)
        .ok_or(ConstantBooleanError::ConstraintMismatch)?;
    if rewritten_row.operands.len() != 1
        || rewritten_row.operands[0].operand != 0
        || rewritten_row.operands[0].access != RegisterOperandAccess::Def
        || rewritten_row.operands[0].class != result_register.class
        || rewritten_row.operands[0].fixed_view.is_some()
        || rewritten_row.operands[0].tied_to.is_some()
        || rewritten_row.operands[0].early_clobber
        || !rewritten_row.implicit_uses.is_empty()
        || !rewritten_row.implicit_defs.is_empty()
        || !rewritten_row.clobbers.is_empty()
    {
        return Err(ConstantBooleanError::ConstraintMismatch);
    }
    let mut flag_universe: Vec<RegisterUnitId> = Vec::new();
    for producer_kind in declared_producers() {
        let key = keys
            .for_semantic(producer_kind)
            .ok_or(ConstantBooleanError::ConstraintMismatch)?;
        for &unit in &environment
            .constraint(key)
            .ok_or(ConstantBooleanError::ConstraintMismatch)?
            .implicit_defs
        {
            if !flag_universe.contains(&unit) {
                flag_universe.push(unit);
            }
        }
    }
    let entry = entry_index(function).ok_or(ConstantBooleanError::SourceMismatch)?;
    let mut cfg_and_cone: Option<(BlockAdjacency, Vec<bool>)> = None;
    let mut flag_uses = Vec::new();
    let mut plain_uses = Vec::new();
    let mut compare_site = None;
    for unit in &materialization_instruction.implicit_uses {
        if !flag_universe.contains(unit) {
            plain_uses.push(*unit);
            continue;
        }
        flag_uses.push(*unit);
        let event = if let Some(site) =
            same_block_reaching_event(function, block_index, materialization_index, *unit, work)?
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
            return Err(ConstantBooleanError::UnsupportedUse);
        }
        compare_site = Some(event);
    }
    if flag_uses.is_empty() {
        return Err(ConstantBooleanError::UnsupportedUse);
    }
    let compare_site = compare_site.ok_or(ConstantBooleanError::UnsupportedUse)?;
    let compare_instruction = instruction_at(function, compare_site);
    if flag_uses
        .iter()
        .any(|unit| !compare_instruction.implicit_defs.contains(unit))
    {
        return Err(ConstantBooleanError::UnsupportedUse);
    }
    let rule = condition_materialization_for(
        machine_semantic_kind(compare_instruction.kind),
        consumer_kind,
    )
    .ok_or(ConstantBooleanError::UnsupportedProducer)?;
    if !rule.matches_producer(compare_instruction.kind) {
        return Err(ConstantBooleanError::UnsupportedProducer);
    }
    debug_assert!(
        CONDITION_MATERIALIZATION_RULES
            .iter()
            .all(|declared| declared.rewritten() == rule.rewritten()),
        "every declared materialization pair rewrites to MaterializeI64"
    );
    if !rule.admits_unit_flow(
        &flag_uses,
        &plain_uses,
        materialization_instruction,
        rewritten_row,
    ) {
        return Err(ConstantBooleanError::UnsupportedUse);
    }
    let (left, right) = resolved_operands(
        function,
        compare_instruction,
        rule.operand_resolution(),
        work,
    )?;
    let value = rule.decided_value(left, right);
    let consumer_declaration = effect_declaration(
        effect_catalog,
        consumer_kind,
        materialization_instruction.constraint,
    )
    .ok_or(ConstantBooleanError::EffectSurfaceMismatch)?;
    let rewritten_declaration =
        effect_declaration(effect_catalog, rule.rewritten(), rewritten_row.key)
            .ok_or(ConstantBooleanError::EffectSurfaceMismatch)?;
    if !rule.admits_declarations(&flag_universe, consumer_declaration, rewritten_declaration) {
        return Err(ConstantBooleanError::EffectSurfaceMismatch);
    }
    debug_assert!(
        rewritten_row.implicit_uses.is_empty()
            && rewritten_row.implicit_defs.is_empty()
            && rewritten_row.clobbers.is_empty()
    );
    let commit_steps = crate::selected_rewrites::rewrites::function_scan(function)
        .ok_or(ConstantBooleanError::IdentityOverflow)?;
    work.charge(
        commit_steps,
        || ConstantBooleanError::IdentityOverflow,
        || ConstantBooleanError::WorkBudgetExceeded,
    )?;
    Ok(Admission {
        block_index,
        materialization_index,
        materialization_id: materialization,
        provenance: materialization_instruction.provenance.clone(),
        operand: *operand,
        value,
        row: rewritten_row,
    })
}

pub(crate) fn rewritten(admitted: &Admission<'_>) -> SelectedInstruction {
    SelectedInstruction {
        id: admitted.materialization_id,
        kind: SelectedInstructionKind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                admitted.value,
            )
            .expect("selected immediate fits 64 bits"),
        },
        constraint: admitted.row.key,
        operands: (vec![admitted.operand]).into(),
        implicit_uses: admitted.row.implicit_uses.as_slice().into(),
        implicit_defs: admitted.row.implicit_defs.as_slice().into(),
        clobbers: admitted.row.clobbers.as_slice().into(),
        provenance: admitted.provenance.clone(),
    }
}
