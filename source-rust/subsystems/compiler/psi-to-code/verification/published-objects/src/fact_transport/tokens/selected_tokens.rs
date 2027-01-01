use super::backed_facts::integer_value_to_i128;
use super::exact_tokens::{ProofKey, proof_key};
use super::legalized_tokens::lookup_integer_constant;
use super::operands::{ExactDefinition, OperandDefinitions};
use super::{
    ExactArithmeticKind, ExactOperationTokenRecord, FactTransportAuditReport,
    FactTransportViolation, sort_by_key_if_needed,
};
use legalized_operations::LegalizedOperationPlan;
use selected_instructions::{
    SelectedFunction, SelectedInstructionKind, SelectedInstructionPlan, VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerSign, MachineId, ObligationId, ScalarType, ValueId};
use terminal_psi::TerminalModule;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct SelectedExactTokenRecord {
    pub(super) record: ExactOperationTokenRecord,
    pub(super) literals: [Option<i128>; 2], // Immediate or locally materialized constant values for `[left, right]`.
}

/// Account for both operands of every selected exact operation. A register
/// without a source is never a wildcard. A literal can be an immediate or
/// the value of a materialization used by this instruction.
pub(super) fn restore_operands(
    original: &ExactOperationTokenRecord,
    selected: &mut SelectedExactTokenRecord,
    integer_constants: &[(MachineId, ValueId, i128)],
) -> bool {
    use ExactArithmeticKind::{Add, Subtract};
    let record = &mut selected.record;
    let [left, mut right] = selected.literals;
    // Selection may emit x - c for x + (-c), or x + c for x - (-c).
    // Check the original negative literal before accepting the new opcode.
    if matches!(
        (original.operator, record.operator),
        (Add, Subtract) | (Subtract, Add)
    ) && let Some(positive) = right
        && positive > 0
    {
        right = Some(-positive);
        record.operator = original.operator;
    }
    let resolve = |actual: Option<ValueId>,
                   literal: Option<i128>,
                   expected: Option<ValueId>,
                   other: Option<ValueId>| {
        let Some(number) = literal else { return actual };
        let agrees = |value| {
            lookup_integer_constant(integer_constants, original.machine, value) == Some(number)
        };
        expected
            .filter(|&id| agrees(id))
            .or_else(|| other.filter(|&id| original.operator.is_commutative() && agrees(id)))
    };
    record.left_value = resolve(
        record.left_value,
        left,
        original.left_value,
        original.right_value,
    );
    record.right_value = resolve(
        record.right_value,
        right,
        original.right_value,
        original.left_value,
    );
    record.left_value.is_some() && record.right_value.is_some()
}

pub(super) fn extract_selected_exact_instruction_details(
    kind: SelectedInstructionKind,
) -> Option<(
    ExactArithmeticKind,
    ObligationId,
    selected_instructions::ExactFactHandle,
    bool,
    Option<i128>,
    Option<IntegerSign>,
)> {
    // Only the 13 Exact* variants out of the full target SelectedInstructionKind
    // catalog carry exact-arithmetic obligation tokens.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        SelectedInstructionKind::ExactAddI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Add,
            obligation,
            accepted_fact,
            false,
            None,
            None,
        )),
        SelectedInstructionKind::ExactSubtractI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Subtract,
            obligation,
            accepted_fact,
            false,
            None,
            None,
        )),
        SelectedInstructionKind::ExactMultiplyI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Multiply,
            obligation,
            accepted_fact,
            false,
            None,
            None,
        )),
        SelectedInstructionKind::ExactAddI64Immediate {
            immediate,
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Add,
            obligation,
            accepted_fact,
            true,
            integer_value_to_i128(immediate.into_integer_value()),
            None,
        )),
        SelectedInstructionKind::ExactSubtractI64Immediate {
            immediate,
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Subtract,
            obligation,
            accepted_fact,
            true,
            integer_value_to_i128(immediate.into_integer_value()),
            None,
        )),
        SelectedInstructionKind::ExactMultiplyI64Immediate {
            immediate,
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Multiply,
            obligation,
            accepted_fact,
            true,
            Some(i128::from(immediate)),
            None,
        )),
        SelectedInstructionKind::ExactDivideU64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Divide,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Unsigned),
        )),
        SelectedInstructionKind::ExactDivideI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Divide,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Signed),
        )),
        SelectedInstructionKind::ExactRemainderU64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Remainder,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Unsigned),
        )),
        SelectedInstructionKind::ExactRemainderI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::Remainder,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Signed),
        )),
        SelectedInstructionKind::ExactShiftLeftI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::ShiftLeft,
            obligation,
            accepted_fact,
            false,
            None,
            None,
        )),
        SelectedInstructionKind::ExactShiftRightI64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::ShiftRight,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Signed),
        )),
        SelectedInstructionKind::ExactShiftRightU64 {
            obligation,
            accepted_fact,
        } => Some((
            ExactArithmeticKind::ShiftRight,
            obligation,
            accepted_fact,
            false,
            None,
            Some(IntegerSign::Unsigned),
        )),
        SelectedInstructionKind::Bmi2ExactShiftI64 {
            direction,
            obligation,
            accepted_fact,
        } => {
            let (kind, sign) = match direction {
                selected_instructions::instructions::Bmi2ShiftDirection::Left => {
                    (ExactArithmeticKind::ShiftLeft, None)
                }
                selected_instructions::instructions::Bmi2ShiftDirection::RightLogical => {
                    (ExactArithmeticKind::ShiftRight, Some(IntegerSign::Unsigned))
                }
                selected_instructions::instructions::Bmi2ShiftDirection::RightArithmetic => {
                    (ExactArithmeticKind::ShiftRight, Some(IntegerSign::Signed))
                }
            };
            Some((kind, obligation, accepted_fact, false, None, sign))
        }
        _ => None,
    }
}

pub(super) fn extract_selected_exact_instruction(
    kind: SelectedInstructionKind,
) -> Option<(
    ExactArithmeticKind,
    ObligationId,
    selected_instructions::ExactFactHandle,
    bool,
    Option<i128>,
)> {
    let (operator, obligation, accepted_fact, is_immediate, immediate, _) =
        extract_selected_exact_instruction_details(kind)?;
    Some((operator, obligation, accepted_fact, is_immediate, immediate))
}

/// Optimization can reuse a temporary for an exact result or materialize a
/// constant outside the arithmetic instruction. Recover the producer only
/// from a unique earlier definition in this block.
fn temporary_producer<'a>(
    function: &SelectedFunction,
    block: &'a selected_instructions::SelectedBlock,
    position: usize,
    id: selected_instructions::VirtualRegisterId,
) -> Option<(&'a selected_instructions::SelectedInstruction, ScalarType)> {
    let register = function.virtual_register(id)?;
    let VirtualRegisterOrigin::InstructionScratch { instruction, .. } = register.origin else {
        return None;
    };
    let at = function
        .blocks
        .instruction_index_in_block(function.block_index(block.id)?, instruction)?;
    if at >= position {
        return None;
    }
    let producer = &block.instructions[at];
    if !producer.vreg_defs().eq([id])
        || block.instructions[at + 1..position]
            .iter()
            .any(|later| later.vreg_defs().any(|def| def == id))
    {
        return None;
    }
    Some((producer, register.scalar_type))
}

/// Verify that one source exact definition matches the selected word signedness.
fn verify_exact_definition_word(
    definition: &ExactDefinition,
    kind: SelectedInstructionKind,
) -> Result<(), &'static str> {
    let Some(selected_sign) =
        extract_selected_exact_instruction_details(kind).and_then(|(_, _, _, _, _, sign)| sign)
    else {
        return Ok(());
    };
    let Some(integer) = definition.scalar_type.as_integer() else {
        return Err("non-integer exact result");
    };
    if integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed || integer.bits() > 64 {
        return Err("exact result is not a fixed integer word");
    }
    // Zero extension keeps every narrow unsigned value nonnegative in a
    // signed word. Sign extension does not provide the converse guarantee.
    let fits_both = integer.sign() == IntegerSign::Unsigned && integer.bits() < 64;
    if !fits_both && integer.sign() != selected_sign {
        return Err("exact word signedness changed");
    }
    Ok(())
}

/// A proof key identifies the source operation. Multiple inlined copies of the
/// same callee site share one proof key and must agree on their result word type
/// before signedness verification accepts the selected instruction.
fn checked_exact_definitions_word<'a, 'source>(
    definitions: &'a [&'source ExactDefinition],
    key: ProofKey,
    kind: SelectedInstructionKind,
) -> Result<&'a [&'source ExactDefinition], &'static str> {
    let start = definitions.partition_point(|row| proof_key(&row.token) < key);
    let end = start
        + definitions[start..]
            .iter()
            .take_while(|row| proof_key(&row.token) == key)
            .count();
    let matches = &definitions[start..end];
    let Some(&first) = matches.first() else {
        // Some selected operations are backed by non-exact source operations.
        // The caller must still reconcile these against their own evidence.
        return Ok(matches);
    };
    if matches
        .iter()
        .any(|row| row.scalar_type != first.scalar_type)
    {
        return Err("ambiguous exact definition");
    }
    verify_exact_definition_word(first, kind)?;
    Ok(matches)
}

pub(super) fn temporary_exact_result(
    payloads: &selected_instructions::SelectedPayloads,
    definitions: &[&ExactDefinition],
    machine: MachineId,
    kind: SelectedInstructionKind,
    scalar: ScalarType,
) -> Option<ValueId> {
    let (operator, obligation, accepted, _, _) = extract_selected_exact_instruction(kind)?;
    let key = (
        machine,
        obligation,
        payloads.exact_facts.get(accepted)?.bytes(),
    );
    let matches = checked_exact_definitions_word(definitions, key, kind).ok()?;
    let &[definition] = matches else {
        return None;
    };
    (definition.token.operator == operator && definition.scalar_type.as_checking() == scalar)
        .then_some(definition.value)
}

/// Strength reduction may leave x + (x << k) in a temporary. Recover an
/// exact product only when the original operation and result are among the
/// producer's origins and the two terms use the same typed word.
pub(super) fn shifted_product(
    definitions: &[ExactDefinition],
    constants: &[(MachineId, ValueId, i128)],
    machine: MachineId,
    provenance: &selected_instructions::SelectedInstructionProvenance,
    scalar: ScalarType,
    input: ValueId,
    shift: u8,
) -> Option<ValueId> {
    let ScalarType::Integer(word) = scalar else {
        return None;
    };
    if word.bits() != Some(64) || shift >= 64 {
        return None;
    }
    let multiplier = 1 + (1_i128 << shift);
    let matches_operands = |variable, literal: Option<ValueId>| {
        variable == Some(input)
            && literal.and_then(|value| lookup_integer_constant(constants, machine, value))
                == Some(multiplier)
    };
    let start = definitions.partition_point(|row| row.token.machine < machine);
    let mut products = definitions[start..]
        .iter()
        .take_while(|row| row.token.machine == machine)
        .filter(|row| {
            let token = row.token;
            token.operator == ExactArithmeticKind::Multiply
                && row.scalar_type.as_checking() == scalar
                && provenance.values_slice().contains(&row.value)
                && provenance.operations_slice().contains(&row.operation)
                && (matches_operands(token.left_value, token.right_value)
                    || matches_operands(token.right_value, token.left_value))
        });
    let product = products.next()?.value;
    products.next().is_none().then_some(product)
}

pub(super) fn audit_selected_word(
    definitions: &[&ExactDefinition],
    key: ProofKey,
    operator: ExactArithmeticKind,
    kind: SelectedInstructionKind,
    report: &mut FactTransportAuditReport,
) -> Result<(), ()> {
    if matches!(
        operator,
        ExactArithmeticKind::Divide
            | ExactArithmeticKind::Remainder
            | ExactArithmeticKind::ShiftRight
    ) && let Err(reason) = checked_exact_definitions_word(definitions, key, kind)
    {
        report.exact_tokens_in += 1;
        report.exact_tokens_substituted += 1;
        report
            .violations
            .push(FactTransportViolation::SilentSubstitution {
                stage_boundary: "stage04_to_stage06",
                machine: key.0,
                detail: format!("{reason} on {operator:?} for {:?}", key.1).into(),
            });
        return Err(());
    }
    Ok(())
}

pub(super) fn exact_operand_sources(
    function: &SelectedFunction,
    source_machine: MachineId,
    definitions: &OperandDefinitions,
) -> Vec<Option<ValueId>> {
    let mut source_values = build_vreg_source_value_table(function);
    let start = definitions
        .hoisted
        .partition_point(|row| row.0 < source_machine);
    for &(_, register, value) in definitions.hoisted[start..]
        .iter()
        .take_while(|row| row.0 == source_machine)
    {
        if let Some(slot @ None) = source_values.get_mut(register.0 as usize) {
            *slot = Some(value);
        }
    }
    source_values
}

pub(super) fn collect_selected_exact_tokens(
    _terminal_module: &TerminalModule,
    _legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    definitions: &OperandDefinitions,
    constants: &[(MachineId, ValueId, i128)],
    report: &mut FactTransportAuditReport,
) -> Vec<SelectedExactTokenRecord> {
    let mut exact: Vec<_> = definitions.arithmetic.iter().collect();
    sort_by_key_if_needed(&mut exact, |row| proof_key(&row.token));
    let mut tokens = Vec::new();
    for function in selected_plan.functions.iter() {
        let source_machine = selected_plan.contracts.original_machine(function.machine);
        let source_values = exact_operand_sources(function, source_machine, definitions);
        for block in &function.blocks {
            for (position, instruction) in block.instructions.iter().enumerate() {
                if let Some((operator, obligation, accepted_fact, is_immediate, immediate)) =
                    extract_selected_exact_instruction(instruction.kind)
                {
                    // Abstract inlining already lowered inlined operations into
                    // `source_machine`'s Stage 04 slab, so legalized exact
                    // tokens, `ValueId`s, operand definitions, backed facts,
                    // and integer constants are all keyed by `source_machine`.
                    // Stage 00 provenance attribution separately reads
                    // `inlined_obligations()` in `provenance.rs`.
                    let owner_machine = source_machine;
                    let Some(&accepted_fact) = function.payloads.exact_facts.get(accepted_fact)
                    else {
                        report.exact_tokens_in += 1;
                        report.exact_tokens_substituted += 1;
                        report
                            .violations
                            .push(FactTransportViolation::SilentSubstitution {
                                stage_boundary: "stage04_to_stage06",
                                machine: owner_machine,
                                detail: "invalid selected fact handle".into(),
                            });
                        continue;
                    };
                    if audit_selected_word(
                        &exact,
                        (owner_machine, obligation, accepted_fact.bytes()),
                        operator,
                        instruction.kind,
                        report,
                    )
                    .is_err()
                    {
                        continue;
                    }
                    let mut read_values = [None, None];
                    let mut literals = [None, None];
                    for (slot, id) in instruction.vreg_uses().take(2).enumerate() {
                        read_values[slot] = source_values.get(id.0 as usize).copied().flatten();
                        if read_values[slot].is_none()
                            && let Some((producer, scalar)) =
                                temporary_producer(function, block, position, id)
                        {
                            if let SelectedInstructionKind::MaterializeI64 { value } = producer.kind
                            {
                                literals[slot] = integer_value_to_i128(value.into_integer_value());
                            } else if let SelectedInstructionKind::AddShiftedLeftI64 { shift } =
                                producer.kind
                            {
                                let mut terms = producer.vreg_uses();
                                if let Some(input) = terms.next()
                                    && terms.eq([input])
                                    && let Some(reg) = function.virtual_register(input)
                                    && reg.scalar_type == scalar
                                    && let Some(&Some(value)) = source_values.get(input.0 as usize)
                                {
                                    read_values[slot] = shifted_product(
                                        &definitions.arithmetic,
                                        constants,
                                        owner_machine,
                                        &producer.provenance,
                                        scalar,
                                        value,
                                        shift,
                                    );
                                }
                            } else {
                                read_values[slot] = temporary_exact_result(
                                    &function.payloads,
                                    &exact,
                                    owner_machine,
                                    producer.kind,
                                    scalar,
                                );
                            }
                        }
                    }
                    if is_immediate {
                        literals[1] = immediate;
                    }
                    let (left_value, right_value) = if is_immediate {
                        (read_values[0], None)
                    } else {
                        (read_values[0], read_values[1])
                    };
                    tokens.push(SelectedExactTokenRecord {
                        record: ExactOperationTokenRecord {
                            machine: owner_machine,
                            operator,
                            obligation,
                            accepted_fact,
                            left_value,
                            right_value,
                        },
                        literals,
                    });
                }
            }
        }
    }
    tokens
}

pub(super) fn build_vreg_source_value_table(function: &SelectedFunction) -> Vec<Option<ValueId>> {
    let max_register_slot = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize)
        .max()
        .map_or(0, |highest| highest + 1);
    let mut table = vec![None; max_register_slot];
    for register in &function.virtual_registers {
        let source_value = match register.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::InstructionResult { source_value, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { source_value, .. } => Some(source_value),
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => None,
        };
        table[register.id.0 as usize] = source_value;
    }
    // Propagate source values across CopyI64 instructions so copies preserve operand identity.
    for block in &function.blocks {
        for instruction in &block.instructions {
            if matches!(instruction.kind, SelectedInstructionKind::CopyI64)
                && let (Some(source_register), Some(destination_register)) = (
                    instruction.vreg_uses().next(),
                    instruction.vreg_defs().next(),
                )
                && let Some(source_value) = table.get(source_register.0 as usize).copied().flatten()
                && let Some(destination_slot) = table.get_mut(destination_register.0 as usize)
                && destination_slot.is_none()
            {
                *destination_slot = Some(source_value);
            }
        }
    }
    table
}
