// Diamond arm safety checks, flag liveness, arm shared-def lowering, and branch extraction.
// Mirrors Omega `control_flow/if-convert/arm_lowering_and_branch_extract.omg`.

use super::super::licm::owns_only_obligation;
use super::super::literal_speculation::LiteralSpeculationSite;
use super::diamond_rewrite::{collect_resolved_subst_targets, resolve_subst_vreg};
use super::*;
use operation_evidence::value_ranges::{ValueOrder, ValueRange};
use selected_instructions::{
    ObligationSafety, SelectI64Condition, SelectedCasePayloadTransport,
    SelectedStructuralTransport, SelectedValueRanges,
};

pub(super) fn local_frame_store_target(
    kind: SelectedInstructionKind,
) -> Option<(LocalStorageSlotId, u32, u8)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted integer local-frame store recognizer; non-integer stores return None.
    match kind {
        SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, byte_offset, 8)),
        SelectedInstructionKind::Store32Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, byte_offset, 4)),
        SelectedInstructionKind::Store16Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, byte_offset, 2)),
        SelectedInstructionKind::Store8Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset,
        } => Some((slot, byte_offset, 1)),
        _ => None,
    }
}

pub(super) fn local_frame_load_matches(
    kind: SelectedInstructionKind,
    slot: LocalStorageSlotId,
    byte_offset: u32,
    width: u8,
    stored_is_bool_01: bool,
) -> bool {
    match (width, kind) {
        (
            8,
            SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(load_slot),
                byte_offset: load_off,
            },
        ) => load_slot == slot && load_off == byte_offset,
        (
            4,
            SelectedInstructionKind::Load32Frame {
                slot: FrameStorageSlotId::Local(load_slot),
                byte_offset: load_off,
            },
        ) if stored_is_bool_01 => load_slot == slot && load_off == byte_offset,
        (
            2,
            SelectedInstructionKind::Load16Frame {
                slot: FrameStorageSlotId::Local(load_slot),
                byte_offset: load_off,
            },
        ) if stored_is_bool_01 => load_slot == slot && load_off == byte_offset,
        (
            1,
            SelectedInstructionKind::Load8Frame {
                slot: FrameStorageSlotId::Local(load_slot),
                byte_offset: load_off,
            },
        ) if stored_is_bool_01 => load_slot == slot && load_off == byte_offset,
        _ => false,
    }
}

pub(super) fn lookup_const_01(
    virtual_register: VirtualRegisterId,
    instruction_slices: &[&[SelectedInstruction]],
) -> Option<u8> {
    for slice in instruction_slices {
        for inst in *slice {
            if let SelectedInstructionKind::MaterializeI64 { value } = inst.kind
                && inst.operands.len() == 1
                && inst.operands[0].access == RegisterOperandAccess::Def
                && inst.operands[0].virtual_register == virtual_register
                && inst.operands[0].fixed_view.is_none()
                && inst.operands[0].tied_to.is_none()
                && !inst.provenance.has_any_obligations()
            {
                return match value {
                    IntegerValue::Unsigned(0) | IntegerValue::Signed(0) => Some(0),
                    IntegerValue::Unsigned(1) | IntegerValue::Signed(1) => Some(1),
                    IntegerValue::Unsigned(_) | IntegerValue::Signed(_) => None,
                };
            }
        }
    }
    None
}

pub(super) fn materialize_boolean_for_select(
    cond: SelectI64Condition,
    true_const: Option<u8>,
    false_const: Option<u8>,
) -> Option<SelectedInstructionKind> {
    let eff = match (true_const, false_const) {
        (Some(1), Some(0)) => cond,
        (Some(0), Some(1)) => cond.invert(),
        _ => return None,
    };
    match eff {
        SelectI64Condition::Equal => Some(SelectedInstructionKind::MaterializeBooleanEqual),
        SelectI64Condition::NotEqual => Some(SelectedInstructionKind::MaterializeBooleanNotEqual),
        SelectI64Condition::U64LessThan => {
            Some(SelectedInstructionKind::MaterializeBooleanU64LessThan)
        }
        SelectI64Condition::I64LessThan => {
            Some(SelectedInstructionKind::MaterializeBooleanI64LessThan)
        }
        SelectI64Condition::U64LessOrEqual => {
            Some(SelectedInstructionKind::MaterializeBooleanU64LessOrEqual)
        }
        SelectI64Condition::I64LessOrEqual => {
            Some(SelectedInstructionKind::MaterializeBooleanI64LessOrEqual)
        }
        SelectI64Condition::U64GreaterOrEqual
        | SelectI64Condition::I64GreaterOrEqual
        | SelectI64Condition::U64GreaterThan
        | SelectI64Condition::I64GreaterThan => None,
    }
}

pub(super) fn find_trailing_flag_group_start<'a>(
    header_insts: &[SelectedInstruction],
    nzcv_units: &[register_model::RegisterUnitId],
    arm_insts: impl Iterator<Item = &'a SelectedInstruction>,
) -> Option<usize> {
    if header_insts.is_empty() {
        return None;
    }
    let mut instruction_index = header_insts.len();
    let mut tail_defs = SmallVregSet::new();
    while instruction_index > 0 {
        instruction_index -= 1;
        let instruction = &header_insts[instruction_index];
        if is_pure_flag_setter(instruction)
            && instruction.implicit_uses.is_empty()
            && nzcv_units
                .iter()
                .all(|unit| instruction.implicit_defs.contains(unit))
        {
            if tail_defs.is_empty() {
                return Some(instruction_index);
            }
            for arm_instruction in arm_insts {
                for operand in &arm_instruction.operands {
                    if operand.access != RegisterOperandAccess::Def
                        && tail_defs.contains(&operand.virtual_register)
                    {
                        return None;
                    }
                }
            }
            return Some(instruction_index);
        }
        let can_step_past = (is_pure_flag_consumer(&instruction.kind)
            || matches!(
                instruction.kind,
                SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::MaterializeI64 { .. }
                    | SelectedInstructionKind::AddressOffset { .. }
            ))
            && instruction.implicit_defs.is_empty()
            && instruction.clobbers.is_empty();
        if !can_step_past {
            return None;
        }
        for operand in &instruction.operands {
            if operand.access != RegisterOperandAccess::Use {
                tail_defs.insert(operand.virtual_register);
            }
        }
    }
    None
}

pub(super) fn is_pure_flag_setter(instruction: &SelectedInstruction) -> bool {
    instruction.kind.is_pure_flag_setter()
        && instruction
            .operands
            .iter()
            .all(|operand| operand.access == RegisterOperandAccess::Use)
}

pub(super) fn is_pure_flag_consumer(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::SelectI64 { .. }
            | SelectedInstructionKind::MaterializeBooleanEqual
            | SelectedInstructionKind::MaterializeBooleanNotEqual
            | SelectedInstructionKind::MaterializeBooleanU64LessThan
            | SelectedInstructionKind::MaterializeBooleanI64LessThan
            | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
            | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
    )
}

pub(super) fn is_pure_flag_updater(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::ConditionalCompareI64 { .. }
            | SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
    )
}

pub(in crate::selected_rewrites::vector_promotion) fn is_unconditionally_total_imm_shift(
    kind: &SelectedInstructionKind,
) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::ShiftLeftI64Immediate { shift }
            | SelectedInstructionKind::ShiftRightU64Immediate { shift }
            | SelectedInstructionKind::ShiftRightI64Immediate { shift }
            if *shift < 64
    )
}

pub(super) struct ArmSpeculationContext<'a, 'b> {
    pub(super) literal: Option<&'a LiteralSpeculationSite<'b, 'b>>,
    pub(super) ordered_difference_pair: Option<(VirtualRegisterId, VirtualRegisterId)>,
    pub(super) header: SelectedBlockId,
    pub(super) header_facts: &'a dyn Fn(VirtualRegisterId) -> Option<&'a SelectedValueRanges>,
    pub(super) has_feature_probe: bool,
}

pub(super) fn ordered_difference_compared_pair(
    cond: SelectI64Condition,
    header_insts: &[SelectedInstruction],
    trailing_flag_group_start: Option<usize>,
) -> Option<(VirtualRegisterId, VirtualRegisterId)> {
    let is_ordering = matches!(
        cond,
        SelectI64Condition::U64LessThan
            | SelectI64Condition::U64LessOrEqual
            | SelectI64Condition::U64GreaterThan
            | SelectI64Condition::U64GreaterOrEqual
            | SelectI64Condition::I64LessThan
            | SelectI64Condition::I64LessOrEqual
            | SelectI64Condition::I64GreaterThan
            | SelectI64Condition::I64GreaterOrEqual
    );
    if !is_ordering {
        return None;
    }
    let comparison_instruction = header_insts.get(trailing_flag_group_start?)?;
    if comparison_instruction.kind != SelectedInstructionKind::CompareI64 {
        return None;
    }
    let [left, right] = comparison_instruction.operands.as_slice() else {
        return None;
    };
    let left_register = left.virtual_register;
    let right_register = right.virtual_register;
    (left_register != right_register).then_some((left_register, right_register))
}

/// Ordered-difference arms (`a >= b ? a - b : b - a`) compute an exact
/// subtraction over the exact register pair compared by the diamond's header.
/// Hardware 64-bit subtraction never traps, and admitting only the instruction's
/// own exact-subtraction obligation lets if-conversion expose the symmetric
/// `SelectI64` pattern without speculating unrelated branch-guarded obligations.
fn is_ordered_difference_exact_subtract(
    instruction: &SelectedInstruction,
    compared_pair: Option<(VirtualRegisterId, VirtualRegisterId)>,
    vreg_info: &DenseIdMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
) -> bool {
    let Some((first, second)) = compared_pair else {
        return false;
    };
    let SelectedInstructionKind::ExactSubtractI64 { obligation, .. } = instruction.kind else {
        return false;
    };
    let [left, right, output] = instruction.operands.as_slice() else {
        return false;
    };
    let Some(output_info @ &(_, ScalarType::Integer(integer))) =
        vreg_info.get(&output.virtual_register)
    else {
        return false;
    };
    let matches_pair = (left.virtual_register == first && right.virtual_register == second)
        || (left.virtual_register == second && right.virtual_register == first);
    matches_pair
        && left.access == RegisterOperandAccess::Use
        && right.access == RegisterOperandAccess::Use
        && output.access == RegisterOperandAccess::Def
        && integer.bits().is_some_and(|bits| bits <= 64)
        && vreg_info.get(&left.virtual_register) == Some(output_info)
        && vreg_info.get(&right.virtual_register) == Some(output_info)
        && owns_only_obligation(instruction, obligation)
}

/// Both operands and the result must retain their original integer domain.
/// Only header facts may justify an operation on the newly exposed path.
struct IntegerInputs {
    carrier: ValueRange,
    width: u16,
    left: Option<ValueRange>,
    right: ValueRange,
    order: ValueOrder,
}

fn integer_inputs(
    instruction: &SelectedInstruction,
    vreg_info: &DenseIdMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    speculation: &ArmSpeculationContext<'_, '_>,
    safety: ObligationSafety,
) -> Option<IntegerInputs> {
    use SelectedInstructionKind as Kind;
    let (output, inputs) = instruction.operands.split_last()?;
    let (left, rest) = inputs.split_first()?;
    let &(_, scalar_type @ ScalarType::Integer(integer)) =
        vreg_info.get(&output.virtual_register)?
    else {
        return None;
    };
    if output.access != RegisterOperandAccess::Def
        || inputs
            .iter()
            .any(|operand| operand.access != RegisterOperandAccess::Use)
        || vreg_info.get(&left.virtual_register) != vreg_info.get(&output.virtual_register)
    {
        return None;
    }
    let carrier = ValueRange::from_scalar_type(scalar_type)?;
    // Decode the accepted token and encoded operand. Inline traps have no
    // accepted token and need an extra scratch definition. They cannot
    // participate in this single-result rewrite.
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "reject unknown guarded operand encodings"
    )]
    let (obligation, immediate) = match instruction.kind {
        Kind::ExactAddI64Immediate {
            obligation,
            immediate,
            ..
        }
        | Kind::ExactSubtractI64Immediate {
            obligation,
            immediate,
            ..
        } => {
            let value = match immediate {
                IntegerValue::Signed(value) => value,
                IntegerValue::Unsigned(value) => i128::try_from(value).ok()?,
            };
            (obligation, Some(value))
        }
        Kind::ExactMultiplyI64Immediate {
            obligation,
            immediate,
            ..
        } => (obligation, Some(i128::from(immediate))),
        Kind::ExactAddI64 { obligation, .. }
        | Kind::ExactSubtractI64 { obligation, .. }
        | Kind::ExactMultiplyI64 { obligation, .. }
        | Kind::ExactShiftLeftI64 { obligation, .. }
        | Kind::ExactShiftRightI64 { obligation, .. }
        | Kind::ExactShiftRightU64 { obligation, .. }
        | Kind::Bmi2ExactShiftI64 { obligation, .. } => (obligation, None),
        Kind::ExactDivideU64 { obligation, .. } | Kind::ExactRemainderU64 { obligation, .. }
            if integer.sign() == IntegerSign::Unsigned =>
        {
            (obligation, None)
        }
        Kind::ExactDivideI64 { obligation, .. }
        | Kind::ExactRemainderI64 { obligation, .. }
        | Kind::WrappingDivideI64 { obligation, .. }
        | Kind::WrappingRemainderI64 { obligation, .. }
            if integer.sign() == IntegerSign::Signed =>
        {
            (obligation, None)
        }
        Kind::SaturatingDivide {
            carrier,
            obligation,
            ..
        }
        | Kind::SaturatingRemainder {
            carrier,
            obligation,
            ..
        } if carrier.integer_type() == integer => (obligation, None),
        _ => return None,
    };
    if !owns_only_obligation(instruction, obligation) {
        return None;
    }
    let left_facts = (speculation.header_facts)(left.virtual_register);
    let mut order = None;
    let right = match (rest, immediate) {
        ([], Some(value)) => ValueRange::new(value, value)?,
        ([right], None) => {
            let &(_, right_type @ ScalarType::Integer(_)) =
                vreg_info.get(&right.virtual_register)?
            else {
                return None;
            };
            if !matches!(safety, ObligationSafety::ShiftCountBelowWidth { .. })
                && vreg_info.get(&right.virtual_register) != vreg_info.get(&output.virtual_register)
            {
                return None;
            }
            let facts = (speculation.header_facts)(right.virtual_register)?;
            // A relation requires two live-ins. It can stand alone without
            // interval rows, in which case each operand spans its full type.
            if left_facts.is_some() && matches!(instruction.kind, Kind::ExactSubtractI64 { .. }) {
                order = facts.order_at_block(
                    left.virtual_register,
                    right.virtual_register,
                    speculation.header,
                );
            }
            let range = facts
                .range_at_block(right.virtual_register, speculation.header)
                .or(order.map(|_| carrier))?;
            if range.intersect(ValueRange::from_scalar_type(right_type)?) != Some(range) {
                return None;
            }
            range
        }
        _ => return None,
    };
    if immediate.is_some() && right.intersect(carrier) != Some(right) {
        return None;
    }
    let left = left_facts
        .and_then(|facts| facts.range_at_block(left.virtual_register, speculation.header))
        .or(order.map(|_| carrier));
    if left.is_some_and(|range| range.intersect(carrier) != Some(range)) {
        return None;
    }
    Some(IntegerInputs {
        carrier,
        width: integer.bits()?,
        left,
        right,
        order: order.unwrap_or(ValueOrder::ANY),
    })
}

fn exact_arithmetic_fits(
    kind: SelectedInstructionKind,
    inputs: IntegerInputs,
    signed: bool,
) -> bool {
    use SelectedInstructionKind as Kind;
    let IntegerInputs {
        carrier,
        left,
        right,
        order,
        ..
    } = inputs;
    // I64 add/subtract/multiply can transport unsigned and narrow values.
    // Check mathematical extrema before any clipping to the source carrier.
    let fits = |result| carrier.min <= result && result <= carrier.max;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "no bounds proof for unrecognized arithmetic"
    )]
    match kind {
        Kind::ExactAddI64 { .. } | Kind::ExactAddI64Immediate { .. } => {
            left.is_some_and(|value| fits(value.min + right.min) && fits(value.max + right.max))
        }
        Kind::ExactSubtractI64 { .. } | Kind::ExactSubtractI64Immediate { .. } => {
            left.is_some_and(|value| {
                // Order only bounds the sign of the difference. On signed
                // carriers the other endpoint can still overflow.
                let mut minimum = value.min - right.max;
                let mut maximum = value.max - right.min;
                if order.decides(ValueOrder::LESS) == Some(false) {
                    minimum = minimum.max(0);
                }
                if order.decides(ValueOrder::LESS_OR_EQUAL) == Some(true) {
                    maximum = maximum.min(0);
                }
                minimum <= maximum && fits(minimum) && fits(maximum)
            })
        }
        Kind::ExactMultiplyI64 { .. } | Kind::ExactMultiplyI64Immediate { .. } => {
            left.is_some_and(|value| {
                // Two u64 endpoints can overflow i128.
                [value.min, value.max].into_iter().all(|factor| {
                    [right.min, right.max]
                        .into_iter()
                        .all(|other| factor.checked_mul(other).is_some_and(fits))
                })
            })
        }
        Kind::ExactDivideI64 { .. } | Kind::ExactRemainderI64 { .. } => {
            // The quotient must be defined even for remainder.
            (right.min > 0 || right.max < 0)
                && (!signed
                    || right.min > -1
                    || right.max < -1
                    || left.is_some_and(|value| value.min > carrier.min))
        }
        _ => false,
    }
}

/// Check the operation on the entire header domain. An arm's accepted
/// obligation alone says nothing about the values on the opposite edge.
fn speculation_preserves_obligations(
    instruction: &SelectedInstruction,
    vreg_info: &DenseIdMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    speculation: &ArmSpeculationContext<'_, '_>,
) -> bool {
    let properties = instruction.kind.algebraic_properties();
    // A runtime CPU probe may have established a feature on the arm alone.
    if speculation.has_feature_probe
        && (properties.required_x86_feature.is_some()
            || properties.required_aarch64_feature.is_some())
    {
        return false;
    }
    let inputs = || {
        integer_inputs(
            instruction,
            vreg_info,
            speculation,
            properties.obligation_safety,
        )
    };
    match properties.obligation_safety {
        ObligationSafety::MemoryOrBarrier => false,
        ObligationSafety::AlwaysTotal => {
            if !properties.is_pure_value_op || !instruction.provenance.has_any_obligations() {
                return properties.is_pure_value_op;
            }
            // A lowered constant shift may retain its discharged count
            // obligation. It cannot discharge unrelated obligations.
            let provenance = &instruction.provenance;
            let (([obligation], []) | ([], [(_, obligation)])) = (
                provenance.obligations.as_slice(),
                provenance.inlined_obligations(),
            ) else {
                return false;
            };
            is_unconditionally_total_imm_shift(&instruction.kind)
                && owns_only_obligation(instruction, *obligation)
        }
        ObligationSafety::ShiftCountBelowWidth { width_bits } => inputs().is_some_and(|values| {
            let limit = values.width.min(u16::from(width_bits));
            let count = values.right;
            count.min >= 0
                && count.max < i128::from(limit)
                && (!properties.requires_shift_result_proof
                    || values.left.is_some_and(|value| {
                        value.min >= values.carrier.min >> count.max
                            && value.max <= values.carrier.max >> count.max
                    }))
        }),
        ObligationSafety::ExactIntArithmetic { signed } => {
            is_ordered_difference_exact_subtract(
                instruction,
                speculation.ordered_difference_pair,
                vreg_info,
            ) || inputs()
                .is_some_and(|values| exact_arithmetic_fits(instruction.kind, values, signed))
        }
        ObligationSafety::DivisionByNonZero => {
            inputs().is_some_and(|values| values.right.min > 0 || values.right.max < 0)
        }
    }
}

pub(super) fn successor_is_plain(succ: &selected_instructions::SelectedSuccessor) -> bool {
    succ.structural_case.as_ref().is_none_or(|case| {
        case.cleanup_actions.is_empty()
            && case
                .payloads
                .iter()
                .all(|payload| matches!(payload.transport, SelectedCasePayloadTransport::Unused))
    }) && succ
        .structural_bindings
        .iter()
        .all(|sb| matches!(sb.transport, SelectedStructuralTransport::Unused))
}

pub(super) fn compute_flags_live_on_entry(
    blocks: &selected_instructions::SelectedBlocks,
    index_by_id: &DenseIdMap<SelectedBlockId, usize>,
    flag_units: &[register_model::RegisterUnitId],
    block_states: &mut [BlockIfConvertState],
) {
    if flag_units.is_empty() || blocks.is_empty() {
        return;
    }
    let touches_flags = |units: &[register_model::RegisterUnitId]| {
        units.iter().any(|unit| flag_units.contains(unit))
    };
    let mut pending: Vec<usize> = Vec::new();
    for (block_index, block) in blocks.iter().enumerate() {
        let mut reads_before_write = false;
        let mut block_passes = true;
        for instruction in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            if touches_flags(&instruction.implicit_uses) {
                reads_before_write = true;
                block_passes = false;
                break;
            }
            if touches_flags(&instruction.implicit_defs) || touches_flags(&instruction.clobbers) {
                block_passes = false;
                break;
            }
        }
        if block_passes
            && terminator_successors(&block.terminator)
                .iter()
                .any(|succ| index_by_id.get(&succ.block).is_none())
        {
            reads_before_write = true;
            block_passes = false;
        }
        block_states[block_index].set_flags_live_in(reads_before_write);
        block_states[block_index].set_passes_flags(block_passes);
        if reads_before_write {
            pending.push(block_index);
        }
    }
    if !pending.is_empty() {
        // Build flat CSR predecessor edges directly using `flag_pred_start`/`flag_pred_end`.
        for (block_index, block) in blocks.iter().enumerate() {
            if !block_states[block_index].passes_flags() {
                continue;
            }
            for succ in terminator_successors(&block.terminator) {
                if let Some(&target) = index_by_id.get(&succ.block) {
                    block_states[target].flag_pred_end += 1;
                }
            }
        }
        let mut total = 0u32;
        for state in block_states.iter_mut() {
            let count = state.flag_pred_end;
            state.flag_pred_start = total;
            state.flag_pred_end = total;
            total += count;
        }
        let mut pred_sources = vec![0usize; total as usize];
        for (block_index, block) in blocks.iter().enumerate() {
            if !block_states[block_index].passes_flags() {
                continue;
            }
            for succ in terminator_successors(&block.terminator) {
                if let Some(&target) = index_by_id.get(&succ.block) {
                    let slot = block_states[target].flag_pred_end as usize;
                    pred_sources[slot] = block_index;
                    block_states[target].flag_pred_end += 1;
                }
            }
        }
        while let Some(block_index) = pending.pop() {
            let start = block_states[block_index].flag_pred_start as usize;
            let end = block_states[block_index].flag_pred_end as usize;
            for &pred in &pred_sources[start..end] {
                if !block_states[pred].is_flags_live_in() {
                    block_states[pred].set_flags_live_in(true);
                    pending.push(pred);
                }
            }
        }
    }
}

pub(super) fn work_units(work: &[operation_evidence::provenance::WorkSettlement]) -> u64 {
    work.iter().map(|site| site.units).sum()
}

pub(super) fn bindings_all_unused(bindings: &[SelectedValueBinding]) -> bool {
    bindings
        .iter()
        .all(|binding| binding.transport == SelectedValueTransport::Unused)
}

pub(super) fn count_non_copy(instructions: &[SelectedInstruction]) -> usize {
    instructions
        .iter()
        .filter(|instruction| !matches!(instruction.kind, SelectedInstructionKind::CopyI64))
        .count()
}

pub(super) fn count_effective_non_copy(instructions: &[SelectedInstruction]) -> (usize, usize) {
    let mut non_copy = 0usize;
    let mut ccmp_discount = 0usize;
    for instruction in instructions {
        if matches!(instruction.kind, SelectedInstructionKind::CopyI64) {
            continue;
        }
        non_copy += 1;
        if is_pure_flag_updater(&instruction.kind) && ccmp_discount < 4 {
            ccmp_discount += 1;
        }
    }
    (non_copy - ccmp_discount, ccmp_discount)
}

pub(super) fn is_small_select_chain_immediate(value: IntegerValue) -> bool {
    match value {
        IntegerValue::Signed(raw) => (-65536..=65535).contains(&raw),
        IntegerValue::Unsigned(raw) => {
            raw <= 65535
                || (raw <= u128::from(u64::MAX) && (-65536..=65535).contains(&(raw as u64 as i64)))
        }
    }
}

pub(super) fn is_pure_select_chain_inst(instruction: &SelectedInstruction) -> bool {
    matches!(instruction.kind, SelectedInstructionKind::CopyI64)
        || is_pure_flag_setter(instruction)
        || is_pure_flag_consumer(&instruction.kind)
        || is_pure_flag_updater(&instruction.kind)
        || matches!(
            instruction.kind,
            SelectedInstructionKind::MaterializeI64 { value }
                if is_small_select_chain_immediate(value)
        )
}

pub(super) fn arm_instructions_are_safe_with_limits(
    instructions: &[SelectedInstruction],
    mem_access_insts: &DenseIdSet<SelectedInstructionId>,
    vreg_info: &DenseIdMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    gpr64_class: RegisterClassId,
    clobberable_flag_units: Option<&[register_model::RegisterUnitId]>,
    max_insts: usize,
    max_non_copy: usize,
    local_flags_defined: &mut bool,
    speculation: ArmSpeculationContext<'_, '_>,
) -> bool {
    let (eff_non_copy, ccmp_discount) = count_effective_non_copy(instructions);
    if instructions.len() > max_insts + ccmp_discount || eff_non_copy > max_non_copy {
        return false;
    }
    for instruction in instructions {
        // One narrow decision covers both rejection points below: a proved
        // in-bounds read of a published immutable literal may be speculated.
        let speculative_literal_load = speculation
            .literal
            .is_some_and(|site| site.admits(instruction));
        if !speculative_literal_load && mem_access_insts.contains(&instruction.id) {
            return false;
        }
        // Local flag chains have their own proof and no integer obligations.
        // They are not independently speculatable value instructions.
        if is_pure_flag_setter(instruction) {
            let Some(flags) = clobberable_flag_units else {
                return false;
            };
            if instruction.provenance.has_any_obligations()
                || !instruction.implicit_uses.is_empty()
                || instruction.implicit_defs.is_empty()
                || !instruction
                    .implicit_defs
                    .iter()
                    .all(|unit| flags.contains(unit))
                || !instruction.clobbers.iter().all(|unit| flags.contains(unit))
            {
                return false;
            }
            for operand in &instruction.operands {
                if operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || operand.early_clobber
                    || operand.access != RegisterOperandAccess::Use
                    || vreg_info
                        .get(&operand.virtual_register)
                        .is_none_or(|&(class, _)| class != gpr64_class)
                {
                    return false;
                }
            }
            *local_flags_defined = true;
            continue;
        }
        if is_pure_flag_updater(&instruction.kind) {
            let Some(flags) = clobberable_flag_units else {
                return false;
            };
            if instruction.provenance.has_any_obligations()
                || !*local_flags_defined
                || instruction.implicit_uses.is_empty()
                || !instruction
                    .implicit_uses
                    .iter()
                    .all(|unit| flags.contains(unit))
                || instruction.implicit_defs.is_empty()
                || !instruction
                    .implicit_defs
                    .iter()
                    .all(|unit| flags.contains(unit))
                || !instruction.clobbers.iter().all(|unit| flags.contains(unit))
            {
                return false;
            }
            for operand in &instruction.operands {
                if operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || operand.early_clobber
                    || operand.access != RegisterOperandAccess::Use
                    || vreg_info
                        .get(&operand.virtual_register)
                        .is_none_or(|&(class, _)| class != gpr64_class)
                {
                    return false;
                }
            }
            *local_flags_defined = true;
            continue;
        }
        if is_pure_flag_consumer(&instruction.kind) {
            let Some(flags) = clobberable_flag_units else {
                return false;
            };
            if instruction.provenance.has_any_obligations()
                || !*local_flags_defined
                || instruction.implicit_uses.is_empty()
                || !instruction
                    .implicit_uses
                    .iter()
                    .all(|unit| flags.contains(unit))
                || !instruction.implicit_defs.is_empty()
                || !instruction.clobbers.iter().all(|unit| flags.contains(unit))
            {
                return false;
            }
            let mut def_count = 0usize;
            for operand in &instruction.operands {
                if operand.fixed_view.is_some()
                    || operand.tied_to.is_some()
                    || (operand.access != RegisterOperandAccess::Def && operand.early_clobber)
                {
                    return false;
                }
                match operand.access {
                    RegisterOperandAccess::Def => {
                        def_count += 1;
                        if vreg_info
                            .get(&operand.virtual_register)
                            .is_none_or(|&(class, _)| class != gpr64_class)
                        {
                            return false;
                        }
                    }
                    RegisterOperandAccess::Use => {
                        if vreg_info
                            .get(&operand.virtual_register)
                            .is_none_or(|&(class, _)| class != gpr64_class)
                        {
                            return false;
                        }
                    }
                    RegisterOperandAccess::UseDef => return false,
                }
            }
            if def_count != 1 {
                return false;
            }
            if !instruction.clobbers.is_empty() {
                *local_flags_defined = false;
            }
            continue;
        }
        if !speculative_literal_load
            && !speculation_preserves_obligations(instruction, vreg_info, &speculation)
        {
            return false;
        }
        let clobbers_ok = instruction.clobbers.is_empty()
            || clobberable_flag_units
                .is_some_and(|flags| instruction.clobbers.iter().all(|unit| flags.contains(unit)));
        if !instruction.implicit_uses.is_empty()
            || !instruction.implicit_defs.is_empty()
            || !clobbers_ok
        {
            return false;
        }
        let mut def_count = 0usize;
        for operand in &instruction.operands {
            if operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || (operand.access != RegisterOperandAccess::Def && operand.early_clobber)
            {
                return false;
            }
            match operand.access {
                RegisterOperandAccess::Def => {
                    def_count += 1;
                    if vreg_info
                        .get(&operand.virtual_register)
                        .is_none_or(|&(class, _)| class != gpr64_class)
                    {
                        return false;
                    }
                }
                RegisterOperandAccess::Use => {}
                RegisterOperandAccess::UseDef => return false,
            }
        }
        if def_count != 1 {
            return false;
        }
        if !instruction.clobbers.is_empty() {
            *local_flags_defined = false;
        }
    }
    true
}

pub(super) fn arm_instructions_are_safe(
    instructions: &[SelectedInstruction],
    mem_access_insts: &DenseIdSet<SelectedInstructionId>,
    vreg_info: &DenseIdMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    gpr64_class: RegisterClassId,
    clobberable_flag_units: Option<&[register_model::RegisterUnitId]>,
    max_insts: usize,
    max_non_copy: usize,
    speculation: ArmSpeculationContext<'_, '_>,
) -> bool {
    let mut local_flags_defined = false;
    arm_instructions_are_safe_with_limits(
        instructions,
        mem_access_insts,
        vreg_info,
        gpr64_class,
        clobberable_flag_units,
        max_insts,
        max_non_copy,
        &mut local_flags_defined,
        speculation,
    )
}

/// Wrapping and saturating divisions also carry a fact about the original
/// divisor. Neither arm remapping nor join forwarding may replace that input.
pub(super) fn preserves_operand_identity(instruction: &SelectedInstruction) -> bool {
    crate::selected_rewrites::carries_exact_token(&instruction.kind)
        || (instruction.provenance.has_any_obligations()
            && instruction.kind.algebraic_properties().obligation_safety
                == ObligationSafety::DivisionByNonZero)
}

/// Lowering an arm redirects each multi-def write to a scratch register
/// (or to a copy source). Only uses following that write are renamed.
pub(super) fn collect_renamable_arm_defs(
    instructions: &[SelectedInstruction],
    multi_def_vregs: &DenseIdSet<VirtualRegisterId>,
    written: &mut SmallVregSet,
) -> bool {
    for instruction in instructions {
        if preserves_operand_identity(instruction)
            && instruction
                .vreg_uses()
                .any(|register| written.contains(&register))
        {
            return false;
        }
        for operand in &instruction.operands {
            if operand.access == RegisterOperandAccess::Def
                && multi_def_vregs.contains(&operand.virtual_register)
            {
                written.insert(operand.virtual_register);
            }
        }
    }
    true
}

pub(super) fn arm_has_mdef(
    instructions: &[SelectedInstruction],
    multi_def_vregs: &DenseIdSet<VirtualRegisterId>,
) -> bool {
    instructions.iter().any(|inst| {
        inst.operands.iter().any(|operand| {
            operand.access == RegisterOperandAccess::Def
                && multi_def_vregs.contains(&operand.virtual_register)
        })
    })
}

pub(in crate::selected_rewrites::vector_promotion) fn origin_instruction(
    origin: VirtualRegisterOrigin,
) -> Option<SelectedInstructionId> {
    match origin {
        VirtualRegisterOrigin::InstructionScratch { instruction, .. }
        | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => Some(instruction),
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => None,
    }
}

pub(super) fn rehome_origin_instruction(
    origin: &mut VirtualRegisterOrigin,
    new_instruction: SelectedInstructionId,
    new_operand: u16,
) {
    match origin {
        VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        } => {
            *instruction = new_instruction;
            *operand = new_operand;
        }
        VirtualRegisterOrigin::StructuralObservation { instruction, .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
        | VirtualRegisterOrigin::SpillAddress { instruction, .. }
        | VirtualRegisterOrigin::AbiTransport { instruction, .. }
        | VirtualRegisterOrigin::InstructionResult { instruction, .. } => {
            *instruction = new_instruction;
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::BlockParameter { .. } => {}
    }
}

/// Rewrites an arm's instructions so that any definition of a shared multi-def
/// destination `d` in `shared_mdefs` writes into a fresh temporary vreg instead
/// (or elides a pure `CopyI64(src -> d)` directly to `src`), returning the
/// rewritten instructions and a map `d -> final_arm_vreg`.
pub(super) fn lower_arm_shared_defs(
    instructions: Vec<SelectedInstruction>,
    shared_mdefs: &SmallVregSet,
    vreg_info: &DenseIdMap<VirtualRegisterId, (RegisterClassId, ScalarType)>,
    origin_vregs_by_instruction: &DenseIdMap<SelectedInstructionId, InstOriginVregs>,
    gpr64_class: RegisterClassId,
    next_vreg_id: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
    elided_inst_ids: &mut Vec<SelectedInstructionId>,
    merged_prov: &mut SelectedInstructionProvenance,
) -> (Vec<SelectedInstruction>, SmallVregRemap) {
    let mut remap = SmallVregRemap::new();
    if shared_mdefs.is_empty() {
        return (instructions, remap);
    }
    let mut out = Vec::with_capacity(instructions.len());

    for mut inst in instructions {
        // Rewrite Uses through the arm's current local remap.
        for operand in &mut inst.operands {
            if operand.access == RegisterOperandAccess::Use
                && let Some(mapped) = remap.get(operand.virtual_register)
            {
                operand.virtual_register = mapped;
            }
        }
        let def_pos = inst
            .operands
            .iter()
            .position(|operand| operand.access == RegisterOperandAccess::Def);
        if let Some(dp) = def_pos {
            let def_vreg = inst.operands[dp].virtual_register;
            if shared_mdefs.contains(&def_vreg) {
                // Pure `CopyI64(src -> def_vreg)` just binds `def_vreg -> src` with 0 instructions,
                // provided `src != def_vreg` (so the caller is guaranteed to emit a surviving
                // defining instruction for `def_vreg`) and no other virtual register's origin
                // depends on this instruction id.
                let other_origin_depends = origin_vregs_by_instruction
                    .get(&inst.id)
                    .is_some_and(|regs| regs.has_other_than(def_vreg));
                if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                    && inst.operands.len() == 2
                    && inst.operands[0].access == RegisterOperandAccess::Use
                    && inst.operands[0].virtual_register != def_vreg
                    && !shared_mdefs.contains(&inst.operands[0].virtual_register)
                    && !other_origin_depends
                    && inst.implicit_uses.is_empty()
                    && inst.implicit_defs.is_empty()
                    && inst.clobbers.is_empty()
                    && !inst.provenance.has_any_obligations()
                    && inst.provenance.edges.is_empty()
                    && inst.provenance.work_settles_only_claimed_sites()
                {
                    let source = inst.operands[0].virtual_register;
                    elided_inst_ids.push(inst.id);
                    merge_provenance_data(merged_prov, inst.provenance);
                    remap.insert(def_vreg, source);
                    continue;
                }
                let fresh = VirtualRegisterId(*next_vreg_id);
                *next_vreg_id += 1;
                let scalar_type = vreg_info
                    .get(&def_vreg)
                    .map(|&(_, ty)| ty)
                    .expect("shared mdef vreg must exist");
                new_vregs.push(VirtualRegister {
                    id: fresh,
                    scalar_type,
                    class: gpr64_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: inst.id,
                        operand: inst.operands[dp].operand,
                    },
                    entry_fixed_view: None,
                    definition_site: None,
                });
                inst.operands[dp].virtual_register = fresh;
                // `inst` no longer defines `def_vreg`, so if `def_vreg`'s origin
                // pointed here, rehome it to the replacement `SelectI64`/`CopyI64`.
                elided_inst_ids.push(inst.id);
                remap.insert(def_vreg, fresh);
            }
        }
        out.push(inst);
    }

    (out, remap)
}

pub(super) fn inlined_context_provenance(
    source: &SelectedInstructionProvenance,
) -> SelectedInstructionProvenance {
    let mut provenance = SelectedInstructionProvenance::default();
    if let Some(machine) = source.inlined_machine() {
        provenance.set_inlined_machine(machine);
    }
    let chain = source.inlined_call_chain();
    if !chain.is_empty() {
        provenance.set_inlined_call_chain(chain.to_vec());
    }
    provenance
}

pub(in crate::selected_rewrites::vector_promotion) fn merge_provenance_data(
    destination: &mut SelectedInstructionProvenance,
    source: SelectedInstructionProvenance,
) {
    let inlined_obligations: Vec<_> = source.inlined_obligations().to_vec();
    let source_data = source.into_data();
    if source_data.is_empty() && inlined_obligations.is_empty() {
        return;
    }
    if !inlined_obligations.is_empty() {
        destination.extend_inlined_obligations(inlined_obligations);
    }
    if source_data.is_empty() {
        return;
    }
    let destination_data = &mut **destination;
    for operation in source_data.operations {
        if !destination_data.operations.contains(&operation) {
            destination_data.operations.push(operation);
        }
    }
    for value in source_data.values {
        if !destination_data.values.contains(&value) {
            destination_data.values.push(value);
        }
    }
    for obl in source_data.obligations {
        if !destination_data.obligations.contains(&obl) {
            destination_data.obligations.push(obl);
        }
    }
    for work in source_data.work {
        if let Some(existing) = destination_data
            .work
            .iter_mut()
            .find(|work_item| work_item.site == work.site)
        {
            existing.units = existing.units.saturating_add(work.units);
        } else {
            destination_data.work.push(work);
        }
    }
    for edge in source_data.edges {
        if !destination_data.edges.contains(&edge) {
            destination_data.edges.push(edge);
        }
    }
    if destination_data.edges.len() > 1 {
        if !destination_data.edges.is_sorted() {
            destination_data.edges.sort();
        }
        destination_data.edges.dedup();
    }
}

pub(super) fn extract_conditional_branch(
    terminator: &SelectedTerminator,
) -> Option<(
    &SelectedInstruction,
    SelectI64Condition,
    &selected_instructions::SelectedSuccessor,
    &selected_instructions::SelectedSuccessor,
    Option<VirtualRegisterId>,
)> {
    match terminator {
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero => Some((
            instruction,
            SelectI64Condition::NotEqual,
            when_nonzero,
            when_zero,
            None,
        )),
        SelectedTerminator::ConditionalBranch {
            instruction,
            when_nonzero,
            when_zero,
        } if instruction.kind == SelectedInstructionKind::BranchIfNonZeroI64
            && instruction.operands.len() == 1
            && instruction.operands[0].access == RegisterOperandAccess::Use
            && instruction.operands[0].fixed_view.is_none()
            && instruction.operands[0].tied_to.is_none()
            && !instruction.operands[0].early_clobber =>
        {
            Some((
                instruction,
                SelectI64Condition::NotEqual,
                when_nonzero,
                when_zero,
                Some(instruction.operands[0].virtual_register),
            ))
        }
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == SelectedInstructionKind::ConditionalBranchZero => Some((
            instruction,
            SelectI64Condition::Equal,
            when_zero,
            when_nonzero,
            None,
        )),
        SelectedTerminator::ConditionalBranchZero {
            instruction,
            when_zero,
            when_nonzero,
        } if instruction.kind == SelectedInstructionKind::BranchIfZeroI64
            && instruction.operands.len() == 1
            && instruction.operands[0].access == RegisterOperandAccess::Use
            && instruction.operands[0].fixed_view.is_none()
            && instruction.operands[0].tied_to.is_none()
            && !instruction.operands[0].early_clobber =>
        {
            Some((
                instruction,
                SelectI64Condition::Equal,
                when_zero,
                when_nonzero,
                Some(instruction.operands[0].virtual_register),
            ))
        }
        SelectedTerminator::ConditionalBranchU64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some((
            instruction,
            SelectI64Condition::U64LessThan,
            when_less,
            when_not_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchI64LessThan {
            instruction,
            when_less,
            when_not_less,
        } => Some((
            instruction,
            SelectI64Condition::I64LessThan,
            when_less,
            when_not_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some((
            instruction,
            SelectI64Condition::U64GreaterOrEqual,
            when_not_less,
            when_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            instruction,
            when_not_less,
            when_less,
        } => Some((
            instruction,
            SelectI64Condition::I64GreaterOrEqual,
            when_not_less,
            when_less,
            None,
        )),
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            instruction,
            when_less_or_equal,
            when_greater,
        } => Some((
            instruction,
            SelectI64Condition::U64LessOrEqual,
            when_less_or_equal,
            when_greater,
            None,
        )),
        SelectedTerminator::ConditionalBranchU64GreaterThan {
            instruction,
            when_greater,
            when_less_or_equal,
        } => Some((
            instruction,
            SelectI64Condition::U64GreaterThan,
            when_greater,
            when_less_or_equal,
            None,
        )),
        SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::Jump { .. }
        | SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => None,
    }
}

pub(super) fn replace_vreg_uses(
    function: &mut SelectedFunction,
    subst: &TrackedVregMap<VirtualRegisterId>,
    next_value_id: &mut u64,
) {
    if subst.is_empty() {
        return;
    }
    let resolve =
        |register: VirtualRegisterId| -> VirtualRegisterId { resolve_subst_vreg(subst, register) };
    let resolved_subst_targets = collect_resolved_subst_targets(subst);
    let mut sv_by_vreg: DenseIdMap<VirtualRegisterId, ValueId> =
        DenseIdMap::with_capacity(function.virtual_registers.len());
    for register in &mut function.virtual_registers {
        match register.origin {
            VirtualRegisterOrigin::EntryParameter { source_value, .. }
            | VirtualRegisterOrigin::BlockParameter { source_value, .. }
            | VirtualRegisterOrigin::InstructionResult { source_value, .. } => {
                sv_by_vreg.insert(register.id, source_value);
            }
            VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                if resolved_subst_targets.contains(register.id.0) =>
            {
                let sv = alloc_value_id(next_value_id);
                register.origin = VirtualRegisterOrigin::InstructionResult {
                    instruction,
                    source_value: sv,
                };
                sv_by_vreg.insert(register.id, sv);
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::InstructionScratch { .. }
            | VirtualRegisterOrigin::StructuralObservation { .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
            | VirtualRegisterOrigin::SpillAddress { .. }
            | VirtualRegisterOrigin::AbiTransport { .. } => {}
        }
    }
    let rewrite_succ = |succ: &mut selected_instructions::SelectedSuccessor| {
        for binding in &mut succ.bindings {
            if let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport {
                let resolved = resolve(*argument);
                if resolved != *argument {
                    *argument = resolved;
                    if let Some(&sv) = sv_by_vreg.get(&resolved) {
                        binding.semantic.argument = sv;
                    }
                }
            }
        }
        for sb in &mut succ.structural_bindings {
            match &mut sb.transport {
                selected_instructions::SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Register(register),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Register(register),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::WholeValue {
                    argument: register,
                    ..
                } => {
                    *register = resolve(*register);
                }
                selected_instructions::SelectedStructuralTransport::Address {
                    base: selected_instructions::SelectedAddressBase::Local(_),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::ScalarReference {
                    base: selected_instructions::SelectedAddressBase::Local(_),
                    ..
                }
                | selected_instructions::SelectedStructuralTransport::Unused => {}
            }
        }
        if let Some(case) = &mut succ.structural_case {
            if let selected_instructions::SelectedCaseDispatchSource::Borrowed { pointer, .. } =
                &mut case.source
            {
                *pointer = resolve(*pointer);
            }
            for payload in &mut case.payloads {
                if let selected_instructions::SelectedCasePayloadTransport::Registers {
                    argument,
                    ..
                } = &mut payload.transport
                {
                    *argument = resolve(*argument);
                }
            }
        }
    };
    for block in function.blocks.iter_mut() {
        for inst in &mut block.instructions {
            for operand in &mut inst.operands {
                if !matches!(operand.access, RegisterOperandAccess::Def) {
                    operand.virtual_register = resolve(operand.virtual_register);
                }
            }
        }
        match &mut block.terminator {
            SelectedTerminator::EliminateEmpty { instruction, .. }
            | SelectedTerminator::InvokeNoNormal { instruction, .. }
            | SelectedTerminator::OperationInvokeNoNormal { instruction, .. }
            | SelectedTerminator::OperationTrap { instruction, .. }
            | SelectedTerminator::Crash { instruction, .. }
            | SelectedTerminator::PrivilegeExit { instruction, .. }
            | SelectedTerminator::HostedExitProcess { instruction, .. }
            | SelectedTerminator::Return { instruction, .. }
            | SelectedTerminator::TailCall { instruction, .. } => {
                for operand in &mut instruction.operands {
                    if !matches!(operand.access, RegisterOperandAccess::Def) {
                        operand.virtual_register = resolve(operand.virtual_register);
                    }
                }
            }
            SelectedTerminator::Jump {
                instruction,
                successor,
            } => {
                for operand in &mut instruction.operands {
                    if !matches!(operand.access, RegisterOperandAccess::Def) {
                        operand.virtual_register = resolve(operand.virtual_register);
                    }
                }
                rewrite_succ(successor);
            }
            SelectedTerminator::ConditionalBranch {
                instruction,
                when_nonzero: s1,
                when_zero: s2,
            }
            | SelectedTerminator::ConditionalBranchZero {
                instruction,
                when_zero: s1,
                when_nonzero: s2,
            }
            | SelectedTerminator::ConditionalBranchU64LessThan {
                instruction,
                when_less: s1,
                when_not_less: s2,
            }
            | SelectedTerminator::ConditionalBranchI64LessThan {
                instruction,
                when_less: s1,
                when_not_less: s2,
            }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction,
                when_not_less: s1,
                when_less: s2,
            }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                instruction,
                when_not_less: s1,
                when_less: s2,
            }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual {
                instruction,
                when_less_or_equal: s1,
                when_greater: s2,
            }
            | SelectedTerminator::ConditionalBranchU64GreaterThan {
                instruction,
                when_greater: s1,
                when_less_or_equal: s2,
            } => {
                for operand in &mut instruction.operands {
                    if !matches!(operand.access, RegisterOperandAccess::Def) {
                        operand.virtual_register = resolve(operand.virtual_register);
                    }
                }
                rewrite_succ(s1);
                rewrite_succ(s2);
            }
        }
    }
}

/// Follows a linear chain of up to `MAX_ARM_CHAIN_LEN` single-predecessor
/// `Jump` blocks starting from `start_edge`, stopping at the first block that
/// cannot be absorbed into the arm (such as the `Join` block, which has
/// `pred_counts >= 2`). Returns the landed block index, the incoming
/// `SelectedSuccessor` edge into that landed block, and the ordered list of
/// absorbed arm blocks (which are exclusively reachable along this arm and
/// Conservative syntactic pre-filter for `has_candidate_diamond`: returns
/// `false` only when an instruction can never be accepted by
/// `arm_instructions_are_safe_with_limits`, local-frame store/load peeling, or
/// (when `has_publication` is true) `literal_speculation::load_shape`.
pub(super) fn arm_inst_may_be_convertible(
    inst: &SelectedInstruction,
    has_publication: bool,
) -> bool {
    if inst.kind.algebraic_properties().obligation_safety != ObligationSafety::MemoryOrBarrier
        || is_pure_flag_setter(inst)
        || is_pure_flag_updater(&inst.kind)
        || is_pure_flag_consumer(&inst.kind)
        || local_frame_store_target(inst.kind).is_some()
        || matches!(
            inst.kind,
            SelectedInstructionKind::Load8Frame { .. }
                | SelectedInstructionKind::Load16Frame { .. }
                | SelectedInstructionKind::Load32Frame { .. }
                | SelectedInstructionKind::Load64Frame { .. }
        )
    {
        return true;
    }
    has_publication
        && matches!(
            inst.kind,
            SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Load8Indexed
                | SelectedInstructionKind::Load16Indexed
                | SelectedInstructionKind::Load32Indexed
                | SelectedInstructionKind::Load64Indexed
                | SelectedInstructionKind::LoadIndexed {
                    byte_size: 1 | 2 | 4 | 8,
                    ..
                }
        )
}

/// Zero-allocation endpoint lookup mirroring `follow_arm_chain` for the
/// candidate diamond pre-check.
pub(super) fn follow_arm_chain_endpoint(
    start_edge: &selected_instructions::SelectedSuccessor,
    header_index: usize,
    entry_index: usize,
    blocks: &selected_instructions::SelectedBlocks,
    index_by_id: &DenseIdMap<SelectedBlockId, usize>,
    block_states: &[BlockIfConvertState],
    block_has_parameters: &DenseIdSet<SelectedBlockId>,
    has_publication: bool,
) -> Option<(usize, bool)> {
    let mut current_edge = start_edge;
    let mut current_block_index = *index_by_id.get(&current_edge.block)?;
    let mut visited = [usize::MAX; MAX_ARM_CHAIN_LEN];
    let mut total_insts = 0usize;
    for visited_len in 0..MAX_ARM_CHAIN_LEN {
        if current_block_index == entry_index
            || current_block_index == header_index
            || block_states[current_block_index].pred_count != 1
            || !bindings_all_unused(&current_edge.bindings)
            || block_has_parameters.contains(&blocks[current_block_index].id)
            || visited[..visited_len].contains(&current_block_index)
        {
            break;
        }
        let SelectedTerminator::Jump {
            instruction,
            successor,
        } = &blocks[current_block_index].terminator
        else {
            break;
        };
        if instruction.provenance.has_any_obligations() || !successor_is_plain(successor) {
            break;
        }
        let Some(&next_idx) = index_by_id.get(&successor.block) else {
            break;
        };
        if next_idx == current_block_index {
            break;
        }
        total_insts += blocks[current_block_index].instructions.len();
        if total_insts > MAX_RETURN_PER_ARM_INSTS + 6
            || !blocks[current_block_index]
                .instructions
                .iter()
                .all(|inst| arm_inst_may_be_convertible(inst, has_publication))
        {
            return Some((current_block_index, false));
        }
        visited[visited_len] = current_block_index;
        current_edge = successor;
        current_block_index = next_idx;
    }
    Some((current_block_index, true))
}

/// removed on conversion).
pub(super) fn follow_arm_chain<'a>(
    start_edge: &'a selected_instructions::SelectedSuccessor,
    header_index: usize,
    entry_index: usize,
    blocks: &'a selected_instructions::SelectedBlocks,
    index_by_id: &DenseIdMap<SelectedBlockId, usize>,
    block_states: &[BlockIfConvertState],
    block_has_parameters: &DenseIdSet<SelectedBlockId>,
) -> Option<(
    usize,
    &'a selected_instructions::SelectedSuccessor,
    ArmChain,
)> {
    let mut current_edge = start_edge;
    let mut current_block_index = *index_by_id.get(&current_edge.block)?;
    let mut chain = ArmChain::new();
    for _ in 0..MAX_ARM_CHAIN_LEN {
        let state = block_states[current_block_index];
        if current_block_index == entry_index
            || current_block_index == header_index
            || state.is_removed()
            || state.is_touched()
            || state.pred_count != 1
            || !bindings_all_unused(&current_edge.bindings)
            || block_has_parameters.contains(&blocks[current_block_index].id)
            || chain.contains(&current_block_index)
        {
            break;
        }
        let SelectedTerminator::Jump {
            instruction,
            successor,
        } = &blocks[current_block_index].terminator
        else {
            break;
        };
        if instruction.provenance.has_any_obligations() || !successor_is_plain(successor) {
            break;
        }
        let Some(&next_idx) = index_by_id.get(&successor.block) else {
            break;
        };
        if next_idx == current_block_index {
            break;
        }
        chain.push(current_block_index);
        current_edge = successor;
        current_block_index = next_idx;
    }
    Some((current_block_index, current_edge, chain))
}

/// Evaluate a speculatable return arm under a given guard.
/// Only live-ins may use that block's ranges. An arm-local result has
/// evidence from its own path, which need not hold on the other path.
/// The caller has already checked single definitions and bounded arm size.
pub(super) fn return_source_on_path(
    instructions: &[SelectedInstruction],
    mut result: VirtualRegisterId,
    path: SelectedBlockId,
    ranges: &selected_instructions::SelectedValueRanges,
) -> VirtualRegisterId {
    use SelectedInstructionKind as Kind;
    let definition = |register| {
        instructions.iter().rev().find(|row| {
            row.operands.iter().any(|operand| {
                operand.access == RegisterOperandAccess::Def && operand.virtual_register == register
            })
        })
    };
    let is_zero = |register| {
        let Some(row) = definition(register) else {
            return ranges
                .range_at_block(register, path)
                .is_some_and(|range| range.min == 0 && range.max == 0);
        };
        // A left shift clears every lower bit. A live-in that fits
        // entirely below that cutoff cannot intersect the shifted word.
        let fits_below = |word, shift: u8| {
            shift < 64
                && definition(word).is_none()
                && ranges
                    .range_at_block(word, path)
                    .is_some_and(|bound| bound.min >= 0 && bound.max < (1i128 << shift))
        };
        if let [left, right, output] = row.operands.as_slice()
            && output.virtual_register == register
        {
            if let Kind::ShiftedAluI64 {
                op: selected_instructions::ShiftedAluOp::BitwiseAnd,
                shift_kind: selected_instructions::ShiftDirection::Left,
                shift,
            } = row.kind
            {
                return fits_below(left.virtual_register, shift);
            }
            if row.kind == Kind::BitwiseAndI64 {
                return [(left, right), (right, left)]
                    .into_iter()
                    .any(|(word, shifted)| {
                        definition(shifted.virtual_register).is_some_and(|producer| {
                            matches!(producer.kind, Kind::ShiftLeftI64Immediate { shift }
                            if fits_below(word.virtual_register, shift))
                        })
                    });
            }
        }
        let [input, output] = row.operands.as_slice() else {
            return false;
        };
        if output.virtual_register != register || definition(input.virtual_register).is_some() {
            return false;
        }
        let incoming_range = || ranges.range_at_block(input.virtual_register, path);
        if let Kind::ShiftRightU64Immediate { shift } = row.kind {
            fits_below(input.virtual_register, shift)
        } else if let Kind::BitwiseAndI64Immediate { mask } = row.kind {
            incoming_range().is_some_and(|range| range.masked_bits_are_zero(i128::from(mask)))
        } else {
            false
        }
    };
    for row in instructions.iter().rev() {
        match (row.kind, row.operands.as_slice()) {
            (Kind::CopyI64, [input, output]) if output.virtual_register == result => {
                result = input.virtual_register;
            }
            (Kind::BitwiseOrI64 | Kind::BitwiseXorI64, [left, right, output])
                if output.virtual_register == result =>
            {
                if is_zero(left.virtual_register) {
                    result = right.virtual_register;
                } else if is_zero(right.virtual_register) {
                    result = left.virtual_register;
                }
            }
            (
                Kind::InvokeNoNormal { .. }
                | Kind::TailCall { .. }
                | Kind::RegisterAccess { .. }
                | Kind::InstalledInterruptCpuCheck { .. }
                | Kind::InstalledInterruptTaskCommit { .. }
                | Kind::InstalledInterruptTablePublication { .. }
                | Kind::PortWrite { .. }
                | Kind::AccessorScalarAccess { .. }
                | Kind::AtomicFence
                | Kind::AtomicAccess { .. }
                | Kind::NearestIeeeFloatArithmetic { .. }
                | Kind::ScalarFloatBinaryReg { .. }
                | Kind::ScalarFloatUnaryReg { .. }
                | Kind::ScalarFloatCompareReg { .. }
                | Kind::CopyFloat64
                | Kind::ScalarFloatCompareFlags { .. }
                | Kind::FloatResultPolicy { .. }
                | Kind::Crash
                | Kind::PrivilegedCrash
                | Kind::PackedLoadI16x4ZeroExtend
                | Kind::PackedAesEncryptRound
                | Kind::PackedAesEncryptLastRound
                | Kind::PackedAesDecryptRound
                | Kind::PackedAesDecryptLastRound
                | Kind::PackedSha256Message1
                | Kind::PackedSha256Message2
                | Kind::PackedIntegerBinary512 { .. }
                | Kind::PackedIntegerUnary512 { .. }
                | Kind::PackedInsertHigh256Of512Reg
                | Kind::PackedExtract256Of512Reg { .. }
                | Kind::PackedWidenU8x32ToI16x32Reg
                | Kind::PackedBroadcastGpr512 { .. }
                | Kind::PackedAddF32x16
                | Kind::PackedMulF32x16
                | Kind::PackedUsdotAddU8I8x64ToI32x16
                | Kind::Vpternlogd128 { .. }
                | Kind::Vpternlogd256 { .. }
                | Kind::Vpternlogd512 { .. }
                | Kind::PackedFmaF32x16
                | Kind::PackedSha256Rounds2
                | Kind::PackedDeinterleave3U8x16
                | Kind::PackedInterleave3U8x16
                | Kind::PackedDeinterleave4U8x16
                | Kind::PackedInterleave4U8x16
                | Kind::PackedInterleave4U8x8
                | Kind::PackedCmpEqU8x16
                | Kind::PackedMovemaskU8x16
                | Kind::PackedLoad128 { .. }
                | Kind::PackedStore128 { .. }
                | Kind::PackedStore128Streaming { .. }
                | Kind::PackedUsdotAddU8I8x16ToI32x4
                | Kind::PackedLoad64ZeroExtend { .. }
                | Kind::PackedStore64 { .. }
                | Kind::PackedLoad32ZeroExtend { .. }
                | Kind::PackedStore32 { .. }
                | Kind::PackedLoad32ZeroExtendIndexed
                | Kind::PackedLoad32ScaledIndexed { .. }
                | Kind::PackedStore32Indexed
                | Kind::PackedLoad64ZeroExtendIndexed { .. }
                | Kind::PackedLoad128Indexed { .. }
                | Kind::PackedStore128Indexed { .. }
                | Kind::PackedLoad256Indexed { .. }
                | Kind::PackedStore256Indexed { .. }
                | Kind::PackedStore64Indexed { .. }
                | Kind::PackedLoad128Pair { .. }
                | Kind::PackedStore128Pair { .. }
                | Kind::PackedMaterializeZero
                | Kind::PackedFromGpr64ZeroExtend
                | Kind::PackedBroadcastGpr { .. }
                | Kind::PackedToGpr64
                | Kind::PackedHighToGpr64
                | Kind::PackedLaneToGpr { .. }
                | Kind::PackedMovemaskU8x16Reg
                | Kind::PackedMovemaskU8x32Reg
                | Kind::PackedMovemaskU32x4Reg
                | Kind::PackedMovemaskU64x2Reg
                | Kind::Float64ToVector128
                | Kind::Vector128ToFloat64
                | Kind::MaterializeScalarFloatImmediate { .. }
                | Kind::PackedFromGpr64Pair
                | Kind::PackedAddI16x8Reg
                | Kind::PackedSubI16x8Reg
                | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
                | Kind::PackedShuffleI16x8Reg { .. }
                | Kind::PackedWidenU8x8ToI16x8Reg
                | Kind::PackedWidenHighU8x16ToI16x8Reg
                | Kind::PackedNarrowI16x8ToU8x8SaturatingReg
                | Kind::PackedAddU8x16Reg
                | Kind::PackedMinI16x8Reg
                | Kind::PackedCmpGtI16x8Reg
                | Kind::PackedBitAndI16x8Reg
                | Kind::PackedBitAndNotI16x8Reg
                | Kind::PackedAddU32x4Reg
                | Kind::PackedUdotU8x16ToU32x4Reg
                | Kind::PackedBitXorU64x2Reg
                | Kind::PackedClmulStepU64x2Reg
                | Kind::PackedClmulXorU64x2Reg
                | Kind::PackedAddF32x4Reg
                | Kind::PackedSubF32x4Reg
                | Kind::PackedMulF32x4Reg
                | Kind::PackedFmaF32x4Reg
                | Kind::PackedFmaF64x2Reg
                | Kind::PackedTableLookup2U8x16Reg
                | Kind::PackedAbsDiffI16x8Reg
                | Kind::PackedDifferenceReg { .. }
                | Kind::PackedBitSelectI16x8Reg
                | Kind::PackedMulI16x8Reg
                | Kind::PackedTblU8x16Reg
                | Kind::PackedSanitizeTblIndicesU8x16Reg
                | Kind::PackedTblU8x16RawReg
                | Kind::PackedBitOrU8x16Reg
                | Kind::PackedMulI32x4Reg
                | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
                | Kind::PackedWidenI16x4ToI32x4Reg
                | Kind::PackedNarrowI32x4ToI16x4SaturatingReg
                | Kind::PackedNarrowI32x4ToI16x4WrappingReg
                | Kind::PackedSubI32x4Reg
                | Kind::PackedPackI32x4PairToI16x8SaturatingReg
                | Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg
                | Kind::PackedWidenDupU8x4ToI16x8Reg
                | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
                | Kind::PackedWidenLowI16x8ToI32x4Reg
                | Kind::PackedWidenHighI16x8ToI32x4Reg
                | Kind::PackedCmpEqU8x16Reg
                | Kind::PackedCmpGtI8x16Reg
                | Kind::PackedBitAndU8x16Reg
                | Kind::PackedVexShiftLeftU32x4Reg { .. }
                | Kind::PackedVexShiftRightArithmeticI32x4Reg { .. }
                | Kind::PackedShiftLeftU32x4Reg { .. }
                | Kind::PackedShiftRightLogicalU32x4Reg { .. }
                | Kind::PackedShiftLeftI16x8Reg { .. }
                | Kind::PackedShiftRightLogicalI16x8Reg { .. }
                | Kind::PackedShiftLeftU64x2Reg { .. }
                | Kind::PackedShiftRightLogicalU64x2Reg { .. }
                | Kind::PackedShiftLeftBytesU8x16Reg { .. }
                | Kind::PackedShiftRightBytesU8x16Reg { .. }
                | Kind::PackedAlignRightBytesU8x16Reg { .. }
                | Kind::PackedShuffleU32x4Reg { .. }
                | Kind::PackedBitAndU32x4Reg
                | Kind::PackedBitAndNotU32x4Reg
                | Kind::PackedBitXorU32x4Reg
                | Kind::PackedBitOrU32x4Reg
                | Kind::PackedSubU8x16Reg
                | Kind::PackedMinU8x16Reg
                | Kind::PackedMaxU8x16Reg
                | Kind::PackedCmpEqU32x4Reg
                | Kind::PackedCmpGtI32x4Reg
                | Kind::PackedDivF32x4Reg
                | Kind::PackedAddF64x2Reg
                | Kind::PackedSubF64x2Reg
                | Kind::PackedMulF64x2Reg
                | Kind::PackedDivF64x2Reg
                | Kind::PackedMinF32x4Reg
                | Kind::PackedMaxF32x4Reg
                | Kind::PackedMinF64x2Reg
                | Kind::PackedMaxF64x2Reg
                | Kind::PackedNegF32x4Reg
                | Kind::PackedBitSelectF32x4Reg
                | Kind::PackedCmpEqF32x4Reg
                | Kind::PackedCmpLtF32x4Reg
                | Kind::PackedCmpLeF32x4Reg
                | Kind::PackedCmpEqF64x2Reg
                | Kind::PackedCmpLtF64x2Reg
                | Kind::PackedCmpLeF64x2Reg
                | Kind::PackedMulHighI16x8Reg
                | Kind::PackedMulHighRoundScaleI16x8Reg
                | Kind::PackedMulHighRoundScaleI16x8RawReg
                | Kind::PackedAddU64x2Reg
                | Kind::PackedSubU64x2Reg
                | Kind::PackedMaxI16x8Reg
                | Kind::PackedCmpEqI16x8Reg
                | Kind::PackedSaturatingAddU8x16Reg
                | Kind::PackedSaturatingSubU8x16Reg
                | Kind::PackedSaturatingAddI8x16Reg
                | Kind::PackedSaturatingSubI8x16Reg
                | Kind::PackedSaturatingAddI16x8Reg
                | Kind::PackedSaturatingSubI16x8Reg
                | Kind::PackedSaturatingAddU16x8Reg
                | Kind::PackedSaturatingSubU16x8Reg
                | Kind::PackedMinI8x16Reg
                | Kind::PackedMaxI8x16Reg
                | Kind::PackedMinU16x8Reg
                | Kind::PackedMaxU16x8Reg
                | Kind::PackedMinI32x4Reg
                | Kind::PackedMaxI32x4Reg
                | Kind::PackedMinU32x4Reg
                | Kind::PackedMaxU32x4Reg
                | Kind::PackedAvgU8x16Reg
                | Kind::PackedAvgU16x8Reg
                | Kind::PackedMulHighU16x8Reg
                | Kind::PackedMulAddWordsToI32x4Reg
                | Kind::PackedMulAddBytesU8I8SatToI16x8Reg
                | Kind::PackedCmpEqU64x2Reg
                | Kind::PackedCmpGtI64x2Reg
                | Kind::PackedAbsI16x8Reg
                | Kind::PackedAbsI8x16Reg
                | Kind::PackedAbsI32x4Reg
                | Kind::PackedSqrtF32x4Reg
                | Kind::PackedSqrtF64x2Reg
                | Kind::PackedConvertI32x4ToF32x4Reg
                | Kind::PackedConvertF16x4ToF32x4Reg
                | Kind::PackedConvertF32x4ToF16x4Reg
                | Kind::PackedConvertF32x4ToI32x4SaturatingReg
                | Kind::PackedMulAddI32x4Reg
                | Kind::PackedMulSubI32x4Reg
                | Kind::PackedMulAddI16x8Reg
                | Kind::PackedMulSubI16x8Reg
                | Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { .. }
                | Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { .. }
                | Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
                    ..
                }
                | Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
                | Kind::PackedCopy128Reg
                | Kind::VZeroUpper
                | Kind::PackedLoadInteger512 { .. }
                | Kind::PackedStoreInteger512 { .. }
                | Kind::PackedLoad512 { .. }
                | Kind::PackedLoad256 { .. }
                | Kind::PackedStore512 { .. }
                | Kind::PackedStore256 { .. }
                | Kind::PackedMaterializeZero256
                | Kind::PackedMaterializeZero512
                | Kind::PackedBroadcastGpr256 { .. }
                | Kind::PackedBroadcastLoad64To256 { .. }
                | Kind::PackedBroadcastLoad128To256 { .. }
                | Kind::PackedCopy512Reg
                | Kind::PackedCopy256Reg
                | Kind::PackedSplatF32x8Reg
                | Kind::PackedAddF32x8Reg
                | Kind::PackedSubF32x8Reg
                | Kind::PackedMulF32x8Reg
                | Kind::PackedFmaF32x8Reg
                | Kind::PackedSdotAddI8x32ToI32x8Reg { .. }
                | Kind::PackedUsdotAddU8I8x32ToI32x8Reg
                | Kind::PackedAvxVnniDotAddU8I8x32Reg { .. }
                | Kind::PackedConvertF16x8ToF32x8Reg
                | Kind::PackedConvertF32x8ToF16x8Reg
                | Kind::PackedHsumF32x8ToF32Reg
                | Kind::PackedAddI16x16Reg
                | Kind::PackedSubI16x16Reg
                | Kind::PackedMaddI16x16ToI32x8Reg
                | Kind::PackedAddI32x8Reg
                | Kind::PackedSubI32x8Reg
                | Kind::PackedMulI32x8Reg
                | Kind::PackedPackI32x8ToI16x16Reg
                | Kind::PackedNarrowI16x16ToU8x32Reg
                | Kind::PackedSraI16x16Reg { .. }
                | Kind::PackedSraI32x8Reg { .. }
                | Kind::PackedSllI32x8Reg { .. }
                | Kind::PackedMinI32x8Reg
                | Kind::PackedMaxI32x8Reg
                | Kind::PackedSrlI32x8Reg { .. }
                | Kind::PackedPermuteVarI32x8Reg
                | Kind::PackedMinI16x16Reg
                | Kind::PackedMaxI16x16Reg
                | Kind::PackedSllI16x16Reg { .. }
                | Kind::PackedSrlI16x16Reg { .. }
                | Kind::PackedMinF32x8Reg
                | Kind::PackedMaxF32x8Reg
                | Kind::PackedConvertF32x8ToI32x8SaturatingReg
                | Kind::PackedConvertI32x8ToF32x8Reg
                | Kind::PackedCmpGtI16x16Reg
                | Kind::PackedCmpF32x8Reg { .. }
                | Kind::PackedAndNotU8x32Reg
                | Kind::PackedAbsDiffI16x16Reg
                | Kind::PackedWidenU8x16ToI16x16Reg
                | Kind::PackedWidenI16x8ToI32x8Reg
                | Kind::PackedAddU8x32Reg
                | Kind::PackedSubU8x32Reg
                | Kind::PackedSaturatingAddU8x32Reg
                | Kind::PackedSaturatingSubU8x32Reg
                | Kind::PackedSaturatingAddI16x16Reg
                | Kind::PackedSaturatingSubI16x16Reg
                | Kind::PackedXorU8x32Reg
                | Kind::PackedAndU8x32Reg
                | Kind::PackedOrU8x32Reg
                | Kind::PackedSaturatingAddI8x32Reg
                | Kind::PackedSaturatingAddU16x16Reg
                | Kind::PackedSaturatingSubU16x16Reg
                | Kind::PackedCmpEqI16x16Reg
                | Kind::PackedAddI64x4Reg
                | Kind::PackedSubI64x4Reg
                | Kind::PackedCmpEqI64x4Reg
                | Kind::PackedCmpGtI64x4Reg
                | Kind::PackedSaturatingSubI8x32Reg
                | Kind::PackedMinI8x32Reg
                | Kind::PackedMaxI8x32Reg
                | Kind::PackedCmpGtI8x32Reg
                | Kind::PackedMinU8x32Reg
                | Kind::PackedShuffleBytesU8x32Reg
                | Kind::PackedMaxU8x32Reg
                | Kind::PackedEqualU8x32Reg
                | Kind::PackedUnpackLowWordsI16x16Reg
                | Kind::PackedUnpackHighWordsI16x16Reg
                | Kind::PackedPackInLanesI32x8ToI16x16Reg
                | Kind::PackedUnpackLowDoublewordsI16x16Reg
                | Kind::PackedUnpackHighDoublewordsI16x16Reg
                | Kind::PackedUnpackLowQuadwordsI16x16Reg
                | Kind::PackedUnpackHighQuadwordsI16x16Reg
                | Kind::PackedNarrowPairInLanesI16x16ToU8x32Reg
                | Kind::PackedBlendHalvesI256Reg
                | Kind::PackedInsertHigh128Of256Reg
                | Kind::PackedExtractLow128Of256Reg
                | Kind::PackedExtractHigh128Of256Reg
                | Kind::PackedWidenLowInLanesU8x32Reg
                | Kind::PackedWidenHighInLanesU8x32Reg
                | Kind::PackedMulI16x16Reg
                | Kind::PackedMulHighI16x16Reg
                | Kind::PackedMulHighRoundScaleI16x16Reg
                | Kind::PackedMulHighRoundScaleI16x16RawReg
                | Kind::PackedMulAddBytesU8I8SatToI16x16Reg
                | Kind::PackedAlignRightBytesU8x32Reg { .. }
                | Kind::PackedPermute2x128I16x16Reg { .. }
                | Kind::PackedWidenU8x8ToI32x8Reg
                | Kind::PackedUnpackLowBytesU8x32Reg
                | Kind::PackedUnpackHighBytesU8x32Reg
                | Kind::PackedUnpackLowBytesU8x16Reg
                | Kind::PackedUnpackHighBytesU8x16Reg
                | Kind::PackedConcatU8x8Reg
                | Kind::PackedWidenAddU8x8ToI16x8Reg
                | Kind::PackedWidenAddHighU8x16ToI16x8Reg
                | Kind::PackedWidenMulU8x8ToU16x8Reg
                | Kind::PackedWidenMulHighU8x16ToU16x8Reg
                | Kind::PackedWidenMulAddU8x8ToU16x8Reg
                | Kind::PackedWidenMulAddHighU8x16ToU16x8Reg
                | Kind::PackedWidenMulI16x4ToI32x4Reg
                | Kind::PackedWidenMulHighI16x8ToI32x4Reg
                | Kind::PackedWidenMulAddI16x4ToI32x4Reg
                | Kind::PackedWidenMulAddHighI16x8ToI32x4Reg
                | Kind::PackedWidenMulI32x2ToI64x2Reg
                | Kind::PackedWidenMulHighI32x4ToI64x2Reg
                | Kind::PackedWidenMulU32x2ToU64x2Reg
                | Kind::PackedWidenMulHighU32x4ToU64x2Reg
                | Kind::PackedWidenMulAddI32x2ToI64x2Reg
                | Kind::PackedWidenMulAddHighI32x4ToI64x2Reg
                | Kind::PackedWidenMulAddU32x2ToU64x2Reg
                | Kind::PackedWidenMulAddHighU32x4ToU64x2Reg
                | Kind::PackedUdotAddU8x16ToU32x4Reg
                | Kind::PackedSdotAddI8x16ToI32x4Reg
                | Kind::PackedUsdotAddU8I8x16ToI32x4Reg
                | Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
                | Kind::PackedCmpGeU16x8Reg
                | Kind::PackedCmpGtU16x8Reg
                | Kind::PackedSubHalvingU16x8Reg
                | Kind::PackedShiftLanesI16x8Reg
                | Kind::PackedShiftLanesU16x8Reg
                | Kind::PackedShiftLeftUniformI16x8Reg
                | Kind::PackedVexShiftLeftUniformI16x8Reg
                | Kind::PackedSseBinary128Reg { .. }
                | Kind::PackedSseUnary128Reg { .. }
                | Kind::PackedSseMaterializeZero
                | Kind::PackedSadU8x32Reg
                | Kind::PackedAbsI8x32Reg
                | Kind::PackedAbsI16x16Reg
                | Kind::PackedAbsI32x8Reg
                | Kind::PackedMinU16x16Reg
                | Kind::PackedMaxU16x16Reg
                | Kind::PackedMinU32x8Reg
                | Kind::PackedMaxU32x8Reg
                | Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
                | Kind::PackedAbsF32x4Reg
                | Kind::PackedAbsF64x2Reg
                | Kind::PackedNegF64x2Reg
                | Kind::PackedReduceIntReg { .. }
                | Kind::PackedReduceFloatReg { .. }
                | Kind::PackedShuffleGeneralI16x8Reg { .. }
                | Kind::PackedDeinterleave3U8x16MemToRegs
                | Kind::PackedInterleave3U8x16RegsToMem
                | Kind::PackedDeinterleave4U8x16MemToRegs
                | Kind::PackedInterleave4U8x16RegsToMem
                | Kind::PackedInterleave4U8x8RegsToMem
                | Kind::CopyBytes
                | Kind::VectorCopyBytes
                | Kind::StreamingCopy
                | Kind::ZeroBytes
                | Kind::VectorZeroBytes
                | Kind::LoadEncodedScalar
                | Kind::StoreEncodedScalar
                | Kind::ScanByteSequence { .. }
                | Kind::CompareByteSequences
                | Kind::LoadPacked { .. }
                | Kind::StorePacked { .. }
                | Kind::HostedExitProcessI32
                | Kind::HostedWriteByteI32 { .. }
                | Kind::Store { .. }
                | Kind::AddressOffset { .. }
                | Kind::ByteViewAddress
                | Kind::AddShiftedLeftI64 { .. }
                | Kind::MultiplyAddI64
                | Kind::ShiftedAluI64 { .. }
                | Kind::ShiftedAluI32 { .. }
                | Kind::Load8Indexed
                | Kind::Load16Indexed
                | Kind::Load32Indexed
                | Kind::Load64Indexed
                | Kind::LoadIndexed { .. }
                | Kind::StoreIndexed { .. }
                | Kind::CompareMemI64 { .. }
                | Kind::CompareMemI64Immediate { .. }
                | Kind::AddMemI64 { .. }
                | Kind::Load64 { .. }
                | Kind::Load64Pair { .. }
                | Kind::Store64Pair { .. }
                | Kind::Load8 { .. }
                | Kind::Load16 { .. }
                | Kind::Load32 { .. }
                | Kind::Store64 { .. }
                | Kind::Load8Frame { .. }
                | Kind::Load16Frame { .. }
                | Kind::Load32Frame { .. }
                | Kind::Load64Frame { .. }
                | Kind::Store8Frame { .. }
                | Kind::Store16Frame { .. }
                | Kind::Store32Frame { .. }
                | Kind::PackedLoad256Frame { .. }
                | Kind::PackedLoad512Frame { .. }
                | Kind::PackedLoad128Frame { .. }
                | Kind::PackedStore256Frame { .. }
                | Kind::PackedStore512Frame { .. }
                | Kind::PackedStore128Frame { .. }
                | Kind::PackedLoad128FramePair { .. }
                | Kind::PackedStore128FramePair { .. }
                | Kind::LoadFloat64Frame { .. }
                | Kind::StoreFloat64Frame { .. }
                | Kind::FrameAddress { .. }
                | Kind::ImageAddress { .. }
                | Kind::CallUnit { .. }
                | Kind::CompareI64Zero
                | Kind::CompareI64
                | Kind::CompareShiftedI64 { .. }
                | Kind::CompareShiftedI32 { .. }
                | Kind::TestShiftedI64 { .. }
                | Kind::TestShiftedI32 { .. }
                | Kind::CompareI64Immediate { .. }
                | Kind::ConditionalCompareI64 { .. }
                | Kind::ConditionalCompareI64Immediate { .. }
                | Kind::MaterializeI64 { .. }
                | Kind::ExactDivideU64 { .. }
                | Kind::ExactRemainderU64 { .. }
                | Kind::WrappingRemainderI64 { .. }
                | Kind::WrappingDivideI64 { .. }
                | Kind::ExactDivideI64 { .. }
                | Kind::ExactRemainderI64 { .. }
                | Kind::MultiplyHighU64
                | Kind::MultiplyHighI64
                | Kind::SaturatingAdd { .. }
                | Kind::SaturatingSubtract { .. }
                | Kind::SaturatingDivide { .. }
                | Kind::SaturatingRemainder { .. }
                | Kind::SaturatingMultiply { .. }
                | Kind::TrappingInteger { .. }
                | Kind::WrappingAddI64
                | Kind::WrappingSubtractI64
                | Kind::WrappingMultiplyI64
                | Kind::CopyI64
                | Kind::Bmi1AndnI64
                | Kind::Bmi1BlsrI64
                | Kind::Bmi2BzhiU64
                | Kind::BitwiseAndI64
                | Kind::BitwiseOrI64
                | Kind::BitwiseXorI64
                | Kind::BitwiseNotI64
                | Kind::LzcntU64
                | Kind::LzcntU32
                | Kind::LeadingZerosNonZeroU64
                | Kind::LeadingZerosNonZeroU32
                | Kind::TrailingZerosNonZeroU64
                | Kind::TrailingZerosNonZeroU32
                | Kind::Bmi1TrailingZerosU64
                | Kind::Bmi1TrailingZerosU32
                | Kind::TrailingZerosU64
                | Kind::TrailingZerosU32
                | Kind::LeadingZerosU64
                | Kind::LeadingZerosU32
                | Kind::SwapBytesU64
                | Kind::SwapBytesU32
                | Kind::CountOnesU64
                | Kind::CountOnesU32
                | Kind::Sse42CountOnesU64
                | Kind::Sse42CountOnesU32
                | Kind::WrappingShiftLeftI64
                | Kind::WrappingShiftRightI64
                | Kind::WrappingShiftRightU64
                | Kind::Bmi2WrappingShiftI64 { .. }
                | Kind::Bmi2ExactShiftI64 { .. }
                | Kind::ExactShiftLeftI64 { .. }
                | Kind::ExactShiftRightI64 { .. }
                | Kind::ExactShiftRightU64 { .. }
                | Kind::Float32ToBits
                | Kind::Float64ToBits
                | Kind::BitsToFloat32
                | Kind::BitsToFloat64
                | Kind::ZeroExtendU8
                | Kind::ZeroExtendU32
                | Kind::ZeroExtendU16
                | Kind::ExtendIntegerWord(..)
                | Kind::SignExtendI8
                | Kind::SignExtendI16
                | Kind::SignExtendI32
                | Kind::ExactAddI64 { .. }
                | Kind::ExactSubtractI64 { .. }
                | Kind::ExactMultiplyI64 { .. }
                | Kind::ExactAddI64Immediate { .. }
                | Kind::ExactMultiplyI64Immediate { .. }
                | Kind::WrappingMultiplyI64Immediate { .. }
                | Kind::ExactSubtractI64Immediate { .. }
                | Kind::WrappingSubtractI64Immediate { .. }
                | Kind::ShiftLeftI64Immediate { .. }
                | Kind::ShiftRightU64Immediate { .. }
                | Kind::ShiftRightI64Immediate { .. }
                | Kind::RotateRightI64Immediate { .. }
                | Kind::RotateRightI32Immediate { .. }
                | Kind::BitwiseAndI64Mask { .. }
                | Kind::ExtractBitsU64 { .. }
                | Kind::WrappingAddI64Immediate { .. }
                | Kind::BitwiseAndI64Immediate { .. }
                | Kind::BitwiseOrI64Immediate { .. }
                | Kind::BitwiseXorI64Immediate { .. }
                | Kind::ConditionalBranchNonZero
                | Kind::ConditionalBranchZero
                | Kind::BranchIfNonZeroI64
                | Kind::BranchIfZeroI64
                | Kind::ConditionalBranchU64LessThan
                | Kind::ConditionalBranchI64LessThan
                | Kind::ConditionalBranchU64GreaterOrEqual
                | Kind::ConditionalBranchI64GreaterOrEqual
                | Kind::ConditionalBranchU64LessOrEqual
                | Kind::ConditionalBranchU64GreaterThan
                | Kind::Jump
                | Kind::ReturnScalar
                | Kind::ReturnAggregate { .. }
                | Kind::ReturnUnit
                | Kind::CallScalar { .. }
                | Kind::NormalizedForeignCall { .. }
                | Kind::CallAggregate { .. }
                | Kind::MaterializeBooleanEqual
                | Kind::MaterializeBooleanNotEqual
                | Kind::MaterializeBooleanU64LessThan
                | Kind::MaterializeBooleanI64LessThan
                | Kind::MaterializeBooleanU64LessOrEqual
                | Kind::MaterializeBooleanI64LessOrEqual
                | Kind::SelectTransformedI64 { .. }
                | Kind::SelectI64 { .. }
                | Kind::SaveFloatingControl { .. }
                | Kind::RestoreFloatingControl { .. },
                _,
            ) => {}
        }
    }
    result
}
