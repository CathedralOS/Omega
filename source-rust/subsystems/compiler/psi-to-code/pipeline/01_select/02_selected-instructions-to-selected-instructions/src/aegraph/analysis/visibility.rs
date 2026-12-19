// Decide whether the tail instruction of the previous pure region can be folded across read-only separator instructions into the current consumer region.

use super::*;

/// Only consider the tail of the previous pure region. All of its uses must
/// belong to this consumer region. This keeps work linear in the block length
/// and rules out duplicating a shared value or dropping a live output.
pub(super) fn foldable_tail(
    instructions: &[SelectedInstruction],
    previous_end: usize,
    start: usize,
    consumers: &[SelectedInstruction],
    output: Option<&[SelectedInstruction]>,
    definitions: &[u32],
    uses: &[u32],
    edge_arguments: &[bool],
    live_after: &LiveImplicitUnits,
    protected_foreign_ops: &[semantic_vocabulary::OperationId],
) -> Option<usize> {
    use SelectedInstructionKind::*;
    if previous_end == 0 || previous_end == start {
        return None;
    }
    // This position already passed is_pure_aegraph_inst. Only allow total
    // scalar operations here. Exact arithmetic carries proof obligations.
    let position = previous_end - 1;
    let producer = &instructions[position];
    if !producer.provenance.obligations.is_empty()
        || !producer.implicit_defs.is_empty()
        || !matches!(
            producer.kind,
            CopyI64
                | MaterializeI64 { .. }
                | ShiftLeftI64Immediate { .. }
                | ShiftRightU64Immediate { .. }
                | ShiftRightI64Immediate { .. }
                | BitwiseAndI64Mask { .. }
                | ZeroExtendU8
                | ZeroExtendU16
                | ZeroExtendU32
                | WrappingMultiplyI64
                | WrappingAddI64
                | WrappingSubtractI64
        )
    {
        return None;
    }
    let result = producer.operands.last()?.virtual_register;
    let required = uses[result.0 as usize];
    if required == 0 {
        return None;
    }
    // Check O(1) prefix, producer-input, and clobber guards before scanning
    // every consumer instruction and intervening separator.
    let gap = &instructions[previous_end..start];
    if let Some(prefix) = output {
        let tail = prefix.len().checked_sub(gap.len() + 1)?;
        if prefix[tail] != *producer {
            return None;
        }
    }
    if producer.vreg_uses().any(|source| {
        let index = source.0 as usize;
        definitions[index] != 1 || edge_arguments[index]
    }) || live_after.clobbers_live_at(position, &producer.clobbers)
    {
        return None;
    }
    if consumers
        .iter()
        .flat_map(|instruction| instruction.vreg_uses())
        .filter(|&input| input == result)
        .count()
        != required as usize
    {
        return None;
    }
    // No call, store, flag dependency, ABI constraint, edge transfer or
    // foreign transport. Keep each separator intact, including memory IDs.
    let producer_has_work = !producer.provenance.work.is_empty();
    for separator in gap {
        if !matches!(
            separator.kind,
            Load8 { .. }
                | Load16 { .. }
                | Load32 { .. }
                | Load64 { .. }
                | Load8Frame { .. }
                | Load16Frame { .. }
                | Load32Frame { .. }
                | Load64Frame { .. }
                | LoadIndexed { .. }
                | AddressOffset { .. }
                | FrameAddress { .. }
                | BitwiseAndI64Immediate { .. }
                | BitwiseOrI64Immediate { .. }
                | BitwiseXorI64Immediate { .. }
        ) || (producer_has_work
            && (separator.kind.is_call_or_barrier()
                || matches!(separator.kind, SelectedInstructionKind::Crash)
                || !separator.provenance.obligations.is_empty()))
            || !separator.implicit_uses.is_empty()
            || !separator.implicit_defs.is_empty()
            || !separator.provenance.edges.is_empty()
            || separator.operands.iter().any(|operand| {
                operand.early_clobber
                    || operand.tied_to.is_some()
                    || operand.fixed_view.is_some()
                    || operand.virtual_register == result
                    || (operand.access.writes()
                        && (edge_arguments[operand.virtual_register.0 as usize]
                            || producer
                                .vreg_uses()
                                .any(|source| source == operand.virtual_register)))
            })
            || (!protected_foreign_ops.is_empty()
                && crate::selected_rewrites::vector_promotion::cleanup::has_protected_foreign_op(
                    separator,
                    protected_foreign_ops,
                ))
        {
            return None;
        }
    }
    Some(position)
}
