// Decide whether the tail instruction of the previous pure region can be folded across read-only separator instructions into the current consumer region.

use super::*;

/// Fast check that avoids computing block implicit liveness when no producer
/// tail from the previous pure region could possibly fold into `consumers`.
#[cfg(not(feature = "dag-bytes"))]
pub(super) fn may_have_foldable_tail(
    instructions: &[SelectedInstruction],
    previous_end: usize,
    start: usize,
    consumers: &[SelectedInstruction],
    uses: &[u32],
) -> bool {
    use SelectedInstructionKind::*;
    if previous_end == 0 || previous_end == start {
        return false;
    }
    let producer = &instructions[previous_end - 1];
    if producer.provenance.has_any_obligations()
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
        return false;
    }
    let Some(result) = producer
        .operands
        .last()
        .map(|operand| operand.virtual_register)
    else {
        return false;
    };
    let required = uses[result.0 as usize];
    if required == 0 {
        return false;
    }
    consumers
        .iter()
        .flat_map(|instruction| instruction.vreg_uses())
        .filter(|&input| input == result)
        .count()
        == required as usize
}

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
    if producer.provenance.has_any_obligations()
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
    let producer_has_work = !producer.provenance.work_slice().is_empty();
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
                || separator.kind.effect().may_trap
                || separator.provenance.has_any_obligations()))
            || !separator.implicit_uses.is_empty()
            || !separator.implicit_defs.is_empty()
            || !separator.provenance.edges_slice().is_empty()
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

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use selected_instructions::{
        SelectedInstructionId, SelectedInstructionProvenance, SelectedOperand, VirtualRegisterId,
    };
    use semantic_vocabulary::{MachineId, ObligationId, OperationId};

    #[test]
    fn foldable_tail_guards_inlined_obligations_on_producer_and_separator() {
        let gpr = RegisterClassId(0);
        let key = RegisterConstraintKey::instruction(1);
        let make_operand = |operand, virtual_register, access| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(virtual_register),
            access,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let make_instruction = |id, kind, operands, provenance| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance,
        };
        let operation_id = OperationId::new(1).unwrap();
        let mut work_prov = SelectedInstructionProvenance::default();
        work_prov.extend_operations([operation_id]);
        work_prov.push_work(WorkSettlement {
            site: PsiProvenance::Operation(operation_id),
            units: 1,
        });
        let mut inlined_obl_prov = SelectedInstructionProvenance::default();
        inlined_obl_prov
            .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(1).unwrap());

        let run = |prod_prov: SelectedInstructionProvenance,
                   sep_prov: SelectedInstructionProvenance| {
            let instructions = vec![
                make_instruction(
                    1,
                    SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::unsigned(7),
                    },
                    vec![make_operand(0, 1, RegisterOperandAccess::Def)].into(),
                    prod_prov,
                ),
                make_instruction(
                    2,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    vec![
                        make_operand(0, 0, RegisterOperandAccess::Use),
                        make_operand(1, 2, RegisterOperandAccess::Def),
                    ]
                    .into(),
                    sep_prov,
                ),
                make_instruction(
                    3,
                    SelectedInstructionKind::WrappingAddI64,
                    vec![
                        make_operand(0, 1, RegisterOperandAccess::Use),
                        make_operand(1, 2, RegisterOperandAccess::Use),
                        make_operand(2, 3, RegisterOperandAccess::Def),
                    ]
                    .into(),
                    SelectedInstructionProvenance::default(),
                ),
            ];
            let defs = vec![1, 1, 1, 1];
            let uses = vec![1, 1, 1, 0];
            let edge_arguments = vec![false; 4];
            let live_after = LiveImplicitUnits::default();
            foldable_tail(
                &instructions,
                1,
                2,
                &instructions[2..3],
                None,
                &defs,
                &uses,
                &edge_arguments,
                &live_after,
                &[],
            )
        };

        assert_eq!(
            run(work_prov.clone(), SelectedInstructionProvenance::default()),
            Some(0),
            "clean work-bearing producer should fold across plain Load64 separator"
        );
        assert_eq!(
            run(
                inlined_obl_prov.clone(),
                SelectedInstructionProvenance::default()
            ),
            None,
            "producer carrying inlined_obligations must not fold across separator"
        );
        assert_eq!(
            run(work_prov, inlined_obl_prov),
            None,
            "work-bearing producer must not fold across separator carrying inlined_obligations"
        );
    }
}
