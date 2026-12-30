// Checks whether a selected spill victim is a single-block fixed unsigned
// 64-bit `MaterializeI64` value with clean provenance and at least one flexible
// future use eligible for rematerialization.

use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedInstruction, SelectedInstructionKind, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerSign, ScalarType};

use crate::RecoveryClassificationError;
use register_homes::{NoAdmittedRecoveryReason, RecoveryClassification, RecoveryFutureUse};
use selected_instructions::VirtualFixedConstraintSite;

pub(super) fn classify(
    function: usize,
    selected: &selected_instructions::SelectedFunction,
    ranges: &selected_instructions::FunctionLiveRanges,
    choice: &register_homes::SpillChoice,
    victim: &selected_instructions::VirtualRegister,
    range: &selected_instructions::VirtualLiveRange,
) -> Result<RecoveryClassification, RecoveryClassificationError> {
    if !is_fixed_unsigned_u64(victim.scalar_type) {
        return no_recovery(NoAdmittedRecoveryReason::UnsupportedScalarType);
    }
    let (defining_id, source_value) = match victim.origin {
        VirtualRegisterOrigin::BlockParameter { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => {
            return no_recovery(NoAdmittedRecoveryReason::UnsupportedRangeShape);
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::EntryParameter { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. } => {
            return no_recovery(NoAdmittedRecoveryReason::EntryParameter);
        }
        VirtualRegisterOrigin::InstructionResult {
            instruction,
            source_value,
        } => (instruction, source_value),
    };
    let fragments = ranges.fragments(range);
    if crate::liveness::edge_values::has_edge_use(selected, victim.id)
        || fragments.len() != 1
        || fragments[0].block != choice.block
        || !range.edge_connectors.is_empty()
    {
        return no_recovery(NoAdmittedRecoveryReason::UnsupportedRangeShape);
    }
    if ranges.fixed_constraints(range).iter().any(|fixed| {
        matches!(
            fixed.site,
            VirtualFixedConstraintSite::Operand { point, .. } if point >= choice.point
        )
    }) {
        return no_recovery(NoAdmittedRecoveryReason::FutureFixedUse);
    }
    let defining = unique_definition(function, selected, victim.id, defining_id)?;
    // Reject proof-bearing arithmetic definitions explicitly so we never
    // rematerialize an operation that carries proof obligations instead of a
    // pure constant.
    // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for rematerializable ops.
    #[allow(clippy::wildcard_enum_match_arm)]
    match defining.kind {
        SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::ExactAddI64Immediate { .. }
        | SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::ExactMultiplyI64 { .. }
        | SelectedInstructionKind::ExactRemainderU64 { .. }
        | SelectedInstructionKind::WrappingDivideI64 { .. }
        | SelectedInstructionKind::ExactDivideI64 { .. }
        | SelectedInstructionKind::ExactRemainderI64 { .. } => {
            return no_recovery(NoAdmittedRecoveryReason::ProofBearingDefinition);
        }
        SelectedInstructionKind::MaterializeI64 { .. } => {}
        _ => return no_recovery(NoAdmittedRecoveryReason::NonMaterializeDefinition),
    }
    let SelectedInstructionKind::MaterializeI64 { value } = defining.kind else {
        unreachable!("materialize kind established above")
    };
    if defining.operands.len() != 1
        || defining.operands[0].virtual_register != victim.id
        || defining.operands[0].access != RegisterOperandAccess::Def
        || defining.provenance.values_slice() != [source_value]
        || defining.provenance.operations_slice().len() != 1
        || !defining.provenance.edges_slice().is_empty()
        || defining.provenance.has_any_obligations()
        || defining.provenance.work_slice().is_empty()
        || !defining.provenance.work_slice().iter().all(|work| {
            work.site
                == operation_evidence::provenance::PsiProvenance::Operation(
                    defining.provenance.operations_slice()[0],
                )
        })
        || !matches!(victim.scalar_type, ScalarType::Integer(integer) if integer.admits(value.into_integer_value()))
    {
        return Err(RecoveryClassificationError::VictimMismatch {
            function,
            register: victim.id.0,
        });
    }
    let future_uses = future_uses(function, selected, ranges, choice, victim.id, range)?;
    if future_uses.is_empty() {
        return no_recovery(NoAdmittedRecoveryReason::NoFutureUse);
    }
    Ok(
        RecoveryClassification::ImmediateU64RematerializationCandidate {
            defining_instruction: defining.id,
            source_value,
            value: value.into_integer_value(),
            provenance: defining.provenance.clone(),
            future_uses,
        },
    )
}

// Scans every block and instruction (including terminators) to fail closed
// with `VictimMismatch` if `victim` has multiple definitions or does not match
// the instruction recorded in `victim.origin`.
fn unique_definition(
    function: usize,
    selected: &selected_instructions::SelectedFunction,
    victim: VirtualRegisterId,
    expected: selected_instructions::SelectedInstructionId,
) -> Result<&SelectedInstruction, RecoveryClassificationError> {
    let mut found = None;
    for block in &selected.blocks {
        for instruction in block_instructions(block) {
            if instruction.operands.iter().any(|operand| {
                operand.virtual_register == victim
                    && matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    )
            }) {
                if found.is_some() {
                    return Err(RecoveryClassificationError::VictimMismatch {
                        function,
                        register: victim.0,
                    });
                }
                found = Some(instruction);
            }
        }
    }
    match found {
        Some(instruction) if instruction.id == expected => Ok(instruction),
        _ => Err(RecoveryClassificationError::VictimMismatch {
            function,
            register: victim.0,
        }),
    }
}

fn future_uses(
    function: usize,
    selected: &selected_instructions::SelectedFunction,
    ranges: &selected_instructions::FunctionLiveRanges,
    choice: &register_homes::SpillChoice,
    victim: VirtualRegisterId,
    range: &selected_instructions::VirtualLiveRange,
) -> Result<Vec<RecoveryFutureUse>, RecoveryClassificationError> {
    let choice_block = selected.block(choice.block).or_else(|| {
        selected
            .blocks
            .iter()
            .find(|candidate| candidate.id == choice.block)
    });
    let mut uses = Vec::new();
    for occurrence in ranges.occurrences(range) {
        if occurrence.point < choice.point || occurrence.access != RegisterOperandAccess::Use {
            continue;
        }
        let block = ranges.block_domain_at(occurrence.point).ok_or(
            RecoveryClassificationError::VictimMismatch {
                function,
                register: victim.0,
            },
        )?;
        let Some(candidate) = choice_block.filter(|_| block.block == choice.block) else {
            return Err(RecoveryClassificationError::VictimMismatch {
                function,
                register: victim.0,
            });
        };
        if !block_instructions(candidate).any(|instruction| {
            instruction.id == occurrence.instruction
                && instruction.operands.iter().any(|operand| {
                    operand.operand == occurrence.operand
                        && operand.virtual_register == victim
                        && operand.access == RegisterOperandAccess::Use
                        && operand.fixed_view.is_none()
                })
        }) {
            return Err(RecoveryClassificationError::VictimMismatch {
                function,
                register: victim.0,
            });
        }
        uses.push(RecoveryFutureUse {
            block: block.block,
            point: occurrence.point,
            instruction: occurrence.instruction,
            operand: occurrence.operand,
        });
    }
    if uses.len() > 1 {
        uses.sort_unstable();
        uses.dedup();
    }
    Ok(uses)
}

fn block_instructions(
    block: &selected_instructions::SelectedBlock,
) -> impl Iterator<Item = &SelectedInstruction> {
    let terminator = selected_instructions::terminator_instruction(&block.terminator);
    block.instructions.iter().chain(std::iter::once(terminator))
}

fn is_fixed_unsigned_u64(scalar: ScalarType) -> bool {
    matches!(
        scalar,
        ScalarType::Integer(integer)
            if !integer.is_address()
                && integer.sign() == IntegerSign::Unsigned
                && integer.bits() == Some(64)
    )
}

fn no_recovery(
    reason: NoAdmittedRecoveryReason,
) -> Result<RecoveryClassification, RecoveryClassificationError> {
    Ok(RecoveryClassification::NoAdmittedRecovery { reason })
}
#[cfg(test)]
mod tests;
