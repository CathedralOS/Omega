// Records pre- and post-insertion instruction index maps so boundary
// settlements can be remapped accurately when rewrites insert instructions.

use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBoundarySettlement, SelectedBoundarySettlementPayload,
};

pub(crate) fn gap_tables(carries: bool, block: &SelectedBlock) -> (Vec<u32>, Vec<u32>) {
    let capacity = usize::from(carries) * (block.instructions.len() + 1);
    (Vec::with_capacity(capacity), Vec::with_capacity(capacity))
}

pub(crate) fn push_position(table: &mut Vec<u32>, carries: bool, at: usize) -> Option<()> {
    if carries {
        table.push(u32::try_from(at).ok()?);
    }
    Some(())
}

pub(crate) fn remap(
    settlements: &mut [SelectedBoundarySettlement],
    boundaries: &[u32],
    positions: &[u32],
    block: SelectedBlockId,
) -> Option<()> {
    for settlement in settlements {
        if settlement.block != block {
            continue;
        }
        // `ClaimCompletion` settlements anchor at the gap before any inserted
        // pre-instruction code (`boundaries`), whereas other settlements track
        // the rewritten instruction's final index (`positions`).
        let table = match settlement.settlement {
            SelectedBoundarySettlementPayload::ClaimCompletion(_) => boundaries,
            SelectedBoundarySettlementPayload::HostedExitProcessI32 { .. }
            | SelectedBoundarySettlementPayload::HostedWriteByteI32 { .. } => positions,
        };
        settlement.instruction_index = *table.get(settlement.instruction_index as usize)?;
    }
    Some(())
}

pub(crate) fn shift_before_insertion(
    settlements: &mut [SelectedBoundarySettlement],
    block: SelectedBlockId,
    insertion_index: u32,
) -> Option<()> {
    for settlement in settlements {
        if settlement.block != block {
            continue;
        }
        // `ClaimCompletion` anchors at the gap before pre-instruction code
        // inserted at `insertion_index`, so only strictly later indices shift;
        // `HostedWriteByteI32` and `HostedExitProcessI32` track the
        // instruction's final index and shift at `>=`.
        let shifts = match settlement.settlement {
            SelectedBoundarySettlementPayload::ClaimCompletion(_) => {
                settlement.instruction_index > insertion_index
            }
            SelectedBoundarySettlementPayload::HostedExitProcessI32 { .. }
            | SelectedBoundarySettlementPayload::HostedWriteByteI32 { .. } => {
                settlement.instruction_index >= insertion_index
            }
        };
        if shifts {
            settlement.instruction_index = settlement.instruction_index.checked_add(1)?;
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::shift_before_insertion;
    use selected_instructions::{
        SelectedBlockId, SelectedBoundarySettlement, SelectedBoundarySettlementPayload,
    };
    use semantic_vocabulary::{BoundaryMachineId, EdgeId, OperationId, ValueId};

    fn claim_completion(operation: u64) -> SelectedBoundarySettlementPayload {
        SelectedBoundarySettlementPayload::ClaimCompletion(
            target_vocabulary::LegalizedBoundarySettlement {
                operation: OperationId::new(operation).unwrap(),
                boundary: BoundaryMachineId::new(1).unwrap(),
                provider_execution:
                    target_vocabulary::ProviderExecutionBinding::from_execution_record(
                        target_vocabulary::ProviderPlanReportIdentity::new(1).unwrap(),
                        1,
                        2,
                        3,
                        4,
                    )
                    .unwrap(),
                realization: target_vocabulary::ClaimCompletionOnlyRealization,
                arguments: std::sync::Arc::from([]),
                completion_claim_sources: std::sync::Arc::from([]),
                completion_receipts: std::sync::Arc::from([]),
                work: std::sync::Arc::from([]),
                effect: operation_evidence::provenance::EffectLink {
                    input: 1,
                    output: 2,
                },
                ownership: std::sync::Arc::from([]),
            },
        )
    }

    #[test]
    fn shift_before_insertion_keeps_claim_completion_at_gap_and_advances_hosted_anchors() {
        let block = SelectedBlockId(3);
        let other_block = SelectedBlockId(4);
        let mut settlements = vec![
            SelectedBoundarySettlement {
                block,
                instruction_index: 2,
                settlement: claim_completion(10),
            },
            SelectedBoundarySettlement {
                block,
                instruction_index: 3,
                settlement: claim_completion(11),
            },
            SelectedBoundarySettlement {
                block,
                instruction_index: 2,
                settlement: SelectedBoundarySettlementPayload::HostedWriteByteI32 {
                    operation: OperationId::new(1).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32,
                    ),
                    boundary: BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
            },
            SelectedBoundarySettlement {
                block,
                instruction_index: 2,
                settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    edge: EdgeId::new(3).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                    ),
                    boundary: BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
            },
            SelectedBoundarySettlement {
                block: other_block,
                instruction_index: 2,
                settlement: SelectedBoundarySettlementPayload::HostedWriteByteI32 {
                    operation: OperationId::new(2).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32,
                    ),
                    boundary: BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
            },
        ];

        assert!(shift_before_insertion(&mut settlements, block, 2).is_some());
        assert_eq!(settlements[0].instruction_index, 2);
        assert_eq!(settlements[1].instruction_index, 4);
        assert_eq!(settlements[2].instruction_index, 3);
        assert_eq!(settlements[3].instruction_index, 3);
        assert_eq!(settlements[4].instruction_index, 2);
    }
}
