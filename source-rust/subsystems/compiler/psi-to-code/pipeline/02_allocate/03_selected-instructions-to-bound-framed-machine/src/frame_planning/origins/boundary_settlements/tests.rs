// Unit tests verifying boundary settlement anchor capture and refusal of substituted sources, scratch slots, or duplicate/missing blocks.

use super::*;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBoundarySettlement,
    SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionProvenance, SelectedOperand, VirtualRegisterId,
};
use semantic_vocabulary::{BlockId, BoundaryMachineId, EdgeId, MachineId, OperationId, ValueId};

fn fixture() -> SelectedFunction {
    let operation = OperationId::new(1).unwrap();
    let edge = EdgeId::new(2).unwrap();
    let value = ValueId::new(3).unwrap();
    let boundary = BoundaryMachineId::new(4).unwrap();
    let block = SelectedBlockId(0);
    let instruction = |id, kind, provenance| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: register_model::RegisterConstraintKey::instruction(0),
        operands: (vec![SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(0),
            access: register_model::RegisterOperandAccess::Use,
            class: register_model::RegisterClassId(0),
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance,
    };
    SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            payloads: Default::default(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: std::sync::Arc::from([operation]),
                edges: std::sync::Arc::from([edge]),
            },
            structural: None,
            structural_block_parameters: vec![],
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            virtual_registers: vec![],
            boundary_settlements: vec![
                SelectedBoundarySettlement {
                    block,
                    instruction_index: 0,
                    settlement: SelectedBoundarySettlementPayload::HostedWriteByteI32 {
                        operation,
                        boundary,
                        source: value,
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32,
                        ),
                    },
                },
                SelectedBoundarySettlement {
                    block,
                    instruction_index: 1,
                    settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge,
                        boundary,
                        source: value,
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                    },
                },
            ],
        }),
        entry_block: block,
        blocks: vec![SelectedBlock {
            id: block,
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![instruction(
                10,
                SelectedInstructionKind::HostedWriteByteI32 {
                    slot: LocalStorageSlotId::Boundary { operation }.into(),
                },
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        operations: vec![operation],
                        values: vec![value],
                        ..Default::default()
                    },
                ),
            )],
            terminator: SelectedTerminator::HostedExitProcess {
                completion_edge: edge,
                instruction: instruction(
                    11,
                    SelectedInstructionKind::HostedExitProcessI32,
                    SelectedInstructionProvenance::from_data(
                        selected_instructions::SelectedInstructionProvenanceData {
                            edges: vec![edge],
                            values: vec![value],
                            ..Default::default()
                        },
                    ),
                ),
            },
        }]
        .into(),
    }
}

#[test]
fn boundary_anchors_preserve_ordinary_and_nonreturning_occurrences() {
    let rows = capture_function(&fixture()).unwrap();
    assert_eq!(
        rows.iter().map(|row| row.anchor).collect::<Vec<_>>(),
        vec![SelectedInstructionId(10), SelectedInstructionId(11)]
    );
    let mut changed = fixture();
    changed.boundary_settlements[1].instruction_index = 0;
    assert_eq!(
        capture_function(&changed),
        Err("process exit source substitution")
    );
    let mut changed = fixture();
    if let SelectedTerminator::HostedExitProcess {
        completion_edge, ..
    } = &mut changed.blocks[0].terminator
    {
        *completion_edge = EdgeId::new(9).unwrap();
    }
    assert_eq!(
        capture_function(&changed),
        Err("process exit source substitution")
    );
}

#[test]
fn boundary_sources_and_scratch_slots_cannot_be_substituted() {
    let mut changed = fixture();
    changed.blocks[0].instructions[0].provenance.clear_values();
    assert_eq!(
        capture_function(&changed),
        Err("byte output source or scratch substitution")
    );
    let mut changed = fixture();
    changed.blocks[0].instructions[0].kind = SelectedInstructionKind::HostedWriteByteI32 {
        slot: LocalStorageSlotId::Boundary {
            operation: OperationId::new(7).unwrap(),
        }
        .into(),
    };
    assert_eq!(
        capture_function(&changed),
        Err("byte output source or scratch substitution")
    );
    let mut changed = fixture();
    changed.blocks[0].instructions[0]
        .provenance
        .clear_operations();
    assert_eq!(
        capture_function(&changed),
        Err("byte output source or scratch substitution")
    );
}

#[test]
fn duplicate_blocks_and_empty_settlements_preserve_lookup_contract() {
    let mut empty = fixture();
    empty.boundary_settlements.clear();
    assert_eq!(capture_function(&empty), Ok(Vec::new()));

    let mut duplicated = fixture();
    let duplicate = duplicated.blocks[0].clone();
    duplicated.blocks.push(duplicate);
    assert_eq!(
        capture_function(&duplicated),
        Err("settlement has duplicate blocks")
    );

    let mut missing = fixture();
    missing.boundary_settlements[0].block = SelectedBlockId(9);
    assert_eq!(capture_function(&missing), Err("settlement has no block"));
}
