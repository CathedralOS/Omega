// Unit tests verifying call-origin capture for completion terminators and refusal of absent or ambiguous instruction IDs.

use super::*;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedCallTarget, SelectedInstruction,
    SelectedInstructionKind, SelectedTerminator, terminator_instruction,
};
use semantic_vocabulary::{BlockId, EdgeId, MachineId};

fn completion() -> SelectedBlock {
    let edge = EdgeId::new(7).unwrap();
    let mut provenance = selected_instructions::SelectedInstructionProvenance::default();
    provenance.edges.push(edge);
    SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: Vec::new(),
        terminator: SelectedTerminator::InvokeNoNormal {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::InvokeNoNormal {
                    target: SelectedCallTarget::Machine(MachineId::new(9).unwrap()),
                },
                constraint: register_model::RegisterConstraintKey::instruction(0),
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance,
            },
            psi_edge: edge,
        },
    }
}

#[test]
fn completion_call_keeps_the_callee_and_edge_without_retaining_the_block() {
    let blocks = [completion()];
    let roster = SelectedInstructionRoster::new(&blocks);
    let origin = instruction_origin(&roster, SelectedInstructionId(3)).unwrap();
    drop(roster);
    drop(blocks);
    assert_eq!(origin.block, SelectedBlockId(0));
    assert_eq!(origin.callee, MachineId::new(9));
    assert_eq!(origin.edges, [EdgeId::new(7).unwrap()]);
    assert!(origin.operations.is_empty());
}

#[test]
fn absent_or_ambiguous_instruction_does_not_acquire_call_custody() {
    let mut block = completion();
    let roster = SelectedInstructionRoster::new([&block]);
    assert!(instruction_origin(&roster, SelectedInstructionId(4)).is_none());
    block
        .instructions
        .push(terminator_instruction(&block.terminator).clone());
    let roster = SelectedInstructionRoster::new([&block]);
    assert!(instruction_origin(&roster, SelectedInstructionId(3)).is_none());
}
