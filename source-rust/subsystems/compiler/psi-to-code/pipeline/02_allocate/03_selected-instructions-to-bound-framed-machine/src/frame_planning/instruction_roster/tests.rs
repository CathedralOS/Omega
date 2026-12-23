// Unit tests for `SelectedInstructionRoster` covering dense O(1), sparse binary-search, and duplicate-ID block-order lookups.

use super::SelectedInstructionRoster;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedCallTarget, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedTerminator,
};
use semantic_vocabulary::{BlockId, EdgeId, MachineId};

fn instruction(id: u32, callee: u32) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::InvokeNoNormal {
            target: SelectedCallTarget::Machine(MachineId::new(u64::from(callee)).unwrap()),
        },
        constraint: register_model::RegisterConstraintKey::instruction(0),
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: Default::default(),
    }
}

fn block(id: u32, body: Vec<SelectedInstruction>, terminator: u32) -> SelectedBlock {
    SelectedBlock {
        id: SelectedBlockId(id),
        origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(id) + 1).unwrap()),
        instructions: body,
        terminator: SelectedTerminator::InvokeNoNormal {
            instruction: instruction(terminator, 90 + id),
            psi_edge: EdgeId::new(u64::from(id) + 1).unwrap(),
        },
    }
}

fn callee(instruction: &SelectedInstruction) -> Option<MachineId> {
    instruction.kind.machine_callee()
}

#[test]
fn lookups_match_a_front_to_back_scan_of_bodies_and_terminators() {
    // Id 4 is a body instruction in block 1 and the terminator of block 0,
    // so block order puts the terminator first.
    let blocks = [
        block(0, vec![instruction(7, 1)], 4),
        block(1, vec![instruction(4, 2), instruction(2, 3)], 9),
    ];
    let roster = SelectedInstructionRoster::new(&blocks);

    let first = roster.instruction_or_terminator(SelectedInstructionId(4));
    assert_eq!(first.and_then(callee), MachineId::new(90));
    let body = roster.body_instruction(SelectedInstructionId(4));
    assert_eq!(body.and_then(callee), MachineId::new(2));
    assert!(roster.unique(SelectedInstructionId(4)).is_none());
    let (owner, row) = roster
        .unique_body_instruction(SelectedInstructionId(4))
        .unwrap();
    assert_eq!(
        (owner.id, callee(row)),
        (SelectedBlockId(1), MachineId::new(2))
    );

    let (owner, row) = roster.unique(SelectedInstructionId(9)).unwrap();
    assert_eq!(
        (owner.id, callee(row)),
        (SelectedBlockId(1), MachineId::new(91))
    );
    assert!(roster.body_instruction(SelectedInstructionId(9)).is_none());
    assert!(
        roster
            .unique_body_instruction(SelectedInstructionId(9))
            .is_none()
    );

    assert!(roster.contains(SelectedInstructionId(2)));
    assert!(!roster.contains(SelectedInstructionId(3)));
    assert!(
        roster
            .instruction_or_terminator(SelectedInstructionId(8))
            .is_none()
    );
    assert!(!SelectedInstructionRoster::default().contains(SelectedInstructionId(7)));
}

#[test]
fn dense_and_sparse_unique_rosters_resolve_all_ids() {
    let dense_blocks = [
        block(0, vec![instruction(10, 1), instruction(11, 2)], 12),
        block(1, vec![instruction(13, 3)], 14),
    ];
    let dense = SelectedInstructionRoster::new(&dense_blocks);
    assert_eq!(dense.dense_base, Some(10));
    assert!(dense.unique_ids);
    assert!(!dense.contains(SelectedInstructionId(9)));
    assert!(!dense.contains(SelectedInstructionId(15)));
    assert_eq!(
        dense
            .unique(SelectedInstructionId(11))
            .and_then(|(b, i)| Some((b.id, callee(i)?))),
        Some((SelectedBlockId(0), MachineId::new(2).unwrap()))
    );
    assert_eq!(
        dense
            .unique(SelectedInstructionId(14))
            .and_then(|(b, i)| Some((b.id, callee(i)?))),
        Some((SelectedBlockId(1), MachineId::new(91).unwrap()))
    );

    let sparse_blocks = [block(0, vec![instruction(2, 5), instruction(10, 6)], 20)];
    let sparse = SelectedInstructionRoster::new(&sparse_blocks);
    assert_eq!(sparse.dense_base, None);
    assert!(sparse.unique_ids);
    assert!(sparse.contains(SelectedInstructionId(10)));
    assert!(!sparse.contains(SelectedInstructionId(11)));
    assert_eq!(
        sparse
            .unique_body_instruction(SelectedInstructionId(2))
            .and_then(|(_, i)| callee(i)),
        MachineId::new(5)
    );
}

#[test]
fn transport_positions_follow_insertions_and_reject_ambiguous_ids() {
    let blocks = [
        block(
            0,
            vec![instruction(4, 1), instruction(42, 1), instruction(5, 1)],
            6,
        ),
        block(1, vec![instruction(4, 1)], 7),
    ];
    let roster = SelectedInstructionRoster::new(blocks.iter());
    assert_eq!(
        roster.position_in(&blocks[0], SelectedInstructionId(5)),
        Some(2)
    );
    assert_eq!(
        roster.position_in(&blocks[1], SelectedInstructionId(5)),
        None
    );
    assert_eq!(
        roster.position_in(&blocks[0], SelectedInstructionId(4)),
        None
    );
    assert_eq!(
        roster.position_in(&blocks[0], SelectedInstructionId(6)),
        None
    );
}
