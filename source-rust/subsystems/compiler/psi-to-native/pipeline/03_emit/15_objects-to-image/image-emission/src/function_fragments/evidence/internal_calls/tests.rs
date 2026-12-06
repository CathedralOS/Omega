use super::*;
use machine_code::{
    FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentControlProvenance,
    FunctionFragmentInstructionSpan,
};
use selected_instructions::{
    MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId, SelectedInstructionId,
};
fn fragment() -> FunctionFragment {
    FunctionFragment {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: target_vocabulary::TerminalPsiProvenance {
            operations: vec![],
            edges: vec![],
        },
        byte_count: 12,
        bytes: vec![0x90; 12],
        blocks: vec![FunctionFragmentBlockSpan {
            block: SelectedBlockId(0),
            offset: 0,
            byte_count: 12,
            instructions: [0, 4, 8]
                .into_iter()
                .enumerate()
                .map(|(id, offset)| FunctionFragmentInstructionSpan {
                    instruction: SelectedInstructionId(id as u32),
                    offset,
                    bytes: vec![0x90; 2],
                    alternative: MachineAlternativeKey {
                        family: MachineAlternativeFamily::MaterializeI64,
                        variant: 0,
                    },
                    branch: None,
                    internal_machine_fixup: None,
                    normalized_foreign_call_fixup: None,
                    image_address_fixup: None,
                    provenance: Default::default(),
                    control: FunctionFragmentControlProvenance::None,
                })
                .collect(),
        }],
    }
}
fn copies() -> PhysicalArgumentSpan {
    PhysicalArgumentSpan::Copy {
        extent: vec![SelectedInstructionId(0), SelectedInstructionId(1)],
        transfers: vec![SelectedInstructionId(0), SelectedInstructionId(1)],
    }
}
#[test]
fn current_internal_copy_spans_preserve_gaps_and_follow_layout() {
    let mut fragment = fragment();
    assert_eq!(
        argument_extent(&fragment, &copies(), &fragment.blocks[0].instructions[2]).unwrap(),
        (0, 6)
    );
    fragment.blocks[0].instructions[1].offset = 6;
    assert_eq!(
        argument_extent(&fragment, &copies(), &fragment.blocks[0].instructions[2]).unwrap(),
        (0, 8)
    );
    assert_eq!(
        argument_extent(
            &fragment,
            &PhysicalArgumentSpan::Call,
            &fragment.blocks[0].instructions[2]
        )
        .unwrap(),
        (8, 2)
    );
}
#[test]
fn current_internal_copy_spans_refuse_missing_duplicate_overlapping_and_empty_transfers() {
    for mutation in 0..6 {
        let mut fragment = fragment();
        match mutation {
            0 => {
                fragment.blocks[0].instructions.remove(0);
            }
            1 => {
                let row = fragment.blocks[0].instructions[0].clone();
                fragment.blocks[0].instructions.push(row);
            }
            2 => fragment.blocks[0].instructions[1].offset = 1,
            3 => fragment.blocks[0].instructions[1].bytes.clear(),
            4 => fragment.blocks[0].instructions[1].offset = u64::MAX,
            _ => fragment.blocks[0].instructions.swap(0, 1),
        }
        let call = fragment.blocks[0]
            .instructions
            .iter()
            .find(|row| row.instruction == SelectedInstructionId(2))
            .unwrap();
        assert!(
            argument_extent(&fragment, &copies(), call).is_err(),
            "mutation {mutation}"
        );
    }
    let fragment = fragment();
    let incomplete = PhysicalArgumentSpan::Copy {
        extent: vec![SelectedInstructionId(0), SelectedInstructionId(1)],
        transfers: vec![SelectedInstructionId(0)],
    };
    assert!(argument_extent(&fragment, &incomplete, &fragment.blocks[0].instructions[2]).is_err());
}
