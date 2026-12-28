// Unit tests for span coalescing, frame attribution, overflow rejection, and `MachineIndex` lookup in `code_layout`.

use super::*;

#[test]
fn attributed_spans_preserve_gaps_and_allow_shared_overlap() {
    let machine = MachineId::new(1).unwrap();
    let regions = canonical_regions(
        machine,
        vec![
            code_region(40, 3),
            code_region(10, 2),
            code_region(12, 4),
            code_region(11, 3),
        ],
    )
    .unwrap();
    assert_eq!(regions, vec![code_region(10, 6), code_region(40, 3)]);
}

#[test]
fn frame_instructions_join_final_rows_without_filling_unattributed_bytes() {
    use machine_code::{FunctionAppliedFrameEpilogue, PlacedBlockSpan, PlacedInstructionSpan};
    use selected_instructions::{
        MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId, SelectedInstructionId,
    };
    use semantic_vocabulary::EdgeId;
    let machine = MachineId::new(1).unwrap();
    let block = SelectedBlockId(1);
    let instruction = |ordinal, offset, count| PlacedInstructionSpan {
        instruction: SelectedInstructionId(ordinal),
        alternative: MachineAlternativeKey {
            family: MachineAlternativeFamily::CompareI64Zero,
            variant: 1,
        },
        function_offset: offset,
        section_offset: 100 + offset,
        byte_count: count,
    };
    let mut fragment = PlacedFunctionFragment {
        source_function_index: 0,
        machine,
        section_offset: 100,
        byte_count: 22,
        blocks: vec![PlacedBlockSpan {
            block,
            function_offset: 2,
            section_offset: 102,
            byte_count: 20,
            instructions: vec![
                instruction(1, 2, 3),
                instruction(2, 7, 1),
                instruction(3, 20, 2),
            ],
        }],
    };
    let frame = FunctionAppliedFrameProtocol {
        machine,
        prologue_function_offset: 0,
        prologue_byte_count: 2,
        epilogues: vec![
            FunctionAppliedFrameEpilogue {
                block,
                return_instruction: SelectedInstructionId(2),
                psi_return_edge: EdgeId::new(1).unwrap(),
                function_offset: 5,
                byte_count: 2,
            },
            FunctionAppliedFrameEpilogue {
                block,
                return_instruction: SelectedInstructionId(3),
                psi_return_edge: EdgeId::new(2).unwrap(),
                function_offset: 18,
                byte_count: 2,
            },
        ],
    };
    let mut spans = Vec::new();
    append_fragment_spans(&fragment, &frame, 122, &mut spans).unwrap();
    assert_eq!(
        canonical_regions(machine, spans).unwrap(),
        vec![code_region(100, 8), code_region(118, 4)]
    );
    fragment.blocks[0].instructions[0].section_offset += 1;
    assert_eq!(
        append_fragment_spans(&fragment, &frame, 122, &mut Vec::new()),
        Err(NativeCodeLayoutError::InvalidInstructionSpan(machine))
    );
}

#[test]
fn overflowing_native_span_rejects() {
    let machine = MachineId::new(1).unwrap();
    assert_eq!(
        canonical_regions(machine, vec![code_region(u64::MAX, 1)]),
        Err(NativeCodeLayoutError::InvalidInstructionSpan(machine))
    );
}

#[test]
fn machine_index_uses_direct_slice_when_sorted_and_matches_unsorted_fallback() {
    let machine_2 = MachineId::new(2).unwrap();
    let machine_5 = MachineId::new(5).unwrap();
    let machine_7 = MachineId::new(7).unwrap();
    let machine_9 = MachineId::new(9).unwrap();

    let sorted = [machine_2, machine_5, machine_5, machine_9];
    let direct = MachineIndex::build(&sorted, |&machine| machine);
    assert!(matches!(direct, MachineIndex::Direct(_)));
    assert_eq!(direct.lookup_unique(machine_2, |&m| m), Ok(Some(0)));
    assert_eq!(
        direct.lookup_unique(machine_5, |&m| m),
        Err(NativeCodeLayoutError::AmbiguousRealization(machine_5))
    );
    assert_eq!(direct.lookup_unique(machine_7, |&m| m), Ok(None));
    assert_eq!(direct.lookup_unique(machine_9, |&m| m), Ok(Some(3)));

    let unsorted = [machine_9, machine_5, machine_2, machine_5];
    let fallback = MachineIndex::build(&unsorted, |&machine| machine);
    assert!(matches!(fallback, MachineIndex::Sorted(_)));
    assert_eq!(fallback.lookup_unique(machine_2, |&m| m), Ok(Some(2)));
    assert_eq!(
        fallback.lookup_unique(machine_5, |&m| m),
        Err(NativeCodeLayoutError::AmbiguousRealization(machine_5))
    );
    assert_eq!(fallback.lookup_unique(machine_7, |&m| m), Ok(None));
    assert_eq!(fallback.lookup_unique(machine_9, |&m| m), Ok(Some(0)));
}
