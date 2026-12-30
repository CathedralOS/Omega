// Unit tests for `attribution`: ordinal/interval exactness, zero-byte anchors, conditional
// branch fallthroughs, bridge continuations, operation traps, and corruption rejection.

use super::{
    Control, FunctionFragment, SelectedSuccessorRole, SemanticCodeAttribution, SemanticCodeSite,
    produce_current as produce, validate_current as validate,
};
use machine_code::{FunctionFragmentBlockSpan, FunctionFragmentInstructionSpan};
use selected_instructions::{
    MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId, SelectedInstructionId,
};
use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId};
use target_vocabulary::NativeFunctionPublication;

#[test]
fn attribution_requires_the_published_ordinal_and_complete_interval() {
    let (fragment, mut source) = fixture();
    let operation = OperationId::new(2).unwrap();
    let rows = produce(&fragment, &source).unwrap();
    validate(&fragment, &source, &rows).unwrap();
    let position = rows
        .iter()
        .position(|row| row.site == SemanticCodeSite::Operation(operation))
        .unwrap();
    assert_eq!(
        (
            rows[position].operation_ordinal,
            rows[position].code_offset,
            rows[position].byte_count
        ),
        (1, 5, 2)
    );
    for corruption in 0..4 {
        let mut changed = rows.clone();
        match corruption {
            0 => {
                changed.remove(position);
            }
            1 => changed[position].byte_count -= 1,
            2 => {
                changed[position].code_offset -= 1;
                changed[position].byte_count += 1;
            }
            3 => changed[position].operation_ordinal = 0,
            _ => unreachable!(),
        }
        assert!(
            validate(&fragment, &source, &changed).is_err(),
            "attribution corruption {corruption}"
        );
    }
    source
        .sites
        .retain(|(site, _)| *site != SemanticCodeSite::Operation(operation));
    assert!(produce(&fragment, &source).is_err());
    assert!(validate(&fragment, &source, &rows).is_err());
}

fn fixture() -> (FunctionFragment, NativeFunctionPublication) {
    let first = OperationId::new(1).unwrap();
    let second = OperationId::new(2).unwrap();
    let edge = EdgeId::new(3).unwrap();
    let source = NativeFunctionPublication {
        machine: MachineId::new(1).unwrap(),
        operation_count: 3,
        sites: vec![
            (first.into(), 0),
            (second.into(), 1),
            (SemanticCodeSite::Edge(edge), 2),
        ],
        byte_literals: Vec::new(),
        call_targets: Vec::new(),
    };
    let mut instructions = Vec::new();
    for (index, (offset, length, operation)) in [
        (0, 2, Some(first)),
        (2, 3, Some(first)),
        (5, 2, Some(second)),
        (7, 1, None),
    ]
    .into_iter()
    .enumerate()
    {
        instructions.push(FunctionFragmentInstructionSpan {
            instruction: SelectedInstructionId(index as u32),
            alternative: MachineAlternativeKey {
                family: MachineAlternativeFamily::MaterializeI64,
                variant: 0,
            },
            offset,
            bytes: vec![0x90; length].into(),
            branch: None,
            internal_machine_fixup: None,
            normalized_foreign_call_fixup: None,
            image_address_fixup: None,
            provenance: selected_instructions::SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: operation.into_iter().collect(),
                    ..Default::default()
                },
            ),
            control: if operation.is_some() {
                Control::None
            } else {
                Control::Return {
                    psi_return_edge: edge,
                }
            },
        });
    }
    let fragment = FunctionFragment {
        machine: source.machine,
        attachment: None,
        provenance: Default::default(),
        byte_count: 8,
        bytes: vec![0x90; 8],
        blocks: vec![FunctionFragmentBlockSpan {
            block: SelectedBlockId(0),
            offset: 0,
            byte_count: 8,
            instructions,
        }],
    };
    (fragment, source)
}

#[test]
fn process_exit_completion_edge_owns_its_terminal_span() {
    let (mut fragment, source) = fixture();
    let terminal = fragment.blocks[0].instructions.last_mut().unwrap();
    let Control::Return { psi_return_edge } = &terminal.control else {
        panic!("return fixture");
    };
    let psi_return_edge = *psi_return_edge;
    terminal.control = Control::HostedExitProcess {
        completion_edge: psi_return_edge,
    };
    let start = usize::try_from(terminal.offset).unwrap();
    let byte_count = terminal.bytes.len();
    let rows = produce(&fragment, &source).unwrap();
    validate(&fragment, &source, &rows).unwrap();
    let position = rows
        .iter()
        .position(|row| row.site == SemanticCodeSite::Edge(psi_return_edge))
        .unwrap();
    assert_eq!(rows[position].code_offset, start);
    assert_eq!(rows[position].byte_count, byte_count);
    let mut changed = rows.clone();
    changed[position].byte_count = 0;
    assert!(validate(&fragment, &source, &changed).is_err());
    let mut changed = rows;
    changed[position].code_offset += 1;
    assert!(validate(&fragment, &source, &changed).is_err());
}

#[test]
fn contiguous_spans_coalesce_without_absorbing_neighboring_operations() {
    let (fragment, source) = fixture();
    let rows = produce(&fragment, &source).unwrap();
    assert_eq!(rows.len(), 3);
    assert_eq!((rows[0].code_offset, rows[0].byte_count), (0, 5));
    validate(&fragment, &source, &rows).unwrap();

    let mut extended = rows.clone();
    extended[0].byte_count = 7;
    assert!(validate(&fragment, &source, &extended).is_err());
    let mut shifted = rows.clone();
    shifted[1].code_offset -= 1;
    shifted[1].byte_count += 1;
    assert!(validate(&fragment, &source, &shifted).is_err());
}

#[test]
fn an_empty_instruction_can_name_another_operation_inside_a_byte_range() {
    let (mut fragment, source) = fixture();
    let instructions = &mut fragment.blocks[0].instructions;
    // The second operation has a zero-byte site between the first operation's
    // two emitted spans, and a real instruction after them.
    let mut marker = instructions[2].clone();
    marker.instruction = SelectedInstructionId(4);
    marker.offset = 2;
    marker.bytes.clear();
    instructions.insert(1, marker);
    let rows = produce(&fragment, &source).unwrap();
    validate(&fragment, &source, &rows).unwrap();
    assert_eq!((rows[0].code_offset, rows[0].byte_count), (0, 5));
    let anchor = rows
        .iter()
        .position(|row| {
            row.site == SemanticCodeSite::Operation(OperationId::new(2).unwrap())
                && row.byte_count == 0
        })
        .unwrap();
    assert_eq!(rows[anchor].code_offset, 2);
    let mut shifted = rows.clone();
    shifted[anchor].code_offset += 1;
    let mut widened = rows.clone();
    widened[0].byte_count += 2;
    for (changed, broken) in [(&shifted, anchor), (&widened, 0)] {
        assert!(validate(&fragment, &source, changed).is_err());
        assert!(!super::interval_is_exact(&fragment, &changed[broken]).unwrap());
    }
    assert!(
        rows.iter()
            .all(|row| super::interval_is_exact(&fragment, row).unwrap())
    );
    let mut missing = rows;
    missing.remove(anchor);
    assert!(validate(&fragment, &source, &missing).is_err());
}

#[test]
fn omitted_operation_and_return_attribution_reject() {
    let (fragment, source) = fixture();
    let rows = produce(&fragment, &source).unwrap();
    for removed in 0..rows.len() {
        let mut omitted = rows.clone();
        omitted.remove(removed);
        assert!(validate(&fragment, &source, &omitted).is_err());
    }
}

#[test]
fn branch_edges_share_an_ordinal_and_keep_their_own_byte_ranges() {
    use machine_code::{
        FunctionFragmentBranchEvidence, FunctionFragmentConditionalBranchEvidence,
        FunctionFragmentConditionalBranchPredicate, FunctionFragmentSuccessorProvenance,
    };

    let (mut fragment, mut source) = fixture();
    let taken = EdgeId::new(3).unwrap();
    let fallthrough = EdgeId::new(4).unwrap();
    source.sites.push((SemanticCodeSite::Edge(fallthrough), 2));
    let successor = |edge, block| {
        std::sync::Arc::new(FunctionFragmentSuccessorProvenance {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(edge),
            block: SelectedBlockId(block),
            source_target: BlockId::new(block as u64).unwrap(),
            bindings: Vec::new(),
            work: Vec::new(),
        })
    };
    let branch = fragment.blocks[0].instructions.last_mut().unwrap();
    let predicate = FunctionFragmentConditionalBranchPredicate::NonZeroV1;
    branch.control = Control::ConditionalBranch {
        predicate,
        when_taken: successor(taken, 1),
        when_fallthrough: successor(fallthrough, 2),
    };
    branch.branch = Some(std::sync::Arc::new(
        FunctionFragmentBranchEvidence::Conditional(FunctionFragmentConditionalBranchEvidence {
            predicate,
            source_block: SelectedBlockId(0),
            when_taken_edge: Some(taken),
            when_taken_block: SelectedBlockId(1),
            when_taken_offset: 0,
            when_fallthrough_edge: Some(fallthrough),
            when_fallthrough_block: SelectedBlockId(2),
            when_fallthrough_offset: 8,
            byte_displacement: -8,
            decoded_register_reads: std::sync::Arc::from([]),
            decoded_effects: std::sync::Arc::new(
                selected_instructions::MachineEncodedEffects::fallthrough_v1(
                    Vec::new(),
                    Vec::new(),
                ),
            ),
        }),
    ));
    let mut rows = produce(&fragment, &source).unwrap();
    validate(&fragment, &source, &rows).unwrap();
    let expected = [(taken, 7, 1), (fallthrough, 8, 0)];
    for (row, (edge, offset, count)) in rows[2..].iter().zip(expected) {
        assert_eq!(
            *row,
            SemanticCodeAttribution {
                site: SemanticCodeSite::Edge(edge),
                operation_ordinal: 2,
                code_offset: offset,
                byte_count: count,
            }
        );
    }
    rows.last_mut().unwrap().code_offset = 9;
    assert!(validate(&fragment, &source, &rows).is_err());

    // The other edge's fallthrough anchor lies between two consecutive
    // instruction spans of the taken edge, all at the same authored ordinal.
    let mut following = fragment.blocks[0].instructions[0].clone();
    following.instruction = SelectedInstructionId(4);
    following.offset = 8;
    following.bytes = vec![0x90; 2].into();
    following.provenance = selected_instructions::SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            edges: vec![taken],
            ..Default::default()
        },
    );
    fragment.blocks[0].instructions.push(following);
    fragment.blocks[0].byte_count = 10;
    fragment.byte_count = 10;
    fragment.bytes.resize(10, 0x90);
    let rows = produce(&fragment, &source).unwrap();
    let edges: Vec<_> = rows
        .iter()
        .filter(|row| row.operation_ordinal == 2)
        .map(|row| (row.site, row.code_offset, row.byte_count))
        .collect();
    assert_eq!(
        edges,
        [
            (SemanticCodeSite::Edge(taken), 7, 3),
            (SemanticCodeSite::Edge(fallthrough), 8, 0)
        ]
    );
    validate(&fragment, &source, &rows).unwrap();
}

#[test]
fn bridge_continuation_does_not_attribute_the_semantic_edge_twice() {
    let (mut fragment, mut source) = fixture();
    let edge = EdgeId::new(4).unwrap();
    source
        .sites
        .push((SemanticCodeSite::Edge(edge), source.operation_count));
    source.operation_count += 1;
    let successor = machine_code::FunctionFragmentSuccessorProvenance {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(edge),
        block: SelectedBlockId(1),
        source_target: BlockId::new(2).unwrap(),
        bindings: Vec::new(),
        work: Vec::new(),
    };
    let mut jump = fragment.blocks[0].instructions[3].clone();
    jump.instruction = SelectedInstructionId(4);
    jump.offset = 8;
    jump.control = Control::Jump {
        successor: std::sync::Arc::new(successor.clone()),
    };
    fragment.blocks[0].instructions.push(jump.clone());
    jump.instruction = SelectedInstructionId(5);
    jump.offset = 9;
    jump.control = Control::Jump {
        successor: std::sync::Arc::new(machine_code::FunctionFragmentSuccessorProvenance {
            role: SelectedSuccessorRole::EdgeTransferContinuation,
            block: SelectedBlockId(2),
            ..successor
        }),
    };
    fragment.blocks[0].instructions.push(jump);
    fragment.blocks[0].byte_count = 10;
    fragment.byte_count = 10;
    fragment.bytes.resize(10, 0x90);
    let rows = produce(&fragment, &source).unwrap();
    validate(&fragment, &source, &rows).unwrap();
    let row = rows
        .iter()
        .find(|row| row.site == SemanticCodeSite::Edge(edge))
        .unwrap();
    assert_eq!((row.code_offset, row.byte_count), (8, 1));
    let mut forged = rows.clone();
    let row = forged
        .iter_mut()
        .find(|row| row.site == SemanticCodeSite::Edge(edge))
        .unwrap();
    row.byte_count = 2;
    assert!(validate(&fragment, &source, &forged).is_err());
    let row = forged
        .iter_mut()
        .find(|row| row.site == SemanticCodeSite::Edge(edge))
        .unwrap();
    row.code_offset = 9;
    row.byte_count = 1;
    assert!(validate(&fragment, &source, &forged).is_err());
}

#[test]
fn disjoint_same_site_spans_are_not_widened_over_another_operation() {
    let (mut fragment, source) = fixture();
    let instructions = &mut fragment.blocks[0].instructions;
    instructions[1]
        .provenance
        .set_operations(vec![OperationId::new(2).unwrap()]);
    instructions[2]
        .provenance
        .set_operations(vec![OperationId::new(1).unwrap()]);
    let rows = produce(&fragment, &source).unwrap();
    validate(&fragment, &source, &rows).unwrap();
    assert_eq!(rows.len(), 4);
    assert_eq!((rows[0].code_offset, rows[0].byte_count), (0, 2));
    assert_eq!((rows[1].code_offset, rows[1].byte_count), (5, 2));
    let forged = vec![
        SemanticCodeAttribution {
            site: SemanticCodeSite::Operation(OperationId::new(1).unwrap()),
            operation_ordinal: 0,
            code_offset: 0,
            byte_count: 7,
        },
        SemanticCodeAttribution {
            site: SemanticCodeSite::Operation(OperationId::new(2).unwrap()),
            operation_ordinal: 1,
            code_offset: 2,
            byte_count: 3,
        },
        SemanticCodeAttribution {
            site: SemanticCodeSite::Edge(EdgeId::new(3).unwrap()),
            operation_ordinal: 2,
            code_offset: 7,
            byte_count: 1,
        },
    ];
    assert!(validate(&fragment, &source, &forged).is_err());
}

#[test]
fn operation_trap_attributes_only_its_owning_occurrence() {
    let (mut fragment, source) = fixture();
    let expected = produce(&fragment, &source).unwrap();
    let operation = fragment.blocks[0].instructions[0]
        .provenance
        .operations_slice()[0];
    fragment.blocks[0].instructions[0].control = Control::OperationTrap { operation };
    let actual = produce(&fragment, &source).unwrap();
    assert_eq!(actual, expected);
    validate(&fragment, &source, &actual).unwrap();
    fragment.blocks[0].instructions[0].control = Control::OperationTrap {
        operation: OperationId::new(99).unwrap(),
    };
    assert!(produce(&fragment, &source).is_err());
    assert!(validate(&fragment, &source, &actual).is_err());
    fragment.blocks[0].instructions[0].control = Control::OperationTrap { operation };
    fragment.blocks[0].instructions[0]
        .provenance
        .push_edge(EdgeId::new(1).unwrap());
    assert!(produce(&fragment, &source).is_err());
    assert!(validate(&fragment, &source, &actual).is_err());
}

#[test]
fn internal_jump_attributes_its_operation_not_a_fabricated_edge() {
    let (mut fragment, source) = fixture();
    let expected = produce(&fragment, &source).unwrap();
    let operation = fragment.blocks[0].instructions[0]
        .provenance
        .operations_slice()[0];
    let successor = machine_code::FunctionFragmentSuccessorProvenance {
        role: SelectedSuccessorRole::OperationContinuation { operation },
        psi_edge: None,
        block: SelectedBlockId(1),
        source_target: BlockId::new(1).unwrap(),
        bindings: Vec::new(),
        work: Vec::new(),
    };
    fragment.blocks[0].instructions[0].control = Control::Jump {
        successor: std::sync::Arc::new(successor.clone()),
    };
    let actual = produce(&fragment, &source).unwrap();
    assert_eq!(actual, expected);
    validate(&fragment, &source, &actual).unwrap();
    for forged in [
        machine_code::FunctionFragmentSuccessorProvenance {
            psi_edge: EdgeId::new(1),
            ..successor.clone()
        },
        machine_code::FunctionFragmentSuccessorProvenance {
            role: SelectedSuccessorRole::OperationContinuation {
                operation: OperationId::new(99).unwrap(),
            },
            ..successor
        },
    ] {
        fragment.blocks[0].instructions[0].control = Control::Jump {
            successor: std::sync::Arc::new(forged),
        };
        assert!(produce(&fragment, &source).is_err());
        assert!(validate(&fragment, &source, &actual).is_err());
    }
}

#[test]
fn compiler_spill_gaps_remain_unattributed_and_every_site_interval_is_required() {
    let (mut fragment, source) = fixture();
    let instructions = &mut fragment.blocks[0].instructions;
    instructions[1].provenance = Default::default();
    instructions[2]
        .provenance
        .set_operations(vec![OperationId::new(1).unwrap()]);
    let rows = produce(&fragment, &source).unwrap();
    validate(&fragment, &source, &rows).unwrap();
    assert_eq!(rows.len(), 3);
    assert_eq!((rows[0].code_offset, rows[0].byte_count), (0, 2));
    assert_eq!((rows[1].code_offset, rows[1].byte_count), (5, 2));
    for missing in [0, 1] {
        let mut omitted = rows.clone();
        omitted.remove(missing);
        assert!(validate(&fragment, &source, &omitted).is_err());
    }
    let mut widened = rows.clone();
    widened[0].byte_count = 7;
    widened.remove(1);
    assert!(validate(&fragment, &source, &widened).is_err());
    let mut duplicate = rows.clone();
    duplicate.insert(1, rows[0]);
    assert!(validate(&fragment, &source, &duplicate).is_err());
    let mut reordered = rows.clone();
    reordered.swap(0, 1);
    assert!(validate(&fragment, &source, &reordered).is_err());
    let mut shifted = rows.clone();
    shifted[1].code_offset += 1;
    shifted[1].byte_count -= 1;
    assert!(validate(&fragment, &source, &shifted).is_err());
}

#[test]
fn contiguous_membership_cannot_be_forged_as_nonmaximal_intervals() {
    let (fragment, source) = fixture();
    let mut rows = produce(&fragment, &source).unwrap();
    let mut second = rows[0];
    rows[0].byte_count = 2;
    second.code_offset = 2;
    second.byte_count = 3;
    rows.insert(1, second);
    assert!(validate(&fragment, &source, &rows).is_err());
}

#[test]
fn duplicate_provenance_entries_on_adjacent_instruction_coalesce_cleanly() {
    let first = OperationId::new(1).unwrap();
    let edge = EdgeId::new(3).unwrap();

    // Adjacent instruction carrying duplicate operation provenance `[first, first]`
    // must deduplicate before coalescing, matching canonical set-then-coalesce order.
    let (mut fragment, source) = fixture();
    fragment.blocks[0].instructions[1]
        .provenance
        .set_operations(vec![first, first]);
    let rows = produce(&fragment, &source).unwrap();
    assert_eq!((rows[0].code_offset, rows[0].byte_count), (0, 5));
    validate(&fragment, &source, &rows).unwrap();

    // Adjacent instructions carrying duplicate edge provenance `[edge, edge]` on Control::None.
    let (mut edge_fragment, edge_source) = fixture();
    edge_fragment.blocks[0].instructions[0]
        .provenance
        .clear_operations();
    edge_fragment.blocks[0].instructions[0]
        .provenance
        .set_edges(vec![edge]);
    edge_fragment.blocks[0].instructions[1]
        .provenance
        .clear_operations();
    edge_fragment.blocks[0].instructions[1]
        .provenance
        .set_edges(vec![edge, edge]);
    let edge_rows = produce(&edge_fragment, &edge_source).unwrap();
    let coalesced_edge = edge_rows
        .iter()
        .find(|row| row.site == SemanticCodeSite::Edge(edge) && row.code_offset == 0)
        .unwrap();
    assert_eq!(coalesced_edge.byte_count, 5);
    validate(&edge_fragment, &edge_source, &edge_rows).unwrap();
}

#[test]
fn unordered_zero_byte_anchor_at_coalesced_boundary_coalesces_cleanly() {
    let (mut fragment, source) = fixture();
    let mut marker = fragment.blocks[0].instructions[0].clone();
    marker.instruction = SelectedInstructionId(4);
    marker.offset = 2;
    marker.bytes.clear();
    fragment.blocks[0].instructions.push(marker);
    let rows = produce(&fragment, &source).unwrap();
    assert_eq!((rows[0].code_offset, rows[0].byte_count), (0, 5));
    validate(&fragment, &source, &rows).unwrap();
}

#[test]
fn overlapping_instruction_matching_coalesced_span_fails_closed() {
    let (mut fragment, source) = fixture();
    let mut forged = fragment.blocks[0].instructions[0].clone();
    forged.instruction = SelectedInstructionId(4);
    forged.offset = 0;
    forged.bytes = vec![0x90; 5].into();
    fragment.blocks[0].instructions.push(forged);
    let error = produce(&fragment, &source).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("semantic physical intervals overlap"),
        "expected overlap error, got: {error}"
    );
}
