//! Exercise the emitted branch words after placement as well as the surviving
//! Psi edges. A compacted loop uses the PC of its new branch for displacement.
use super::{
    add_imm, csel_eq, make_row, optimize_function_fragment, replay_optimized_source, sub_imm,
    subs_reg,
};
use crate::frame_application::patch_branches;
use crate::pgo_layout::{ResolvedControls, branch_flip::family_for_predicate};
use isa_aarch64::{
    Aarch64ConditionalBranchForm,
    encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form,
    encode_aarch64_selected_conditional_branch_form, encode_aarch64_selected_jump_form,
    validated_aarch64_physical_register_model,
};
use machine_code::{
    BranchDisplacementField as Field, DeferredControlEncodingReason, EncodedBranchAlternative,
    EncodedControlAlternatives, EncodedControlIndex, FunctionFragment, FunctionFragmentBlockSpan,
    FunctionFragmentBranchEvidence as Branch,
    FunctionFragmentConditionalBranchEvidence as Conditional,
    FunctionFragmentConditionalBranchPredicate as Predicate,
    FunctionFragmentControlProvenance as Control, ResolvedJumpEvidence,
    SelectedFormDecodedFootprint, SelectedFormEncodingRow, SelectedFormEncodingState,
    SelectedFormMachineDisposition,
};
use selected_instructions::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, SelectedBlockId,
};
use semantic_vocabulary::{EdgeId, MachineId};
use target::Architecture;

#[derive(Clone, Copy)]
enum Exit {
    Jump(u32),
    If(Predicate, u32),
    FusedCbnz(u32),
    Return,
}

use Exit::{FusedCbnz, If, Jump, Return};
use Predicate::{NonZeroV1, U64GreaterOrEqualV1, U64LessThanV1};

fn placed(blocks: &[(&[u32], Exit)]) -> FunctionFragment {
    let physical = validated_aarch64_physical_register_model();
    let mut controls = Vec::new();
    let mut fragment = FunctionFragment {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        byte_count: 0,
        bytes: Vec::new(),
        blocks: Vec::new(),
    };
    for (index, &(words, exit)) in blocks.iter().enumerate() {
        let start = fragment.bytes.len() as u64;
        let source_block = SelectedBlockId(index as u32);
        let mut instructions = Vec::new();
        let mut append = |bytes: &[u8], control| {
            let offset = fragment.bytes.len() as u64;
            fragment.bytes.extend_from_slice(bytes);
            instructions.push(make_row(
                (offset / 4) as u32,
                offset,
                bytes.to_vec(),
                control,
            ));
        };
        for word in words {
            append(&word.to_le_bytes(), Control::None);
        }
        let edge = EdgeId::new(index as u64 * 2 + 1);
        if matches!(exit, Return) {
            append(
                &0xd65f_03c0u32.to_le_bytes(),
                Control::Return {
                    psi_return_edge: edge.unwrap(),
                },
            );
        } else {
            let (target, predicate) = match exit {
                Jump(target) => (target, None),
                If(predicate, target) => (target, Some(predicate)),
                FusedCbnz(target) => (target, Some(NonZeroV1)),
                Return => unreachable!(),
            };
            let family = predicate.map_or(Family::Jump, family_for_predicate);
            let alternative = MachineAlternativeKey { family, variant: 0 };
            let encoding = match exit {
                Jump(_) => encode_aarch64_selected_jump_form(physical, alternative, 0),
                If(..) => encode_aarch64_selected_conditional_branch_form(
                    physical,
                    alternative,
                    family,
                    Aarch64ConditionalBranchForm::CanonicalWordV1,
                    0,
                ),
                FusedCbnz(_) => encode_aarch64_fused_compare_i64_zero_branch_nonzero_to_cbnz_form(
                    physical,
                    physical.model().view_named("x5").unwrap().id,
                    0,
                ),
                Return => unreachable!(),
            }
            .unwrap();
            append(encoding.bytes(), Control::None);
            let row = instructions.last_mut().unwrap();
            row.alternative = alternative;
            let footprint = encoding.footprint();
            row.branch = Some(Box::new(if let Some(predicate) = predicate {
                Branch::Conditional(Conditional {
                    predicate,
                    source_block,
                    when_taken_edge: edge,
                    when_taken_block: SelectedBlockId(target),
                    when_taken_offset: 0,
                    when_fallthrough_edge: EdgeId::new(index as u64 * 2 + 2),
                    when_fallthrough_block: SelectedBlockId(index as u32 + 1),
                    when_fallthrough_offset: 0,
                    byte_displacement: 0,
                    decoded_register_reads: footprint.register_reads.clone(),
                    decoded_effects: footprint.encoded.clone(),
                })
            } else {
                Branch::Jump(ResolvedJumpEvidence {
                    source_block,
                    target_edge: edge,
                    target_block: SelectedBlockId(target),
                    target_offset: 0,
                    byte_displacement: 0,
                    decoded_effects: footprint.encoded.clone(),
                })
            }));
            let baseline = EncodedBranchAlternative {
                alternative,
                bytes: row.bytes.clone(),
                field: if predicate.is_some() {
                    Field::Aarch64Conditional19
                } else {
                    Field::Aarch64Branch26
                },
                field_offset: 0,
                reference_offset: 0,
                footprint: SelectedFormDecodedFootprint {
                    register_reads: footprint.register_reads.clone(),
                    register_writes: footprint.register_writes.clone(),
                    implicit_defs: footprint.encoded.implicit_unit_defs.clone(),
                    implicit_clobbers: footprint.encoded.implicit_unit_clobbers.clone(),
                    encoded: footprint.encoded.clone(),
                },
            };
            controls.push(SelectedFormEncodingRow {
                instruction: row.instruction,
                alternative,
                machine_disposition: SelectedFormMachineDisposition::RetainedV1,
                code: Default::default(),
                address: None,
                footprint: Default::default(),
                state: SelectedFormEncodingState::DeferredControl {
                    reason: DeferredControlEncodingReason::RequiresResolvedBranchLayout,
                    alternatives: EncodedControlAlternatives {
                        baseline,
                        widened: None,
                        shortened: None,
                    }
                    .into(),
                },
            });
        }
        fragment.byte_count = fragment.bytes.len() as u64;
        fragment.blocks.push(FunctionFragmentBlockSpan {
            block: source_block,
            offset: start,
            byte_count: fragment.byte_count - start,
            instructions,
        });
    }
    let controls = ResolvedControls::unchanged(EncodedControlIndex::new(&controls).unwrap());
    let architecture = Architecture::Aarch64;
    patch_branches(&mut fragment, &mut [], architecture, &controls).unwrap();
    let placement = Some(crate::post_alloc_opt::PlacementContext {
        controls: &controls,
        contracts: None,
        next_machine: None,
    });
    let replay = replay_optimized_source(&fragment, architecture, placement, None).unwrap();
    optimize_function_fragment(&mut fragment, &mut [], architecture, placement, None).unwrap();
    assert_eq!(fragment, replay);
    patch_branches(&mut fragment, &mut [], architecture, &controls).unwrap();
    fragment
}

fn conditional(fragment: &FunctionFragment, index: usize) -> &Conditional {
    let row = fragment.blocks[index].instructions.last().unwrap();
    let Some(Branch::Conditional(condition)) = row.branch.as_deref() else {
        panic!("expected a conditional branch")
    };
    assert_eq!(
        condition.when_taken_offset,
        fragment.blocks[condition.when_taken_block.0 as usize].offset
    );
    assert_eq!(condition.when_fallthrough_offset, row.offset + 4);
    assert_eq!(condition.when_taken_edge, EdgeId::new(index as u64 * 2 + 1));
    condition
}

fn compare_immediate(source: u32, immediate: u32) -> u32 {
    0xf100_001f | source << 5 | immediate << 10
}

#[test]
fn fallthrough_and_countdown_compact_the_placed_loop() {
    let fragment = placed(&[
        (&[add_imm(3, 4, 0)], Jump(1)),
        (
            &[sub_imm(3, 3, 1), compare_immediate(3, 0)],
            If(NonZeroV1, 1),
        ),
        (&[], Return),
    ]);
    let jump = &fragment.blocks[0].instructions[1];
    let Some(Branch::Jump(evidence)) = jump.branch.as_deref() else {
        panic!("lost the entry edge")
    };
    assert!(jump.bytes.is_empty());
    assert_eq!(evidence.target_edge, EdgeId::new(1));
    assert_eq!(
        (
            jump.offset,
            evidence.target_offset,
            evidence.byte_displacement
        ),
        (4, 4, 0)
    );
    let body = &fragment.blocks[1];
    assert_eq!((body.offset, body.byte_count), (4, 8));
    assert!(body.instructions[1].bytes.is_empty());
    assert_eq!(body.instructions[1].offset, body.instructions[2].offset);
    assert_eq!(conditional(&fragment, 1).byte_displacement, -4);
    // subs x3, x3, #1 ; b.ne .-4 ; ret
    assert_eq!(
        fragment.bytes[4..],
        [0xf100_0463u32, 0x54ff_ffe1, 0xd65f_03c0]
            .map(u32::to_le_bytes)
            .concat()
    );
}

#[test]
fn only_physical_fallthrough_jumps_disappear() {
    let fragment = placed(&[(&[], Jump(2)), (&[], Jump(0)), (&[], Return)]);
    assert_eq!(
        fragment.blocks[0].instructions[0].bytes,
        0x1400_0002u32.to_le_bytes()
    );
    assert_eq!(
        fragment.blocks[1].instructions[0].bytes,
        0x17ff_ffffu32.to_le_bytes()
    );
}

#[test]
fn countdown_preserves_live_carry_on_either_edge_and_nonzero_cutoffs() {
    // CSEL.HS observes the carry bit that SUBS and CMP #0 may set differently.
    let select_carry = csel_eq(4, 5, 6) | (2 << 12);
    for (before, after) in [
        (&[select_carry][..], &[][..]),
        (&[][..], &[select_carry][..]),
    ] {
        let update = sub_imm(3, 3, 1);
        let mut body = before.to_vec();
        body.extend([update, compare_immediate(3, 0)]);
        let fragment = placed(&[(&body, If(NonZeroV1, 0)), (after, Return)]);
        assert_eq!(fragment.blocks[0].byte_count, 4 * (body.len() as u64 + 1));
        assert_eq!(
            fragment.blocks[0].instructions[before.len()].bytes,
            update.to_le_bytes()
        );
    }
    for (update, compare, predicate) in [
        (sub_imm(3, 3, 1), compare_immediate(3, 0), U64LessThanV1),
        (sub_imm(3, 3, 1), compare_immediate(3, 1), NonZeroV1),
        (add_imm(3, 3, 64), compare_immediate(3, 964), U64LessThanV1),
    ] {
        let fragment = placed(&[(&[update, compare], If(predicate, 0)), (&[], Return)]);
        assert_eq!(
            fragment.blocks[0].instructions[1].bytes,
            compare.to_le_bytes()
        );
    }
}

#[test]
fn identical_subtraction_preserves_all_flags_unless_an_input_was_overwritten() {
    let compare = subs_reg(31, 1, 3);
    for destination in [9, 1, 3] {
        let update = subs_reg(destination, 1, 3) & !(1 << 29);
        let fragment = placed(&[
            (&[update, compare], If(U64LessThanV1, 0)),
            (&[csel_eq(4, 5, 6)], Return),
        ]);
        let body = &fragment.blocks[0].instructions;
        assert_eq!(body[1].bytes.is_empty(), destination == 9);
        let expected = if destination == 9 {
            subs_reg(9, 1, 3)
        } else {
            update
        };
        assert_eq!(body[0].bytes, expected.to_le_bytes());
    }
}

#[test]
fn repeated_range_test_routes_exhaustion_to_return_and_short_ranges_to_scalar() {
    let range = subs_reg(31, 3, 1);
    let difference = subs_reg(9, 1, 3) & !(1 << 29);
    let short = compare_immediate(9, 4);
    let fragment = placed(&[
        (&[range], If(U64GreaterOrEqualV1, 3)),
        (&[difference, short], If(U64LessThanV1, 3)),
        (&[], Return),
        (&[range], If(U64GreaterOrEqualV1, 5)),
        (&[add_imm(3, 3, 1)], Jump(0)),
        (&[], Return),
    ]);
    assert_eq!(
        conditional(&fragment, 0).when_taken_block,
        SelectedBlockId(5)
    );
    assert_eq!(
        conditional(&fragment, 1).when_taken_block,
        SelectedBlockId(4)
    );
    assert_eq!(
        conditional(&fragment, 3).when_taken_block,
        SelectedBlockId(5)
    );
}

#[test]
fn scalar_shortcut_requires_a_unique_predecessor_unchanged_inputs_and_dead_flags() {
    let range = subs_reg(31, 3, 1);
    for (operation, scalar, other_exit) in [
        (add_imm(3, 3, 1), add_imm(9, 9, 1), Return),
        (add_imm(9, 9, 1), csel_eq(4, 5, 6), Return),
        (add_imm(9, 9, 1), add_imm(9, 9, 1), Jump(1)),
    ] {
        let fragment = placed(&[
            (&[range], If(U64GreaterOrEqualV1, 3)),
            (&[operation, compare_immediate(9, 4)], If(U64LessThanV1, 3)),
            (&[], other_exit),
            (&[range], If(U64GreaterOrEqualV1, 5)),
            (&[scalar], Return),
            (&[], Return),
        ]);
        assert_eq!(
            conditional(&fragment, 1).when_taken_block,
            SelectedBlockId(3)
        );
    }
}

#[test]
fn fused_register_branch_does_not_test_the_preceding_compare() {
    let compare = compare_immediate(3, 0);
    for (first, repeated) in [
        (FusedCbnz(2), If(NonZeroV1, 4)),
        (If(NonZeroV1, 2), FusedCbnz(4)),
    ] {
        let fragment = placed(&[
            (&[compare], first),
            (&[], Return),
            (&[compare], repeated),
            (&[], Return),
            (&[], Return),
        ]);
        assert_eq!(
            conditional(&fragment, 0).when_taken_block,
            SelectedBlockId(2)
        );
    }
}
