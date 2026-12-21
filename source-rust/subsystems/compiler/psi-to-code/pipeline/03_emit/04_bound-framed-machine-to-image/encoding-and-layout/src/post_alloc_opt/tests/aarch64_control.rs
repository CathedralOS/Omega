// Unit tests for AArch64 control-flow folding, loop-test rotation, redundant
// bound pruning, and register-fold relocation, checking both emitted branch
// words after placement and surviving Psi edges.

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

fn placed(blocks: &[(&[u32], Exit)]) -> FunctionFragment {
    place_with_scratch(blocks, 0)
}

fn place_with_scratch(blocks: &[(&[u32], Exit)], scratch: u32) -> FunctionFragment {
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
                FusedCbnz(target) => (target, Some(Predicate::NonZeroV1)),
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
    let mut controls = ResolvedControls::unchanged(EncodedControlIndex::new(&controls).unwrap());
    let architecture = Architecture::Aarch64;
    patch_branches(&mut fragment, &mut [], architecture, &controls).unwrap();
    let original_controls = controls.clone();
    if scratch != 0 {
        let successors = super::super::spill_reload::build_successors(&fragment).unwrap();
        if super::super::aarch64_bounds::prune_redundant_bounds(
            &mut fragment,
            &successors,
            &mut controls,
            scratch,
        ) {
            super::super::rebuild_fragment_layout(&mut fragment, &mut []).unwrap();
        }
    }
    fn placement(
        controls: &mut ResolvedControls,
    ) -> Option<crate::post_alloc_opt::PlacementContext<'_>> {
        Some(crate::post_alloc_opt::PlacementContext {
            controls,
            contracts: None,
            next_machine: None,
            preserve_unwritten_volatiles: false,
        })
    }
    let mut replay_controls = controls.clone();
    let replay = replay_optimized_source(
        &fragment,
        architecture,
        placement(&mut replay_controls),
        None,
    )
    .unwrap();
    optimize_function_fragment(
        &mut fragment,
        &mut [],
        architecture,
        placement(&mut controls),
        None,
    )
    .unwrap();
    assert_eq!(controls, replay_controls);
    assert_eq!(fragment, replay);
    patch_branches(&mut fragment, &mut [], architecture, &controls).unwrap();
    for row in fragment
        .instructions()
        .filter(|row| controls.is_fallthrough_guard(row.instruction))
    {
        let validate = |candidate: &machine_code::FunctionFragmentInstructionSpan,
                        plan: &ResolvedControls| {
            crate::relative_branches::validate_branch_row(
                row.branch.as_deref().unwrap(),
                true,
                candidate,
                &candidate.bytes,
                architecture,
                plan,
                |block| Some(fragment.blocks[block.0 as usize].offset),
            )
        };
        validate(row, &controls).unwrap();
        assert!(validate(row, &original_controls).is_err());
        let mut moved = row.clone();
        moved.offset += 4;
        assert!(validate(&moved, &controls).is_err());
    }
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
    assert_eq!(
        condition.when_fallthrough_offset,
        row.offset + row.bytes.len() as u64
    );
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
            If(Predicate::NonZeroV1, 1),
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
        let fragment = placed(&[(&body, If(Predicate::NonZeroV1, 0)), (after, Return)]);
        assert_eq!(fragment.blocks[0].byte_count, 4 * (body.len() as u64 + 1));
        assert_eq!(
            fragment.blocks[0].instructions[before.len()].bytes,
            update.to_le_bytes()
        );
    }
    for (update, compare, predicate) in [
        (
            sub_imm(3, 3, 1),
            compare_immediate(3, 0),
            Predicate::U64LessThanV1,
        ),
        (
            sub_imm(3, 3, 1),
            compare_immediate(3, 1),
            Predicate::NonZeroV1,
        ),
        (
            add_imm(3, 3, 64),
            compare_immediate(3, 964),
            Predicate::U64LessThanV1,
        ),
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
            (&[update, compare], If(Predicate::U64LessThanV1, 0)),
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
        (&[range], If(Predicate::U64GreaterOrEqualV1, 3)),
        (&[difference, short], If(Predicate::U64LessThanV1, 3)),
        (&[], Return),
        (&[range], If(Predicate::U64GreaterOrEqualV1, 5)),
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
    let latch = conditional(&fragment, 4);
    assert_eq!(latch.predicate, Predicate::U64LessThanV1);
    assert_eq!(latch.when_taken_block, SelectedBlockId(1));
    assert_eq!(latch.when_fallthrough_block, SelectedBlockId(5));
    assert_eq!(latch.when_taken_edge, latch.when_fallthrough_edge);
    assert_eq!(
        fragment.blocks[4].instructions[0].bytes,
        [add_imm(3, 3, 1).to_le_bytes(), range.to_le_bytes()].concat()
    );
}

#[test]
fn rotated_counter_keeps_the_unsigned_cutoff_even_when_the_stride_skips_it() {
    let update = add_imm(3, 3, 64);
    let compare = compare_immediate(3, 964);
    let exit = If(Predicate::U64GreaterOrEqualV1, 2);
    let fragment = placed(&[(&[compare], exit), (&[update], Jump(0)), (&[], Return)]);
    let latch = conditional(&fragment, 1);
    assert_eq!(latch.predicate, Predicate::U64LessThanV1);
    assert_eq!(latch.byte_displacement, -8);
    assert_eq!(latch.when_taken_block, SelectedBlockId(1));
    assert_eq!(
        fragment.blocks[1].instructions[0].bytes,
        [update.to_le_bytes(), compare.to_le_bytes()].concat()
    );
    for (header, arithmetic) in [
        (&[add_imm(5, 5, 1), compare][..], update),
        (&[compare][..], add_imm(5, 5, 1)),
        (&[compare][..], add_imm(3, 5, 1)),
    ] {
        let fragment = placed(&[(header, exit), (&[arithmetic], Jump(0)), (&[], Return)]);
        assert!(matches!(
            fragment.blocks[1].instructions[1].branch.as_deref(),
            Some(Branch::Jump(_))
        ));
    }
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
            (&[range], If(Predicate::U64GreaterOrEqualV1, 3)),
            (
                &[operation, compare_immediate(9, 4)],
                If(Predicate::U64LessThanV1, 3),
            ),
            (&[], other_exit),
            (&[range], If(Predicate::U64GreaterOrEqualV1, 5)),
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
        (FusedCbnz(2), If(Predicate::NonZeroV1, 4)),
        (If(Predicate::NonZeroV1, 2), FusedCbnz(4)),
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

#[test]
fn countdown_may_widen_the_zero_test_but_cannot_truncate_it() {
    let subtract = sub_imm(3, 3, 1);
    let compare = compare_immediate(3, 0);
    let narrow = !(1 << 31);
    for (arithmetic, test, folded) in [
        (subtract & narrow, compare & narrow, true),
        (subtract & narrow, compare, true),
        (subtract, compare & narrow, false),
    ] {
        let fragment = placed(&[
            (&[arithmetic, test], If(Predicate::NonZeroV1, 0)),
            (&[], Return),
        ]);
        assert_eq!(fragment.blocks[0].instructions[1].bytes.is_empty(), folded);
    }
}

#[test]
fn inverted_guard_takes_the_repeated_tests_fallthrough() {
    let compare = compare_immediate(3, 4);
    let fragment = placed(&[
        (&[compare], If(Predicate::U64GreaterOrEqualV1, 2)),
        (&[], Return),
        (&[compare], If(Predicate::U64LessThanV1, 4)),
        (&[], Return),
        (&[], Return),
    ]);
    assert_eq!(
        conditional(&fragment, 0).when_taken_block,
        SelectedBlockId(3)
    );
}

#[test]
fn rotate_only_a_register_test_with_an_adjacent_exit() {
    let decrement = sub_imm(5, 5, 1);
    let fragment = placed(&[(&[], FusedCbnz(2)), (&[decrement], Jump(0)), (&[], Return)]);
    let latch = conditional(&fragment, 1);
    assert_eq!(latch.predicate, Predicate::ZeroV1);
    assert_eq!(latch.when_taken_block, SelectedBlockId(1));
    assert_eq!(latch.when_fallthrough_block, SelectedBlockId(2));
    assert_eq!(latch.byte_displacement, -4);
    assert_eq!(
        fragment.blocks[1].instructions[1].bytes,
        0xb4ff_ffe5u32.to_le_bytes()
    );
    for (prefix, exit) in [(&[add_imm(3, 3, 1)][..], 2), (&[][..], 3)] {
        let fragment = placed(&[
            (prefix, FusedCbnz(exit)),
            (&[decrement], Jump(0)),
            (&[], Return),
            (&[], Return),
        ]);
        assert!(matches!(
            fragment.blocks[1].instructions[1].branch.as_deref(),
            Some(Branch::Jump(_))
        ));
    }
}

#[test]
fn entry_check_discharges_only_a_dominated_bound_with_dead_scratch_and_flags() {
    // CMP count, #257 accepts counts through 256. The wider bound protects
    // a left shift even for callers whose count is not otherwise bounded.
    let limit = 0xd2e8_0006; // MOVZ X6, #0x4000, LSL #48
    let compare = subs_reg(31, 1, 6);
    for (setup, extra, next, scratch, reject, eliminated) in [
        (limit, 0x4e04_0c00, add_imm(3, 3, 4), 1 << 6, Return, true),
        (
            limit,
            add_imm(4, 6, 0),
            add_imm(3, 3, 4),
            1 << 6,
            Return,
            false,
        ),
        (
            limit,
            add_imm(4, 4, 1),
            add_imm(1, 1, 1),
            1 << 6,
            Return,
            false,
        ),
        (
            limit,
            add_imm(4, 4, 1),
            csel_eq(4, 5, 7),
            1 << 6,
            Return,
            false,
        ),
        (
            limit,
            add_imm(4, 4, 1),
            add_imm(3, 3, 4),
            1 << 7,
            Return,
            false,
        ),
        (
            limit,
            add_imm(4, 4, 1),
            add_imm(3, 3, 4),
            1 << 6,
            Jump(2),
            false,
        ),
        (
            0xd280_2006,
            add_imm(4, 4, 1),
            add_imm(3, 3, 4),
            1 << 6,
            Return,
            false,
        ),
        (limit, 0xd503_3fdf, add_imm(3, 3, 4), 1 << 6, Return, false),
    ] {
        let fragment = place_with_scratch(
            &[
                (
                    &[compare_immediate(1, 257)],
                    If(Predicate::U64LessThanV1, 2),
                ),
                (&[], reject),
                (&[setup, extra], Jump(3)),
                (&[compare], If(Predicate::U64GreaterOrEqualV1, 5)),
                (
                    &[next, compare_immediate(3, 256)],
                    If(Predicate::U64LessThanV1, 3),
                ),
                (&[], Return),
            ],
            scratch,
        );
        assert_eq!(
            fragment.blocks[2].instructions[0].bytes.is_empty(),
            eliminated
        );
        assert_eq!(fragment.blocks[3].byte_count == 0, eliminated);
        if eliminated {
            let guard = conditional(&fragment, 3);
            assert_eq!(guard.when_fallthrough_block, SelectedBlockId(4));
            assert_eq!(guard.when_fallthrough_offset, fragment.blocks[4].offset);
            assert_eq!(guard.when_fallthrough_edge, EdgeId::new(8));
        }
    }
}

#[test]
fn register_test_latch_can_follow_multiple_body_blocks() {
    let fragment = placed(&[
        (&[], FusedCbnz(3)),
        (&[add_imm(3, 3, 1)], Jump(2)),
        (&[sub_imm(5, 5, 1)], Jump(0)),
        (&[], Return),
    ]);
    let latch = conditional(&fragment, 2);
    assert_eq!(latch.when_taken_block, SelectedBlockId(1));
    assert_eq!(latch.when_fallthrough_block, SelectedBlockId(3));
}

#[test]
fn register_folds_preserve_rows_and_relocate_fused_branches() {
    // MUL x3,x1,x2 / MOV x3,x3 / ADD x3,x3,x4 -> MADD x3,x1,x2,x4.
    // An isolated self-copy in the fallthrough block disappears too.
    let fragment = placed(&[
        (&[0x9b02_7c23, 0xaa03_03e3, 0x8b04_0063], FusedCbnz(2)),
        (&[0xaa05_03e5], Return),
        (&[], Return),
    ]);
    let rows = &fragment.blocks[0].instructions;
    assert_eq!(rows.len(), 4);
    assert!(rows[0].bytes.is_empty() && rows[1].bytes.is_empty());
    assert_eq!(rows[2].offset, 0);
    assert_eq!(rows[3].offset, 4);
    assert_eq!(conditional(&fragment, 0).byte_displacement, 8);
    assert_eq!(
        fragment.bytes,
        [0x9b02_1023u32, 0xb500_0045, 0xd65f_03c0, 0xd65f_03c0]
            .map(u32::to_le_bytes)
            .concat()
    );
}

#[test]
fn placed_arithmetic_folds_only_exact_register_forms() {
    for (producer, consumer, expected) in [
        (0x9b02_7c23, 0xcb03_0083, 0x9b02_9023u32), // msub x3,x1,x2,x4
        (0x1b02_7c23, 0x0b03_0083, 0x1b02_1023),    // madd w3,w1,w2,w4
        (0xd37d_f023, 0x8b04_0063, 0x8b01_0c83),    // add x3,x4,x1,lsl #3
        (0x9345_fc23, 0xcb03_0083, 0xcb81_1483),    // sub x3,x4,x1,asr #5
        (0x5307_7c23, 0x4a03_0083, 0x4a41_1c83),    // eor w3,w4,w1,lsr #7
    ] {
        let fragment = placed(&[(&[producer, consumer], Return)]);
        assert_eq!(
            fragment.bytes,
            [expected, 0xd65f_03c0].map(u32::to_le_bytes).concat()
        );
    }
    for words in [
        [0x9b02_7c23, 0xcb04_0063], // product minus addend
        [0x9b02_7c23, 0x8b03_0063], // both operands read product
        [0x9b02_7c23, 0x8b04_0065], // product survives
        [0x9b02_7c23, 0xab04_0063], // flags
        [0x9b02_7c23, 0x0b04_0063], // mixed widths
        [0x9b02_1023, 0x8b04_0063], // existing accumulator
        [0xd37d_f023, 0x8b04_0463], // already shifted
        [0xd37d_ec23, 0x8b04_0063], // bitfield insert into zeros
        [0x5327_7c23, 0x4a03_0083], // reserved W shift
        [0x2a03_03e3, 0xaa04_03e3], // zero extension, real move
    ] {
        let fragment = placed(&[(&words, Return)]);
        assert_eq!(fragment.bytes[..8], words.map(u32::to_le_bytes).concat());
    }
}

#[test]
fn word_pairs_respect_register_banks_and_scaled_writeback() {
    for (first, second, pair, post) in [
        (0xb940_0061, 0xb940_0462, 0x2940_0861u32, 0x28c1_0861u32),
        (0xbd00_0462, 0xbd00_0061, 0x2d00_0861, 0x2c81_0861),
    ] {
        let fragment = placed(&[(&[first, second], Return)]);
        assert_eq!(
            fragment.bytes,
            [pair, 0xd65f_03c0].map(u32::to_le_bytes).concat()
        );
        let fragment = placed(&[(&[first, second, add_imm(3, 3, 8)], Return)]);
        assert_eq!(
            fragment.bytes,
            [post, 0xd65f_03c0].map(u32::to_le_bytes).concat()
        );
    }
    for words in [
        [0xb940_0063, 0xb940_0462], // first W load overwrites X base
        [0xb940_0061, 0xb940_0461], // same destination
        [0xb940_0061, 0xbd40_0462], // different register banks
        [0xb941_0061, 0xb941_0462], // scaled offset +64
    ] {
        let fragment = placed(&[(&words, Return)]);
        assert_eq!(fragment.bytes[..8], words.map(u32::to_le_bytes).concat());
    }
}

#[test]
fn neon_accumulate_requires_a_dead_shift_result_on_both_edges() {
    // SSHR v2.4s, v2.4s, #5 / ADD v1.4s, v2.4s, v1.4s
    let pair = [0x4f3b_0442, 0x4ea1_8441];
    let kill = super::ldr_q(2, 0, 0);
    let read = super::str_q(2, 0, 0);
    let good = placed(&[
        (&pair, If(Predicate::NonZeroV1, 2)),
        (&[kill], Return),
        (&[kill], Return),
    ]);
    let bad = placed(&[
        (&pair, If(Predicate::NonZeroV1, 2)),
        (&[kill], Return),
        (&[read], Return),
    ]);
    assert!(good.blocks[0].instructions[0].bytes.is_empty());
    assert_eq!(
        good.blocks[0].instructions[1].bytes,
        0x4f3b_1441u32.to_le_bytes()
    );
    assert_eq!(bad.blocks[0].instructions[0].bytes, pair[0].to_le_bytes());
    assert_eq!(bad.blocks[0].instructions[1].bytes, pair[1].to_le_bytes());
}

#[test]
fn neon_accumulate_keeps_live_partial_and_unknown_consumers() {
    // USHR v0.4s, v0.4s, #5 / ADD v1.4s, v1.4s, v0.4s
    let shift = 0x6f3b_0400u32;
    let add = 0x4ea0_8421u32;
    let kill = super::ldr_q(0, 1, 0);
    let folded = placed(&[(&[shift, add, kill], Return)]);
    assert_eq!(
        folded.blocks[0].instructions[1].bytes,
        0x6f3b_1401u32.to_le_bytes()
    );
    for barrier in [super::str_q(0, 1, 0), 0x4e18_1d20, 0xd503_3f9f] {
        let kept = placed(&[(&[shift, add, barrier, kill], Return)]);
        assert_eq!(kept.blocks[0].instructions[0].bytes, shift.to_le_bytes());
    }
    let live = placed(&[(&[shift, add], Return)]);
    assert_eq!(live.blocks[0].instructions[0].bytes, shift.to_le_bytes());
}

#[test]
fn neon_accumulate_checks_backedge_before_discarding_a_shift() {
    let shift = 0x4f3b_0442u32;
    let add = 0x4ea1_8441u32;
    let kill = super::ldr_q(2, 0, 0);
    let read = super::str_q(2, 0, 0);
    // The fallthrough path exits with a fresh V2. On the loop path the
    // first instruction either overwrites or observes the previous shift.
    for (first, expected) in [(kill, true), (read, false)] {
        let code = [first, shift, add];
        let result = placed(&[(&code, If(Predicate::NonZeroV1, 0)), (&[kill], Return)]);
        assert_eq!(result.blocks[0].instructions[1].bytes.is_empty(), expected);
    }
}

#[test]
fn neon_accumulate_rejects_wrong_shapes_and_register_ties() {
    let shift = 0x4f3b_0442u32;
    let add = 0x4ea1_8441u32;
    let kill = super::ldr_q(2, 0, 0);
    for (producer, consumer) in [
        (shift, 0x4ea1_8442), // result overwrites the temporary, not the accumulator
        (shift, 0x4ea2_8441), // both inputs read the temporary
        (shift, 0x4ea1_8443), // third destination
        (shift, 0x6ea1_8441), // subtract
        (shift, 0x4e61_8441), // 8H add
        (0x4f3b_2442, add),   // rounding shift
        (0x0f3b_0442, add),   // 2S shift
        (0x4f1b_0442, add),   // 8H shift
    ] {
        let result = placed(&[(&[producer, consumer, kill], Return)]);
        assert_eq!(
            result.blocks[0].instructions[0].bytes,
            producer.to_le_bytes()
        );
    }
}

#[test]
fn neon_shift_subtraction_respects_the_shift_input_and_live_accumulator() {
    let prefix = [0x4f3b_0442u32, 0x4ea1_8441];
    for (sub, next, reorder) in [
        (0x6ea0_8420, super::ldr_q(1, 0, 0), true),
        (0x6ea0_8420, super::str_q(1, 0, 0), false),
        (0x6ea0_8422, super::ldr_q(1, 0, 0), false),
    ] {
        let f = placed(&[(
            &[prefix[0], prefix[1], sub, next, super::ldr_q(2, 0, 0)],
            Return,
        )]);
        assert_eq!(
            f.blocks[0].instructions[1].bytes == sub.to_le_bytes(),
            reorder
        );
    }
}

#[test]
fn counted_vector_loop_needs_an_exact_multiple_and_an_unmodified_counter() {
    for (start, limit, update, expected) in [
        (0, 16, 1, true),
        (1, 16, 1, false),
        (0, 15, 1, false),
        (0, 16, 2, false),
    ] {
        let mut f = placed(&[
            (&[0xd280_0003 | (start << 5)], Jump(1)),
            (
                &[compare_immediate(3, limit)],
                If(Predicate::U64GreaterOrEqualV1, 4),
            ),
            (&[0x4ea1_8400, add_imm(3, 3, update)], Jump(3)),
            (&[], Jump(1)),
            (&[], Return),
        ]);
        let edges = super::super::spill_reload::build_successors(&f).unwrap();
        assert_eq!(
            super::super::aarch64_unroll::unroll(&mut f, &edges, 0),
            expected
        );
        if expected {
            assert_eq!(f.blocks[2].instructions[1].bytes.len(), 4 + 7 * 8)
        }
    }
}

#[test]
fn integer_lane_loads_keep_vector_reads_and_occupied_destinations() {
    for (last, expected) in [
        (super::str_q(2, 1, 0), false),
        (super::ldr_q(2, 1, 0), true),
    ] {
        let mut f = placed(&[(
            &[
                super::ldr_q(2, 0, 32),
                add_imm(4, 10, 3),
                0x9e66_004a,
                0x4e18_3c4b,
                last,
            ],
            Return,
        )]);
        let edges = super::super::spill_reload::build_successors(&f).unwrap();
        assert_eq!(
            super::super::aarch64_lanes::lower(&mut f, &edges, 1 << 14, 0),
            expected
        );
        if expected {
            assert_eq!(
                f.blocks[0].instructions[0].bytes,
                0xa942_2c0eu32.to_le_bytes()
            );
            assert_eq!(
                f.blocks[0].instructions[2].bytes,
                0xaa0e_03eau32.to_le_bytes()
            );
        }
    }
}

#[test]
fn unused_lane_still_reads_the_full_pair_and_keeps_live_vector_consumers() {
    for (end, accept) in [
        (super::ldr_q(5, 0, 0), true),
        (super::str_q(5, 0, 0), false),
    ] {
        let mut f = placed(&[(&[super::ldr_q(5, 7, 32), 0x9e66_00abu32, end], Return)]);
        let edges = super::super::spill_reload::build_successors(&f).unwrap();
        assert_eq!(
            super::super::aarch64_lanes::lower(&mut f, &edges, 0, 0),
            accept
        );
        if accept {
            assert_eq!(
                f.blocks[0].instructions[0].bytes,
                0xa942_7cebu32.to_le_bytes()
            )
        }
    }
}

fn aapcs64_void_contracts(machine: MachineId) -> selected_instructions::SelectedProgramContracts {
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use std::sync::Arc;
    use target_vocabulary::{
        LegalizedFunctionAbi, NativeExecutionFacts, NativeExecutionRoots,
        NativeFunctionPublication, NativePublicationFacts,
    };

    let call_plan = evaluate_call_plan(
        CallingPolicy::Aapcs64,
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let abis = [LegalizedFunctionAbi {
        ordinary_entry: None,
        machine,
        call_plan,
        entry_scalar_codecs: Vec::new(),
        scalar_parameters: Vec::new(),
        structural_parameters: Vec::new(),
        scalar: None,
        mixed_structural_scalar: None,
        assembly_return: None,
        assembly_register_versions: Vec::new(),
        assembly_hardware_entry: None,
    }];
    let publication = [NativeFunctionPublication {
        machine,
        operation_count: 0,
        sites: Vec::new(),
        call_targets: Vec::new(),
        byte_literals: Vec::new(),
    }];
    let summary = Arc::new(
        target_vocabulary::execution_facts::ReachableCallableInvocations {
            roots: vec![machine],
            reached_machines: vec![machine],
            invocations: Vec::new(),
            inputs: Vec::new(),
        },
    );
    let execution = NativeExecutionFacts::seal(
        NativeExecutionRoots {
            psi: terminal_psi::TerminalPsiIdentity {
                vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
            },
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
            work_schedule: semantic_vocabulary::WorkScheduleIdentity::new(1).unwrap(),
            selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3; 32]),
            budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
            entry: machine,
        },
        summary,
        Vec::new(),
    )
    .unwrap();
    selected_instructions::SelectedProgramContracts::new(
        Default::default(),
        None,
        Arc::from(abis),
        NativePublicationFacts::seal(publication.into(), Default::default()).unwrap(),
        Some(execution),
    )
    .unwrap()
}

fn written_masks(fragment: &FunctionFragment) -> (u32, u32) {
    let mut writes = 0u128;
    for block in &fragment.blocks {
        for row in &block.instructions {
            if !matches!(row.control, Control::None) || row.branch.is_some() {
                continue;
            }
            for &bytes in row.bytes.as_chunks::<4>().0 {
                let word = u32::from_le_bytes(bytes);
                if let Some((_, w)) = super::super::aarch64_ramp::registers(word) {
                    writes |= w;
                } else {
                    let dec = super::super::aarch64_decode::decode_aarch64(word);
                    if !dec.is_barrier {
                        writes |= dec.writes;
                    }
                }
            }
        }
    }
    ((writes as u32) & 0x7fff_ffff, (writes >> 32) as u32)
}

#[test]
fn ipra_preserve_unwritten_volatiles_blocks_ramp_and_restricts_lanes_scratch_to_ip_regs() {
    let machine = MachineId::new(1).unwrap();
    let contracts = aapcs64_void_contracts(machine);

    // 1. Packed affine ramp: writes only x8, x9, x10 and v1.
    //    With preserve_unwritten_volatiles=false, ramp hoists an offset vector into
    //    unwritten x11 and v0. With preserve_unwritten_volatiles=true, no unwritten
    //    GPR (x0..x7, x11..x15) or vector (v0, v2..v31) may be clobbered.
    let mut ramp_rows: Vec<_> = [
        0xd340_3c09u32,
        0x9100_0528,
        0xaa08_8128,
        0x9100_092a,
        0x9100_0d29,
        0xaa09_8149,
        0x9e67_0101,
    ]
    .into_iter()
    .enumerate()
    .map(|(i, w)| {
        make_row(
            i as u32,
            4 * i as u64,
            w.to_le_bytes().to_vec(),
            Control::None,
        )
    })
    .collect();
    ramp_rows[6]
        .bytes
        .extend_from_slice(&0x4e18_1d21u32.to_le_bytes());
    ramp_rows.push(make_row(
        7,
        32,
        0xd65f_03c0u32.to_le_bytes().to_vec(),
        Control::Return {
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    ));
    let ramp_bytes: Vec<u8> = ramp_rows
        .iter()
        .flat_map(|r| r.bytes.iter().copied())
        .collect();
    let ramp_base = FunctionFragment {
        machine,
        attachment: None,
        provenance: Default::default(),
        byte_count: ramp_bytes.len() as u64,
        bytes: ramp_bytes,
        blocks: vec![FunctionFragmentBlockSpan {
            block: SelectedBlockId(0),
            offset: 0,
            byte_count: 36,
            instructions: ramp_rows,
        }],
    };
    let (init_gprs, init_vecs) = written_masks(&ramp_base);
    assert_eq!(init_gprs, (1 << 8) | (1 << 9) | (1 << 10));
    assert_eq!(init_vecs, 1 << 1);

    // Non-IPRA caller-free mode still hoists the ramp using free caller-saved regs.
    let mut unguarded = ramp_base.clone();
    let mut unguarded_controls =
        ResolvedControls::unchanged(EncodedControlIndex::new(&[]).unwrap());
    optimize_function_fragment(
        &mut unguarded,
        &mut [],
        Architecture::Aarch64,
        Some(crate::post_alloc_opt::PlacementContext {
            controls: &mut unguarded_controls,
            contracts: Some(&contracts),
            next_machine: None,
            preserve_unwritten_volatiles: false,
        }),
        None,
    )
    .unwrap();
    let (_, unguarded_vecs) = written_masks(&unguarded);
    assert_ne!(
        unguarded_vecs & !init_vecs,
        0,
        "without IPRA protection, ramp should hoist into a fresh volatile vector"
    );

    // IPRA callee mode must NOT write any unwritten GPR (except x16/x17) or vector.
    let mut guarded = ramp_base.clone();
    let mut guarded_controls = ResolvedControls::unchanged(EncodedControlIndex::new(&[]).unwrap());
    let mut replay_controls = ResolvedControls::unchanged(EncodedControlIndex::new(&[]).unwrap());
    let replayed = replay_optimized_source(
        &ramp_base,
        Architecture::Aarch64,
        Some(crate::post_alloc_opt::PlacementContext {
            controls: &mut replay_controls,
            contracts: Some(&contracts),
            next_machine: None,
            preserve_unwritten_volatiles: true,
        }),
        None,
    )
    .unwrap();
    optimize_function_fragment(
        &mut guarded,
        &mut [],
        Architecture::Aarch64,
        Some(crate::post_alloc_opt::PlacementContext {
            controls: &mut guarded_controls,
            contracts: Some(&contracts),
            next_machine: None,
            preserve_unwritten_volatiles: true,
        }),
        None,
    )
    .unwrap();
    assert_eq!(guarded, replayed);
    let (guarded_gprs, guarded_vecs) = written_masks(&guarded);
    assert_eq!(
        guarded_gprs & !(init_gprs | (1 << 16) | (1 << 17)),
        0,
        "IPRA callee must not clobber unwritten GPRs"
    );
    assert_eq!(
        guarded_vecs & !init_vecs,
        0,
        "IPRA callee must not clobber unwritten vector registers"
    );

    // 2. Lane lowering with an occupied destination:
    //    writes x4, x10, x11, v2; x9 and x12..x15 are unwritten.
    //    With preserve_unwritten_volatiles=true, scratch must use x16 (IP0), NOT x9!
    let lanes_base = placed(&[(
        &[
            super::ldr_q(2, 0, 32),
            add_imm(4, 10, 3),
            0x9e66_004a,
            0x4e18_3c4b,
            super::ldr_q(2, 1, 0),
        ],
        Return,
    )]);
    let (lanes_init_gprs, lanes_init_vecs) = written_masks(&lanes_base);
    assert_eq!(lanes_init_gprs & (1 << 9), 0);

    let mut lanes_unguarded = lanes_base.clone();
    let mut lanes_unguarded_controls =
        ResolvedControls::unchanged(EncodedControlIndex::new(&[]).unwrap());
    optimize_function_fragment(
        &mut lanes_unguarded,
        &mut [],
        Architecture::Aarch64,
        Some(crate::post_alloc_opt::PlacementContext {
            controls: &mut lanes_unguarded_controls,
            contracts: Some(&contracts),
            next_machine: None,
            preserve_unwritten_volatiles: false,
        }),
        None,
    )
    .unwrap();
    let (lanes_unguarded_gprs, _) = written_masks(&lanes_unguarded);
    assert_ne!(
        lanes_unguarded_gprs & (1 << 9),
        0,
        "without IPRA protection, lanes lowering picks x9"
    );

    let mut lanes_guarded = lanes_base.clone();
    let mut lanes_guarded_controls =
        ResolvedControls::unchanged(EncodedControlIndex::new(&[]).unwrap());
    let mut lanes_replay_controls =
        ResolvedControls::unchanged(EncodedControlIndex::new(&[]).unwrap());
    let lanes_replayed = replay_optimized_source(
        &lanes_base,
        Architecture::Aarch64,
        Some(crate::post_alloc_opt::PlacementContext {
            controls: &mut lanes_replay_controls,
            contracts: Some(&contracts),
            next_machine: None,
            preserve_unwritten_volatiles: true,
        }),
        None,
    )
    .unwrap();
    optimize_function_fragment(
        &mut lanes_guarded,
        &mut [],
        Architecture::Aarch64,
        Some(crate::post_alloc_opt::PlacementContext {
            controls: &mut lanes_guarded_controls,
            contracts: Some(&contracts),
            next_machine: None,
            preserve_unwritten_volatiles: true,
        }),
        None,
    )
    .unwrap();
    assert_eq!(lanes_guarded, lanes_replayed);
    let (lanes_guarded_gprs, lanes_guarded_vecs) = written_masks(&lanes_guarded);
    assert_eq!(
        lanes_guarded_gprs & !(lanes_init_gprs | (1 << 16) | (1 << 17)),
        0,
        "IPRA callee lane lowering must not clobber unwritten GPRs like x9"
    );
    assert_ne!(
        lanes_guarded_gprs & (1 << 16),
        0,
        "IPRA callee lane lowering should still succeed using IPRA-clobbered x16"
    );
    assert_eq!(lanes_guarded_vecs & !lanes_init_vecs, 0);
}

#[test]
fn direct_internal_callee_matches_only_machine_calls_and_tail_calls() {
    let callee = MachineId::new(42).unwrap();
    let owner = target_vocabulary::CallSiteOwner::Operation(
        semantic_vocabulary::OperationId::new(1).unwrap(),
    );
    let edge = EdgeId::new(1).unwrap();
    assert_eq!(
        super::super::direct_internal_callee(&Control::InternalCall {
            target: selected_instructions::SelectedCallTarget::Machine(callee),
            owner,
        }),
        Some(callee)
    );
    assert_eq!(
        super::super::direct_internal_callee(&Control::TailCall {
            target: selected_instructions::SelectedCallTarget::Machine(callee),
            owner,
            psi_return_edge: edge,
        }),
        Some(callee)
    );
    assert_eq!(
        super::super::direct_internal_callee(&Control::InternalCall {
            target: selected_instructions::SelectedCallTarget::Callable {
                contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
            },
            owner,
        }),
        None
    );
    assert_eq!(
        super::super::direct_internal_callee(&Control::Return {
            psi_return_edge: edge,
        }),
        None
    );
}
