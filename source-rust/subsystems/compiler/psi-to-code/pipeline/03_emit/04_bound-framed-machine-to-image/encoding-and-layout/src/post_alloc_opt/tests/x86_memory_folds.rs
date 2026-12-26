use super::super::x86::peephole::optimize_x86_64_region;
use super::{make_x86_single_block_fragment, optimize_function_fragment};
use iced_x86::{Decoder, DecoderOptions, Instruction, OpKind, Register};
use target::Architecture;

fn optimize(input: &[&[u8]], live: u16) -> Vec<u8> {
    let mut fragment = make_x86_single_block_fragment(input);
    let rows = &mut fragment.blocks[0].instructions;
    optimize_x86_64_region(rows, false, live);
    rows.iter()
        .flat_map(|row| row.bytes.iter().copied())
        .collect()
}

pub(super) fn decode(bytes: &[u8]) -> Instruction {
    let mut decoder = Decoder::new(64, bytes, DecoderOptions::NONE);
    let instruction = decoder.decode();
    assert!(!instruction.is_invalid(), "{bytes:02x?}");
    assert!(!decoder.can_decode(), "{bytes:02x?}");
    instruction
}

#[test]
fn stack_updates_preserve_flags_width_and_signed_immediates() {
    type Case = (&'static [u8], &'static [u8], &'static [u8], &'static [u8]);
    let cases: &[Case] = &[
        (
            &[0x8b, 0x44, 0x24, 0xf0],
            &[0x81, 0xc0, 0, 0, 0, 0x80],
            &[0x89, 0x44, 0x24, 0xf0],
            &[0x81, 0x44, 0x24, 0xf0, 0, 0, 0, 0x80],
        ),
        (
            &[0x4c, 0x8b, 0x94, 0x24, 0, 1, 0, 0],
            &[0x49, 0x81, 0xea, 0xff, 0xff, 0xff, 0xff],
            &[0x4c, 0x89, 0x94, 0x24, 0, 1, 0, 0],
            &[0x48, 0x81, 0xac, 0x24, 0, 1, 0, 0, 0xff, 0xff, 0xff, 0xff],
        ),
        (
            &[0x48, 0x8b, 4, 0x24],
            &[0x48, 5, 1, 2, 3, 4],
            &[0x48, 0x89, 0x44, 0x24, 0],
            &[0x48, 0x81, 4, 0x24, 1, 2, 3, 4],
        ),
        (
            &[0x8b, 4, 0x24],
            &[0x2d, 1, 2, 3, 4],
            &[0x89, 4, 0x24],
            &[0x81, 0x2c, 0x24, 1, 2, 3, 4],
        ),
        (
            &[0x44, 0x8b, 0x0c, 0x24],
            &[0x41, 0x83, 0xc1, 0xff],
            &[0x44, 0x89, 0x0c, 0x24],
            &[0x83, 4, 0x24, 0xff],
        ),
    ];
    for &(load, arithmetic, store, expected) in cases {
        let output = optimize(&[load, arithmetic, store], 0);
        assert_eq!(output, expected);
        let folded = decode(&output);
        let original = decode(arithmetic);
        assert_eq!(folded.mnemonic(), original.mnemonic());
        assert_eq!(folded.rflags_written(), original.rflags_written());
        assert_eq!(folded.immediate(1), original.immediate(1));
        assert_eq!(folded.memory_base(), Register::RSP);
        assert_eq!(folded.memory_size(), decode(load).memory_size());
        assert_eq!(
            folded.memory_displacement64(),
            decode(store).memory_displacement64()
        );
    }
}

const LOAD: &[u8] = &[0x48, 0x8b, 0x4c, 0x24, 8];
const ADD: &[u8] = &[0x48, 0x81, 0xc1, 1, 2, 3, 4];
const STORE: &[u8] = &[0x48, 0x89, 0x4c, 0x24, 8];

#[test]
fn stack_updates_require_identical_slot_register_width_and_last_use() {
    let cases: &[&[&[u8]]] = &[
        &[LOAD, ADD, STORE, &[0x48, 0x85, 0xc9]],
        &[LOAD, ADD, &[0x48, 0x89, 0x4c, 0x24, 9]],
        &[LOAD, ADD, &[0x48, 0x89, 0x54, 0x24, 8]],
        &[LOAD, ADD, &STORE[1..]],
        &[LOAD, &ADD[1..], STORE],
        &[&LOAD[1..], ADD, STORE],
        &[LOAD, &[0x48, 0x83, 0xd1, 1], STORE],
        &[LOAD, &[0x48, 0x83, 0xc2, 1], STORE],
        &[
            &[0x48, 0x8b, 0x4c, 0x44, 8],
            ADD,
            &[0x48, 0x89, 0x4c, 0x44, 8],
        ],
        &[
            &[0x49, 0x8b, 0x4c, 0x24, 8],
            ADD,
            &[0x49, 0x89, 0x4c, 0x24, 8],
        ],
    ];
    for &input in cases {
        assert_eq!(optimize(input, 0), input.concat());
    }
    let input = [LOAD, ADD, STORE];
    assert_eq!(optimize(&input, 2), input.concat());
}

#[test]
fn packed_integer_memory_operands_round_trip_at_each_width() {
    for opcode in [
        0xd5, 0xd8, 0xd9, 0xda, 0xdb, 0xdc, 0xdd, 0xde, 0xdf, 0xe0, 0xe3, 0xe4, 0xe5, 0xe8, 0xe9,
        0xea, 0xeb, 0xec, 0xed, 0xee, 0xef, 0xf5, 0xf8, 0xf9, 0xfa, 0xfc, 0xfd, 0xfe,
    ] {
        for length in [0, 1] {
            let load = [0xc5, 0xfa | length << 2, 0x6f, 0x57, 0xfe];
            let arithmetic = [0xc5, 0xf1 | length << 2, opcode, 0xd2];
            check_vector(&load, &arithmetic);
        }
        for length in [8, 0x28, 0x48] {
            let arithmetic = [0x62, 0xf1, 0x75, length, opcode, 0xd2];
            for (prefix, movement) in [(0x7c, 0x10), (0x7e, 0x6f), (0x7f, 0x6f), (0xff, 0x6f)] {
                check_vector(
                    &[0x62, 0xf1, prefix, length, movement, 0x57, 0xfe],
                    &arithmetic,
                );
                check_vector(
                    &[0x62, 0xf1, prefix, length, movement, 0x97, 1, 1, 0, 0],
                    &arithmetic,
                );
            }
        }
    }
}

fn check_vector(load: &[u8], arithmetic: &[u8]) {
    let folded = decode(&optimize(&[load, arithmetic], u16::MAX));
    let original = decode(arithmetic);
    let source = decode(load);
    assert_eq!(folded.mnemonic(), original.mnemonic());
    assert_eq!(folded.op0_register(), original.op0_register());
    assert_eq!(folded.op1_register(), original.op1_register());
    assert_eq!(folded.op2_kind(), OpKind::Memory);
    assert_eq!(folded.memory_size().size(), source.memory_size().size());
    assert_eq!(folded.memory_base(), source.memory_base());
    assert_eq!(
        folded.memory_displacement64(),
        source.memory_displacement64()
    );
}

const VECTOR: &[u8] = &[0x62, 0xf1, 0x7e, 0x48, 0x6f, 0x17];
const SUB: &[u8] = &[0x62, 0xf1, 0x75, 0x48, 0xf8, 0xd2];

#[test]
fn vector_folds_respect_order_width_masks_and_liveness() {
    for arithmetic in [
        [0x62, 0xf1, 0x6d, 0x48, 0xf8, 0xd1], // sub with load on left
        [0x62, 0xf1, 0x6d, 0x48, 0xf9, 0xd1],
        [0x62, 0xf1, 0x75, 0x28, 0xf8, 0xd2],
        [0x62, 0xf1, 0x75, 0x49, 0xf8, 0xd2],
        [0x62, 0xf1, 0x6d, 0x48, 0xfc, 0xd2], // both operands
    ] {
        let input = [VECTOR, &arithmetic];
        assert_eq!(optimize(&input, u16::MAX), input.concat());
    }
    let other_destination = &[0x62, 0xf1, 0x75, 0x48, 0xf8, 0xda][..];
    let use_again = &[0x62, 0xf1, 0x7e, 0x48, 0x7f, 0x17][..];
    let input = [VECTOR, other_destination, use_again];
    assert_eq!(optimize(&input, u16::MAX), input.concat());
    let kill = &[0x62, 0xf1, 0x6d, 0x48, 0xef, 0xd2][..];
    assert_eq!(
        optimize(&[VECTOR, other_destination, kill], u16::MAX),
        [&[0x62, 0xf1, 0x75, 0x48, 0xf8, 0x1f][..], kill].concat()
    );
}

#[test]
fn folds_stop_at_target_block_entries() {
    for (input, split) in [
        (&[LOAD, ADD, STORE, &[0xb9, 1, 0, 0, 0]][..], 1),
        (&[LOAD, ADD, STORE, &[0xb9, 1, 0, 0, 0]][..], 2),
        (&[VECTOR, SUB][..], 1),
    ] {
        let mut fragment = make_x86_single_block_fragment(input);
        let first = &mut fragment.blocks[0];
        let mut suffix = first.instructions.split_off(split);
        let offset = suffix[0].offset;
        first.byte_count = offset;
        // A back edge enters directly at the arithmetic or store.
        let displacement = offset as i64 - fragment.byte_count as i64 - 2;
        let mut jump = super::make_row(
            input.len() as u32,
            fragment.byte_count,
            vec![0xeb, displacement as u8],
            super::FunctionFragmentControlProvenance::None,
        );
        jump.alternative.family = selected_instructions::MachineAlternativeFamily::Jump;
        jump.branch = Some(std::sync::Arc::new(
            machine_code::FunctionFragmentBranchEvidence::Jump(
                machine_code::ResolvedJumpEvidence {
                    source_block: super::SelectedBlockId(1),
                    target_edge: None,
                    target_block: super::SelectedBlockId(1),
                    target_offset: offset,
                    byte_displacement: displacement,
                    decoded_effects: std::sync::Arc::new(
                        selected_instructions::MachineEncodedEffects::fallthrough_v1(
                            vec![],
                            vec![],
                        ),
                    ),
                },
            ),
        ));
        fragment.bytes.extend_from_slice(&jump.bytes);
        fragment.byte_count += 2;
        suffix.push(jump);
        let expected = fragment.bytes.clone();
        fragment.blocks.push(super::FunctionFragmentBlockSpan {
            block: super::SelectedBlockId(1),
            offset,
            byte_count: fragment.byte_count - offset,
            instructions: suffix,
        });
        optimize_function_fragment(&mut fragment, &mut [], Architecture::X86_64, None, None)
            .unwrap();
        assert_eq!(fragment.bytes, expected);
    }
}
