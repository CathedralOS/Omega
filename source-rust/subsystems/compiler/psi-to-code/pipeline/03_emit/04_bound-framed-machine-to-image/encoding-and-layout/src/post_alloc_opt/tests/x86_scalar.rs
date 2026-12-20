use super::super::{
    ForeignSiteSet, optimize_block, x86_decode::decode_liveness,
    x86_peephole::optimize_x86_64_region,
};
use super::make_x86_single_block_fragment;
use target::{Architecture, X86FeatureSet, X86TargetFeature};

fn optimize(instructions: &[&[u8]], live: u16) -> Vec<Vec<u8>> {
    let mut fragment = make_x86_single_block_fragment(instructions);
    let rows = &mut fragment.blocks[0].instructions;
    optimize_x86_64_region(rows, false, live);
    rows.iter().map(|row| row.bytes.clone()).collect()
}

#[test]
fn frame_address_exposes_a_reload_after_cfg_forwarding() {
    use super::super::{optimize_function_fragment, replay_optimized_source};

    // The original store has an unknown base to the CFG pass. Folding
    // [r10+8] exposes the exact slot, and the reload kills the address.
    let original = make_x86_single_block_fragment(&[
        &[0x4c, 0x8d, 0x54, 0x24, 0x18], // lea r10, [rsp+24]
        &[0x49, 0x89, 0x42, 8],          // mov [r10+8], rax
        &[0x4c, 0x8b, 0x54, 0x24, 0x20], // mov r10, [rsp+32]
    ]);
    let mut fragment = original.clone();
    optimize_function_fragment(&mut fragment, &mut [], Architecture::X86_64, None, None).unwrap();
    assert_eq!(
        fragment.bytes,
        [0x48, 0x89, 0x44, 0x24, 0x20, 0x49, 0x89, 0xc2]
    );
    let replay = replay_optimized_source(&original, Architecture::X86_64, None, None).unwrap();
    assert_eq!(replay.bytes, fragment.bytes);
}

#[test]
fn stack_forwarding_tracks_width_and_registers_across_independent_work() {
    let store: &[u8] = &[0x4c, 0x89, 0x54, 0x24, 0xf0]; // [rsp-16] = r10
    let reload: &[u8] = &[0x4c, 0x8b, 0x4c, 0x24, 0xf0]; // r9 = [rsp-16]
    let compare: &[u8] = &[0x48, 0x39, 0xc8];
    let mut rows = vec![store];
    rows.extend_from_slice(&[&[0x48, 0x83, 0xc0, 1][..]; 12]); // add rax, 1
    rows.extend_from_slice(&[&[0x48, 0x89, 0x44, 0x24, 0xf8], compare, reload]);
    let output = optimize(&rows, u16::MAX);
    assert_eq!(output[0], store);
    assert_eq!(output[14], compare);
    assert_eq!(output[15], [0x4d, 0x89, 0xd1]); // mov r9, r10
    let same = [0x4c, 0x8b, 0x54, 0x24, 0xf0];
    assert!(optimize(&[store, &same], u16::MAX)[1].is_empty());
    assert_eq!(
        optimize(&[&same, compare, reload], u16::MAX)[2],
        [0x4d, 0x89, 0xd1]
    );
    let narrow = [0x44, 0x8b, 0x54, 0x24, 0xf0];
    for source in [store, &[0x44, 0x89, 0x54, 0x24, 0xf0]] {
        assert_eq!(
            optimize(&[source, &narrow], u16::MAX)[1],
            [0x45, 0x89, 0xd2]
        );
    }
    let pair = optimize(&[&narrow, compare, &[0x8b, 0x44, 0x24, 0xf0]], u16::MAX);
    assert_eq!(pair[2], [0x44, 0x89, 0xd0]); // eax = r10d
    let disjoint_vector: &[u8] = &[0xc5, 0xfc, 0x11, 0x04, 0x24];
    let output = optimize(&[store, disjoint_vector, reload], u16::MAX);
    assert_eq!(output[2], [0x4d, 0x89, 0xd1]);
    let other_slot: &[u8] = &[0x4c, 0x89, 0x14, 0x24];
    let output = optimize(&[store, other_slot, reload], u16::MAX);
    assert_eq!(output[2], [0x4d, 0x89, 0xd1]);
}

#[test]
fn stack_forwarding_stops_at_possible_aliases_and_clobbers() {
    let store: &[u8] = &[0x48, 0x89, 0x44, 0x24, 8];
    let load: &[u8] = &[0x48, 0x8b, 0x4c, 0x24, 8];
    for barrier in [
        &[0xe8, 0, 0, 0, 0][..],         // call
        &[0x48, 0x89, 0x11],             // [rcx] may alias the frame
        &[0x48, 0x89, 0x14, 0x44],       // [rsp + 2*rax]
        &[0x49, 0x89, 0x54, 0x24, 8],    // [r12+8]
        &[0x48, 0x89, 0x54, 0x24, 1],    // overlaps by one byte
        &[0x40, 0x88, 0x54, 0x24, 15],   // last byte
        &[0xc5, 0xfc, 0x11, 0x04, 0x24], // overlapping YMM store
        &[0xc5, 0xfc, 0x11, 0x02],       // YMM store through rdx
        &[0x48, 0x83, 0xec, 8],          // stack adjustment
        &[0x48, 0x8b, 0x24, 0x24],       // reload rsp
        &[0x48, 0x83, 0xc0, 1],          // new rax
        &[0x0f, 0x94, 0xc0],             // sete al
        &[0x48, 0x0f, 0x44, 0xc2],       // cmove rax, rdx
        &[0x0f, 0xa2],                   // unknown instruction
        &[0x48, 0x89, 0x04, 0x24, 0x90], // compound span
    ] {
        assert_eq!(
            optimize(&[store, barrier, load], u16::MAX)[2],
            load,
            "{barrier:02x?}"
        );
    }
    for other in [
        &[0x89, 0x44, 0x24, 8][..],   // too narrow
        &[0x48, 0x89, 0x44, 0x24, 9], // displaced
        &[0x4a, 0x89, 0x44, 0x24, 8], // r12 index
        &[0x48, 0x89, 0x64, 0x24, 8], // rsp source
    ] {
        assert_eq!(optimize(&[other, load], u16::MAX)[1], load);
    }
}

#[test]
fn self_extension_folds_preserve_address_size_and_signed_load_width() {
    let compare: &[u8] = &[0x48, 0x39, 0xc8];
    let truncate: &[u8] = &[0x89, 0xc0];
    let lea: &[u8] = &[0x48, 0x8d, 0x40, 0xff];
    let output = optimize(&[lea, compare, truncate], u16::MAX);
    assert_eq!(output[0], lea);
    assert_eq!(output[2], truncate); // cmp observed the high bits
    let independent: &[u8] = &[0x48, 0x39, 0xd1];
    let output = optimize(&[lea, independent, truncate], u16::MAX);
    assert_eq!(output[0], [0x8d, 0x40, 0xff]);
    assert_eq!(output[1], independent);
    assert!(output[2].is_empty());
    let indexed = [0x4f, 0x8d, 0x54, 0x65, 0x10];
    let output = optimize(&[&indexed, &[0x45, 0x89, 0xd2]], u16::MAX);
    assert_eq!(output[0], [0x47, 0x8d, 0x54, 0x65, 0x10]);
    assert!(output[1].is_empty());
}

#[test]
fn stack_extensions_keep_sign_and_zero_extension_distinct() {
    let truncate: &[u8] = &[0x89, 0xc0];
    let dword: &[u8] = &[0x44, 0x8b, 0x8c, 0x24, 0x98, 0, 0, 0];
    let sign: &[u8] = &[0x4d, 0x63, 0xc9];
    let other_load: &[u8] = &[0x48, 0x8b, 0x54, 0x24, 0x78];
    let output = optimize(&[dword, other_load, sign], u16::MAX);
    assert_eq!(output[0], [0x4c, 0x63, 0x8c, 0x24, 0x98, 0, 0, 0]);
    assert_eq!(output[1], other_load);
    assert!(output[2].is_empty());
    let output = optimize(
        &[&[0x8b, 0x04, 0x24], &[0x89, 0x44, 0x24, 8], truncate],
        u16::MAX,
    );
    assert!(output[2].is_empty());
    for middle in [
        &[0x4c, 0x39, 0xc8][..],   // compare r9
        &[0x49, 0x8b, 0x01],       // address depends on r9
        &[0x41, 0x0f, 0x94, 0xc1], // partial write
        &[0x48, 0x83, 0xc4, 8],
        &[0xe8, 0, 0, 0, 0],
    ] {
        assert_eq!(optimize(&[dword, middle, sign], u16::MAX)[2], sign);
    }
    for source in [
        &[0x4c, 0x8b, 0x0c, 0x24][..], // qword access
        &[0x44, 0x8b, 0x0f],           // non-stack
        &[0x44, 0x8b, 0x04, 0x24],     // different destination
        &[0x45, 0x01, 0xc1],           // bit 31 may be set
    ] {
        assert_eq!(optimize(&[source, sign], u16::MAX)[1], sign);
    }
}

#[test]
fn frame_address_folding_checks_first_use_liveness_and_signed_displacement() {
    let address: &[u8] = &[0x4c, 0x8d, 0x54, 0x24, 0x78]; // r10 = rsp + 120
    let load: &[u8] = &[0x48, 0x8b, 0x44, 0x24, 8];
    let store: &[u8] = &[0x49, 0x89, 0x42, 8]; // [r10+8] = rax
    let dead = !(1 << 10);
    let output = optimize(&[address, load, store], dead);
    assert!(output[0].is_empty());
    assert_eq!(output[1], load);
    assert_eq!(output[2], [0x48, 0x89, 0x84, 0x24, 0x80, 0, 0, 0]);
    let output = optimize(&[address, &[0x45, 0x0f, 0xb6, 0x52, 0x88]], u16::MAX);
    assert!(output[0].is_empty());
    assert_eq!(output[1], [0x44, 0x0f, 0xb6, 0x14, 0x24]); // r10d = byte [rsp]
    assert_eq!(optimize(&[address, load, store], u16::MAX)[0], address);
    for middle in [
        &[0x49, 0x39, 0xd2][..], // reads address
        &[0x48, 0x83, 0xec, 8],  // changes rsp
        &[0xe8, 0, 0, 0, 0],
    ] {
        assert_eq!(optimize(&[address, middle, store], dead)[0], address);
    }
    for consumer in [
        &[0x4d, 0x89, 0x52, 8][..],   // stored value is also r10
        &[0x49, 0x89, 0x44, 0x4a, 8], // index rcx
        &[0x41, 0x8a, 0x52, 8, 0x90], // trailing instruction
    ] {
        assert_eq!(optimize(&[address, consumer], dead)[0], address);
    }
    let maximum = [0x4c, 0x8d, 0x94, 0x24, 0xff, 0xff, 0xff, 0x7f];
    assert_eq!(optimize(&[&maximum, store], dead)[0], maximum);
}

#[test]
fn bmi2_forwards_both_inputs_and_preserves_direction_width_and_flags() {
    let copy = [0x4c, 0x89, 0xea]; // rdx = r13
    for control in [0xe9, 0xea, 0xeb, 0x69, 0x6a, 0x6b] {
        for (map, operands, expected_map, expected_control, expected_operands) in [
            (0xe2, 0xd1, 0xe2, control ^ 0x78, 0xd1), // count, overwriting rdx
            (0xe2, 0xd2, 0xc2, control ^ 0x78, 0xd5), // both, overwriting rdx
            (0x62, 0xca, 0x42, control ^ 0x78, 0xcd), // both, writing r9
        ] {
            let shift = [0xc4, map, control, 0xf7, operands];
            let expected = [
                0xc4,
                expected_map,
                expected_control,
                0xf7,
                expected_operands,
            ];
            let live = if operands == 0xca {
                !(1 << 2)
            } else {
                u16::MAX
            };
            let output = optimize(&[&copy, &shift], live);
            assert!(output[0].is_empty());
            assert_eq!(output[1], expected);
            let effects = decode_liveness(&expected);
            assert_eq!(
                effects.writes,
                if operands == 0xca { 1 << 9 } else { 1 << 2 }
            );
            assert_eq!(
                effects.reads,
                (1 << 13) | if operands == 0xd1 { 1 << 1 } else { 0 }
            );
        }
    }
    // r13 = rdx, then sarx r13, r13, r9. Clear the high value bit.
    let output = optimize(
        &[&[0x49, 0x89, 0xd5], &[0xc4, 0x42, 0xb2, 0xf7, 0xed]],
        u16::MAX,
    );
    assert_eq!(output[1], [0xc4, 0x62, 0xb2, 0xf7, 0xea]);
    assert!(output[0].is_empty());
}

#[test]
fn bmi2_requires_a_kill_and_an_exact_register_shift() {
    let copy = [0x4d, 0x89, 0xe8]; // r8 = r13
    let shift = [0xc4, 0xe2, 0xb9, 0xf7, 0xc9]; // shlx rcx, rcx, r8
    let kill = [0x49, 0x89, 0xe8]; // r8 = rbp
    assert_eq!(optimize(&[&copy, &shift], u16::MAX)[0], copy);
    for later in [
        &[0x4c, 0x89, 0xc2][..],
        &[0x41, 0x0f, 0x94, 0xc0],
        &[0x0f, 0xa2],
    ] {
        assert_eq!(optimize(&[&copy, &shift, later, &kill], u16::MAX)[0], copy);
    }
    let output = optimize(&[&copy, &shift, &kill], u16::MAX);
    assert!(output[0].is_empty());
    assert_eq!(output[1], [0xc4, 0xe2, 0x91, 0xf7, 0xc9]);
    for other in [
        &[0xc4, 0xe2, 0xb8, 0xf7, 0xc9][..], // BEXTR
        &[0xc4, 0xe2, 0xbd, 0xf7, 0xc9],     // L=1
        &[0xc4, 0xe2, 0xb9, 0xf7, 0x09],     // memory
        &[0xc4, 0xe3, 0xb9, 0xf7, 0xc9],     // wrong map
        &[0xc4, 0xe2, 0xb9, 0xf7, 0xc9, 0x90],
    ] {
        assert_eq!(optimize(&[&copy, other, &kill], u16::MAX)[0], copy);
    }
}

#[test]
fn bmi2_preserves_a_comparison_unless_it_changes_a_compared_register() {
    let compare = [0x48, 0x39, 0xd8]; // cmp rax, rbx
    for (operands, redundant) in [(0xc9, true), (0xc1, false)] {
        let shift = [0xc4, 0xe2, 0xe9, 0xf7, operands];
        assert_eq!(
            optimize(&[&compare, &shift, &compare], u16::MAX)[2].is_empty(),
            redundant
        );
    }
}

#[test]
fn baseline_scan_proves_nonzero_at_the_scanned_width_only() {
    let set = [0x48, 0x83, 0xca, 1]; // or rdx, 1
    let copy = [0x48, 0x89, 0xd1];
    let high_only = [0x48, 0xba, 0, 0, 0, 0, 1, 0, 0, 0];
    for wide in [false, true] {
        for leading in [false, true] {
            let width = if wide { 64 } else { 32 };
            let mut scan = if wide { vec![0x48] } else { vec![] };
            scan.extend([0x0f, if leading { 0xbd } else { 0xbc }, 0xc1]);
            let mut baseline = scan.clone();
            baseline.extend([
                0x75,
                5,
                0xb8,
                if leading { 2 * width - 1 } else { width },
                0,
                0,
                0,
            ]);
            if leading {
                baseline.extend([0x83, 0xf0, width - 1]);
                scan.extend([0x83, 0xf0, width - 1]);
            }
            assert_eq!(optimize(&[&set, &copy, &baseline], u16::MAX)[2], scan);
            assert_eq!(
                optimize(&[&high_only, &copy, &baseline], u16::MAX)[2],
                if wide { &scan } else { &baseline }.as_slice()
            );
            for invalidation in [
                &[0x31, 0xd2][..],
                &[0x0f, 0x94, 0xc2],
                &[0x48, 0x29, 0xda],
                &[0x0f, 0xa2],
                &[0x48, 0x8b, 0x14, 0x24],
            ] {
                assert_eq!(
                    optimize(&[&set, invalidation, &copy, &baseline], u16::MAX)[3],
                    baseline
                );
            }
            assert_eq!(
                optimize(&[&[0x48, 0x83, 0xca, 0], &copy, &baseline], u16::MAX)[2],
                baseline
            );
        }
    }
}

#[test]
fn nonzero_or_can_share_the_scan_destination_but_subtraction_can_produce_zero() {
    let scan = [0x0f, 0xbd, 0xd2, 0x75, 5, 0xba, 63, 0, 0, 0, 0x83, 0xf2, 31];
    let copied_or = [0x48, 0x89, 0xf2, 0x48, 0x83, 0xca, 1];
    assert_eq!(
        optimize(&[&copied_or, &scan], u16::MAX)[1],
        [0x0f, 0xbd, 0xd2, 0x83, 0xf2, 31]
    );
    let subtract = [0x48, 0x29, 0xea];
    assert_eq!(optimize(&[&copied_or, &subtract, &scan], u16::MAX)[2], scan);
    // RSP and the scan result cannot be scratch even when overwritten later.
    for overwrite in [&[0x48, 0x89, 0xec], &[0x48, 0x89, 0xea]] {
        assert_eq!(optimize(&[&scan, overwrite], u16::MAX)[0], scan);
    }
}

#[test]
fn unknown_scan_selects_the_zero_sentinel_only_with_local_scratch() {
    let leading = [
        0x4c, 0x0f, 0xbd, 0xca, 0x75, 6, 0x41, 0xb9, 127, 0, 0, 0, 0x41, 0x83, 0xf1, 63,
    ];
    let adjust = [0x4d, 0x8d, 0x49, 0xd0];
    let kill = [0x4c, 0x89, 0xcb];
    let output = optimize(&[&leading, &adjust, &kill], u16::MAX);
    assert_eq!(
        output[0],
        [
            0x4c, 0x0f, 0xbd, 0xca, 0xbb, 127, 0, 0, 0, 0x44, 0x0f, 0x44, 0xcb, 0x41, 0x83, 0xf1,
            63
        ]
    );
    let trailing = [0x0f, 0xbc, 0xc0, 0x75, 5, 0xb8, 32, 0, 0, 0];
    let result = optimize(&[&trailing, &[0x49, 0x89, 0xc5]], u16::MAX);
    assert_eq!(
        result[0],
        [
            0x0f, 0xbc, 0xc0, 0x41, 0xbd, 32, 0, 0, 0, 0x41, 0x0f, 0x44, 0xc5
        ]
    );
    for input in [0_u64, 1, 2, 1 << 31, 1 << 32, 1 << 63, u64::MAX] {
        let index = if input == 0 {
            u32::from(output[0][5])
        } else {
            input.ilog2()
        };
        assert_eq!(index ^ u32::from(output[0][16]), input.leading_zeros());
        let low = input as u32;
        let index = if low == 0 {
            u32::from(result[0][5])
        } else {
            low.isolate_lowest_one().ilog2()
        };
        assert_eq!(index, low.trailing_zeros());
    }
    for later in [
        &[0x48, 0x85, 0xdb][..], // reads scratch
        &[0x0f, 0xa2],           // barrier
        &[0x0f, 0x94, 0xc3],     // partial write
    ] {
        assert_eq!(optimize(&[&leading, later, &kill], u16::MAX)[0], leading);
    }
    assert_eq!(optimize(&[&leading, &adjust], 0)[0], leading);
    for byte in [4, 5, 7, 8, 14, 15] {
        let mut malformed = leading;
        malformed[byte] ^= 1;
        assert_eq!(optimize(&[&malformed, &kill], u16::MAX)[0], malformed);
    }
}

#[test]
fn masked_field_requires_bmi2_dead_flags_and_no_retained_wraparound() {
    let fold = |instructions: &[&[u8]], feature, flags_live| {
        let mut fragment = make_x86_single_block_fragment(instructions);
        let rows = &mut fragment.blocks[0].instructions;
        optimize_block(
            rows,
            Architecture::X86_64,
            if flags_live { 0x1ffff } else { 0xffff },
            X86FeatureSet::from_feature(feature),
            &mut ForeignSiteSet::default(),
            &mut Vec::new(),
            &mut Vec::new(),
        );
        rows.iter()
            .flat_map(|row| row.bytes.iter().copied())
            .collect::<Vec<_>>()
    };
    let shift = [0x4d, 0x89, 0xca, 0x49, 0xc1, 0xea, 12]; // r10 = r9 >> 12
    let narrow = [0x45, 0x0f, 0xb6, 0xd2];
    let rotate = [0xc4, 0x43, 0xfb, 0xf0, 0xd1, 12];
    let bmi2 = X86TargetFeature::Bmi2;
    let inputs: &[&[u8]] = &[&shift, &narrow];
    for feature in [X86TargetFeature::Bmi1, X86TargetFeature::Avx2] {
        assert_eq!(fold(inputs, feature, false), inputs.concat());
    }
    assert_eq!(fold(inputs, bmi2, true), inputs.concat());
    let read_carry = [0x0f, 0x92, 0xc0];
    assert_eq!(
        fold(&[&shift, &narrow, &read_carry], bmi2, false),
        [&shift[..], &narrow, &read_carry].concat()
    );
    assert_eq!(fold(inputs, bmi2, false), [&rotate[..], &narrow].concat());
    let effects = decode_liveness(&rotate);
    assert_eq!((effects.reads, effects.writes), (1 << 9, 1 << 10));
    let mask = [0x41, 0x83, 0xe2, 0x7f];
    assert_eq!(
        fold(&[&shift[..3], &shift[3..], &mask], bmi2, true),
        [&rotate[..], &mask].concat()
    );
    let mut excessive = shift;
    excessive[6] = 57;
    for consumer in [
        &narrow[..],
        &[0x45, 0x0f, 0xb7, 0xd2],
        &[0x41, 0x83, 0xe2, 0xff],
        &[0x41, 0x83, 0xe1, 1],
    ] {
        assert_eq!(
            fold(&[&excessive, consumer], bmi2, false),
            [&excessive[..], consumer].concat()
        );
    }
}

#[test]
fn masked_rotate_matches_logical_shift_at_every_bit_boundary() {
    for count in 1..64_u8 {
        for retained in [8, 16, 32] {
            let shift = [0x48, 0x89, 0xf2, 0x48, 0xc1, 0xea, count];
            let consumer: &[u8] = match retained {
                8 => &[0x0f, 0xb6, 0xd2],
                16 => &[0x0f, 0xb7, 0xd2],
                32 => &[0x89, 0xd2],
                _ => unreachable!(),
            };
            let mut fragment = make_x86_single_block_fragment(&[&shift, consumer]);
            let rows = &mut fragment.blocks[0].instructions;
            let changed = super::super::x86_peephole::fold_masked_shifts(rows, true);
            assert_eq!(changed, count + retained <= 64);
            if changed {
                assert_eq!(rows[0].bytes, [0xc4, 0xe3, 0xfb, 0xf0, 0xd6, count]);
                let mask = (1_u64 << retained) - 1;
                for bit in 0..64 {
                    let input = 1_u64 << bit;
                    assert_eq!(
                        input.rotate_right(u32::from(count)) & mask,
                        (input >> count) & mask
                    );
                }
            }
        }
    }
}
