use super::super::{
    ForeignSiteSet, optimize_block, x86::decode::decode_liveness,
    x86::peephole::optimize_x86_64_region,
};
use super::make_x86_single_block_fragment;
use selected_instructions::{
    MachineAlternativeFamily as ScanFamily, SelectedBlockId, SelectedValueRanges,
    VirtualRegisterId, value_ranges::ValueRange,
};
use target::{Architecture, X86FeatureSet, X86TargetFeature};

fn optimize(instructions: &[&[u8]], live: u16) -> Vec<Vec<u8>> {
    let mut fragment = make_x86_single_block_fragment(instructions);
    let rows = &mut fragment.blocks[0].instructions;
    optimize_x86_64_region(rows, false, live);
    rows.iter().map(|row| row.bytes.to_vec()).collect()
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

fn specialize_scan(
    instructions: &[&[u8]],
    family: ScanFamily,
    source: &str,
    range: ValueRange,
) -> Vec<u8> {
    let mut fragment = make_x86_single_block_fragment(instructions);
    let mut frame = super::test_frame(fragment.machine, Vec::new());
    let scan = &mut fragment.blocks[0].instructions[0];
    scan.alternative.family = family;
    let register = VirtualRegisterId(9);
    let view = isa_x86_64::validated_x86_64_physical_register_model()
        .model()
        .view_named(source)
        .unwrap()
        .id;
    frame.set_allocated_facts(
        Box::new([]),
        Box::new([(scan.instruction, SelectedBlockId(0), family, register, view)]),
    );
    let ranges = SelectedValueRanges {
        register_ranges: [(register, range)].into(),
        block_offsets: [].into(),
        block_entries: [].into(),
    };
    let contracts = selected_instructions::SelectedProgramContracts::default()
        .with_selected_value_ranges(vec![(fragment.machine, ranges.into())]);
    let mut controls = crate::pgo_layout::ResolvedControls::unchanged_owned(
        machine_code::EncodedControlIndex::new(&[]).unwrap(),
    );
    let optimized = super::replay_optimized_source(
        &fragment,
        Architecture::X86_64,
        Some(super::super::PlacementContext {
            controls: &mut controls,
            contracts: Some(&contracts),
            value_ranges: None,
            next_machine: None,
            preserve_unwritten_volatiles: false,
            ipra_enabled: false,
        }),
        Some(&frame),
    )
    .unwrap();
    optimized.blocks[0].instructions[0].bytes.to_vec()
}

#[test]
fn baseline_scan_uses_the_proved_operand_at_the_scanned_width_only() {
    for (family, wide, leading) in [
        (ScanFamily::LeadingZerosU32, false, true),
        (ScanFamily::LeadingZerosU64, true, true),
        (ScanFamily::TrailingZerosU32, false, false),
        (ScanFamily::TrailingZerosU64, true, false),
    ] {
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
        let specialize =
            |min, max| specialize_scan(&[&baseline], family, "rcx", ValueRange { min, max });
        assert_eq!(specialize(1, 31), scan);
        assert_eq!(specialize(-10, -1), scan);
        assert_eq!(specialize(0, 31), baseline);
        assert_eq!(specialize(10, 5), baseline);
        assert_eq!(
            specialize(1 << 32, 1 << 32),
            if wide { &scan } else { &baseline }.as_slice()
        );
        assert_eq!(specialize(1 << 64, 1 << 64), baseline);
    }
}

#[test]
fn scan_requires_the_exact_allocated_use_and_block_refinement() {
    use super::super::{BitScanFacts, x86::peephole::optimize_with_branch_with_scratch};
    use selected_instructions::SelectedInstructionId;

    let baseline = [0x0f, 0xbd, 0xd2, 0x75, 5, 0xba, 63, 0, 0, 0, 0x83, 0xf2, 31];
    let leading = ScanFamily::LeadingZerosU32;
    let register = VirtualRegisterId(9);
    let ranges = SelectedValueRanges {
        register_ranges: [(register, ValueRange { min: 0, max: 255 })].into(),
        block_offsets: [0, 0, 1].into(),
        block_entries: [(register, ValueRange { min: 1, max: 127 })].into(),
    };
    let specialize = |block, instruction, family, source, operand| {
        let mut fragment = make_x86_single_block_fragment(&[&baseline]);
        let mut frame = super::test_frame(fragment.machine, Vec::new());
        let view = isa_x86_64::validated_x86_64_physical_register_model()
            .model()
            .view_named(source)
            .unwrap()
            .id;
        frame.set_allocated_facts(
            Box::new([]),
            Box::new([(
                SelectedInstructionId(instruction),
                SelectedBlockId(1),
                family,
                operand,
                view,
            )]),
        );
        let rows = &mut fragment.blocks[0].instructions;
        rows[0].alternative.family = leading;
        optimize_with_branch_with_scratch(
            rows,
            false,
            u16::MAX,
            None,
            &mut Vec::new(),
            Some(BitScanFacts {
                block: SelectedBlockId(block),
                frame: &frame,
                ranges: &ranges,
            }),
        );
        rows[0].bytes.to_vec()
    };
    assert_eq!(
        specialize(1, 0, leading, "rdx", register),
        [0x0f, 0xbd, 0xd2, 0x83, 0xf2, 31]
    );
    assert_eq!(specialize(0, 0, leading, "rdx", register), baseline);
    assert_eq!(specialize(1, 1, leading, "rdx", register), baseline);
    assert_eq!(specialize(1, 0, leading, "rcx", register), baseline);
    assert_eq!(
        specialize(1, 0, leading, "rdx", VirtualRegisterId(8)),
        baseline
    );
    assert_eq!(
        specialize(1, 0, ScanFamily::LeadingZerosU64, "rdx", register),
        baseline
    );
    let range = ValueRange { min: 1, max: 3 };
    assert_eq!(
        specialize_scan(&[&baseline], ScanFamily::TrailingZerosU32, "rdx", range),
        baseline
    );
}

#[test]
fn reused_scan_home_does_not_transfer_the_previous_operands_proof() {
    use super::super::{BitScanFacts, x86::peephole::optimize_with_branch_with_scratch};
    let baseline = [0x0f, 0xbc, 0xc2, 0x75, 5, 0xb8, 32, 0, 0, 0];
    let mut instructions = vec![&[0x48, 0x83, 0xc1, 1][..]; 20];
    instructions.extend_from_slice(&[
        &baseline,
        &[0x49, 0x89, 0xc0],       // movq %rax, %r8 (keep first scan live)
        &[0x48, 0x8b, 0x14, 0x24], // movq (%rsp), %rdx
        &baseline,
    ]);
    let mut fragment = make_x86_single_block_fragment(&instructions);
    let mut frame = super::test_frame(fragment.machine, Vec::new());
    let rows = &mut fragment.blocks[0].instructions;
    let family = ScanFamily::TrailingZerosU32;
    let source = isa_x86_64::validated_x86_64_physical_register_model()
        .model()
        .view_named("rdx")
        .unwrap()
        .id;
    let block = SelectedBlockId(0);
    let proved = VirtualRegisterId(5);
    let unknown = VirtualRegisterId(7);
    rows[20].alternative.family = family;
    rows[23].alternative.family = family;
    frame.set_allocated_facts(
        Box::new([]),
        Box::new([
            (rows[20].instruction, block, family, proved, source),
            (rows[23].instruction, block, family, unknown, source),
        ]),
    );
    let ranges = SelectedValueRanges {
        register_ranges: [(proved, ValueRange { min: 1, max: 127 })].into(),
        block_offsets: [].into(),
        block_entries: [].into(),
    };
    optimize_with_branch_with_scratch(
        rows,
        false,
        u16::MAX,
        None,
        &mut Vec::new(),
        Some(BitScanFacts {
            block,
            frame: &frame,
            ranges: &ranges,
        }),
    );
    assert_eq!(rows[20].bytes, [0x0f, 0xbc, 0xc2]);
    assert_eq!(rows[23].bytes, baseline);
}

#[test]
fn scan_keeps_the_baseline_without_proof_even_after_a_nonzero_or_and_copy() {
    let scan = [0x0f, 0xbd, 0xd2, 0x75, 5, 0xba, 63, 0, 0, 0, 0x83, 0xf2, 31];
    let copied_or = [0x48, 0x89, 0xf2, 0x48, 0x83, 0xca, 1];
    let kill = [0x4c, 0x89, 0xcb];
    assert_eq!(optimize(&[&copied_or, &scan, &kill], u16::MAX)[1], scan);
    let set = [0x48, 0x83, 0xc9, 1];
    let copy = [0x48, 0x89, 0xca];
    assert_eq!(optimize(&[&set, &copy, &scan, &kill], u16::MAX)[2], scan);
    // RSP and the scan result cannot be scratch even when overwritten later.
    for overwrite in [&[0x48, 0x89, 0xec], &[0x48, 0x89, 0xea]] {
        assert_eq!(
            specialize_scan(
                &[&scan, overwrite],
                ScanFamily::LeadingZerosU32,
                "rdx",
                ValueRange { min: 0, max: 31 }
            ),
            scan
        );
    }
}

#[test]
fn scan_range_including_zero_selects_the_sentinel_only_with_local_scratch() {
    let leading = [
        0x4c, 0x0f, 0xbd, 0xca, 0x75, 6, 0x41, 0xb9, 127, 0, 0, 0, 0x41, 0x83, 0xf1, 63,
    ];
    let adjust = [0x4d, 0x8d, 0x49, 0xd0];
    let kill = [0x4c, 0x89, 0xcb];
    let optimize_leading = |instructions: &[&[u8]]| {
        specialize_scan(
            instructions,
            ScanFamily::LeadingZerosU64,
            "rdx",
            ValueRange {
                min: 0,
                max: i128::from(u64::MAX),
            },
        )
    };
    let output = optimize_leading(&[&leading, &adjust, &kill]);
    assert_eq!(
        output,
        [
            0x4c, 0x0f, 0xbd, 0xca, 0xbb, 127, 0, 0, 0, 0x44, 0x0f, 0x44, 0xcb, 0x41, 0x83, 0xf1,
            63
        ]
    );
    let trailing = [0x0f, 0xbc, 0xc0, 0x75, 5, 0xb8, 32, 0, 0, 0];
    let result = specialize_scan(
        &[&trailing, &[0x49, 0x89, 0xc5]],
        ScanFamily::TrailingZerosU32,
        "rax",
        ValueRange {
            min: 0,
            max: i128::from(u32::MAX),
        },
    );
    assert_eq!(
        result,
        [
            0x0f, 0xbc, 0xc0, 0x41, 0xbd, 32, 0, 0, 0, 0x41, 0x0f, 0x44, 0xc5
        ]
    );
    for input in [0_u64, 1, 2, 1 << 31, 1 << 32, 1 << 63, u64::MAX] {
        let index = if input == 0 {
            u32::from(output[5])
        } else {
            input.ilog2()
        };
        assert_eq!(index ^ u32::from(output[16]), input.leading_zeros());
        let low = input as u32;
        let index = if low == 0 {
            u32::from(result[5])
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
        assert_eq!(optimize_leading(&[&leading, later, &kill]), leading);
    }
    assert_eq!(optimize_leading(&[&leading, &adjust]), leading);
    for byte in [4, 5, 7, 8, 14, 15] {
        let mut malformed = leading;
        malformed[byte] ^= 1;
        assert_eq!(optimize_leading(&[&malformed, &kill]), malformed);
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
            0xffff,
            0xffff,
            None,
            true,
            &crate::post_alloc_opt::FrameSlotEscapeFacts::default(),
            X86FeatureSet::from_feature(feature),
            &mut ForeignSiteSet::default(),
            false,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
            &mut crate::post_alloc_opt::scheduler::SchedulerScratch::default(),
            None,
            None,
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
            let changed = super::super::x86::peephole::fold_masked_shifts(rows, true);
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

#[test]
fn narrow_identities_require_a_full_register_bound() {
    let byte: &[u8] = &[0x45, 0x0f, 0xb6, 0xd2]; // r10d <- r10b
    let word: &[u8] = &[0x45, 0x0f, 0xb7, 0xd2];
    let load: &[u8] = &[0x44, 0x0f, 0xb6, 0x54, 0x24, 8];
    let wide_load: &[u8] = &[0x44, 0x0f, 0xb7, 0x12];
    for producer in [
        load,
        &[0x41, 0x81, 0xe2, 255, 0, 0, 0],
        &[0x49, 0x83, 0xe2, 63],
    ] {
        let output = optimize(&[producer, &[0x39, 0xc8], byte, word], u16::MAX);
        assert_eq!(output[0], producer);
        assert!(output[2].is_empty() && output[3].is_empty());
    }
    assert!(optimize(&[wide_load, word], u16::MAX)[1].is_empty());
    for producer in [
        wide_load,
        &[0x41, 0x83, 0xe2, 0xff],
        &[0x44, 0x0f, 0xbe, 0x12],
        &[0x41, 0x81, 0xe2, 0, 1, 0, 0],
    ] {
        assert_eq!(optimize(&[producer, byte], u16::MAX)[1], byte);
    }
    for overwrite in [&[0x49, 0x89, 0xca][..], &[0x41, 0x88, 0xca], &[0x0f, 0xa2]] {
        assert_eq!(optimize(&[load, overwrite, byte], u16::MAX)[2], byte);
    }
    for other in [
        &[0x45, 0x0f, 0xb6, 0xd1][..],
        &[0x45, 0x0f, 0xb6, 0xca],
        &[0x45, 0x0f, 0xb6, 0x12],
    ] {
        assert_eq!(optimize(&[load, other], u16::MAX)[1], other);
    }
    let high = [0x0f, 0xb6, 0xed]; // movzx ebp,ch
    assert_eq!(optimize(&[&[0x0f, 0xb6, 0x29], &high], u16::MAX)[1], high);
}

#[test]
fn dword_destinations_even_of_signed_loads_clear_the_high_half() {
    let extend: &[u8] = &[0x89, 0xc0];
    for producer in [
        &[0x0f, 0xbe, 1][..],
        &[0x0f, 0xbf, 1],
        &[0x8d, 0x41, 1],
        &[0xc1, 0xe8, 3],
        &[0x01, 0xc8],
        &[0x29, 0xc8],
    ] {
        assert!(optimize(&[producer, extend], u16::MAX)[1].is_empty());
    }
    for producer in [
        &[0x48, 0x0f, 0xbe, 1][..],
        &[0x0f, 0xbf, 9],
        &[0x66, 0x89, 0xc8],
        &[0xc1, 0xe8, 32],
    ] {
        assert_eq!(optimize(&[producer, extend], u16::MAX)[1], extend);
    }
}

#[test]
fn zero_checks_require_every_flag_reader_to_agree() {
    let add: &[u8] = &[0x45, 0x01, 0xca]; // add r10d,r9d
    let test: &[u8] = &[0x45, 0x85, 0xd2];
    let compare: &[u8] = &[0x41, 0x83, 0xfa, 0];
    let run = |instructions: &[&[u8]]| {
        let mut fragment = make_x86_single_block_fragment(instructions);
        let rows = &mut fragment.blocks[0].instructions;
        optimize_x86_64_region(rows, true, u16::MAX);
        rows[1].bytes.is_empty()
    };
    for condition in 0..16 {
        let safe = matches!(condition, 4 | 5 | 8..=11);
        let set = [0x0f, 0x90 | condition, 0xc0];
        let select = [0x48, 0x0f, 0x40 | condition, 0xc1];
        for check in [test, compare, &[0x41, 0x81, 0xfa, 0, 0, 0, 0]] {
            assert_eq!(run(&[add, check, &set]), safe);
            assert_eq!(run(&[&[0x45, 0x2b, 0xd1], check, &select]), safe);
            for logical in [0x21, 0x09, 0x31] {
                assert!(run(&[&[0x45, logical, 0xca], check, &set]));
            }
        }
    }
    let equal = [0x0f, 0x94, 0xc0];
    let carry = [0x0f, 0x92, 0xc1];
    assert!(!run(&[add, test, &equal, &carry]));
    assert!(!run(&[add, test, &[0xc1, 0xe9, 32], &carry]));
    assert!(!run(&[add, test, &[0x83, 0xd1, 1]])); // adc
    assert!(!run(&[add, test, &[0x9f]])); // lahf reads AF
    assert!(run(&[add, test, &equal, &[0x39, 0xc1], &carry]));
    assert_eq!(optimize(&[add, test, &equal], u16::MAX)[1], test);
    for other in [
        &[0x4d, 0x85, 0xd2][..],
        &[0x45, 0x85, 0xca],
        &[0x41, 0x83, 0xfa, 1],
        &[0x85, 0xd2],
    ] {
        assert!(!run(&[add, other, &equal]));
    }
    let wide = [0x4d, 0x85, 0xd2];
    assert!(run(&[&[0x49, 0x83, 0xea, 1], &wide, &equal]));
    assert!(!run(&[&[0x49, 0x83, 0xc2, 1], &wide, &carry]));
    assert!(run(&[&[0x4c, 0x03, 0x12], &wide, &equal]));
    assert!(!run(&[&[0x4c, 0x03, 0x12], &wide, &carry]));
}

#[test]
fn scalar_load_folding_keeps_width_direction_and_live_temporaries() {
    let load: &[u8] = &[0x44, 0x8b, 0x54, 0x24, 8];
    for opcode in [0x01, 0x09, 0x21, 0x29, 0x31, 0x39] {
        let consumer = [0x44, opcode, 0xd0];
        let output = optimize(&[load, &consumer], !(1 << 10));
        assert!(output[0].is_empty());
        assert_eq!(output[1], [opcode + 2, 0x44, 0x24, 8]);
        let decoded = decode_liveness(&output[1]);
        assert!(!decoded.is_barrier);
        assert_eq!(decoded.reads as u16, 0x11);
        assert_eq!(decoded.writes as u16, u16::from(opcode != 0x39));
        assert_eq!(optimize(&[load, &consumer], u16::MAX)[0], load);
        for barrier in [
            &[0x89, 0x0a][..],
            &[0x89, 0x4c, 0x24, 8],
            &[0x41, 0x88, 0xca],
        ] {
            assert_eq!(optimize(&[load, barrier, &consumer], !(1 << 10))[0], load);
        }
    }
}

#[test]
fn accumulator_masks_and_unit_shifts_define_dwords() {
    let mask: &[u8] = &[0x25, 0xff, 0, 0, 0];
    let decoded = decode_liveness(mask);
    assert!(!decoded.is_barrier);
    assert_eq!(decoded.reads, 1);
    assert_eq!(decoded.writes, 1 | super::super::aarch64::decode::REG_FLAGS);
    assert!(decode_liveness(&mask[..4]).is_barrier);
    assert!(decode_liveness(&[0x66, 0x25, 0xff, 0]).is_barrier);
    let byte: &[u8] = &[0x0f, 0xb6, 0xc0];
    assert!(optimize(&[mask, byte], u16::MAX)[1].is_empty());
    assert_eq!(optimize(&[&[0x25, 0, 1, 0, 0], byte], u16::MAX)[1], byte);
    let test: &[u8] = &[0x85, 0xc0];
    assert!(optimize(&[mask, test], u16::MAX)[1].is_empty());
    let extend: &[u8] = &[0x89, 0xc0];
    for producer in [mask, &[0xd1, 0xe8]] {
        assert!(optimize(&[producer, extend], u16::MAX)[1].is_empty());
    }
    for producer in [
        &[0x48, 0xd1, 0xe8][..],
        &[0xd3, 0xe8],
        &[0x48, 0x25, 255, 255, 255, 255],
    ] {
        assert_eq!(optimize(&[producer, extend], u16::MAX)[1], extend);
    }
}

#[test]
fn reverse_dword_copy_still_has_to_clear_the_original_high_half() {
    let copy: &[u8] = &[0x44, 0x89, 0xd0]; // eax = r10d
    let reverse: &[u8] = &[0x44, 0x8b, 0xd0]; // r10d = eax
    let producer: &[u8] = &[0x41, 0x83, 0xc2, 1];
    let output = optimize(&[producer, copy, reverse], u16::MAX);
    assert_eq!(output[1], copy);
    assert!(output[2].is_empty());
    assert_eq!(optimize(&[copy, reverse], u16::MAX)[1], reverse);
    assert_eq!(
        optimize(&[&[0x49, 0x83, 0xc2, 1], copy, reverse], u16::MAX)[2],
        reverse
    );
    assert_eq!(
        optimize(&[producer, copy, &[0x01, 0xc8], reverse], u16::MAX)[3],
        reverse
    );
}

fn check_scalar_reload(reload: &[u8], consumer: &[u8], output: &[u8]) {
    use super::x86_memory_folds::decode;
    let load = decode(reload);
    let original = decode(consumer);
    let folded = decode(output);
    assert_eq!(folded.mnemonic(), original.mnemonic());
    assert_eq!(folded.rflags_written(), original.rflags_written());
    assert_eq!(folded.memory_size(), load.memory_size());
    assert_eq!(folded.memory_base(), load.memory_base());
    assert_eq!(folded.memory_index(), load.memory_index());
    assert_eq!(folded.memory_index_scale(), load.memory_index_scale());
    assert_eq!(folded.memory_displacement64(), load.memory_displacement64());
    if original.op1_kind() != iced_x86::OpKind::Register {
        assert_eq!(folded.immediate(1), original.immediate(1));
    }
}

#[test]
fn scalar_reload_preserves_address_and_register_effects() {
    use super::super::aarch64::decode::{MemAccess, REG_FLAGS};
    for width in [0, 8] {
        for (address_bits, address, reads) in [
            (0, &[0x44, 0x24, 0xf8][..], 1 << 4),
            (0, &[0x45, 0], 1 << 5),
            (1, &[0x84, 0x24, 0, 1, 0, 0], 1 << 12),
            (1, &[0x45, 0], 1 << 13),
            (0, &[0x44, 0x88, 0x20], 3),
            (3, &[0x44, 0x93, 0x20], (1 << 11) | (1 << 10)),
        ] {
            let mut reload = [&[0x44 | width | address_bits, 0x8b], address].concat();
            reload[2] |= 2 << 3; // r10
            let decoded_load = decode_liveness(&reload);
            assert!(matches!(decoded_load.mem, MemAccess::Load(_)));
            for (opcode, memory_opcode) in [
                (0x01, 0x03),
                (0x09, 0x0b),
                (0x21, 0x23),
                (0x29, 0x2b),
                (0x31, 0x33),
                (0x39, 0x3b),
                (0x3b, 0x39),
                (0x85, 0x85),
            ] {
                // reg = r10, r/m = r8. Retain r8 in the folded ModRM.reg.
                let consumer = [0x45 | width, opcode, 0xd0];
                let output = optimize(&[&reload, &consumer], !(1 << 10));
                assert!(output[0].is_empty());
                assert_eq!(
                    output[1],
                    [&[0x44 | width | address_bits, memory_opcode], address].concat()
                );
                let decoded = decode_liveness(&output[1]);
                check_scalar_reload(&reload, &consumer, &output[1]);
                assert_eq!(decoded.mem, decoded_load.mem);
                assert_eq!(decoded.reads, reads | (1 << 8));
                if opcode != 0x85 {
                    // Same operation with the ModRM register fields exchanged.
                    let alternate = [0x45 | width, opcode ^ 2, 0xc2];
                    assert_eq!(optimize(&[&reload, &alternate], !(1 << 10)), output);
                }
                let flags_only = matches!(opcode, 0x39 | 0x3b | 0x85);
                assert_eq!(
                    decoded.writes,
                    REG_FLAGS | if flags_only { 0 } else { 1 << 8 }
                );
                assert_eq!(optimize(&[&reload, &consumer], u16::MAX)[0], reload);
            }
        }
    }
}

#[test]
fn scalar_reload_preserves_immediates_and_test_order() {
    use super::super::aarch64::decode::REG_FLAGS;
    for width in [0, 8] {
        let prefix: &[u8] = if width == 8 { &[0x48] } else { &[] };
        let reload = [prefix, &[0x8b, 0x44, 0x24, 8]].concat();
        for (consumer, expected) in [
            (&[0x83, 0xf8, 0xff][..], &[0x83, 0x7c, 0x24, 8, 0xff][..]),
            (
                &[0x81, 0xf8, 1, 2, 3, 0xfe],
                &[0x81, 0x7c, 0x24, 8, 1, 2, 3, 0xfe],
            ),
            (
                &[0x3d, 1, 2, 3, 0xfe],
                &[0x81, 0x7c, 0x24, 8, 1, 2, 3, 0xfe],
            ),
            (&[0xa9, 1, 2, 3, 4], &[0xf7, 0x44, 0x24, 8, 1, 2, 3, 4]),
            (&[0x85, 0xc8], &[0x85, 0x4c, 0x24, 8]),
            (&[0x85, 0xc1], &[0x85, 0x4c, 0x24, 8]),
            (&[0x39, 0xc8], &[0x39, 0x4c, 0x24, 8]),
        ] {
            let operation = [prefix, consumer].concat();
            let output = optimize(&[&reload, &operation], !1);
            assert!(output[0].is_empty());
            assert_eq!(output[1], [prefix, expected].concat());
            check_scalar_reload(&reload, &operation, &output[1]);
            let decoded = decode_liveness(&output[1]);
            assert_eq!(decoded.mem, decode_liveness(&reload).mem);
            assert_eq!(decoded.writes, REG_FLAGS);
            assert_eq!(optimize(&[&reload, &operation], u16::MAX)[0], reload);
            assert_eq!(
                optimize(&[&reload, &operation, &[0x89, 0xc2]], !1)[0],
                reload
            );
        }
    }
}

#[test]
fn scalar_reload_rejects_aliases_width_changes_and_rip_relative_addresses() {
    use super::super::aarch64::decode::{MemAccess, MemLoc, REG_FLAGS};
    let rmw = decode_liveness(&[0x83, 0x44, 0x24, 8, 1]); // ADD modifies memory
    assert!(!rmw.is_barrier);
    assert_eq!(
        rmw.mem,
        MemAccess::ReadModifyWrite(MemLoc::BaseOffset {
            base: 4,
            offset: 8,
            size: 4,
        })
    );
    assert_eq!(rmw.reads, 1 << 4);
    assert_eq!(rmw.writes, REG_FLAGS);

    for unsupported in [
        &[0xf7, 0x54, 0x24, 8, 1, 2, 3, 4][..], // wrong group extension
        &[0x81, 0x7c, 0x24, 8, 1, 2, 3],        // truncated CMP
        &[0x66, 0x83, 0x7c, 0x24, 8, 1],        // word CMP
    ] {
        assert!(decode_liveness(unsupported).is_barrier);
    }
    for width in [0, 8] {
        let reload = [0x44 | width, 0x8b, 0x54, 0x24, 8];
        let relative = [0x44 | width, 0x8b, 0x15, 1, 2, 3, 4];
        let dead = !(1 << 10);
        for opcode in [0x01, 0x09, 0x21, 0x29, 0x31, 0x39, 0x85] {
            let consumer = [0x44 | width, opcode, 0xd0];
            let same = [0x45 | width, opcode, 0xd2];
            let mismatch = [0x4c ^ width, opcode, 0xd0];
            assert_eq!(optimize(&[&relative, &consumer], dead)[0], relative);
            // A self-XOR independently makes a stack load dead. It must
            // still use two registers, never the memory operand.
            let output = optimize(&[&reload, &same], dead);
            assert_eq!(output[1], same);
            if opcode != 0x31 {
                assert_eq!(output[0], reload);
            }
            let general = [0x44 | width, 0x8b, 0x52, 8];
            assert_eq!(
                optimize(&[&general, &same], dead),
                [general.to_vec(), same.to_vec()]
            );
            assert_eq!(optimize(&[&reload, &mismatch], dead)[0], reload);
            if !matches!(opcode, 0x39 | 0x85) {
                let writes_temporary = [0x41 | width, opcode, 0xc2];
                assert_eq!(optimize(&[&reload, &writes_temporary], dead)[0], reload);
            }
        }
    }
}

#[test]
fn dead_lea_is_eliminated_after_address_fold_and_preserves_live_dest() {
    // lea rbp, [rdi + r9]
    let lea_rbp: &[u8] = &[0x4a, 0x8d, 0x2c, 0x0f];
    // mov eax, 1 (independent intervening instruction)
    let mov_eax_1: &[u8] = &[0xb8, 0x01, 0x00, 0x00, 0x00];
    // mov edi, [rbp + 0]
    let load_from_rbp: &[u8] = &[0x8b, 0x7d, 0x00];
    // mov ebp, 0x16 (redefines rbp)
    let redefine_rbp: &[u8] = &[0xbd, 0x16, 0x00, 0x00, 0x00];
    // Expected folded load: mov edi, [rdi + r9]
    let expected_folded_load: &[u8] = &[0x42, 0x8b, 0x3c, 0x0f];

    // Positive twin 1: adjacent lea + memory load + redefinition eliminates dead lea.
    let adjacent = optimize(&[lea_rbp, load_from_rbp, redefine_rbp], u16::MAX);
    assert!(adjacent[0].is_empty(), "dead lea should be removed");
    assert_eq!(adjacent[1], expected_folded_load);
    assert_eq!(adjacent[2], redefine_rbp);

    // Positive twin 2: non-stack lea folded across an independent instruction + redefinition.
    let across_gap = optimize(&[lea_rbp, mov_eax_1, load_from_rbp, redefine_rbp], u16::MAX);
    assert!(
        across_gap[0].is_empty(),
        "dead lea across gap should be removed"
    );
    assert_eq!(across_gap[1], mov_eax_1);
    assert_eq!(across_gap[2], expected_folded_load);
    assert_eq!(across_gap[3], redefine_rbp);

    // Positive twin 3: dead `mov rbp, rdi; add rbp, r9` turned into `lea` by Pass 1d
    // followed by redefinition of rbp is eliminated.
    let mov_rbp_rdi: &[u8] = &[0x48, 0x89, 0xfd];
    let add_rbp_r9: &[u8] = &[0x4c, 0x01, 0xcd];
    let mut fragment = make_x86_single_block_fragment(&[
        mov_rbp_rdi,
        add_rbp_r9,
        expected_folded_load,
        redefine_rbp,
    ]);
    let rows = &mut fragment.blocks[0].instructions;
    optimize_x86_64_region(rows, true, u16::MAX);
    assert!(rows[0].bytes.is_empty());
    assert!(
        rows[1].bytes.is_empty(),
        "dead lea created by Pass 1d should be removed"
    );
    assert_eq!(rows[2].bytes, expected_folded_load);
    assert_eq!(rows[3].bytes, redefine_rbp);

    // Negative twin 1: live rbp after the load must preserve lea.
    let live_end = optimize(&[lea_rbp, load_from_rbp], u16::MAX);
    assert_eq!(live_end[0], lea_rbp);
    assert_eq!(live_end[1], load_from_rbp);

    // Negative twin 2: intervening live clobber of address base `rdi` prevents folding across gap.
    let clobber_rdi: &[u8] = &[0xbf, 0x02, 0x00, 0x00, 0x00]; // mov edi, 2
    let load_eax_from_rbp: &[u8] = &[0x8b, 0x45, 0x00]; // mov eax, [rbp + 0]
    let blocked = optimize(
        &[lea_rbp, clobber_rdi, load_eax_from_rbp, redefine_rbp],
        u16::MAX,
    );
    assert_eq!(blocked[0], lea_rbp);
    assert_eq!(blocked[2], load_eax_from_rbp);
}

#[test]
fn dead_count_mov_eliminated_before_specialized_zero_bytes_and_preserved_when_live() {
    use super::super::x86::peephole::optimize_with_branch;
    use selected_instructions::{MachineAlternativeFamily, MachineAlternativeKey};

    // mov $0x138, %eax
    let mov_eax_138: &[u8] = &[0xb8, 0x38, 0x01, 0x00, 0x00];
    // Canonical 54-byte scalar ZeroBytes with destination=rdi(7), count=rax(0), cursor=rcx(1).
    let canonical_zero_bytes: &[u8] = &[
        0x40, 0xb9, 0x08, 0x00, 0x00, 0x00, // mov ecx, 8
        0x48, 0x39, 0xc1, // cmp rcx, rax
        0x77, 0x14, // ja word_done
        0x48, 0xc7, 0x44, 0x0f, 0xf8, 0x00, 0x00, 0x00, 0x00, // mov qword [rdi+rcx-8], 0
        0x48, 0x83, 0xc1, 0x08, // add rcx, 8
        0x72, 0x05, // jc word_done
        0x48, 0x39, 0xc1, // cmp rcx, rax
        0x76, 0xec, // jbe word_loop
        0x48, 0x83, 0xe9, 0x08, // sub rcx, 8
        0x48, 0x39, 0xc1, // cmp rcx, rax
        0x73, 0x0e, // jae done
        0x40, 0xc6, 0x44, 0x0f, 0x00, 0x00, // mov byte [rdi+rcx+0], 0
        0x48, 0xff, 0xc1, // inc rcx
        0x48, 0x39, 0xc1, // cmp rcx, rax
        0x72, 0xf2, // jb byte_loop
    ];
    assert_eq!(canonical_zero_bytes.len(), 54);

    let zero_key = MachineAlternativeKey {
        family: MachineAlternativeFamily::ZeroBytes,
        variant: 0,
    };

    // Positive twin: rax dead after ZeroBytes -> `mov $0x138, %eax` eliminated.
    let mut dead_fragment = make_x86_single_block_fragment(&[mov_eax_138, canonical_zero_bytes]);
    dead_fragment.blocks[0].instructions[1].alternative = zero_key;
    optimize_with_branch(&mut dead_fragment.blocks[0].instructions, true, 0, None);
    assert!(
        dead_fragment.blocks[0].instructions[0].bytes.is_empty(),
        "dead count setup mov $0x138, %eax should be cleared after scalar ZeroBytes specialization"
    );
    assert!(
        dead_fragment.blocks[0].instructions[1].bytes.len() < canonical_zero_bytes.len(),
        "scalar ZeroBytes should specialize for constant 0x138"
    );

    // Negative twin: rax live after ZeroBytes -> `mov $0x138, %eax` preserved.
    let mut live_fragment = make_x86_single_block_fragment(&[mov_eax_138, canonical_zero_bytes]);
    live_fragment.blocks[0].instructions[1].alternative = zero_key;
    optimize_with_branch(
        &mut live_fragment.blocks[0].instructions,
        true,
        1 << 0,
        None,
    );
    assert_eq!(
        live_fragment.blocks[0].instructions[0].bytes, mov_eax_138,
        "count setup mov must stay when rax is live after specialized ZeroBytes"
    );
    assert!(
        live_fragment.blocks[0].instructions[1].bytes.len() < canonical_zero_bytes.len(),
        "scalar ZeroBytes should still specialize when count register stays live"
    );
}

#[test]
fn movslq_pair_cmp_folds_across_compound_jcc_jmp_and_rejects_unsigned() {
    use super::super::x86::peephole::optimize_with_branch;

    let movslq_rcx: &[u8] = &[0x48, 0x63, 0xc9]; // movslq %ecx, %rcx
    let movslq_rdx: &[u8] = &[0x48, 0x63, 0xd2]; // movslq %edx, %rdx
    let cmp_rdx_rcx: &[u8] = &[0x48, 0x39, 0xca]; // cmp %rcx, %rdx

    // Positive twin: signed `jl rel8; jmp rel32` compound terminator.
    let jl_jmp: &[u8] = &[0x7c, 0x05, 0xe9, 0x1c, 0x00, 0x00, 0x00];
    let mut signed = make_x86_single_block_fragment(&[movslq_rcx, movslq_rdx, cmp_rdx_rcx]);
    optimize_with_branch(&mut signed.blocks[0].instructions, false, 0, Some(jl_jmp));
    assert!(signed.blocks[0].instructions[0].bytes.is_empty());
    assert!(signed.blocks[0].instructions[1].bytes.is_empty());
    assert_eq!(
        signed.blocks[0].instructions[2].bytes,
        &[0x39, 0xca],
        "expected 64-bit cmp %rcx, %rdx to narrow to cmp %ecx, %edx"
    );

    // Negative twin: unsigned `jb rel8; jmp rel32` must not fold movslq pair.
    let jb_jmp: &[u8] = &[0x72, 0x05, 0xe9, 0x1c, 0x00, 0x00, 0x00];
    let mut unsigned = make_x86_single_block_fragment(&[movslq_rcx, movslq_rdx, cmp_rdx_rcx]);
    optimize_with_branch(&mut unsigned.blocks[0].instructions, false, 0, Some(jb_jmp));
    assert_eq!(unsigned.blocks[0].instructions[0].bytes, movslq_rcx);
    assert_eq!(unsigned.blocks[0].instructions[1].bytes, movslq_rdx);
    assert_eq!(unsigned.blocks[0].instructions[2].bytes, cmp_rdx_rcx);
}

fn x86_sysv_contracts(
    entry: semantic_vocabulary::MachineId,
    callee: semantic_vocabulary::MachineId,
    entry_returns_rdx: bool,
    callee_takes_rax: bool,
) -> selected_instructions::SelectedProgramContracts {
    use calling_conventions::{
        CallSignature, CallingPolicy, MachineRegister, ValueLocation, ValueShape,
        evaluate_call_plan,
    };
    use semantic_vocabulary::MachineId;
    use std::sync::Arc;
    use target_vocabulary::{
        LegalizedFunctionAbi, NativeExecutionFacts, NativeExecutionRoots,
        NativeFunctionPublication, NativePublicationFacts,
    };

    let make_abi = |machine: MachineId, takes_gpr: bool, returns_pair: bool| {
        let parameters = if takes_gpr {
            vec![ValueShape::integer(8, 8)]
        } else {
            Vec::new()
        };
        let result = returns_pair.then_some(ValueShape::integer(16, 8));
        let mut call_plan = evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature { parameters, result },
        )
        .unwrap();
        if takes_gpr {
            call_plan.parameters[0].locations = vec![ValueLocation::Register {
                register: MachineRegister::X86Rax,
                value_byte_offset: 0,
                byte_size: 8,
            }];
        }
        LegalizedFunctionAbi {
            ordinary_entry: None,
            machine,
            call_plan,
            entry_scalar_codecs: if takes_gpr {
                Arc::from([Some(0)])
            } else {
                Arc::from([])
            },
            scalar_parameters: Arc::from([]),
            structural_parameters: Arc::from([]),
            scalar: None,
            mixed_structural_scalar: None,
            assembly_return: None,
            assembly_register_versions: Arc::from([]),
            assembly_hardware_entry: None,
            assembly_verbatim: false,
        }
    };
    let abis = [
        make_abi(entry, false, entry_returns_rdx),
        make_abi(callee, callee_takes_rax, false),
    ];
    let publication = [
        NativeFunctionPublication {
            machine: entry,
            operation_count: 0,
            sites: Vec::new(),
            call_targets: Vec::new(),
            byte_literals: Vec::new(),
        },
        NativeFunctionPublication {
            machine: callee,
            operation_count: 0,
            sites: Vec::new(),
            call_targets: Vec::new(),
            byte_literals: Vec::new(),
        },
    ];
    let summary = Arc::new(
        target_vocabulary::execution_facts::ReachableCallableInvocations {
            roots: vec![entry],
            reached_machines: vec![entry, callee],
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
            entry,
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

#[test]
fn single_block_x86_liveness_drops_dead_mov_before_zero_bytes_and_call() {
    use super::super::{LivenessScratch, compute_x86_64_live_in_out_into, x86_64_return_live_out};
    use super::make_row;
    use machine_code::{
        FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentControlProvenance,
    };
    use selected_instructions::{
        MachineAlternativeFamily, MachineAlternativeKey, SelectedBlockId, SelectedCallTarget,
    };
    use semantic_vocabulary::MachineId;

    let entry = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let mov_eax_138: &[u8] = &[0xb8, 0x38, 0x01, 0x00, 0x00];
    let zero_key = MachineAlternativeKey {
        family: MachineAlternativeFamily::ZeroBytes,
        variant: 0,
    };
    // Canonical 54-byte scalar ZeroBytes with destination=rdi(7), count=rax(0), cursor=rcx(1).
    let canonical_zero_bytes: &[u8] = &[
        0x40, 0xb9, 0x08, 0x00, 0x00, 0x00, // mov ecx, 8
        0x48, 0x39, 0xc1, // cmp rcx, rax
        0x77, 0x14, // ja word_done
        0x48, 0xc7, 0x44, 0x0f, 0xf8, 0x00, 0x00, 0x00, 0x00, // mov qword [rdi+rcx-8], 0
        0x48, 0x83, 0xc1, 0x08, // add rcx, 8
        0x72, 0x05, // jc word_done
        0x48, 0x39, 0xc1, // cmp rcx, rax
        0x76, 0xec, // jbe word_loop
        0x48, 0x83, 0xe9, 0x08, // sub rcx, 8
        0x48, 0x39, 0xc1, // cmp rcx, rax
        0x73, 0x0e, // jae done
        0x40, 0xc6, 0x44, 0x0f, 0x00, 0x00, // mov byte [rdi+rcx+0], 0
        0x48, 0xff, 0xc1, // inc rcx
        0x48, 0x39, 0xc1, // cmp rcx, rax
        0x72, 0xf2, // jb byte_loop
    ];
    let call_bytes: &[u8] = &[0xe8, 0x00, 0x00, 0x00, 0x00];
    let ret_bytes: &[u8] = &[0xc3];

    let build_fragment = || {
        let mut zero_row = make_row(
            1,
            5,
            canonical_zero_bytes.to_vec(),
            FunctionFragmentControlProvenance::None,
        );
        zero_row.alternative = zero_key;
        let call_row = make_row(
            2,
            59,
            call_bytes.to_vec(),
            FunctionFragmentControlProvenance::InternalCall {
                target: SelectedCallTarget::Machine(callee),
                owner: target_vocabulary::CallSiteOwner::Operation(
                    semantic_vocabulary::OperationId::new(1).unwrap(),
                ),
            },
        );
        let ret_row = make_row(
            3,
            64,
            ret_bytes.to_vec(),
            FunctionFragmentControlProvenance::Return {
                psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            },
        );
        FunctionFragment {
            machine: entry,
            attachment: None,
            provenance: Default::default(),
            byte_count: 65,
            bytes: Vec::new(),
            blocks: vec![FunctionFragmentBlockSpan {
                block: SelectedBlockId(0),
                offset: 0,
                byte_count: 65,
                instructions: vec![
                    make_row(
                        0,
                        0,
                        mov_eax_138.to_vec(),
                        FunctionFragmentControlProvenance::None,
                    ),
                    zero_row,
                    call_row,
                    ret_row,
                ],
            }],
        }
    };

    let run = |contracts: Option<&selected_instructions::SelectedProgramContracts>| {
        let mut frag = build_fragment();
        let return_live = x86_64_return_live_out(entry, contracts);
        let mut scratch = LivenessScratch::default();
        let mut row_transfers = Vec::new();
        let escape = crate::post_alloc_opt::FrameSlotEscapeFacts::default();
        compute_x86_64_live_in_out_into(
            &frag,
            contracts,
            return_live,
            true,
            &mut scratch,
            &mut row_transfers,
        );
        optimize_block(
            &mut frag.blocks[0].instructions,
            Architecture::X86_64,
            scratch.blocks[0].live_out,
            0,
            return_live,
            contracts,
            true,
            &escape,
            X86FeatureSet::EMPTY,
            &mut ForeignSiteSet::default(),
            false,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
            &mut crate::post_alloc_opt::scheduler::SchedulerScratch::default(),
            None,
            None,
        );
        frag
    };

    // Positive: callee takes no rax arg and entry returns void -> mov $0x138, %eax is deleted.
    let no_rax_contracts = x86_sysv_contracts(entry, callee, false, false);
    let optimized = run(Some(&no_rax_contracts));
    assert!(
        optimized.blocks[0].instructions[0].bytes.is_empty(),
        "expected dead mov $0x138, %eax to be deleted when callee does not read rax"
    );

    // Negative twin 1: callee reads rax -> mov $0x138, %eax must be preserved.
    let rax_arg_contracts = x86_sysv_contracts(entry, callee, false, true);
    let preserved_arg = run(Some(&rax_arg_contracts));
    assert_eq!(preserved_arg.blocks[0].instructions[0].bytes, mov_eax_138);

    // Negative twin 2: unknown contracts -> mov $0x138, %eax must be preserved.
    let preserved_none = run(None);
    assert_eq!(preserved_none.blocks[0].instructions[0].bytes, mov_eax_138);
}

#[test]
fn multi_block_x86_return_liveness_folds_movslq_pair_unless_rdx_returned() {
    use super::super::{LivenessScratch, compute_x86_64_live_in_out_into, x86_64_return_live_out};
    use super::make_row;
    use machine_code::{
        FunctionFragment, FunctionFragmentBlockSpan, FunctionFragmentBranchEvidence,
        FunctionFragmentConditionalBranchEvidence, FunctionFragmentConditionalBranchPredicate,
        FunctionFragmentControlProvenance,
    };
    use selected_instructions::{MachineEncodedEffects, SelectedBlockId};
    use semantic_vocabulary::MachineId;
    use std::sync::Arc;

    let entry = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let movslq_rcx: &[u8] = &[0x48, 0x63, 0xc9];
    let movslq_rdx: &[u8] = &[0x48, 0x63, 0xd2];
    let cmp_rdx_rcx: &[u8] = &[0x48, 0x39, 0xca];
    let jl_bytes: &[u8] = &[0x7c, 0x01];
    let ret_bytes: &[u8] = &[0xc3];

    let build_fragment = || {
        let mut cond_row = make_row(
            3,
            9,
            jl_bytes.to_vec(),
            FunctionFragmentControlProvenance::None,
        );
        cond_row.branch = Some(Arc::new(FunctionFragmentBranchEvidence::Conditional(
            FunctionFragmentConditionalBranchEvidence {
                predicate: FunctionFragmentConditionalBranchPredicate::I64LessThanV1,
                source_block: SelectedBlockId(0),
                when_taken_edge: None,
                when_taken_block: SelectedBlockId(1),
                when_taken_offset: 0,
                when_fallthrough_edge: None,
                when_fallthrough_block: SelectedBlockId(2),
                when_fallthrough_offset: 0,
                byte_displacement: 0,
                decoded_effects: Arc::new(MachineEncodedEffects::fallthrough_v1(vec![], vec![])),
                decoded_register_reads: Arc::from([]),
            },
        )));
        let ret_control = || FunctionFragmentControlProvenance::Return {
            psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
        };
        FunctionFragment {
            machine: entry,
            attachment: None,
            provenance: Default::default(),
            byte_count: 13,
            bytes: Vec::new(),
            blocks: vec![
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(0),
                    offset: 0,
                    byte_count: 11,
                    instructions: vec![
                        make_row(
                            0,
                            0,
                            movslq_rcx.to_vec(),
                            FunctionFragmentControlProvenance::None,
                        ),
                        make_row(
                            1,
                            3,
                            movslq_rdx.to_vec(),
                            FunctionFragmentControlProvenance::None,
                        ),
                        make_row(
                            2,
                            6,
                            cmp_rdx_rcx.to_vec(),
                            FunctionFragmentControlProvenance::None,
                        ),
                        cond_row,
                    ],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(1),
                    offset: 11,
                    byte_count: 1,
                    instructions: vec![make_row(4, 11, ret_bytes.to_vec(), ret_control())],
                },
                FunctionFragmentBlockSpan {
                    block: SelectedBlockId(2),
                    offset: 12,
                    byte_count: 1,
                    instructions: vec![make_row(5, 12, ret_bytes.to_vec(), ret_control())],
                },
            ],
        }
    };

    let run = |returns_rdx: bool| {
        let contracts = x86_sysv_contracts(entry, callee, returns_rdx, false);
        let return_live = x86_64_return_live_out(entry, Some(&contracts));
        assert_eq!((return_live & (1 << 2)) != 0, returns_rdx);
        let mut frag = build_fragment();
        let mut scratch = LivenessScratch::default();
        let mut row_transfers = Vec::new();
        let escape = crate::post_alloc_opt::FrameSlotEscapeFacts::default();
        compute_x86_64_live_in_out_into(
            &frag,
            Some(&contracts),
            return_live,
            true,
            &mut scratch,
            &mut row_transfers,
        );
        let range = scratch.blocks[0].row_transfer_start as usize
            ..scratch.blocks[0].row_transfer_end as usize;
        optimize_block(
            &mut frag.blocks[0].instructions,
            Architecture::X86_64,
            scratch.blocks[0].live_out,
            0,
            return_live,
            Some(&contracts),
            true,
            &escape,
            X86FeatureSet::EMPTY,
            &mut ForeignSiteSet::default(),
            false,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut Vec::new(),
            &mut crate::post_alloc_opt::scheduler::SchedulerScratch::default(),
            Some(&row_transfers[range]),
            None,
        );
        frag
    };

    let folded = run(false);
    assert!(folded.blocks[0].instructions[0].bytes.is_empty());
    assert!(folded.blocks[0].instructions[1].bytes.is_empty());
    assert_eq!(folded.blocks[0].instructions[2].bytes, &[0x39, 0xca]);

    let kept = run(true);
    assert_eq!(kept.blocks[0].instructions[0].bytes, movslq_rcx);
    assert_eq!(kept.blocks[0].instructions[1].bytes, movslq_rdx);
    assert_eq!(kept.blocks[0].instructions[2].bytes, cmp_rdx_rcx);
}

#[test]
fn x86_64_indirect_parameter_and_return_liveness_stay_precise() {
    use super::super::{
        X86_64_CALLEE_SAVED_UNION_AND_RSP, x86_64_call_arg_live_mask, x86_64_return_live_out,
    };
    use calling_conventions::{
        CallSignature, CallingPolicy, IndirectPointerLocation, MachineRegister, ValueLocation,
        ValueShape, evaluate_call_plan,
    };
    use semantic_vocabulary::MachineId;
    use std::sync::Arc;
    use target_vocabulary::{
        LegalizedFunctionAbi, NativeExecutionFacts, NativeExecutionRoots,
        NativeFunctionPublication, NativePublicationFacts,
    };

    let entry = MachineId::new(1).unwrap();
    let callee = MachineId::new(2).unwrap();
    let stack_callee = MachineId::new(3).unwrap();

    let mut entry_plan = evaluate_call_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: Vec::new(),
            result: Some(ValueShape::integer(16, 8)),
        },
    )
    .unwrap();
    entry_plan.result.as_mut().unwrap().locations = vec![ValueLocation::Indirect {
        pointer: IndirectPointerLocation::Register(MachineRegister::X86Rdi),
        copy_stack_byte_offset: None,
        byte_size: 24,
        alignment: 8,
    }];

    let mut callee_plan = evaluate_call_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: vec![ValueShape::integer(8, 8)],
            result: None,
        },
    )
    .unwrap();
    callee_plan.parameters[0].locations = vec![ValueLocation::Indirect {
        pointer: IndirectPointerLocation::Register(MachineRegister::X86Rdi),
        copy_stack_byte_offset: None,
        byte_size: 24,
        alignment: 8,
    }];

    let mut stack_callee_plan = evaluate_call_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: vec![ValueShape::integer(8, 8)],
            result: None,
        },
    )
    .unwrap();
    stack_callee_plan.parameters[0].locations = vec![ValueLocation::Indirect {
        pointer: IndirectPointerLocation::Stack {
            stack_byte_offset: 0,
            alignment: 8,
        },
        copy_stack_byte_offset: None,
        byte_size: 24,
        alignment: 8,
    }];

    let make_abi = |machine: MachineId, call_plan, entry_scalar_codecs| LegalizedFunctionAbi {
        ordinary_entry: None,
        machine,
        call_plan,
        entry_scalar_codecs,
        scalar_parameters: Arc::from([]),
        structural_parameters: Arc::from([]),
        scalar: None,
        mixed_structural_scalar: None,
        assembly_return: None,
        assembly_register_versions: Arc::from([]),
        assembly_hardware_entry: None,
        assembly_verbatim: false,
    };

    let abis = [
        make_abi(entry, entry_plan, Arc::from([])),
        make_abi(callee, callee_plan, Arc::from([Some(0)])),
        make_abi(stack_callee, stack_callee_plan, Arc::from([Some(0)])),
    ];
    let publication = [entry, callee, stack_callee].map(|machine| NativeFunctionPublication {
        machine,
        operation_count: 0,
        sites: Vec::new(),
        call_targets: Vec::new(),
        byte_literals: Vec::new(),
    });
    let summary = Arc::new(
        target_vocabulary::execution_facts::ReachableCallableInvocations {
            roots: vec![entry],
            reached_machines: vec![entry, callee, stack_callee],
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
            entry,
        },
        summary,
        Vec::new(),
    )
    .unwrap();
    let contracts = selected_instructions::SelectedProgramContracts::new(
        Default::default(),
        None,
        Arc::from(abis),
        NativePublicationFacts::seal(publication.into(), Default::default()).unwrap(),
        Some(execution),
    )
    .unwrap();

    let call_live = x86_64_call_arg_live_mask(callee, Some(&contracts));
    assert_eq!(call_live, X86_64_CALLEE_SAVED_UNION_AND_RSP | (1u32 << 7));
    assert_eq!(call_live & (1u32 << 0), 0, "rax must not be forced live");
    assert_eq!(call_live & (1u32 << 2), 0, "rdx must not be forced live");

    let stack_call_live = x86_64_call_arg_live_mask(stack_callee, Some(&contracts));
    assert_eq!(stack_call_live, X86_64_CALLEE_SAVED_UNION_AND_RSP);

    let return_live = x86_64_return_live_out(entry, Some(&contracts));
    assert_eq!(return_live, X86_64_CALLEE_SAVED_UNION_AND_RSP | (1u32 << 0));
    assert_eq!(
        return_live & (1u32 << 2),
        0,
        "indirect sret return must not keep rdx live"
    );
}

#[test]
fn x86_folded_rm_rmw_and_vex_decoder_models_exact_classes_and_fails_closed() {
    use super::super::aarch64::decode::{MemAccess, MemLoc, REG_FLAGS, simd_reg};
    use super::super::cost::estimate;
    use super::super::x86::decode::decode_x86_64_for_model;
    use crate::pgo_layout::PgoProfile;
    use selected_instruction_analyses::simd_cost::MicroarchModel;
    use selected_instructions::InstructionSchedulingClass;

    let zen4 = MicroarchModel::X86_64_ZEN4;
    let skylake = MicroarchModel::X86_64_SKYLAKE;

    // 1. All 4 folded R, M sites carry true load+op latency and dual-port classes (never bare ScalarLoad).
    for model in [&zen4, &skylake] {
        // (a) `imul rax, [rdi]` (`0x0f 0xaf`)
        let imul_rm = decode_x86_64_for_model(&[0x48, 0x0f, 0xaf, 0x07], model);
        assert!(!imul_rm.is_barrier);
        assert_eq!(
            imul_rm.scheduling_class,
            InstructionSchedulingClass::ScalarMulMem
        );
        assert_eq!(imul_rm.latency, 7);
        assert_eq!(
            imul_rm.mem,
            MemAccess::Load(MemLoc::BaseOffset {
                base: 7,
                offset: 0,
                size: 8,
            })
        );
        assert!(
            !model
                .entry(imul_rm.scheduling_class)
                .secondary_port_mask
                .is_empty()
        );

        // (b) `imul rax, [rdi], imm8` (`0x6b`) & `imul rax, [rdi], imm32` (`0x69`)
        for bytes in [
            &[0x48, 0x6b, 0x07, 0x05][..],
            &[0x48, 0x69, 0x07, 1, 2, 3, 4],
        ] {
            let imul_imm = decode_x86_64_for_model(bytes, model);
            assert!(!imul_imm.is_barrier);
            assert_eq!(
                imul_imm.scheduling_class,
                InstructionSchedulingClass::ScalarMulMem
            );
            assert_eq!(imul_imm.latency, 7);
            assert!(matches!(imul_imm.mem, MemAccess::Load(_)));
        }

        // (c) `add/or/and/sub/xor/cmp/test rax, [rdi]`
        for opcode in [0x03, 0x0b, 0x23, 0x2b, 0x33, 0x3b, 0x85] {
            let alu_rm = decode_x86_64_for_model(&[0x48, opcode, 0x07], model);
            assert!(!alu_rm.is_barrier);
            assert_eq!(
                alu_rm.scheduling_class,
                InstructionSchedulingClass::ScalarAluMem
            );
            assert_eq!(alu_rm.latency, 5);
            assert!(matches!(alu_rm.mem, MemAccess::Load(_)));
            assert!(
                !model
                    .entry(alu_rm.scheduling_class)
                    .secondary_port_mask
                    .is_empty()
            );
        }

        // (d) `cmp qword [rdi], imm8/imm32` and `test qword [rdi], imm32`
        for bytes in [
            &[0x48, 0x83, 0x3f, 0x01][..],
            &[0x48, 0x81, 0x3f, 1, 0, 0, 0],
            &[0x48, 0xf7, 0x07, 0xff, 0, 0, 0],
        ] {
            let cmp_mem = decode_x86_64_for_model(bytes, model);
            assert!(!cmp_mem.is_barrier);
            assert_eq!(
                cmp_mem.scheduling_class,
                InstructionSchedulingClass::ScalarAluMem
            );
            assert_eq!(cmp_mem.latency, 5);
            assert_eq!(cmp_mem.writes, REG_FLAGS);
            assert!(matches!(cmp_mem.mem, MemAccess::Load(_)));
        }
    }

    // 2. M, R and M, I RMW ops decode as ReadModifyWrite + ScalarRmwMem and count as both load and store.
    for rmw_bytes in [
        &[0x48, 0x01, 0x07][..],         // add [rdi], rax
        &[0x48, 0x29, 0x07],             // sub [rdi], rax
        &[0x48, 0x21, 0x07],             // and [rdi], rax
        &[0x48, 0x09, 0x07],             // or  [rdi], rax
        &[0x48, 0x31, 0x07],             // xor [rdi], rax
        &[0x48, 0x83, 0x07, 0x01],       // add qword [rdi], 1
        &[0x48, 0x81, 0x2f, 1, 0, 0, 0], // sub qword [rdi], 1
    ] {
        let rmw = decode_x86_64_for_model(rmw_bytes, &zen4);
        assert!(!rmw.is_barrier);
        assert_eq!(
            rmw.scheduling_class,
            InstructionSchedulingClass::ScalarRmwMem
        );
        assert_eq!(rmw.writes, REG_FLAGS);
        assert_eq!(
            rmw.mem,
            MemAccess::ReadModifyWrite(MemLoc::BaseOffset {
                base: 7,
                offset: 0,
                size: 8,
            })
        );
    }
    let rmw_fragment = super::make_x86_single_block_fragment(&[&[0x48, 0x01, 0x07]]);
    let rmw_cost = estimate(&rmw_fragment, &PgoProfile::default());
    assert!(rmw_cost.instructions > 0);
    assert_eq!(rmw_cost.loads, rmw_cost.instructions);
    assert_eq!(rmw_cost.stores, rmw_cost.instructions);

    // 3. VEX SIMD decoding: exact simd_reg masks, exact memory widths, folded dual-port classes.
    // vmovdqu ymm0, [rdi]
    let vload = decode_x86_64_for_model(&[0xc5, 0xfe, 0x6f, 0x07], &zen4);
    assert!(!vload.is_barrier);
    assert_eq!(vload.scheduling_class, InstructionSchedulingClass::VecLoad);
    assert_eq!(vload.latency, 7);
    assert_eq!(vload.reads, 1 << 7);
    assert_eq!(vload.writes, simd_reg(0));
    assert_eq!(
        vload.mem,
        MemAccess::Load(MemLoc::BaseOffset {
            base: 7,
            offset: 0,
            size: 32,
        })
    );

    // vmovdqu [rsi], ymm1
    let vstore = decode_x86_64_for_model(&[0xc5, 0xfe, 0x7f, 0x0e], &zen4);
    assert!(!vstore.is_barrier);
    assert_eq!(
        vstore.scheduling_class,
        InstructionSchedulingClass::VecStore
    );
    assert_eq!(vstore.reads, simd_reg(1) | (1 << 6));
    assert_eq!(vstore.writes, 0);
    assert_eq!(
        vstore.mem,
        MemAccess::Store(MemLoc::BaseOffset {
            base: 6,
            offset: 0,
            size: 32,
        })
    );

    // vpxor ymm2, ymm2, ymm2 -> VecZero with no read dep
    let vzero = decode_x86_64_for_model(&[0xc5, 0xed, 0xef, 0xd2], &zen4);
    assert!(!vzero.is_barrier);
    assert_eq!(vzero.scheduling_class, InstructionSchedulingClass::VecZero);
    assert_eq!(vzero.reads, 0);
    assert_eq!(vzero.writes, simd_reg(2));

    // vfmadd231ps ymm3, ymm1, [rdx] (`c4 e2 75 b8 1a`)
    let vfma_mem = decode_x86_64_for_model(&[0xc4, 0xe2, 0x75, 0xb8, 0x1a], &zen4);
    assert!(!vfma_mem.is_barrier);
    assert_eq!(
        vfma_mem.scheduling_class,
        InstructionSchedulingClass::VecFpFmaMem
    );
    assert_eq!(vfma_mem.latency, 11);
    assert_eq!(vfma_mem.reads, simd_reg(3) | simd_reg(1) | (1 << 2));
    assert_eq!(vfma_mem.writes, simd_reg(3));

    // vpmovzxbw ymm0, [rdi] (`c4 e2 7d 30 07`): half-width 16-byte load!
    let vwiden_mem = decode_x86_64_for_model(&[0xc4, 0xe2, 0x7d, 0x30, 0x07], &zen4);
    assert!(!vwiden_mem.is_barrier);
    assert_eq!(
        vwiden_mem.scheduling_class,
        InstructionSchedulingClass::VecWidenMem
    );
    assert_eq!(
        vwiden_mem.mem,
        MemAccess::Load(MemLoc::BaseOffset {
            base: 7,
            offset: 0,
            size: 16,
        })
    );

    // vpbroadcastd ymm0, dword [rdi] (`c4 e2 7d 58 07`): 4-byte load!
    let vbcast_mem = decode_x86_64_for_model(&[0xc4, 0xe2, 0x7d, 0x58, 0x07], &zen4);
    assert!(!vbcast_mem.is_barrier);
    assert_eq!(
        vbcast_mem.scheduling_class,
        InstructionSchedulingClass::VecBroadcastMem
    );
    assert_eq!(
        vbcast_mem.mem,
        MemAccess::Load(MemLoc::BaseOffset {
            base: 7,
            offset: 0,
            size: 4,
        })
    );

    // vinserti128 ymm0, ymm1, [rdi], 1 (`c4 e3 75 38 07 01`): 16-byte load, VecLaneInsertMem!
    let vinsert_mem = decode_x86_64_for_model(&[0xc4, 0xe3, 0x75, 0x38, 0x07, 0x01], &zen4);
    assert!(!vinsert_mem.is_barrier);
    assert_eq!(
        vinsert_mem.scheduling_class,
        InstructionSchedulingClass::VecLaneInsertMem
    );
    assert_eq!(vinsert_mem.latency, 7);
    assert_eq!(
        vinsert_mem.mem,
        MemAccess::Load(MemLoc::BaseOffset {
            base: 7,
            offset: 0,
            size: 16,
        })
    );

    // vextracti128 [rsi], ymm0, 1 (`c4 e3 7d 39 06 01`): 16-byte store, VecLaneExtractMem!
    let vextract_mem = decode_x86_64_for_model(&[0xc4, 0xe3, 0x7d, 0x39, 0x06, 0x01], &zen4);
    assert!(!vextract_mem.is_barrier);
    assert_eq!(
        vextract_mem.scheduling_class,
        InstructionSchedulingClass::VecLaneExtractMem
    );
    assert_eq!(
        vextract_mem.mem,
        MemAccess::Store(MemLoc::BaseOffset {
            base: 6,
            offset: 0,
            size: 16,
        })
    );

    // Fail-closed barriers: EVEX (unmasked & opmasked), vzeroupper, RIP-relative VEX, unknown VEX opcode.
    for barrier_bytes in [
        &[0x62, 0xf1, 0xfe, 0x48, 0x6f, 0x07][..], // EVEX vmovdqu64 zmm0, [rdi]
        &[0x62, 0xf1, 0xfe, 0x49, 0x6f, 0x07],     // EVEX with opmask k1
        &[0xc5, 0xf8, 0x77],                       // vzeroupper
        &[0xc5, 0xfe, 0x6f, 0x05, 0, 0, 0, 0],     // RIP-relative vmovdqu ymm0, [rip+0]
        &[0xc4, 0xe2, 0x7d, 0xff, 0xc0],           // unknown map-2 opcode
        &[0xc4, 0xe2, 0xfb, 0xf7, 0xc1],           // BMI2 shrx (GPR VEX, barrier in decode_x86_64)
    ] {
        assert!(
            decode_x86_64_for_model(barrier_bytes, &zen4).is_barrier,
            "expected barrier for {barrier_bytes:02x?}"
        );
    }

    // 4. Regression check for `is_vec_dead_from` with decoded VEX instructions:
    // With two VEX consumers of `ymm0` followed by `vpxor ymm0, ymm0, ymm0`, `is_vec_dead_from`
    // after the first `vpaddd` MUST observe the second decoded VEX `vpaddd`'s read of `ymm0`
    // and refuse to fold/elide `vmovdqu ymm0, [rsp+32]`. With only one consumer before `vpxor`,
    // `ymm0` is dead after the fold; with zero consumers before `vpxor`, the dead load is elided.
    let vload_sp: &[u8] = &[0xc5, 0xfe, 0x6f, 0x44, 0x24, 0x20]; // vmovdqu ymm0, [rsp+32]
    let vpadd_use_1: &[u8] = &[0xc5, 0xfd, 0xfe, 0xca]; // vpaddd ymm1, ymm0, ymm2
    let vpadd_use_2: &[u8] = &[0xc5, 0xfd, 0xfe, 0xdc]; // vpaddd ymm3, ymm0, ymm4
    let vpxor_kill: &[u8] = &[0xc5, 0xfd, 0xef, 0xc0]; // vpxor ymm0, ymm0, ymm0
    let kept = optimize(&[vload_sp, vpadd_use_1, vpadd_use_2, vpxor_kill], u16::MAX);
    assert_eq!(
        kept[0], vload_sp,
        "live ymm0 read by second decoded VEX op must keep stack load"
    );
    let folded = optimize(&[vload_sp, vpadd_use_1, vpxor_kill], u16::MAX);
    assert!(
        folded[0].is_empty() && folded[1] != vpadd_use_1,
        "single-use ymm0 killed by decoded VEX zero-idiom should fold into vpaddd"
    );
    let killed = optimize(&[vload_sp, vpxor_kill], u16::MAX);
    assert!(
        killed[0].is_empty(),
        "dead ymm0 overwritten by decoded VEX zero-idiom should elide stack load"
    );
}
