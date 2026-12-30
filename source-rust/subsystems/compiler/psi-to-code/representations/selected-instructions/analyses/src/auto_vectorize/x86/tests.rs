// Unit tests for x86-64 SSE/AVX2 map vectorization, SIB element-indexed addressing, and target-feature gating across hosted profiles.

use super::super::tests::{TestLoopKind, build_loop_fixture, set_uniform_operand};
use super::*;
use selected_instructions::{
    SelectedInstructionKind as Kind, SelectedInvariantScratch,
    verify_selected_function_invariants_with_scratch,
};
use target::TargetProfile;

const HOSTED: [TargetProfile; 3] = [
    TargetProfile::LinuxX64,
    TargetProfile::MacosX64,
    TargetProfile::WindowsX64,
];

fn set_fixed_end(
    function: &mut SelectedFunction,
    end: u64,
    constraints: &SelectedConstraintKeys,
    catalog: &PreparedRegisterConstraintCatalog,
) {
    let compare = &mut function.blocks[0].instructions[0];
    *compare = build_inst(
        compare.id,
        Kind::CompareI64Immediate {
            immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                IntegerValue::Unsigned(end.into()),
            )
            .expect("selected immediate fits 64 bits"),
        },
        constraints.compare_i64_immediate,
        &[compare.operands[0].virtual_register],
        catalog,
        compare.provenance.clone(),
    )
    .unwrap();
}

fn select_map(
    profile: TargetProfile,
    feature: X86TargetFeature,
    kind: TestLoopKind,
    uniform_side: Option<usize>,
    fixed_end: Option<u64>,
) -> SelectedFunction {
    let (mut function, structural, constraints, catalog) =
        build_loop_fixture(profile.native_target(), kind);
    if let Some(side) = uniform_side {
        set_uniform_operand(&mut function, side, VirtualRegisterId(3));
    }
    if let Some(end) = fixed_end {
        set_fixed_end(&mut function, end, &constraints, &catalog);
    }
    let scalar_body = function.blocks[1].clone();
    let original_header = function.blocks[0].clone();
    vectorize_scalar_loops(
        &mut function,
        Some(&structural),
        LoopPass::Selection {
            allow_vector128_copy: true,
            isa: LoopIsa::for_target(Some(profile), X86FeatureSet::from_feature(feature)),
        },
        profile.native_target(),
        &constraints,
        &catalog,
    )
    .unwrap();
    verify_selected_function_invariants_with_scratch(
        &function,
        &mut SelectedInvariantScratch::new(),
    )
    .unwrap();
    assert_eq!(function.blocks[1], scalar_body);
    let SelectedTerminator::ConditionalBranchU64GreaterOrEqual { when_not_less, .. } =
        &function.blocks[0].terminator
    else {
        panic!("expected guarded vector entry")
    };
    let tail = function.block(when_not_less.block).unwrap();
    assert_eq!(tail.instructions, original_header.instructions);
    assert_eq!(tail.terminator, original_header.terminator);
    function
}

fn check_transfers(
    function: &SelectedFunction,
    body: &SelectedBlock,
    lane_bytes: u8,
    vector_bytes: u32,
    vectors: u32,
) {
    // Substituting a scalar operand leaves the fixture's two source reads
    // in the original body. Check both ranges independently.
    let mut transfers = [0u32; 3];
    for instruction in &body.instructions {
        // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog in test assertion.
        #[allow(clippy::wildcard_enum_match_arm)]
        let (role, width, offset, scale) = match instruction.kind {
            Kind::PackedLoad128Indexed { byte_offset, scale } => {
                (SelectedMemoryAccessRole::ReadPlace, 16, byte_offset, scale)
            }
            Kind::PackedStore128Indexed { byte_offset, scale } => {
                (SelectedMemoryAccessRole::WritePlace, 16, byte_offset, scale)
            }
            Kind::PackedLoad256Indexed { byte_offset, scale } => {
                (SelectedMemoryAccessRole::ReadPlace, 32, byte_offset, scale)
            }
            Kind::PackedStore256Indexed { byte_offset, scale } => {
                (SelectedMemoryAccessRole::WritePlace, 32, byte_offset, scale)
            }
            Kind::WrappingAddI64 => {
                // A register-sized induction update may remain in the cleanup.
                // It must never compute a pointer for an individual access.
                assert_eq!(
                    instruction.operands[0].virtual_register,
                    VirtualRegisterId(4)
                );
                continue;
            }
            Kind::ShiftLeftI64Immediate { .. }
            | Kind::AddShiftedLeftI64 { .. }
            | Kind::PackedLoad128 { .. }
            | Kind::PackedStore128 { .. }
            | Kind::PackedLoad256 { .. }
            | Kind::PackedStore256 { .. } => {
                panic!("element index must be folded into every vector transfer")
            }
            _ => continue,
        };
        let access = function
            .memory_accesses
            .iter()
            .find(|access| access.instruction == instruction.id)
            .unwrap();
        assert_eq!(
            instruction.operands[1].virtual_register,
            VirtualRegisterId(4)
        );
        assert_eq!((scale, width), (lane_bytes, vector_bytes));
        assert_eq!((access.role, access.byte_count), (role, width));
        let ordinal = match role {
            SelectedMemoryAccessRole::WritePlace if access.place == PlaceId::new(1).unwrap() => {
                &mut transfers[0]
            }
            SelectedMemoryAccessRole::ReadPlace if access.place == PlaceId::new(2).unwrap() => {
                &mut transfers[1]
            }
            SelectedMemoryAccessRole::ReadPlace if access.place == PlaceId::new(3).unwrap() => {
                &mut transfers[2]
            }
            SelectedMemoryAccessRole::ReadReturnedView { .. }
            | SelectedMemoryAccessRole::ReadByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSpan { .. }
            | SelectedMemoryAccessRole::WriteByteSequence { .. }
            | SelectedMemoryAccessRole::ReadByteSequence { .. }
            | SelectedMemoryAccessRole::ReadMeasuredSpan { .. }
            | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
            | SelectedMemoryAccessRole::ReadIndexedPrimitive { .. }
            | SelectedMemoryAccessRole::ReadElementView { .. }
            | SelectedMemoryAccessRole::WriteElementView { .. }
            | SelectedMemoryAccessRole::ReadPlace
            | SelectedMemoryAccessRole::WritePlace
            | SelectedMemoryAccessRole::ReadBacking
            | SelectedMemoryAccessRole::WriteBacking
            | SelectedMemoryAccessRole::ReadBackingSpan
            | SelectedMemoryAccessRole::WriteBackingSpan
            | SelectedMemoryAccessRole::ReadLocal { .. }
            | SelectedMemoryAccessRole::WriteLocal { .. }
            | SelectedMemoryAccessRole::AddressLocal { .. }
            | SelectedMemoryAccessRole::WriteOutgoing { .. }
            | SelectedMemoryAccessRole::AddressOutgoing { .. } => {
                panic!("incorrect packed transfer {access:?}")
            }
        };
        assert_eq!(offset, (*ordinal * width) as i32);
        assert_eq!(access.byte_offset, *ordinal * width);
        *ordinal += 1;
    }
    assert_eq!(transfers, [vectors; 3]);
}

fn saturating_map(
    fixture: TestLoopKind,
    scalar: Kind,
    feature: X86TargetFeature,
    fixed_end: Option<u64>,
    uniform_left: bool,
) -> SelectedFunction {
    use super::super::tests::stored_operation;
    let profile = TargetProfile::WindowsX64;
    let (mut function, structural, constraints, catalog) =
        build_loop_fixture(profile.native_target(), fixture);
    if uniform_left {
        set_uniform_operand(&mut function, 0, VirtualRegisterId(3));
    }
    let original = stored_operation(&mut function).clone();
    let mut registers: Vec<_> = original
        .operands
        .iter()
        .map(|operand| operand.virtual_register)
        .collect();
    // Unsigned subtraction uses the three-operand scalar form. The other
    // carriers need an extra temporary for the clamping sequence.
    let keys = &constraints;
    let key = if matches!(scalar, Kind::SaturatingSubtract { carrier } if !carrier.is_signed()) {
        keys.saturating_subtract_unsigned
    } else {
        let scalar_type = function.virtual_register(registers[2]).unwrap().scalar_type;
        let scratch = push_vreg(
            &mut function,
            original.operands[2].class,
            scalar_type,
            original.id,
            3,
        )
        .unwrap();
        registers.push(scratch);
        if matches!(scalar, Kind::SaturatingAdd { .. }) {
            keys.saturating_add_clamped
        } else {
            keys.saturating_subtract_clamped
        }
    };
    *stored_operation(&mut function) = build_inst(
        original.id,
        scalar,
        key,
        &registers,
        &catalog,
        original.provenance,
    )
    .unwrap();
    if let Some(end) = fixed_end {
        set_fixed_end(&mut function, end, &constraints, &catalog);
    }
    let scalar_body = function.blocks[1].clone();
    vectorize_scalar_loops(
        &mut function,
        Some(&structural),
        LoopPass::Selection {
            allow_vector128_copy: true,
            isa: LoopIsa::for_target(Some(profile), X86FeatureSet::from_feature(feature)),
        },
        profile.native_target(),
        &constraints,
        &catalog,
    )
    .unwrap();
    assert_eq!(function.blocks[1], scalar_body);
    verify_selected_function_invariants_with_scratch(
        &function,
        &mut SelectedInvariantScratch::new(),
    )
    .unwrap();
    function
}

#[test]
fn saturating_maps_choose_the_widest_legal_complete_vector() {
    use X86TargetFeature::{Avx2, Avx512bw, Avx512f, Sse2};
    use selected_instructions::{SaturatingCarrier, instructions::IntegerBinary512 as Binary};
    for (fixture, carrier, lanes, subtract, operation, ymm, wide) in [
        (
            TestLoopKind::U8Add,
            SaturatingCarrier::U8,
            16u64,
            false,
            SseIntegerOp::AddBytesUnsignedSaturating,
            Kind::PackedSaturatingAddU8x32Reg,
            Binary::AddUnsignedByteSaturating,
        ),
        (
            TestLoopKind::U8Add,
            SaturatingCarrier::U8,
            16u64,
            true,
            SseIntegerOp::SubBytesUnsignedSaturating,
            Kind::PackedSaturatingSubU8x32Reg,
            Binary::SubUnsignedByteSaturating,
        ),
        (
            TestLoopKind::I16Add,
            SaturatingCarrier::I16,
            8u64,
            false,
            SseIntegerOp::AddWordsSignedSaturating,
            Kind::PackedSaturatingAddI16x16Reg,
            Binary::AddSignedWordSaturating,
        ),
        (
            TestLoopKind::I16Add,
            SaturatingCarrier::I16,
            8u64,
            true,
            SseIntegerOp::SubWordsSignedSaturating,
            Kind::PackedSaturatingSubI16x16Reg,
            Binary::SubSignedWordSaturating,
        ),
    ] {
        let scalar = if subtract {
            Kind::SaturatingSubtract { carrier }
        } else {
            Kind::SaturatingAdd { carrier }
        };
        let xmm = Kind::PackedSseBinary128Reg { operation };
        let zmm = Kind::PackedIntegerBinary512 { operation: wide };
        for (feature, end, expected) in [
            (Sse2, None, Some(xmm)),
            (Avx2, None, Some(ymm)),
            (Avx2, Some(2 * lanes - 1), Some(xmm)),
            (Avx512f, None, Some(ymm)),
            (Avx512bw, None, Some(zmm)),
            (Avx512bw, Some(4 * lanes), Some(zmm)),
            (Avx512bw, Some(4 * lanes - 1), Some(ymm)),
            (Avx512bw, Some(2 * lanes), Some(ymm)),
            (Avx512bw, Some(2 * lanes - 1), Some(xmm)),
            (Avx512bw, Some(lanes), Some(xmm)),
            (Avx512bw, Some(lanes - 1), None),
        ] {
            let function = saturating_map(fixture, scalar, feature, end, false);
            for kind in [xmm, ymm, zmm] {
                assert_eq!(
                    function
                        .instructions()
                        .any(|instruction| instruction.kind == kind),
                    expected == Some(kind),
                    "{scalar:?} {feature:?} {end:?} {kind:?}"
                );
            }
        }
        if subtract {
            let function = saturating_map(fixture, scalar, Sse2, None, true);
            let broadcast = function
                .instructions()
                .find(|instruction| matches!(instruction.kind, Kind::PackedBroadcastGpr { .. }))
                .unwrap()
                .operands[1]
                .virtual_register;
            let difference = function
                .instructions()
                .find(|instruction| instruction.kind == xmm)
                .unwrap();
            let left = difference.operands[0].virtual_register;
            assert!(function.instructions().any(|instruction| {
                instruction.kind == Kind::PackedCopy128Reg
                    && instruction.operands[0].virtual_register == broadcast
                    && instruction.operands[1].virtual_register == left
            }));
        }
    }
}

#[test]
fn saturating_maps_reject_wrong_width_or_unsigned_word_carriers() {
    use selected_instructions::SaturatingCarrier;
    for carrier in [SaturatingCarrier::U8, SaturatingCarrier::U16] {
        let function = saturating_map(
            TestLoopKind::I16Add,
            Kind::SaturatingAdd { carrier },
            X86TargetFeature::Avx512bw,
            None,
            false,
        );
        assert!(
            function
                .memory_accesses
                .iter()
                .all(|access| access.byte_count < 16)
        );
    }
}

#[test]
fn zmm_maps_require_bw_for_subwords_and_preserve_scalar_tails() {
    use selected_instructions::instructions::IntegerBinary512 as Binary;
    for profile in HOSTED {
        for (kind, lane_bytes, operation) in [
            (TestLoopKind::U8Add, 1, Binary::AddByte),
            (TestLoopKind::I16Add, 2, Binary::AddWord),
            (TestLoopKind::I32Mul, 4, Binary::MulLowDword),
        ] {
            for (feature, end, wide) in [
                (X86TargetFeature::Avx512f, None, lane_bytes == 4),
                (X86TargetFeature::Avx512vl, None, lane_bytes == 4),
                (X86TargetFeature::Avx512Vnni, None, lane_bytes == 4),
                (
                    X86TargetFeature::Avx512bw,
                    Some(64 / u64::from(lane_bytes) - 1),
                    false,
                ),
                (
                    X86TargetFeature::Avx512bw,
                    Some(64 / u64::from(lane_bytes)),
                    true,
                ),
                (X86TargetFeature::Avx512bw, None, true),
            ] {
                let function = select_map(profile, feature, kind, Some(1), end);
                for expected in [
                    Kind::PackedBroadcastGpr512 { lane_bytes },
                    Kind::PackedIntegerBinary512 { operation },
                    Kind::PackedLoadInteger512 { lane_bytes },
                    Kind::PackedStoreInteger512 { lane_bytes },
                ] {
                    assert_eq!(
                        function
                            .instructions()
                            .any(|instruction| instruction.kind == expected),
                        wide,
                        "{profile:?} {feature:?} {expected:?}"
                    );
                }
                assert_eq!(
                    function
                        .memory_accesses
                        .iter()
                        .any(|access| access.byte_count == 64),
                    wide
                );
            }
        }
    }
}

#[test]
fn runtime_maps_share_one_splat_and_use_element_indices_through_cleanup() {
    for profile in HOSTED {
        for (feature, width) in [(X86TargetFeature::Sse4_1, 16), (X86TargetFeature::Avx2, 32)] {
            for (kind, lane_bytes, sse, avx) in [
                (
                    TestLoopKind::U8Add,
                    1,
                    SseIntegerOp::AddBytes,
                    Kind::PackedAddU8x32Reg,
                ),
                (
                    TestLoopKind::I16Add,
                    2,
                    SseIntegerOp::AddWords,
                    Kind::PackedAddI16x16Reg,
                ),
                (
                    TestLoopKind::I32Mul,
                    4,
                    SseIntegerOp::MulLowDoublewords,
                    Kind::PackedMulI32x8Reg,
                ),
            ] {
                for side in [0, 1] {
                    let function = select_map(profile, feature, kind, Some(side), None);
                    let lanes = width / u32::from(lane_bytes);
                    let (broadcast, binary) = if width == 32 {
                        (Kind::PackedBroadcastGpr256 { lane_bytes }, avx)
                    } else {
                        (
                            Kind::PackedBroadcastGpr {
                                lane_bytes,
                                half_width: false,
                            },
                            Kind::PackedSseBinary128Reg { operation: sse },
                        )
                    };
                    let mut broadcasts = function
                        .instructions()
                        .filter(|instruction| instruction.kind == broadcast);
                    let splat = broadcasts.next().unwrap();
                    assert!(broadcasts.next().is_none());
                    assert_eq!(splat.operands[0].virtual_register, VirtualRegisterId(3));
                    let mut counts = Vec::new();
                    for body in &function.blocks {
                        let mut count = 0;
                        for operation in body
                            .instructions
                            .iter()
                            .filter(|instruction| instruction.kind == binary)
                        {
                            count += 1;
                            assert!(
                                operation
                                    .vreg_uses()
                                    .any(|value| value == splat.operands[1].virtual_register)
                            );
                            if width == 16 {
                                assert_eq!(operation.operands[2].tied_to, Some(0));
                                assert_ne!(
                                    operation.operands[0].virtual_register,
                                    splat.operands[1].virtual_register
                                );
                            }
                        }
                        if count == 0 {
                            continue;
                        }
                        check_transfers(&function, body, lane_bytes, width, count);
                        let SelectedTerminator::ConditionalBranchU64LessThan { when_less, .. } =
                            &body.terminator
                        else {
                            panic!("expected an element-count backedge")
                        };
                        assert_eq!(when_less.block, body.id);
                        counts.push(count);
                    }
                    counts.sort_unstable();
                    assert_eq!(counts, [1, 4], "{profile:?}, {feature:?}, lanes={lanes}");
                    assert!(function.instructions().any(|inst| {
                        inst.kind == Kind::CompareI64Immediate {
                            immediate:
                                selected_instructions::SelectedInt64Immediate::from_integer_value(
                                    IntegerValue::Unsigned(lanes.into()),
                                )
                                .expect("selected immediate fits 64 bits"),
                        }
                    }));
                    assert!(function.instructions().any(|inst| {
                        inst.kind == Kind::WrappingSubtractI64Immediate {
                            immediate:
                                selected_instructions::SelectedInt64Immediate::from_integer_value(
                                    IntegerValue::Unsigned((lanes - 1).into()),
                                )
                                .expect("selected immediate fits 64 bits"),
                        }
                    }));
                }
            }
        }
    }
}

#[test]
fn group_cutoffs_count_elements_even_with_nonzero_starts_and_partial_tails() {
    for profile in HOSTED {
        for (feature, lanes) in [
            (X86TargetFeature::Sse4_1, 4u64),
            (X86TargetFeature::Avx2, 8),
        ] {
            for vectors in [2u64, 4] {
                let end = lanes * vectors + 3;
                let function =
                    select_map(profile, feature, TestLoopKind::I32Mul, Some(1), Some(end));
                let group = function
                    .blocks
                    .iter()
                    .find(|body| {
                        body.instructions.iter().any(|instruction| {
                            instruction.kind
                                == Kind::WrappingAddI64Immediate {
                                    offset: (lanes * vectors) as i32,
                                }
                        })
                    })
                    .expect("largest profitable complete group");
                let immediate = IntegerValue::Unsigned(u128::from(end - lanes * vectors + 1));
                assert_eq!(
                    group.instructions.last().unwrap().kind,
                    Kind::CompareI64Immediate {
                        immediate:
                            selected_instructions::SelectedInt64Immediate::from_integer_value(
                                immediate
                            )
                            .expect("selected immediate fits 64 bits")
                    }
                );
                assert_eq!(
                    function.blocks[0].instructions.last().unwrap().kind,
                    Kind::CompareI64Immediate {
                        immediate:
                            selected_instructions::SelectedInt64Immediate::from_integer_value(
                                IntegerValue::Unsigned(u128::from(end - lanes + 1))
                            )
                            .expect("selected immediate fits 64 bits")
                    }
                );
                check_transfers(&function, group, 4, (lanes * 4) as u32, vectors as u32);
            }
        }
    }
}

#[test]
fn baseline_supports_word_add_but_never_selects_sse41_multiply() {
    for profile in HOSTED {
        let (mut function, structural, constraints, catalog) =
            build_loop_fixture(profile.native_target(), TestLoopKind::I32Mul);
        let original = function.clone();
        vectorize_scalar_loops(
            &mut function,
            Some(&structural),
            LoopPass::Selection {
                allow_vector128_copy: true,
                isa: LoopIsa::for_target(Some(profile), X86FeatureSet::BASELINE_X86_64),
            },
            profile.native_target(),
            &constraints,
            &catalog,
        )
        .unwrap();
        assert_eq!(function, original);
        let add = select_map(
            profile,
            X86TargetFeature::Sse2,
            TestLoopKind::I16Add,
            None,
            None,
        );
        assert!(add.instructions().any(|inst| inst.kind
            == Kind::PackedSseBinary128Reg {
                operation: SseIntegerOp::AddWords,
            }));
    }
}

#[test]
fn hosted_f32_maps_select_sse_addps_and_avx2_vaddps_across_targets() {
    for profile in HOSTED {
        for (feature, expected) in [
            (
                X86TargetFeature::Sse4_1,
                Kind::PackedSseBinary128Reg {
                    operation: SseIntegerOp::AddFloat32,
                },
            ),
            (X86TargetFeature::Avx2, Kind::PackedAddF32x8Reg),
        ] {
            let function = select_map(profile, feature, TestLoopKind::F32Add, None, None);
            assert!(
                function
                    .instructions()
                    .filter(|inst| inst.kind == expected)
                    .count()
                    >= 2,
                "expected unrolled {expected:?} on {profile:?} ({feature:?})"
            );
        }
    }
}
