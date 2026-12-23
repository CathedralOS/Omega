// Unit tests for `packed_integer` SSE/VEX/EVEX round-trips and GNU assembler byte-oracle checks.

use super::Instruction::*;
use super::*;

#[test]
fn packed_integer_ymm_operations_round_trip_extended_registers() {
    for (instruction, expected) in [
        (
            VpaddsbYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x41, 0x2d, 0xec, 0xcb],
        ),
        (
            VpadduswYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x41, 0x2d, 0xdd, 0xcb],
        ),
        (
            VpsubuswYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x41, 0x2d, 0xd9, 0xcb],
        ),
        (
            VpaddqYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x41, 0x2d, 0xd4, 0xcb],
        ),
        (
            VpsubqYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x41, 0x2d, 0xfb, 0xcb],
        ),
        (
            VpcmpeqqYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x42, 0x2d, 0x29, 0xcb],
        ),
        (
            VpcmpgtqYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x42, 0x2d, 0x37, 0xcb],
        ),
        (
            VpsubsbYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x41, 0x2d, 0xe8, 0xcb],
        ),
        (
            VpminsbYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x42, 0x2d, 0x38, 0xcb],
        ),
        (
            VpmaxsbYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x42, 0x2d, 0x3c, 0xcb],
        ),
        (
            VpcmpgtbYmm {
                destination_ymm: 9,
                left_ymm: 10,
                right_ymm: 11,
            },
            [0xc4, 0x41, 0x2d, 0x64, 0xcb],
        ),
        (
            VpabsbYmm {
                destination_ymm: 9,
                source_ymm: 11,
            },
            [0xc4, 0x42, 0x7d, 0x1c, 0xcb],
        ),
    ] {
        let mut bytes = Vec::new();
        instruction.encode(&mut bytes).unwrap();
        assert_eq!(bytes, expected);
        assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
    }
    // VPABSB reserves VEX.vvvv.
    assert!(Instruction::decode(&[0xc4, 0x42, 0x2d, 0x1c, 0xcb]).is_none());
}

#[test]
fn zmm_half_transfers_and_unsigned_extrema_match_evex_bytes() {
    let extrema = |operation| BinaryZmm {
        operation,
        destination_zmm: 16,
        left_zmm: 16,
        right_zmm: 17,
    };
    for (instruction, expected) in [
        (
            InsertI64x4 {
                destination_zmm: 16,
                low_zmm: 2,
                high_ymm: 3,
            },
            &[0x62, 0xe3, 0xed, 0x48, 0x3a, 0xc3, 1][..],
        ),
        (
            ExtractI64x4 {
                destination_ymm: 1,
                source_zmm: 16,
                high: true,
            },
            &[0x62, 0xe3, 0xfd, 0x48, 0x3b, 0xc1, 1],
        ),
        (
            extrema(ZmmBinary::MinUnsignedByte),
            &[0x62, 0xa1, 0x7d, 0x40, 0xda, 0xc1],
        ),
        (
            extrema(ZmmBinary::MaxUnsignedByte),
            &[0x62, 0xa1, 0x7d, 0x40, 0xde, 0xc1],
        ),
    ] {
        let mut bytes = Vec::new();
        instruction.encode(&mut bytes).unwrap();
        assert_eq!(bytes, expected);
        assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
    }
}

#[test]
fn streaming_stores_encode_exact_vex_forms() {
    for (instruction, expected) in [
        (
            VmovntdqStore {
                base: 12,
                disp: 0,
                source_xmm: 9,
            },
            &[0xc4, 0x41, 0x79, 0xe7, 0x0c, 0x24][..],
        ),
        (
            VmovntpsYmmStore {
                base: 13,
                disp: 0,
                source_ymm: 0,
            },
            &[0xc4, 0xc1, 0x7c, 0x2b, 0x45, 0],
        ),
    ] {
        let mut bytes = Vec::new();
        instruction.encode(&mut bytes).unwrap();
        assert_eq!(bytes, expected);
        assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
    }
}

#[test]
fn sse2_encodes_unaligned_addresses_and_register_extensions() {
    for (instruction, expected) in [
        (
            LoadUnaligned {
                destination_xmm: 0,
                base: 0,
            },
            &[0xf3, 0x0f, 0x6f, 0x00][..],
        ),
        (
            LoadUnaligned {
                destination_xmm: 15,
                base: 12,
            },
            &[0xf3, 0x45, 0x0f, 0x6f, 0x3c, 0x24],
        ),
        (
            StoreUnaligned {
                base: 13,
                source_xmm: 0,
            },
            &[0xf3, 0x41, 0x0f, 0x7f, 0x45, 0],
        ),
        (
            AddWords {
                destination_xmm: 3,
                source_xmm: 11,
            },
            &[0x66, 0x41, 0x0f, 0xfd, 0xdb],
        ),
        (
            LoadDword {
                destination_xmm: 0,
                base: 12,
            },
            &[0x66, 0x41, 0x0f, 0x6e, 0x04, 0x24],
        ),
        (
            StoreDword {
                base: 13,
                source_xmm: 9,
            },
            &[0x66, 0x45, 0x0f, 0x7e, 0x4d, 0x00],
        ),
    ] {
        let mut bytes = Vec::new();
        instruction.encode(&mut bytes).unwrap();
        assert_eq!(bytes, expected);
        assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
        for length in 0..bytes.len() {
            assert!(Instruction::decode(&bytes[..length]).is_none());
        }
    }
}

#[test]
fn each_register_and_base_round_trips_without_aliasing() {
    for first in 0..16 {
        for second in 0..16 {
            for instruction in [
                MoveQuadFromGpr {
                    destination_xmm: first,
                    source_gpr: second,
                },
                CopyPacked {
                    destination_xmm: first,
                    source_xmm: second,
                },
                CopyLowQuadZeroExtend {
                    destination_xmm: first,
                    source_xmm: second,
                },
                ShuffleLowWords {
                    destination_xmm: first,
                    source_xmm: second,
                    control: 0x88,
                },
                ShuffleHighWords {
                    destination_xmm: first,
                    source_xmm: second,
                    control: 0x88,
                },
                ShuffleDoublewords {
                    destination_xmm: first,
                    source_xmm: second,
                    control: 0,
                },
                ShiftLeftWordsUniform {
                    destination_xmm: first,
                    count_xmm: second,
                },
                SubDoublewords {
                    destination_xmm: first,
                    source_xmm: second,
                },
                MulLowDoublewords {
                    destination_xmm: first,
                    source_xmm: second,
                },
                LoadUnaligned {
                    destination_xmm: first,
                    base: second,
                },
                StoreUnaligned {
                    base: second,
                    source_xmm: first,
                },
                AddWords {
                    destination_xmm: first,
                    source_xmm: second,
                },
                SubWords {
                    destination_xmm: first,
                    source_xmm: second,
                },
                MulLowWords {
                    destination_xmm: first,
                    source_xmm: second,
                },
                AddBytes {
                    destination_xmm: first,
                    source_xmm: second,
                },
                MinWordsSigned {
                    destination_xmm: first,
                    source_xmm: second,
                },
                CompareGreaterWordsSigned {
                    destination_xmm: first,
                    source_xmm: second,
                },
                BitwiseAndPacked {
                    destination_xmm: first,
                    source_xmm: second,
                },
                BitwiseAndNotPacked {
                    destination_xmm: first,
                    source_xmm: second,
                },
                AbsWordsSigned {
                    destination_xmm: first,
                    source_xmm: second,
                },
                UnpackLowBytes {
                    destination_xmm: first,
                    source_xmm: second,
                },
                UnpackLowWords {
                    destination_xmm: first,
                    source_xmm: second,
                },
                UnpackLowDoublewords {
                    destination_xmm: first,
                    source_xmm: second,
                },
                UnpackHighDoublewords {
                    destination_xmm: first,
                    source_xmm: second,
                },
                UnpackLowQuadwords {
                    destination_xmm: first,
                    source_xmm: second,
                },
                UnpackHighQuadwords {
                    destination_xmm: first,
                    source_xmm: second,
                },
                XorPacked {
                    destination_xmm: first,
                    source_xmm: second,
                },
                PackUnsignedSaturatingWordsToBytes {
                    destination_xmm: first,
                    source_xmm: second,
                },
                LoadQuad {
                    destination_xmm: first,
                    base: second,
                },
                StoreQuad {
                    base: second,
                    source_xmm: first,
                },
                LoadDword {
                    destination_xmm: first,
                    base: second,
                },
                StoreDword {
                    base: second,
                    source_xmm: first,
                },
                ShiftRightArithmeticWords {
                    xmm: first,
                    count: second & 15,
                },
                ExtractWord {
                    destination_gpr: first,
                    source_xmm: second,
                    lane: first & 7,
                },
                InsertWord {
                    destination_xmm: first,
                    source_gpr: second,
                    lane: second & 7,
                },
            ] {
                let mut bytes = Vec::new();
                instruction.encode(&mut bytes).unwrap();
                bytes.push(0xcc);
                assert_eq!(
                    Instruction::decode(&bytes),
                    Some((instruction, &[0xcc][..]))
                );
            }
        }
    }
    for invalid in [
        ShiftRightArithmeticWords { xmm: 0, count: 16 },
        ExtractWord {
            destination_gpr: 0,
            source_xmm: 0,
            lane: 8,
        },
        InsertWord {
            destination_xmm: 0,
            source_gpr: 0,
            lane: 8,
        },
    ] {
        let mut bytes = vec![0xcc];
        assert_eq!(invalid.encode(&mut bytes), None);
        assert_eq!(bytes, [0xcc]);
    }
    let mut bytes = vec![0xcc];
    assert_eq!(
        AddWords {
            destination_xmm: 16,
            source_xmm: 0
        }
        .encode(&mut bytes),
        None
    );
    assert_eq!(bytes, [0xcc]);
}

#[test]
fn vex_encodes_ffmpeg_matching_bytes_and_round_trips_all_registers_and_displacements() {
    for (instruction, expected) in [
        (
            VmovqLoad {
                destination_xmm: 0,
                base: 2,
                disp: 0,
            },
            &[0xc5, 0xfa, 0x7e, 0x02][..],
        ),
        (
            VpsrawImm {
                destination_xmm: 4,
                source_xmm: 1,
                count: 1,
            },
            &[0xc5, 0xd9, 0x71, 0xe1, 0x01],
        ),
        (
            Vpaddw {
                destination_xmm: 3,
                left_xmm: 2,
                right_xmm: 0,
            },
            &[0xc5, 0xe9, 0xfd, 0xd8],
        ),
        (
            Vpxor {
                destination_xmm: 6,
                left_xmm: 6,
                right_xmm: 6,
            },
            &[0xc5, 0xc9, 0xef, 0xf6],
        ),
        (
            VmovdLoad {
                destination_xmm: 5,
                base: 1,
                disp: 0,
            },
            &[0xc5, 0xf9, 0x6e, 0x29],
        ),
        (
            VmovdStore {
                base: 1,
                disp: 0,
                source_xmm: 5,
            },
            &[0xc5, 0xf9, 0x7e, 0x29],
        ),
        (
            Vpshufd {
                destination_xmm: 0,
                source_xmm: 1,
                control: 0x1b,
            },
            &[0xc5, 0xf9, 0x70, 0xc1, 0x1b],
        ),
        (
            Vpshufd {
                destination_xmm: 9,
                source_xmm: 10,
                control: 0xe4,
            },
            &[0xc4, 0x41, 0x79, 0x70, 0xca, 0xe4],
        ),
    ] {
        let mut bytes = Vec::new();
        instruction.encode(&mut bytes).unwrap();
        assert_eq!(bytes, expected, "{instruction:?}");
        assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
    }

    for r0 in 0..16 {
        for r1 in 0..16 {
            for disp in [0, 8, -128, 127, 128, 0x1000] {
                for instruction in [
                    VmovdquLoad {
                        destination_xmm: r0,
                        base: r1,
                        disp,
                    },
                    VmovdquStore {
                        base: r1,
                        disp,
                        source_xmm: r0,
                    },
                    VmovntdqStore {
                        base: r1,
                        disp,
                        source_xmm: r0,
                    },
                    VmovntpsYmmStore {
                        base: r1,
                        disp,
                        source_ymm: r0,
                    },
                    VmovqLoad {
                        destination_xmm: r0,
                        base: r1,
                        disp,
                    },
                    VmovqStore {
                        base: r1,
                        disp,
                        source_xmm: r0,
                    },
                    VmovdLoad {
                        destination_xmm: r0,
                        base: r1,
                        disp,
                    },
                    VmovdStore {
                        base: r1,
                        disp,
                        source_xmm: r0,
                    },
                ] {
                    let mut bytes = Vec::new();
                    instruction.encode(&mut bytes).unwrap();
                    bytes.push(0xcc);
                    assert_eq!(
                        Instruction::decode(&bytes),
                        Some((instruction, &[0xcc][..])),
                        "{instruction:?}"
                    );
                }
            }
            for instruction in [
                VmovqFromGpr {
                    destination_xmm: r0,
                    source_gpr: r1,
                },
                VmovqToGpr {
                    destination_gpr: r1,
                    source_xmm: r0,
                },
                Vpextrq {
                    destination_gpr: r1,
                    source_xmm: r0,
                    lane: 1,
                },
                Vpinsrq {
                    destination_xmm: r0,
                    source_xmm: (r0 + 1) & 15,
                    source_gpr: r1,
                    lane: 1,
                },
                Vpxor {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 ^ r1) & 15,
                },
                Vpaddw {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 3) & 15,
                },
                Vpsubw {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 5) & 15,
                },
                Vpmullw {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 5) & 15,
                },
                Vpaddb {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 6) & 15,
                },
                Vpminsw {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 7) & 15,
                },
                Vpcmpgtw {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 8) & 15,
                },
                Vpand {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 9) & 15,
                },
                Vpandn {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 10) & 15,
                },
                Vpabsw {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                Vpabsb {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                Vpabsd {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                Vfmadd231pd {
                    destination_xmm: r0,
                    a_xmm: r1,
                    b_xmm: (r0 + 3) & 15,
                },
                Vfmadd132pd {
                    destination_xmm: r0,
                    c_xmm: r1,
                    b_xmm: (r0 + 3) & 15,
                },
                VpsrawImm {
                    destination_xmm: r0,
                    source_xmm: r1,
                    count: (r0 + r1) & 15,
                },
                Vpunpcklwd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 1) & 15,
                },
                Vpunpckhwd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 1) & 15,
                },
                Vpunpckldq {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 2) & 15,
                },
                Vpunpckhdq {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 3) & 15,
                },
                Vpunpcklqdq {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 4) & 15,
                },
                Vpunpckhqdq {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 5) & 15,
                },
                Vpmovzxbw {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                Vpackuswb {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: r1,
                },
            ] {
                let mut bytes = Vec::new();
                instruction.encode(&mut bytes).unwrap();
                bytes.push(0xcc);
                assert_eq!(
                    Instruction::decode(&bytes),
                    Some((instruction, &[0xcc][..])),
                    "{instruction:?}"
                );
            }
        }
    }
    for (sse2, vex) in [
        (
            UnpackHighWords {
                destination_xmm: 2,
                source_xmm: 9,
            },
            Vpunpckhwd {
                destination_xmm: 2,
                left_xmm: 5,
                right_xmm: 9,
            },
        ),
        (
            UnpackHighWords {
                destination_xmm: 9,
                source_xmm: 2,
            },
            Vpunpckhwd {
                destination_xmm: 9,
                left_xmm: 2,
                right_xmm: 4,
            },
        ),
    ] {
        for bytes_target in [encode_check(sse2), encode_check(vex)] {
            assert!(!bytes_target.is_empty());
        }
    }
}

#[test]
fn widening_packing_and_signed_shift_match_gnu_assembler() {
    assert_eq!(
        encode_check(Vpmovsxwd {
            destination_xmm: 9,
            source_xmm: 10
        }),
        [0xc4, 0x42, 0x79, 0x23, 0xca]
    );
    assert_eq!(
        encode_check(Vpackssdw {
            destination_xmm: 8,
            left_xmm: 9,
            right_xmm: 10
        }),
        [0xc4, 0x41, 0x31, 0x6b, 0xc2]
    );
    assert_eq!(
        encode_check(VpsradImm {
            destination_xmm: 9,
            source_xmm: 10,
            count: 31
        }),
        [0xc4, 0xc1, 0x31, 0x72, 0xe2, 0x1f]
    );
}

#[test]
fn byte_shuffle_registers_match_the_vex_encoding() {
    assert_eq!(
        encode_check(Vpshufb {
            destination_xmm: 8,
            left_xmm: 9,
            right_xmm: 10
        }),
        [0xc4, 0x42, 0x31, 0x00, 0xc2]
    );
}

#[test]
fn byte_compare_movemask_and_store_dword_round_trip() {
    use Instruction::*;
    assert_eq!(
        encode_check(CompareEqualBytes {
            destination_xmm: 0,
            source_xmm: 1,
        }),
        [0x66, 0x0f, 0x74, 0xc1]
    );
    assert_eq!(
        encode_check(CompareGreaterBytesSigned {
            destination_xmm: 0,
            source_xmm: 1,
        }),
        [0x66, 0x0f, 0x64, 0xc1]
    );
    assert_eq!(
        encode_check(MoveMaskBytes {
            destination_gpr: 0,
            source_xmm: 0,
        }),
        [0x66, 0x0f, 0xd7, 0xc0]
    );
    assert_eq!(
        encode_check(MoveMaskBytes {
            destination_gpr: 8,
            source_xmm: 0,
        }),
        [0x66, 0x44, 0x0f, 0xd7, 0xc0]
    );
    assert_eq!(
        encode_check(StoreDwordFromGpr {
            base: 6, // rsi
            source_gpr: 0,
        }),
        [0x89, 0x06]
    );
    assert_eq!(
        encode_check(StoreDwordFromGpr {
            base: 4, // rsp needs SIB
            source_gpr: 0,
        }),
        [0x89, 0x04, 0x24]
    );
    assert_eq!(
        encode_check(StoreDwordFromGpr {
            base: 5, // rbp needs disp8=0
            source_gpr: 8,
        }),
        [0x44, 0x89, 0x45, 0x00]
    );
    assert_eq!(
        encode_check(Vpcmpeqb {
            destination_xmm: 0,
            left_xmm: 1,
            right_xmm: 2,
        }),
        [0xc5, 0xf1, 0x74, 0xc2]
    );
    assert_eq!(
        encode_check(Vpcmpgtb {
            destination_xmm: 0,
            left_xmm: 1,
            right_xmm: 2,
        }),
        [0xc5, 0xf1, 0x64, 0xc2]
    );
    for r0 in 0..16u8 {
        for r1 in [0u8, 4, 5, 7, 8, 12, 13, 15] {
            for instruction in [
                CompareEqualBytes {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                CompareGreaterBytesSigned {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                MoveMaskBytes {
                    destination_gpr: r0,
                    source_xmm: r1,
                },
                Vpmovmskb {
                    destination_gpr: r0,
                    source_xmm: r1,
                },
                Vmovmskps {
                    destination_gpr: r0,
                    source_xmm: r1,
                },
                Vmovmskpd {
                    destination_gpr: r0,
                    source_xmm: r1,
                },
                StoreDwordFromGpr {
                    base: r1,
                    source_gpr: r0,
                },
                Vpcmpeqb {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 3) & 15,
                },
                Vpcmpgtb {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 5) & 15,
                },
                SubBytes {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                MinBytesUnsigned {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                MaxBytesUnsigned {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                CompareEqualDoublewords {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                CompareGreaterDoublewordsSigned {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                Vpsubb {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 3) & 15,
                },
                Vpminub {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 5) & 15,
                },
                Vpmaxub {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 7) & 15,
                },
                Vpcmpeqd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 9) & 15,
                },
                Vpcmpgtd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 11) & 15,
                },
                Vdivps {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 1) & 15,
                },
                Vaddpd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 2) & 15,
                },
                Vsubpd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 4) & 15,
                },
                Vmulpd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 6) & 15,
                },
                Vdivpd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 8) & 15,
                },
                Vminps {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 2) & 15,
                },
                Vmaxps {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 4) & 15,
                },
                Vminpd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 6) & 15,
                },
                Vmaxpd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 8) & 15,
                },
                Vcmpps {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 8) & 15,
                    predicate: 0,
                },
                Vcmpps {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 8) & 15,
                    predicate: 1,
                },
                Vcmpps {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 8) & 15,
                    predicate: 2,
                },
                Vcmppd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 8) & 15,
                    predicate: 0,
                },
                Vcmppd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 8) & 15,
                    predicate: 1,
                },
                Vcmppd {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 8) & 15,
                    predicate: 2,
                },
                Vsqrtps {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                Vsqrtpd {
                    destination_xmm: r0,
                    source_xmm: (r1 + 3) & 15,
                },
                Vcvtdq2ps {
                    destination_xmm: r0,
                    source_xmm: r1,
                },
                Vcvttps2dq {
                    destination_xmm: r0,
                    source_xmm: (r1 + 5) & 15,
                },
                Vpalignr {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: (r0 + 8) & 15,
                    count: (r0 + r1) & 15,
                },
            ] {
                let mut bytes = Vec::new();
                instruction.encode(&mut bytes).unwrap();
                bytes.push(0xcc);
                assert_eq!(
                    Instruction::decode(&bytes),
                    Some((instruction, &[0xcc][..])),
                    "{instruction:?}"
                );
            }
        }
    }
    assert_eq!(
        encode_check(Vcvtdq2ps {
            destination_xmm: 0,
            source_xmm: 0,
        }),
        [0xc5, 0xf8, 0x5b, 0xc0]
    );
    assert_eq!(
        encode_check(Vcvttps2dq {
            destination_xmm: 1,
            source_xmm: 0,
        }),
        [0xc5, 0xfa, 0x5b, 0xc8]
    );
    assert_eq!(
        encode_check(Vcvtdq2ps {
            destination_xmm: 8,
            source_xmm: 9,
        }),
        [0xc4, 0x41, 0x78, 0x5b, 0xc1]
    );
    assert_eq!(
        encode_check(Vcvttps2dq {
            destination_xmm: 8,
            source_xmm: 9,
        }),
        [0xc4, 0x41, 0x7a, 0x5b, 0xc1]
    );
    assert_eq!(
        encode_check(Vpalignr {
            destination_xmm: 0,
            left_xmm: 0,
            right_xmm: 1,
            count: 4,
        }),
        [0xc4, 0xe3, 0x79, 0x0f, 0xc1, 0x04]
    );
}

#[test]
fn u32x4_shift_and_or_instructions_round_trip() {
    assert_eq!(
        encode_check(BitwiseOrPacked {
            destination_xmm: 0,
            source_xmm: 1,
        }),
        [0x66, 0x0f, 0xeb, 0xc1]
    );
    assert_eq!(
        encode_check(ShiftLeftDoublewords { xmm: 0, count: 0 }),
        [0x66, 0x0f, 0x72, 0xf0, 0x00]
    );
    assert_eq!(
        encode_check(ShiftLeftDoublewords { xmm: 0, count: 31 }),
        [0x66, 0x0f, 0x72, 0xf0, 0x1f]
    );
    assert_eq!(
        encode_check(ShiftRightLogicalDoublewords { xmm: 0, count: 0 }),
        [0x66, 0x0f, 0x72, 0xd0, 0x00]
    );
    assert_eq!(
        encode_check(ShiftRightLogicalDoublewords { xmm: 0, count: 31 }),
        [0x66, 0x0f, 0x72, 0xd0, 0x1f]
    );
    assert_eq!(
        encode_check(Vpor {
            destination_xmm: 0,
            left_xmm: 1,
            right_xmm: 2,
        }),
        [0xc5, 0xf1, 0xeb, 0xc2]
    );
    assert_eq!(
        encode_check(VpslldImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 0,
        }),
        [0xc5, 0xf9, 0x72, 0xf1, 0x00]
    );
    assert_eq!(
        encode_check(VpslldImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 31,
        }),
        [0xc5, 0xf9, 0x72, 0xf1, 0x1f]
    );
    assert_eq!(
        encode_check(VpsrldImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 0,
        }),
        [0xc5, 0xf9, 0x72, 0xd1, 0x00]
    );
    assert_eq!(
        encode_check(VpsrldImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 31,
        }),
        [0xc5, 0xf9, 0x72, 0xd1, 0x1f]
    );
    assert_eq!(
        encode_check(ShiftRightLogicalWords { xmm: 0, count: 15 }),
        [0x66, 0x0f, 0x71, 0xd0, 0x0f]
    );
    assert_eq!(
        encode_check(ShiftLeftQuadwords { xmm: 0, count: 40 }),
        [0x66, 0x0f, 0x73, 0xf0, 0x28]
    );
    assert_eq!(
        encode_check(ShiftRightLogicalQuadwords { xmm: 0, count: 63 }),
        [0x66, 0x0f, 0x73, 0xd0, 0x3f]
    );
    assert_eq!(
        encode_check(VpsrlwImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 15,
        }),
        [0xc5, 0xf9, 0x71, 0xd1, 0x0f]
    );
    assert_eq!(
        encode_check(VpsllqImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 40,
        }),
        [0xc5, 0xf9, 0x73, 0xf1, 0x28]
    );
    assert_eq!(
        encode_check(VpsrlqImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 63,
        }),
        [0xc5, 0xf9, 0x73, 0xd1, 0x3f]
    );
    for invalid in [
        ShiftLeftDoublewords { xmm: 0, count: 32 },
        ShiftRightArithmeticDoublewords { xmm: 0, count: 32 },
        MoveQuadFromGpr {
            destination_xmm: 16,
            source_gpr: 0,
        },
        ShiftLeftWordsUniform {
            destination_xmm: 1,
            count_xmm: 16,
        },
        ShiftRightLogicalDoublewords { xmm: 0, count: 32 },
        ShiftRightLogicalWords { xmm: 0, count: 16 },
        ShiftLeftQuadwords { xmm: 0, count: 64 },
        ShiftRightLogicalQuadwords { xmm: 0, count: 64 },
        VpslldImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 32,
        },
        VpsrldImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 32,
        },
        VpsrlwImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 16,
        },
        VpsllqImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 64,
        },
        VpsrlqImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 64,
        },
    ] {
        let mut out = Vec::new();
        assert!(invalid.encode(&mut out).is_none(), "{invalid:?}");
        assert!(out.is_empty());
    }
    assert_eq!(
        encode_check(AddDoublewords {
            destination_xmm: 0,
            source_xmm: 1,
        }),
        [0x66, 0x0f, 0xfe, 0xc1]
    );
    assert_eq!(
        encode_check(Vpaddd {
            destination_xmm: 0,
            left_xmm: 1,
            right_xmm: 2,
        }),
        [0xc5, 0xf1, 0xfe, 0xc2]
    );
    for r0 in 0..16u8 {
        for r1 in [0u8, 1, 7, 8, 15] {
            for count in [0u8, 7, 18, 31] {
                for instruction in [
                    AddDoublewords {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    BitwiseOrPacked {
                        destination_xmm: r0,
                        source_xmm: r1,
                    },
                    ShiftLeftDoublewords { xmm: r0, count },
                    ShiftRightArithmeticDoublewords { xmm: r0, count },
                    ShiftRightLogicalDoublewords { xmm: r0, count },
                    Vpaddd {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 3) & 15,
                    },
                    Vpor {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: (r0 + 3) & 15,
                    },
                    VpslldImm {
                        destination_xmm: r0,
                        source_xmm: r1,
                        count,
                    },
                    VpsrldImm {
                        destination_xmm: r0,
                        source_xmm: r1,
                        count,
                    },
                ] {
                    let mut bytes = Vec::new();
                    instruction.encode(&mut bytes).unwrap();
                    bytes.push(0xcc);
                    assert_eq!(
                        Instruction::decode(&bytes),
                        Some((instruction, &[0xcc][..])),
                        "{instruction:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn vex256_and_vzeroupper_round_trip() {
    use Instruction::*;
    assert_eq!(encode_check(Vzeroupper), [0xc5, 0xf8, 0x77]);
    assert_eq!(
        encode_check(VaddpsYmm {
            destination_ymm: 0,
            left_ymm: 1,
            right_ymm: 2,
        }),
        [0xc5, 0xf4, 0x58, 0xc2]
    );
    assert_eq!(
        encode_check(Vfmadd231psYmm {
            destination_ymm: 0,
            a_ymm: 1,
            b_ymm: 2,
        }),
        [0xc4, 0xe2, 0x75, 0xb8, 0xc2]
    );
    assert_eq!(
        encode_check(Vextractf128Hi {
            destination_xmm: 1,
            source_ymm: 0,
        }),
        [0xc4, 0xe3, 0x7d, 0x19, 0xc1, 0x01]
    );
    assert_eq!(
        encode_check(Vinserti128Hi {
            destination_ymm: 0,
            low_ymm: 1,
            high_xmm: 2,
        }),
        [0xc4, 0xe3, 0x75, 0x38, 0xc2, 0x01]
    );
    assert_eq!(
        encode_check(VbroadcastssYmm {
            destination_ymm: 0,
            source_xmm: 1,
        }),
        [0xc4, 0xe2, 0x7d, 0x18, 0xc1]
    );
    assert_eq!(
        encode_check(Vhaddps {
            destination_xmm: 0,
            left_xmm: 0,
            right_xmm: 0,
        }),
        [0xc5, 0xfb, 0x7c, 0xc0]
    );
    for r0 in [0u8, 1, 7, 8, 12, 15] {
        for r1 in [0u8, 4, 5, 7, 8, 12, 13, 15] {
            let r2 = (r0 + 5) & 15;
            for instruction in [
                VmovapsYmmReg {
                    destination_ymm: r0,
                    source_ymm: r1,
                },
                VbroadcastssYmm {
                    destination_ymm: r0,
                    source_xmm: r1,
                },
                VaddpsYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VsubpsYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VmulpsYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                Vfmadd231psYmm {
                    destination_ymm: r0,
                    a_ymm: r1,
                    b_ymm: r2,
                },
                Vextractf128Hi {
                    destination_xmm: r0,
                    source_ymm: r1,
                },
                Vinserti128Hi {
                    destination_ymm: r0,
                    low_ymm: r1,
                    high_xmm: r2,
                },
                Vhaddps {
                    destination_xmm: r0,
                    left_xmm: r1,
                    right_xmm: r2,
                },
            ] {
                let mut bytes = Vec::new();
                instruction.encode(&mut bytes).unwrap();
                bytes.push(0xcc);
                assert_eq!(
                    Instruction::decode(&bytes),
                    Some((instruction, &[0xcc][..])),
                    "{instruction:?}"
                );
            }
            for disp in [0i32, 32, -128, 127, 128, 1024, -4096] {
                for instruction in [
                    VmovupsYmmLoad {
                        destination_ymm: r0,
                        base: r1,
                        disp,
                    },
                    VmovupsYmmStore {
                        base: r1,
                        disp,
                        source_ymm: r0,
                    },
                ] {
                    let mut bytes = Vec::new();
                    instruction.encode(&mut bytes).unwrap();
                    assert!(
                        (4..=10).contains(&bytes.len()),
                        "len {} for {instruction:?}",
                        bytes.len()
                    );
                    bytes.push(0xcc);
                    assert_eq!(
                        Instruction::decode(&bytes),
                        Some((instruction, &[0xcc][..])),
                        "{instruction:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn byte_unpack_byte_shifts_word_extract_insert_and_movabs_round_trip() {
    for r0 in [0_u8, 7, 8, 15] {
        for r1 in [0_u8, 5, 11, 14] {
            for r2 in [0_u8, 4, 12, 15] {
                for instruction in [
                    Vpunpcklbw {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: r2,
                    },
                    Vpunpckhbw {
                        destination_xmm: r0,
                        left_xmm: r1,
                        right_xmm: r2,
                    },
                    VpslldqImm {
                        destination_xmm: r0,
                        source_xmm: r1,
                        count: 5,
                    },
                    VpsrldqImm {
                        destination_xmm: r0,
                        source_xmm: r1,
                        count: 11,
                    },
                    Vpshufd {
                        destination_xmm: r0,
                        source_xmm: r1,
                        control: 0x1b,
                    },
                    Vpextrw {
                        destination_gpr: r0,
                        source_xmm: r1,
                        lane: 6,
                    },
                    Vpinsrw {
                        destination_xmm: r0,
                        source_xmm: r1,
                        source_gpr: r2,
                        lane: 7,
                    },
                    MovabsGprImm64 {
                        destination_gpr: r0,
                        immediate: 0x0e0b_0805_020f_0c09,
                    },
                ] {
                    let mut bytes = Vec::new();
                    instruction.encode(&mut bytes).unwrap();
                    bytes.push(0xcc);
                    assert_eq!(
                        Instruction::decode(&bytes),
                        Some((instruction, &[0xcc][..])),
                        "{instruction:?}"
                    );
                }
            }
        }
    }
    for invalid in [
        VpslldqImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 16,
        },
        VpsrldqImm {
            destination_xmm: 0,
            source_xmm: 1,
            count: 16,
        },
        Vpextrw {
            destination_gpr: 0,
            source_xmm: 1,
            lane: 8,
        },
        Vpinsrw {
            destination_xmm: 0,
            source_xmm: 1,
            source_gpr: 2,
            lane: 8,
        },
        MovabsGprImm64 {
            destination_gpr: 16,
            immediate: 0,
        },
    ] {
        let mut bytes = Vec::new();
        assert_eq!(invalid.encode(&mut bytes), None);
        assert!(bytes.is_empty());
    }
}

#[test]
fn avx2_int256_instructions_round_trip() {
    for r0 in [0_u8, 3, 7, 8, 12, 15] {
        for r1 in [0_u8, 5, 7, 8, 11, 15] {
            let r2 = (r0 + r1 + 3) & 15;
            for instruction in [
                VpaddwYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpsubwYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpmaddwdYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpadddYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpsubdYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpmulldYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpackssdwYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpackuswbYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpermqYmm {
                    destination_ymm: r0,
                    source_ymm: r1,
                    imm: 0xd8,
                },
                VpsrawImmYmm {
                    destination_ymm: r0,
                    source_ymm: r1,
                    count: (r0 + r1) & 15,
                },
                VpsradImmYmm {
                    destination_ymm: r0,
                    source_ymm: r1,
                    count: (r0 + r1 + 16) & 31,
                },
                VpsrldImmYmm {
                    destination_ymm: r0,
                    source_ymm: r1,
                    count: (r0 + r1 + 7) & 31,
                },
                VpminsdYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpmaxsdYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpermdYmm {
                    destination_ymm: r0,
                    indices_ymm: r1,
                    values_ymm: r2,
                },
                VpminswYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpmaxswYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpcmpgtwYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpmovzxbwYmm {
                    destination_ymm: r0,
                    source_xmm: r1,
                },
                VpmovsxwdYmm {
                    destination_ymm: r0,
                    source_xmm: r1,
                },
                VpaddbYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpsubbYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpaddusbYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpsubusbYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpaddswYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpsubswYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpxorYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpandYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VporYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpminubYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpshufbYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpmaxubYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpcmpeqbYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpunpcklwdYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpunpckhwdYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpunpckldqYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpunpckhdqYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpunpcklqdqYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpunpckhqdqYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpunpcklbwYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpunpckhbwYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpsrlwImmYmm {
                    destination_ymm: r0,
                    source_ymm: r1,
                    count: 8,
                },
                VpsllwImmYmm {
                    destination_ymm: r0,
                    source_ymm: r1,
                    count: 15,
                },
                VpmullwYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpmulhwYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpalignrYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                    count: 5,
                },
                Vperm2i128Ymm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                    imm: 0x31,
                },
                VpmulhrswYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpcmpeqwYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpblenddYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                    imm: 0xf0,
                },
                VminpsYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VmaxpsYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VcmppsYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                    predicate: 2,
                },
                VpandnYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpcmpeqdYmm {
                    destination_ymm: r0,
                    left_ymm: r1,
                    right_ymm: r2,
                },
                VpslldImmYmm {
                    destination_ymm: r0,
                    source_ymm: r1,
                    count: 28,
                },
                Vcvtdq2psYmm {
                    destination_ymm: r0,
                    source_ymm: r1,
                },
                Vcvttps2dqYmm {
                    destination_ymm: r0,
                    source_ymm: r1,
                },
            ] {
                let mut bytes = Vec::new();
                instruction.encode(&mut bytes).unwrap();
                bytes.push(0xcc);
                assert_eq!(
                    Instruction::decode(&bytes),
                    Some((instruction, &[0xcc][..])),
                    "{instruction:?}"
                );
            }
        }
    }
    // Spot-check canonical Intel encodings for 256-bit YMM forms.
    assert_eq!(
        encode_check(VpdpbusdYmm {
            accumulator_ymm: 0,
            unsigned_bytes_ymm: 1,
            signed_bytes_ymm: 2,
        }),
        [0xc4, 0xe2, 0x75, 0x50, 0xc2]
    );
    assert_eq!(
        encode_check(VpdpbusdYmm {
            accumulator_ymm: 9,
            unsigned_bytes_ymm: 10,
            signed_bytes_ymm: 11,
        }),
        [0xc4, 0x42, 0x2d, 0x50, 0xcb]
    );
    assert_eq!(
        encode_check(VpaddwYmm {
            destination_ymm: 0,
            left_ymm: 1,
            right_ymm: 2,
        }),
        [0xc5, 0xf5, 0xfd, 0xc2]
    );
    assert_eq!(
        encode_check(VpmulldYmm {
            destination_ymm: 0,
            left_ymm: 1,
            right_ymm: 2,
        }),
        [0xc4, 0xe2, 0x75, 0x40, 0xc2]
    );
    assert_eq!(
        encode_check(VpermqYmm {
            destination_ymm: 0,
            source_ymm: 0,
            imm: 0xd8,
        }),
        [0xc4, 0xe3, 0xfd, 0x00, 0xc0, 0xd8]
    );
    assert_eq!(
        encode_check(VpmovzxbwYmm {
            destination_ymm: 0,
            source_xmm: 1,
        }),
        [0xc4, 0xe2, 0x7d, 0x30, 0xc1]
    );
    assert_eq!(
        encode_check(VpmovsxwdYmm {
            destination_ymm: 0,
            source_xmm: 1,
        }),
        [0xc4, 0xe2, 0x7d, 0x23, 0xc1]
    );
    assert_eq!(
        encode_check(VpmovzxbdYmm {
            destination_ymm: 0,
            source_xmm: 1,
        }),
        [0xc4, 0xe2, 0x7d, 0x31, 0xc1]
    );
    // vpunpcklbw ymm0, ymm1, ymm2 / vpunpckhbw ymm0, ymm1, ymm2 / vpsrlw ymm0, ymm1, 8.
    assert_eq!(
        encode_check(VpunpcklbwYmm {
            destination_ymm: 0,
            left_ymm: 1,
            right_ymm: 2,
        }),
        [0xc5, 0xf5, 0x60, 0xc2]
    );
    assert_eq!(
        encode_check(VpunpckhbwYmm {
            destination_ymm: 0,
            left_ymm: 1,
            right_ymm: 2,
        }),
        [0xc5, 0xf5, 0x68, 0xc2]
    );
    assert_eq!(
        encode_check(VpsrlwImmYmm {
            destination_ymm: 0,
            source_ymm: 1,
            count: 8,
        }),
        [0xc5, 0xfd, 0x71, 0xd1, 0x08]
    );
    // vpblendd ymm0, ymm1, ymm2, 0xf0.
    assert_eq!(
        encode_check(VpblenddYmm {
            destination_ymm: 0,
            left_ymm: 1,
            right_ymm: 2,
            imm: 0xf0,
        }),
        [0xc4, 0xe3, 0x75, 0x02, 0xc2, 0xf0]
    );
    // vpbroadcast{b,w,d,q} ymm, xmm.
    assert_eq!(
        encode_check(VpbroadcastbYmmXmm {
            destination_ymm: 0,
            source_xmm: 0,
        }),
        [0xc4, 0xe2, 0x7d, 0x78, 0xc0]
    );
    assert_eq!(
        encode_check(VpbroadcastwYmmXmm {
            destination_ymm: 3,
            source_xmm: 3,
        }),
        [0xc4, 0xe2, 0x7d, 0x79, 0xdb]
    );
    assert_eq!(
        encode_check(VpbroadcastdYmmXmm {
            destination_ymm: 10,
            source_xmm: 10,
        }),
        [0xc4, 0x42, 0x7d, 0x58, 0xd2]
    );
    assert_eq!(
        encode_check(VpbroadcastqYmmXmm {
            destination_ymm: 15,
            source_xmm: 15,
        }),
        [0xc4, 0x42, 0x7d, 0x59, 0xff]
    );
    // vpbroadcastq ymm0, [rdi+8] / vbroadcasti128 ymm0, [rdi+0x20].
    assert_eq!(
        encode_check(VpbroadcastqYmmLoad {
            destination_ymm: 0,
            base: 7,
            disp: 8,
        }),
        [0xc4, 0xe2, 0x7d, 0x59, 0x47, 0x08]
    );
    assert_eq!(
        encode_check(Vbroadcasti128Load {
            destination_ymm: 0,
            base: 7,
            disp: 0x20,
        }),
        [0xc4, 0xe2, 0x7d, 0x5a, 0x47, 0x20]
    );
    for instruction in [
        VpbroadcastqYmmLoad {
            destination_ymm: 9,
            base: 12,
            disp: 0,
        },
        Vbroadcasti128Load {
            destination_ymm: 3,
            base: 13,
            disp: -200,
        },
    ] {
        let mut bytes = Vec::new();
        instruction.encode(&mut bytes).unwrap();
        bytes.push(0xcc);
        assert_eq!(
            Instruction::decode(&bytes),
            Some((instruction, &[0xcc][..])),
            "{instruction:?}"
        );
    }
    for invalid in [
        VpsrawImmYmm {
            destination_ymm: 0,
            source_ymm: 1,
            count: 16,
        },
        VpsradImmYmm {
            destination_ymm: 0,
            source_ymm: 1,
            count: 32,
        },
        VpaddwYmm {
            destination_ymm: 32,
            left_ymm: 0,
            right_ymm: 1,
        },
    ] {
        let mut bytes = Vec::new();
        assert_eq!(invalid.encode(&mut bytes), None);
        assert!(bytes.is_empty());
    }
}

fn encode_check(instruction: Instruction) -> Vec<u8> {
    let mut bytes = Vec::new();
    instruction.encode(&mut bytes).unwrap();
    assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
    bytes
}

#[test]
fn vex_encodes_f16c_and_mixed_dot_operands() {
    for (instruction, expected) in [
        (
            Vcvtph2ps {
                destination_xmm: 9,
                source_xmm: 10,
            },
            &[0xc4, 0x42, 0x79, 0x13, 0xca][..],
        ),
        (
            Vcvtps2ph {
                destination_xmm: 10,
                source_xmm: 9,
            },
            &[0xc4, 0x43, 0x79, 0x1d, 0xca, 0x00],
        ),
        (
            Vpmaddubsw {
                destination_xmm: 9,
                left_xmm: 8,
                right_xmm: 10,
            },
            &[0xc4, 0x42, 0x39, 0x04, 0xca],
        ),
    ] {
        let mut bytes = Vec::new();
        instruction.encode(&mut bytes).unwrap();
        assert_eq!(bytes, expected);
        assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
        for length in 0..bytes.len() {
            assert!(Instruction::decode(&bytes[..length]).is_none());
        }
    }
}

#[test]
fn avx2_gather_round_trips_vsib_operands() {
    for (instruction, expected) in [
        (
            VpgatherddYmm {
                destination_ymm: 9,
                base_gpr: 13,
                indices_ymm: 12,
                mask_ymm: 10,
            },
            &[0xc4, 0x02, 0x2d, 0x90, 0x4c, 0xa5, 0x00][..],
        ),
        (
            VgatherdpsYmm {
                destination_ymm: 1,
                base_gpr: 4,
                indices_ymm: 4,
                mask_ymm: 3,
            },
            &[0xc4, 0xe2, 0x65, 0x92, 0x0c, 0xa4][..],
        ),
    ] {
        let mut encoded = Vec::new();
        instruction.encode(&mut encoded).unwrap();
        assert_eq!(encoded, expected);
        assert_eq!(Instruction::decode(expected), Some((instruction, &[][..])));
        for length in 0..expected.len() {
            assert!(Instruction::decode(&expected[..length]).is_none());
        }
    }
    assert!(
        VpgatherddYmm {
            destination_ymm: 9,
            base_gpr: 13,
            indices_ymm: 12,
            mask_ymm: 9,
        }
        .encode_fixed()
        .is_none()
    );
}

#[test]
fn evex_ymm_byte_dot_round_trips_only_unmasked_register_forms() {
    // GNU as and objdump, Intel syntax with an explicit EVEX prefix.
    for (accumulator_ymm, unsigned_bytes_ymm, signed_bytes_ymm, expected) in [
        (1, 2, 3, [0x62, 0xf2, 0x6d, 0x28, 0x50, 0xcb]),
        (12, 2, 3, [0x62, 0x72, 0x6d, 0x28, 0x50, 0xe3]),
        (1, 13, 3, [0x62, 0xf2, 0x15, 0x28, 0x50, 0xcb]),
        (1, 2, 14, [0x62, 0xd2, 0x6d, 0x28, 0x50, 0xce]),
        (8, 9, 15, [0x62, 0x52, 0x35, 0x28, 0x50, 0xc7]),
        (24, 25, 31, [0x62, 0x02, 0x35, 0x20, 0x50, 0xc7]),
    ] {
        assert_eq!(
            encode_check(EvexVpdpbusdYmm {
                accumulator_ymm,
                unsigned_bytes_ymm,
                signed_bytes_ymm
            }),
            expected
        );
    }

    let canonical = [0x62, 0xf2, 0x6d, 0x28, 0x50, 0xcb];
    for (byte_index, changed_bits) in [
        (1, 0x01),
        (2, 0x01),
        (2, 0x80),
        (3, 0x01),
        (3, 0x10),
        (3, 0x20),
        (3, 0x40),
        (3, 0x80),
        (4, 0x01),
        (5, 0x40),
    ] {
        let mut unsupported = canonical;
        unsupported[byte_index] ^= changed_bits;
        assert_eq!(
            Instruction::decode(&unsupported),
            None,
            "{unsupported:02x?}"
        );
    }
    for length in 0..canonical.len() {
        assert_eq!(Instruction::decode(&canonical[..length]), None);
    }
}

#[test]
fn evex_integer_forms_preserve_register_extensions_and_reject_bad_prefixes() {
    let round_trip = |instruction: Instruction| {
        let mut bytes = Vec::new();
        instruction.encode(&mut bytes).unwrap();
        assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
        for end in 0..bytes.len() {
            assert_eq!(Instruction::decode(&bytes[..end]), None);
        }
        for flag in [1, 0x10, 0x80] {
            let mut invalid = bytes.clone();
            invalid[3] |= flag;
            assert_eq!(Instruction::decode(&invalid), None);
        }
    };
    for register in 0..32 {
        for &operation in ZmmBinary::ALL {
            round_trip(BinaryZmm {
                operation,
                destination_zmm: register,
                left_zmm: register ^ 16,
                right_zmm: register ^ 7,
            });
        }
        for &operation in ZmmUnary::ALL {
            round_trip(UnaryZmm {
                operation,
                destination_zmm: register,
                source: register ^ 24,
            });
        }
        for &operation in ZmmShift::ALL {
            round_trip(ShiftZmm {
                operation,
                destination_zmm: register,
                source_zmm: register ^ 24,
                count: 15,
            });
        }
        round_trip(InsertI64x4 {
            destination_zmm: register,
            low_zmm: 13,
            high_ymm: 9,
        });
        round_trip(ExtractI64x4 {
            destination_ymm: 8,
            source_zmm: register,
            high: true,
        });
        for lane in [ZmmLane::Byte, ZmmLane::Word, ZmmLane::Dword, ZmmLane::Qword] {
            round_trip(BroadcastGprZmm {
                lane,
                destination_zmm: register,
                source_gpr: register & 15,
            });
            for displacement in [0, -64, 31, i32::MAX] {
                let base = register & 15;
                round_trip(LoadIntegerZmm {
                    lane,
                    destination_zmm: register,
                    base,
                    displacement,
                });
                round_trip(StoreIntegerZmm {
                    lane,
                    source_zmm: register,
                    base,
                    displacement,
                });
            }
        }
    }
    assert!(
        BinaryZmm {
            operation: ZmmBinary::AddWord,
            destination_zmm: 32,
            left_zmm: 2,
            right_zmm: 3
        }
        .encode_fixed()
        .is_none()
    );
}

#[test]
fn evex_integer_opcodes_pin_high_register_forms() {
    assert_eq!(
        encode_check(LoadIntegerZmm {
            lane: ZmmLane::Qword,
            destination_zmm: 31,
            base: 4,
            displacement: 128
        }),
        [0x62, 0x61, 0xfe, 0x48, 0x6f, 0x7c, 0x24, 2]
    );
    assert_eq!(
        encode_check(VmovupsYmmStore {
            source_ymm: 16,
            base: 4,
            disp: -64
        }),
        [0x62, 0xe1, 0x7e, 0x28, 0x7f, 0x44, 0x24, 0xfe]
    );
    assert_eq!(encode_check(Vzeroupper), [0xc5, 0xf8, 0x77]);
    // VZEROALL also clears the low halves and is not a cleanup substitute.
    assert!(Instruction::decode(&[0xc5, 0xfc, 0x77]).is_none());
    for register in 0..32 {
        for other in 0..32 {
            let left = (register + other) & 31;
            for instruction in [
                VpaddwYmm {
                    destination_ymm: register,
                    left_ymm: left,
                    right_ymm: other,
                },
                Vaddps {
                    destination_xmm: register,
                    left_xmm: left,
                    right_xmm: other,
                },
                BinaryZmm {
                    operation: ZmmBinary::AddWord,
                    destination_zmm: register,
                    left_zmm: left,
                    right_zmm: other,
                },
            ] {
                let bytes = encode_check(instruction);
                assert_eq!(
                    bytes[0] == 0x62,
                    matches!(instruction, BinaryZmm { .. }) || (register | left | other) >= 16
                );
            }
        }
    }
    for register in 16..32 {
        for base in [4, 5, 12, 13] {
            for disp in [-2048, 0, 64, 4096] {
                for instruction in [
                    VmovdquLoad {
                        destination_xmm: register,
                        base,
                        disp,
                    },
                    VmovdquStore {
                        source_xmm: register,
                        base,
                        disp,
                    },
                    VmovupsYmmLoad {
                        destination_ymm: register,
                        base,
                        disp,
                    },
                    VmovupsYmmStore {
                        source_ymm: register,
                        base,
                        disp,
                    },
                    LoadIntegerZmm {
                        lane: ZmmLane::Qword,
                        destination_zmm: register,
                        base,
                        displacement: disp,
                    },
                    StoreIntegerZmm {
                        lane: ZmmLane::Qword,
                        source_zmm: register,
                        base,
                        displacement: disp,
                    },
                    VmovupsLoadZmm {
                        destination_zmm: register,
                        base,
                        displacement: disp,
                    },
                    VmovupsStoreZmm {
                        source_zmm: register,
                        base,
                        displacement: disp,
                    },
                ] {
                    assert_eq!(encode_check(instruction)[0], 0x62);
                }
            }
        }
    }
    for (instruction, expected) in [
        (
            BinaryZmm {
                operation: ZmmBinary::AverageUnsignedByte,
                destination_zmm: 16,
                left_zmm: 16,
                right_zmm: 17,
            },
            &[0x62, 0xa1, 0x7d, 0x40, 0xe0, 0xc1][..],
        ),
        (
            BinaryZmm {
                operation: ZmmBinary::AndNot,
                destination_zmm: 16,
                left_zmm: 16,
                right_zmm: 17,
            },
            &[0x62, 0xa1, 0xfd, 0x40, 0xdf, 0xc1][..],
        ),
        (
            BinaryZmm {
                operation: ZmmBinary::AddSignedWordSaturating,
                destination_zmm: 16,
                left_zmm: 16,
                right_zmm: 17,
            },
            &[0x62, 0xa1, 0x7d, 0x40, 0xed, 0xc1][..],
        ),
        (
            BroadcastGprZmm {
                lane: ZmmLane::Word,
                destination_zmm: 16,
                source_gpr: 10,
            },
            &[0x62, 0xc2, 0x7d, 0x48, 0x7b, 0xc2],
        ),
        (
            LoadIntegerZmm {
                lane: ZmmLane::Word,
                destination_zmm: 16,
                base: 6,
                displacement: 0,
            },
            &[0x62, 0xe1, 0xff, 0x48, 0x6f, 0x06],
        ),
        (
            ShiftZmm {
                operation: ZmmShift::RightArithmeticDword,
                destination_zmm: 16,
                source_zmm: 16,
                count: 16,
            },
            &[0x62, 0xb1, 0x7d, 0x40, 0x72, 0xe0, 0x10],
        ),
    ] {
        assert_eq!(encode_check(instruction), expected);
    }
}

#[test]
fn evex_zmm_forms_match_gnu_objdump() {
    for (instruction, expected) in [
        (
            Vfmadd231psZmm {
                accumulator_zmm: 10,
                left_zmm: 1,
                right_zmm: 2,
            },
            &[0x62, 0x72, 0x75, 0x48, 0xb8, 0xd2][..],
        ),
        (
            VpdpbusdZmm {
                accumulator_zmm: 3,
                unsigned_bytes_zmm: 11,
                signed_bytes_zmm: 4,
            },
            &[0x62, 0xf2, 0x25, 0x48, 0x50, 0xdc],
        ),
        (
            VaddpsZmm {
                destination_zmm: 5,
                left_zmm: 6,
                right_zmm: 12,
            },
            &[0x62, 0xd1, 0x4c, 0x48, 0x58, 0xec],
        ),
        (
            VmulpsZmm {
                destination_zmm: 13,
                left_zmm: 14,
                right_zmm: 0,
            },
            &[0x62, 0x71, 0x0c, 0x48, 0x59, 0xe8],
        ),
        (
            Vfmadd231psZmm {
                accumulator_zmm: 24,
                left_zmm: 25,
                right_zmm: 31,
            },
            &[0x62, 0x02, 0x35, 0x40, 0xb8, 0xc7],
        ),
        (
            VpdpbusdZmm {
                accumulator_zmm: 24,
                unsigned_bytes_zmm: 25,
                signed_bytes_zmm: 31,
            },
            &[0x62, 0x02, 0x35, 0x40, 0x50, 0xc7],
        ),
        (
            VmovupsZmm {
                destination_zmm: 16,
                source_zmm: 31,
            },
            &[0x62, 0x81, 0x7c, 0x48, 0x10, 0xc7],
        ),
        (
            VmovupsLoadZmm {
                destination_zmm: 16,
                base: 12,
                displacement: -64,
            },
            &[0x62, 0xc1, 0x7c, 0x48, 0x10, 0x44, 0x24, 0xff],
        ),
        (
            VmovupsLoadZmm {
                destination_zmm: 1,
                base: 0,
                displacement: 0,
            },
            &[0x62, 0xf1, 0x7c, 0x48, 0x10, 0x08],
        ),
        (
            VmovupsStoreZmm {
                source_zmm: 2,
                base: 5,
                displacement: 0,
            },
            &[0x62, 0xf1, 0x7c, 0x48, 0x11, 0x55, 0x00],
        ),
        (
            Vfmadd231psZmm {
                accumulator_zmm: 8,
                left_zmm: 9,
                right_zmm: 15,
            },
            &[0x62, 0x52, 0x35, 0x48, 0xb8, 0xc7][..],
        ),
        (
            VpdpbusdZmm {
                accumulator_zmm: 8,
                unsigned_bytes_zmm: 9,
                signed_bytes_zmm: 15,
            },
            &[0x62, 0x52, 0x35, 0x48, 0x50, 0xc7],
        ),
        (
            VaddpsZmm {
                destination_zmm: 8,
                left_zmm: 9,
                right_zmm: 15,
            },
            &[0x62, 0x51, 0x34, 0x48, 0x58, 0xc7],
        ),
        (
            VmulpsZmm {
                destination_zmm: 8,
                left_zmm: 9,
                right_zmm: 15,
            },
            &[0x62, 0x51, 0x34, 0x48, 0x59, 0xc7],
        ),
        (
            VmovupsLoadZmm {
                destination_zmm: 8,
                base: 12,
                displacement: 0,
            },
            &[0x62, 0x51, 0x7c, 0x48, 0x10, 0x04, 0x24],
        ),
        (
            VmovupsStoreZmm {
                source_zmm: 15,
                base: 13,
                displacement: 0,
            },
            &[0x62, 0x51, 0x7c, 0x48, 0x11, 0x7d, 0],
        ),
    ] {
        assert_eq!(encode_check(instruction), expected);
    }
}

#[test]
fn wave2_sse_and_avx2_instructions_round_trip() {
    use Instruction::*;
    for instruction in [
        AddFloat32 {
            destination_xmm: 2,
            source_xmm: 5,
        },
        AddFloat32 {
            destination_xmm: 9,
            source_xmm: 14,
        },
        SubFloat32 {
            destination_xmm: 3,
            source_xmm: 11,
        },
        MulFloat32 {
            destination_xmm: 12,
            source_xmm: 4,
        },
        SadUnsignedBytes {
            destination_xmm: 4,
            source_xmm: 8,
        },
        AbsDoublewordsSigned {
            destination_xmm: 6,
            source_xmm: 10,
        },
        SignExtendWordsToDoublewords {
            destination_xmm: 5,
            source_xmm: 12,
        },
        ZeroExtendBytesToWords {
            destination_xmm: 7,
            source_xmm: 9,
        },
        ZeroExtendBytesToDoublewords {
            destination_xmm: 11,
            source_xmm: 3,
        },
        MoveDwordToGpr {
            destination_gpr: 0,
            source_xmm: 0,
        },
        MoveDwordToGpr {
            destination_gpr: 11,
            source_xmm: 9,
        },
        VpsadbwYmm {
            destination_ymm: 4,
            left_ymm: 5,
            right_ymm: 10,
        },
        VpabswYmm {
            destination_ymm: 3,
            source_ymm: 11,
        },
        VpabsdYmm {
            destination_ymm: 9,
            source_ymm: 14,
        },
        VpminuwYmm {
            destination_ymm: 2,
            left_ymm: 3,
            right_ymm: 4,
        },
        VpmaxuwYmm {
            destination_ymm: 8,
            left_ymm: 9,
            right_ymm: 10,
        },
        VpminudYmm {
            destination_ymm: 5,
            left_ymm: 6,
            right_ymm: 7,
        },
        VpmaxudYmm {
            destination_ymm: 12,
            left_ymm: 13,
            right_ymm: 14,
        },
    ] {
        let _ = encode_check(instruction);
    }
}

#[test]
fn wide_moves_round_trip_stack_and_frame_displacements() {
    for base in [4, 5, 12, 13] {
        for displacement in [
            i32::MIN,
            -8256,
            -8192,
            -8191,
            -129,
            -128,
            -64,
            -1,
            0,
            1,
            63,
            64,
            127,
            128,
            8128,
            8129,
            8192,
            i32::MAX,
        ] {
            let compressed = displacement % 64 == 0 && i8::try_from(displacement / 64).is_ok();
            for instruction in [
                LoadIntegerZmm {
                    lane: ZmmLane::Qword,
                    destination_zmm: 31,
                    base,
                    displacement,
                },
                StoreIntegerZmm {
                    lane: ZmmLane::Qword,
                    source_zmm: 8,
                    base,
                    displacement,
                },
            ] {
                let bytes = encode_check(instruction);
                let mode = if displacement == 0 && base & 7 != 5 {
                    0
                } else if compressed {
                    1
                } else {
                    2
                };
                assert_eq!(bytes[5] >> 6, mode);
                if mode == 1 {
                    assert_eq!(bytes.last().copied(), Some((displacement / 64) as u8));
                }
                if mode == 2 {
                    assert!(bytes.ends_with(&displacement.to_le_bytes()));
                }
            }
            for instruction in [
                VmovdquYmmLoad {
                    destination_ymm: 15,
                    base,
                    disp: displacement,
                },
                VmovdquYmmStore {
                    source_ymm: 8,
                    base,
                    disp: displacement,
                },
            ] {
                let bytes = encode_check(instruction);
                let mode = if displacement == 0 && base & 7 != 5 {
                    0
                } else if i8::try_from(displacement).is_ok() {
                    1
                } else {
                    2
                };
                assert_eq!(bytes[if bytes[0] == 0xc5 { 3 } else { 4 }] >> 6, mode);
            }
        }
    }
}

#[test]
fn wide_integer_binary_encodings_distinguish_opcode_maps_and_qword_width() {
    for (operation, map, prefix, opcode) in [
        (ZmmBinary::AddSignedByteSaturating, 0xa1, 0x7d, 0xec),
        (ZmmBinary::SubSignedByteSaturating, 0xa1, 0x7d, 0xe8),
        (ZmmBinary::MinSignedByte, 0xa2, 0x7d, 0x38),
        (ZmmBinary::MaxSignedByte, 0xa2, 0x7d, 0x3c),
        (ZmmBinary::AddUnsignedWordSaturating, 0xa1, 0x7d, 0xdd),
        (ZmmBinary::SubUnsignedWordSaturating, 0xa1, 0x7d, 0xd9),
        (ZmmBinary::MinUnsignedWord, 0xa2, 0x7d, 0x3a),
        (ZmmBinary::MaxUnsignedWord, 0xa2, 0x7d, 0x3e),
        (ZmmBinary::AddQword, 0xa1, 0xfd, 0xd4),
        (ZmmBinary::SubQword, 0xa1, 0xfd, 0xfb),
    ] {
        let instruction = BinaryZmm {
            operation,
            destination_zmm: 16,
            left_zmm: 16,
            right_zmm: 17,
        };
        let mut bytes = Vec::new();
        instruction.encode(&mut bytes).unwrap();
        assert_eq!(bytes, [0x62, map, prefix, 0x40, opcode, 0xc1]);
        assert_eq!(Instruction::decode(&bytes), Some((instruction, &[][..])));
    }
}

#[test]
fn vpternlogd_round_trips_every_table() {
    for length_code in 0..=2 {
        for imm8 in 0..=255 {
            let bytes = encode_check(Vpternlogd {
                length_code,
                destination: 31,
                left: 20,
                right: 9,
                imm8,
            });
            assert_eq!(
                bytes,
                [0x62, 0x43, 0x5d, length_code << 5, 0x25, 0xf9, imm8]
            );
        }
    }
}

#[test]
fn zmm_compare_to_mask_and_mask_to_zmm_encode_exact_evex_bytes() {
    for (operation, p0, p1, opcode) in [
        (ZmmCompare::EqualByte, 0xb1, 0x7d, 0x74),
        (ZmmCompare::GreaterSignedByte, 0xb1, 0x7d, 0x64),
        (ZmmCompare::EqualWord, 0xb1, 0x7d, 0x75),
        (ZmmCompare::GreaterSignedWord, 0xb1, 0x7d, 0x65),
        (ZmmCompare::EqualDword, 0xb1, 0x7d, 0x76),
        (ZmmCompare::GreaterSignedDword, 0xb1, 0x7d, 0x66),
        (ZmmCompare::EqualQword, 0xb2, 0xfd, 0x29),
        (ZmmCompare::GreaterSignedQword, 0xb2, 0xfd, 0x37),
    ] {
        let instruction = CompareZmmToMask {
            operation,
            destination_k: 1,
            left_zmm: 16,
            right_zmm: 17,
        };
        let bytes = encode_check(instruction);
        assert_eq!(bytes, [0x62, p0, p1, 0x40, opcode, 0xc9], "{operation:?}");
    }

    // High registers zmm24, zmm31 -> k1.
    assert_eq!(
        encode_check(CompareZmmToMask {
            operation: ZmmCompare::EqualDword,
            destination_k: 1,
            left_zmm: 24,
            right_zmm: 31,
        }),
        [0x62, 0x91, 0x3d, 0x40, 0x76, 0xcf]
    );

    // Mask-to-ZMM expansion (`vpmovm2b/w/d/q`) for high destination registers.
    for (lane, destination_zmm, p0, p1, opcode, modrm) in [
        (ZmmLane::Byte, 18, 0xe2, 0x7e, 0x28, 0xd1),
        (ZmmLane::Word, 18, 0xe2, 0xfe, 0x28, 0xd1),
        (ZmmLane::Dword, 25, 0x62, 0x7e, 0x38, 0xc9),
        (ZmmLane::Qword, 25, 0x62, 0xfe, 0x38, 0xc9),
    ] {
        let instruction = MaskToZmm {
            lane,
            destination_zmm,
            source_k: 1,
        };
        let bytes = encode_check(instruction);
        assert_eq!(bytes, [0x62, p0, p1, 0x48, opcode, modrm], "{lane:?}");
    }

    for &operation in ZmmCompare::ALL {
        for destination_k in 0..8 {
            encode_check(CompareZmmToMask {
                operation,
                destination_k,
                left_zmm: 24,
                right_zmm: 31,
            });
        }
    }

    // Fail closed on out-of-range opmask register numbers (k8+).
    let mut scratch = Vec::new();
    assert!(
        CompareZmmToMask {
            operation: ZmmCompare::EqualByte,
            destination_k: 8,
            left_zmm: 0,
            right_zmm: 1,
        }
        .encode(&mut scratch)
        .is_none()
    );
    assert!(
        MaskToZmm {
            lane: ZmmLane::Byte,
            destination_zmm: 0,
            source_k: 8,
        }
        .encode(&mut scratch)
        .is_none()
    );
}

#[test]
fn vpmovmskb_ymm_round_trips_low_and_extended_registers() {
    let mut exact = Vec::new();
    Instruction::VpmovmskbYmm {
        destination_gpr: 8,
        source_ymm: 6,
    }
    .encode(&mut exact)
    .unwrap();
    assert_eq!(exact, [0xc5, 0x7d, 0xd7, 0xc6]);
    for destination_gpr in [0_u8, 2, 7, 8, 12, 15] {
        for source_ymm in [0_u8, 3, 6, 8, 11, 15] {
            let instruction = Instruction::VpmovmskbYmm {
                destination_gpr,
                source_ymm,
            };
            let mut bytes = Vec::new();
            instruction.encode(&mut bytes).unwrap();
            assert!((4..=5).contains(&bytes.len()));
            bytes.push(0xcc);
            assert_eq!(
                Instruction::decode(&bytes),
                Some((instruction, &[0xcc][..])),
                "{instruction:?}"
            );
        }
    }
}
