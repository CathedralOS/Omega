// Packed operation wire selectors. Keep these six families in step with
// the hosted packed_selectors_test.omg. Each case pins the tag and selector,
// round-trips the operands and accounts for one assigned selector byte.
use super::{
    CodecError, Reader, Writer, decode_operation_kind, encode_operation_kind,
    encode_operation_kind_ref,
};
use semantic_vocabulary::PlaceId;
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralArgument, StructuralPathSegment,
    TerminalIdentityIndex,
};

fn operand() -> StructuralArgument {
    StructuralArgument::whole(PlaceId::new(1).unwrap(), StructuralAccess::SharedBorrow)
}

fn check_family<T>(
    tag: u8,
    selectors: impl IntoIterator<Item = (u8, T)>,
    make_kind: impl Fn(T) -> OperationKind,
) {
    let mut assigned = [false; 256];
    let mut writer = Writer::default();
    for (selector, operation) in selectors {
        assert!(
            !assigned[usize::from(selector)],
            "duplicate {tag}/{selector}"
        );
        assigned[usize::from(selector)] = true;
        let kind = make_kind(operation);
        writer.clear();
        encode_operation_kind_ref(&mut writer, &kind).unwrap();
        let bytes = writer.as_bytes();
        assert_eq!(&bytes[..2], &[tag, selector]);
        let mut reader = Reader::new(bytes);
        assert_eq!(decode_operation_kind(&mut reader).unwrap(), kind);
        assert_eq!(reader.remaining(), 0);
    }
    for selector in 0..=u8::MAX {
        if !assigned[usize::from(selector)] {
            assert!(
                matches!(
                    decode_operation_kind(&mut Reader::new(&[tag, selector])),
                    Err(CodecError::InvalidTag(_, rejected)) if rejected == selector
                ),
                "unlisted selector {tag}/{selector}"
            );
        }
    }
}

#[test]
fn packed_integer_wire_preserves_both_operand_paths_and_refuses_unknown_arithmetic() {
    let kind = OperationKind::PackedIntegerBinary {
        operation: semantic_vocabulary::PackedIntegerBinaryOperation::WrappingAddI16x8,
        left: StructuralArgument::whole(PlaceId::new(1).unwrap(), StructuralAccess::SharedBorrow),
        right: StructuralArgument {
            place: PlaceId::new(2).unwrap(),
            access: StructuralAccess::SharedBorrow,
            path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))].into(),
        },
    };
    let mut writer = Writer::default();
    encode_operation_kind_ref(&mut writer, &kind).unwrap();
    let mut bytes = writer.finish();
    assert_eq!(&bytes[..2], &[142, 0]);
    let mut reader = Reader::new(&bytes);
    assert_eq!(decode_operation_kind(&mut reader).unwrap(), kind);
    assert_eq!(reader.remaining(), 0);
    bytes[1] = 255;
    assert!(matches!(
        decode_operation_kind(&mut Reader::new(&bytes)),
        Err(CodecError::InvalidTag("PackedIntegerBinaryOperation", 255))
    ));
}

#[test]
fn integer_unary_selectors() {
    use semantic_vocabulary::PackedIntegerUnaryOperation::*;
    check_family(
        143,
        [
            (0, ShiftRightArithmeticI16x8 { count: 15 }),
            (1, WidenU8x8ToI16x8),
            (2, NarrowI16x8ToU8x8Saturating),
            (3, LoadI16x4ZeroExtend),
            (4, WidenU8x4ToI16x8),
            (5, NarrowI16x8ToU8x4Saturating),
            (6, AbsI16x8),
            (7, ShiftRightArithmeticI32x4 { count: 15 }),
            (8, WidenI16x4ToI32x4),
            (9, NarrowI32x4ToI16x4Saturating),
            (10, Deinterleave3U8x16),
            (11, Interleave3U8x16),
            (12, Deinterleave4U8x16),
            (13, Interleave4U8x16),
            (14, WidenDupU8x4ToI16x8),
            (15, RoundingShiftRightArithmeticI32x4 { count: 15 }),
            (16, WidenLowI16x8ToI32x4),
            (17, WidenHighI16x8ToI32x4),
            (18, Interleave4U8x8),
            (19, MovemaskU8x16),
            (20, ShiftLeftU32x4 { count: 31 }),
            (21, ShiftRightLogicalU32x4 { count: 0 }),
            (22, LoadLeU32x4),
            (23, ShiftLeftI16x8 { count: 15 }),
            (24, ShiftRightLogicalI16x8 { count: 15 }),
            (25, ShiftLeftU64x2 { count: 63 }),
            (26, ShiftRightLogicalU64x2 { count: 63 }),
            (27, AbsI8x16),
            (28, AbsI32x4),
            (29, ShiftLeftBytesU8x16 { count: 15 }),
            (30, ShiftRightBytesU8x16 { count: 15 }),
            (31, ShuffleU32x4 { control: 0x1b }),
            (32, ShiftLeftI32x4 { count: 31 }),
            (33, ShiftRightLogicalI32x4 { count: 0 }),
            (34, MovemaskU32x4),
            (35, MovemaskU64x2),
            (
                36,
                RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count: 6 },
            ),
            (37, ShiftRightArithmeticI16x16 { count: 6 }),
            (38, ShiftRightArithmeticI32x8 { count: 15 }),
            (39, WidenU8x16ToI16x16),
            (40, WidenI16x8ToI32x8),
            (
                41,
                RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count: 6 },
            ),
            (42, ReduceAddU8x16),
            (43, ReduceMinU8x16),
            (44, ReduceMaxU8x16),
            (45, ReduceAddI16x8),
            (46, ReduceMinI16x8),
            (47, ReduceMaxI16x8),
            (48, ReduceMinU16x8),
            (49, ReduceMaxU16x8),
            (50, ReduceAddI32x4),
            (51, ReduceMinI32x4),
            (52, ReduceMaxI32x4),
            (53, ReduceMinU32x4),
            (54, ReduceMaxU32x4),
            (55, LoadLeI16x8),
            (56, StoreLeI16x8),
            (57, LoadLeU16x8),
            (58, StoreLeU16x8),
            (59, LoadLeI32x4),
            (60, StoreLeI32x4),
            (61, StoreLeU32x4),
            (62, CastU16x8ToI16x8),
            (63, CastI16x8ToU16x8),
            (64, CastU32x4ToI32x4),
            (65, CastI32x4ToU32x4),
            (66, WidenLowInLanesU8x32ToI16x16),
            (67, WidenHighInLanesU8x32ToI16x16),
            (68, LowHalfU8x32),
            (69, HighHalfU8x32),
            (70, WidenU8x8ToI32x8),
            (71, ShiftRightLogicalI32x8 { count: 31 }),
            (72, BitcastI32x8ToU8x32),
            (73, ShiftLeftI16x16 { count: 15 }),
            (74, BitcastI16x16ToU8x32),
            (75, LoadLeI32x8),
            (76, CastU64x2ToU8x16),
            (77, CastU8x16ToU64x2),
            (78, LowHalfI16x16),
            (79, HighHalfI16x16),
            (80, LowHalfI32x8),
            (81, HighHalfI32x8),
            (82, AbsI8x32),
            (83, BitcastI8x32ToU8x32),
            (84, BitcastU8x32ToI8x32),
            (85, MovemaskU8x32),
            (86, ShiftRightLogicalI16x16 { count: 4 }),
            (87, BitcastU8x32ToI16x16),
            (88, AesMixColumns),
            (89, AesInverseMixColumns),
        ],
        |operation| OperationKind::PackedIntegerUnary {
            operation,
            source: operand(),
        },
    );
}

#[test]
fn integer_binary_selectors() {
    use semantic_vocabulary::PackedIntegerBinaryOperation::*;
    check_family(
        142,
        [
            (0, WrappingAddI16x8),
            (1, WrappingSubI16x8),
            (
                2,
                ShuffleI16x8 {
                    lanes: [1, 15, 0, 8, 7, 7, 14, 2],
                },
            ),
            (3, WrappingAddU8x16),
            (4, MinI16x8),
            (5, CmpGtI16x8),
            (6, BitAndI16x8),
            (7, BitAndNotI16x8),
            (8, WrappingAddU32x4),
            (9, UdotU8x16ToU32x4),
            (10, BitXorU64x2),
            (11, ClmulStepU64x2),
            (12, AbsDiffI16x8),
            (13, WrappingMulI16x8),
            (14, ShuffleBytesU8x16),
            (15, BitOrU8x16),
            (16, WrappingAddI32x4),
            (17, WrappingMulI32x4),
            (18, WrappingSubI32x4),
            (19, PackI32x4PairToI16x8Saturating),
            (20, ConcatU8x8),
            (21, NarrowPairI16x8ToU8x16Saturating),
            (22, CmpEqU8x16),
            (23, CmpGtI8x16),
            (24, BitAndU8x16),
            (25, BitAndU32x4),
            (26, BitAndNotU32x4),
            (27, BitXorU32x4),
            (28, BitOrU32x4),
            (29, UnpackLowDoublewordsU32x4),
            (30, UnpackHighDoublewordsU32x4),
            (31, UnpackLowQuadwordsU32x4),
            (32, UnpackHighQuadwordsU32x4),
            (33, WrappingSubU8x16),
            (34, MinU8x16),
            (35, MaxU8x16),
            (36, CmpEqU32x4),
            (37, CmpGtI32x4),
            (38, MulHighI16x8),
            (39, MulHighRoundScaleI16x8),
            (40, WrappingAddU64x2),
            (41, WrappingSubU64x2),
            (42, MaxI16x8),
            (43, CmpEqI16x8),
            (44, WrappingSubU32x4),
            (45, SaturatingAddU8x16),
            (46, SaturatingSubU8x16),
            (47, SaturatingAddI8x16),
            (48, SaturatingSubI8x16),
            (49, SaturatingAddI16x8),
            (50, SaturatingSubI16x8),
            (51, SaturatingAddU16x8),
            (52, SaturatingSubU16x8),
            (53, MinI8x16),
            (54, MaxI8x16),
            (55, MinU16x8),
            (56, MaxU16x8),
            (57, MinI32x4),
            (58, MaxI32x4),
            (59, MinU32x4),
            (60, MaxU32x4),
            (61, AvgU8x16),
            (62, AvgU16x8),
            (63, MulHighU16x8),
            (64, MulAddWordsToI32x4),
            (65, CmpEqU64x2),
            (66, CmpGtI64x2),
            (67, AlignRightBytesU8x16 { count: 15 }),
            (68, UnpackLowDoublewordsI32x4),
            (69, UnpackHighDoublewordsI32x4),
            (70, UnpackLowQuadwordsI32x4),
            (71, UnpackHighQuadwordsI32x4),
            (72, BitAndI32x4),
            (73, BitAndNotI32x4),
            (74, BitOrI32x4),
            (75, BitXorI32x4),
            (76, BitOrI16x8),
            (77, BitXorI16x8),
            (78, BitAndU16x8),
            (79, BitAndNotU16x8),
            (80, BitOrU16x8),
            (81, BitXorU16x8),
            (82, BitAndI8x16),
            (83, BitAndNotI8x16),
            (84, BitOrI8x16),
            (85, BitXorI8x16),
            (86, BitAndNotU8x16),
            (87, AvgU8x8),
            (88, WidenAddU8x8ToI16x8),
            (89, WidenAddLowU8x16ToI16x8),
            (90, WidenAddHighU8x16ToI16x8),
            (91, WidenMulU8x8ToU16x8),
            (92, WrappingAddI16x16),
            (93, WrappingSubI16x16),
            (94, MulAddWordsI16x16ToI32x8),
            (95, WrappingAddI32x8),
            (96, WrappingSubI32x8),
            (97, WrappingMulI32x8),
            (98, PackI32x8PairToI16x16Saturating),
            (99, NarrowPairI16x16ToU8x32Saturating),
            (100, WrappingAddU8x32),
            (101, WrappingSubU8x32),
            (102, BitXorU8x32),
            (103, BitAndU8x32),
            (104, BitOrU8x32),
            (105, MinU8x32),
            (106, MaxU8x32),
            (107, EqualU8x32),
            (108, UnpackLowWordsInLanesI16x16),
            (109, UnpackHighWordsInLanesI16x16),
            (110, PackI32x8PairInLanesToI16x16Saturating),
            (111, UnpackLowDoublewordsInLanesI16x16),
            (112, UnpackHighDoublewordsInLanesI16x16),
            (113, UnpackLowQuadwordsInLanesI16x16),
            (114, UnpackHighQuadwordsInLanesI16x16),
            (115, NarrowPairInLanesI16x16ToU8x32Saturating),
            (116, CmpGeU16x8),
            (117, CmpGtU16x8),
            (118, SubHalvingU16x8),
            (119, ShiftLanesI16x8),
            (120, ShiftLanesU16x8),
            (121, BroadcastPairI16x4ToI16x16),
            (122, ConcatPairU8x16ToU8x32),
            (123, WrappingMulI16x16),
            (124, MulHighRoundScaleI16x16),
            (125, UnpackLowDwordsInLanesI32x8),
            (126, UnpackHighDwordsInLanesI32x8),
            (127, UnpackLowBytesInLanesU8x32),
            (128, UnpackHighBytesInLanesU8x32),
            (129, UnpackLowWordsInLanesU8x32),
            (130, UnpackHighWordsInLanesU8x32),
            (131, ShuffleBytesU8x32),
            (132, MaxI32x8),
            (133, BitAndI32x8),
            (134, BitOrI32x8),
            (135, PermuteVarI32x8),
            (136, MinI16x16),
            (137, MaxI16x16),
            (138, BitOrI16x16),
            (139, MinI32x8),
            (140, CmpGtI16x16),
            (141, BitAndI16x16),
            (142, BitAndNotI16x16),
            (143, AbsDiffI16x16),
            (144, ConcatPairI16x8ToI16x16),
            (145, MulHighI16x16),
            (146, MulAddBytesU8x16I8x16SaturatingToI16x8),
            (147, MulAddBytesU8x32I8x32SaturatingToI16x16),
            (148, AlignRightBytesU8x32 { count: 15 }),
            (149, Permute2x128I16x16 { imm: 0x31 }),
            (150, UnpackLowBytesU8x16),
            (151, UnpackHighBytesU8x16),
            (152, UnpackLowWordsU8x16),
            (153, UnpackHighWordsU8x16),
            (154, UnpackLowDoublewordsU8x16),
            (155, UnpackHighDoublewordsU8x16),
            (156, UnpackLowQuadwordsU8x16),
            (157, UnpackHighQuadwordsU8x16),
            (158, SaturatingAddU8x32),
            (159, SaturatingSubU8x32),
            (160, ConcatPairI32x4ToI32x8),
            (161, SaturatingAddI8x32),
            (162, SaturatingSubI8x32),
            (163, MinI8x32),
            (164, MaxI8x32),
            (165, CmpGtI8x32),
            (166, BitAndNotU8x32),
            (167, WrappingAddU16x16),
            (168, WrappingSubU16x16),
            (169, WrappingMulU16x16),
            (170, SaturatingAddU16x16),
            (171, SaturatingSubU16x16),
            (172, MinU16x16),
            (173, MaxU16x16),
            (174, CmpEqU16x16),
            (175, BitAndU16x16),
            (176, BitOrU16x16),
            (177, BitXorU16x16),
            (178, WrappingAddI64x4),
            (179, WrappingSubI64x4),
            (180, CmpEqI64x4),
            (181, CmpGtI64x4),
            (182, BitAndI64x4),
            (183, BitOrI64x4),
            (184, BitXorI64x4),
            (185, WrappingAddU16x32),
            (186, WrappingSubU16x32),
            (187, WrappingMulU16x32),
            (188, SaturatingAddU16x32),
            (189, SaturatingSubU16x32),
            (190, MinU16x32),
            (191, MaxU16x32),
            (192, BitAndU16x32),
            (193, BitOrU16x32),
            (194, BitXorU16x32),
            (195, WrappingAddI64x8),
            (196, WrappingSubI64x8),
            (197, BitAndI64x8),
            (198, BitOrI64x8),
            (199, BitXorI64x8),
            (200, WrappingAddI8x64),
            (201, WrappingSubI8x64),
            (202, SaturatingAddI8x64),
            (203, SaturatingSubI8x64),
            (204, MinI8x64),
            (205, MaxI8x64),
            (206, BitAndI8x64),
            (207, BitOrI8x64),
            (208, BitXorI8x64),
            (209, ClmulProductU64x2 { lanes: 3 }),
            (210, AesEncryptRound),
            (211, AesEncryptLastRound),
            (212, AesDecryptRound),
            (213, AesDecryptLastRound),
            (214, AesEncryptAfterKey),
            (215, AesDecryptAfterKey),
            (216, Sha256Message1),
            (217, Sha256Message2),
            (218, RotateAndExclusiveOr1),
        ],
        |operation| OperationKind::PackedIntegerBinary {
            operation,
            left: operand(),
            right: operand(),
        },
    );
}

#[test]
fn carryless_product_rejects_invalid_lane_bits_before_operands() {
    assert!(decode_operation_kind(&mut Reader::new(&[142, 209])).is_err());
    for lanes in 4..=255 {
        assert!(matches!(
            decode_operation_kind(&mut Reader::new(&[142, 209, lanes])),
            Err(CodecError::MalformedStructuralFoundation(
                "invalid carryless product lanes"
            ))
        ));
    }
}

#[test]
fn integer_ternary_selectors() {
    use semantic_vocabulary::PackedIntegerTernaryOperation::*;
    check_family(
        156,
        [
            (0, TableLookup2U8x16),
            (1, MulAddI16x8),
            (2, MulSubI16x8),
            (3, WidenMulAddU8x8ToU16x8),
            (4, UdotAddU8x16ToU32x4),
            (5, SdotAddI8x16ToI32x4),
            (6, UsdotAddU8I8x16ToI32x4),
            (7, SdotAddI8x32ToI32x8),
            (8, UsdotAddU8I8x32ToI32x8),
            (9, UsdotAddU8I8x64ToI32x16),
            (10, Sha256Rounds2),
            (11, Sha256HashUpper),
            (12, Sha256HashLower),
            (13, Sha256Schedule1),
            (14, ExclusiveOr3),
            (15, BitClearExclusiveOr),
        ],
        |operation| OperationKind::PackedIntegerTernary {
            operation,
            a: operand(),
            b: operand(),
            c: operand(),
        },
    );
}

#[test]
fn float_unary_selectors() {
    use semantic_vocabulary::PackedFloatUnaryOperation::*;
    check_family(
        153,
        [
            (0, SplatF32x8),
            (1, HsumF32x8),
            (2, SqrtF32x4),
            (3, SqrtF64x2),
            (4, ConvertI32x4ToF32x4),
            (5, ConvertF32x4ToI32x4Saturating),
            (6, NegF32x4),
            (7, ShuffleF32x4 { control: 0x1b }),
            (8, AbsF32x4),
            (9, AbsF64x2),
            (10, NegF64x2),
            (11, HsumF32x4),
            (12, HminF32x4),
            (13, HmaxF32x4),
            (14, HsumF64x2),
            (15, HminF64x2),
            (16, HmaxF64x2),
            (17, LoadLeF32x4),
            (18, StoreLeF32x4),
            (19, LoadLeF64x2),
            (20, StoreLeF64x2),
            (21, ConvertF16x4ToF32x4),
            (22, ConvertF32x4ToF16x4),
            (23, ConvertF16x8ToF32x8),
            (24, ConvertF32x8ToF16x8),
            (25, ConvertF32x8ToI32x8Saturating),
            (26, ConvertI32x8ToF32x8),
            (27, LowHalfF32x8),
            (28, HighHalfF32x8),
            (29, NegF32x8),
        ],
        |operation| OperationKind::PackedFloatUnary {
            operation,
            source: operand(),
        },
    );
}

#[test]
fn float_binary_selectors() {
    use semantic_vocabulary::PackedFloatBinaryOperation::*;
    check_family(
        148,
        [
            (0, AddF32x4),
            (1, SubF32x4),
            (2, MulF32x4),
            (4, AddF32x8),
            (5, SubF32x8),
            (6, MulF32x8),
            (8, DivF32x4),
            (9, AddF64x2),
            (10, SubF64x2),
            (11, MulF64x2),
            (12, DivF64x2),
            (13, CmpEqF32x4),
            (14, CmpLtF32x4),
            (15, CmpLeF32x4),
            (16, CmpEqF64x2),
            (17, CmpLtF64x2),
            (18, CmpLeF64x2),
            (19, MinF32x4),
            (20, MaxF32x4),
            (21, MinF64x2),
            (22, MaxF64x2),
            (23, MinF32x8),
            (24, MaxF32x8),
            (25, AddF32x16),
            (26, MulF32x16),
            (27, ConcatPairF32x4ToF32x8),
            (28, CmpEqF32x8),
            (29, CmpLtF32x8),
            (30, CmpLeF32x8),
        ],
        |operation| OperationKind::PackedFloatBinary {
            operation,
            left: operand(),
            right: operand(),
        },
    );
}

#[test]
fn float_ternary_selectors() {
    use semantic_vocabulary::PackedFloatTernaryOperation::*;
    check_family(
        149,
        [
            (0, FmaF32x4),
            (3, FmaF32x8),
            (5, FmaF64x2),
            (6, BitSelectF32x4),
            (7, FmaF32x16),
            (8, BitSelectF32x8),
        ],
        |operation| OperationKind::PackedFloatTernary {
            operation,
            a: operand(),
            b: operand(),
            c: operand(),
        },
    );
}

#[test]
fn integer_immediates_reject_out_of_range_counts_and_indexes() {
    use semantic_vocabulary::{PackedIntegerBinaryOperation::*, PackedIntegerUnaryOperation::*};
    let binary = |operation| OperationKind::PackedIntegerBinary {
        operation,
        left: operand(),
        right: operand(),
    };
    let unary = |operation| OperationKind::PackedIntegerUnary {
        operation,
        source: operand(),
    };
    for kind in [
        unary(ShiftRightArithmeticI16x8 { count: 16 }),
        unary(ShiftLeftU32x4 { count: 32 }),
        unary(ShiftRightLogicalU32x4 { count: 32 }),
        unary(ShiftLeftI16x8 { count: 16 }),
        unary(ShiftRightLogicalI16x8 { count: 16 }),
        unary(ShiftLeftU64x2 { count: 64 }),
        unary(ShiftRightLogicalU64x2 { count: 64 }),
        unary(ShiftLeftBytesU8x16 { count: 16 }),
        unary(ShiftRightBytesU8x16 { count: 16 }),
        binary(ShuffleI16x8 { lanes: [16; 8] }),
        binary(AlignRightBytesU8x16 { count: 16 }),
        binary(AlignRightBytesU8x32 { count: 16 }),
    ] {
        let mut writer = Writer::default();
        encode_operation_kind(&mut writer, kind).unwrap();
        assert!(decode_operation_kind(&mut Reader::new(&writer.finish())).is_err());
    }

    let mut writer = Writer::default();
    let shuffle = unary(ShuffleU32x4 { control: 0xff });
    encode_operation_kind_ref(&mut writer, &shuffle).unwrap();
    assert_eq!(
        decode_operation_kind(&mut Reader::new(&writer.finish())).unwrap(),
        shuffle
    );
}

#[test]
fn shuffle_requires_all_lanes_before_checking_indexes() {
    let bytes = [142, 2, 16, 0, 0, 0, 0, 0, 0, 0];
    assert_eq!(
        decode_operation_kind(&mut Reader::new(&bytes[..9])),
        Err(CodecError::UnexpectedEnd)
    );
    let mut reader = Reader::new(&bytes);
    assert!(matches!(
        decode_operation_kind(&mut reader),
        Err(CodecError::MalformedStructuralFoundation(_))
    ));
    assert_eq!(reader.remaining(), 0);
}
