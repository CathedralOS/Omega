// Wire round-trip and tag-distinctness tests for owned structural values,
// packed SIMD operations, native borrows, and empty-elimination terminators.

use super::{Reader, Writer, decode_operation, encode_operation};
use semantic_vocabulary::{ClaimId, OperationId, PlaceId, StructuralDomainId, StructuralTypeId};
use terminal_psi::{
    Operation, OperationKind, OperationResult, StructuralAccess, StructuralArgument,
    StructuralMultiplicity, StructuralOperationResult, StructuralPathQualification,
    StructuralPathSegment, StructuralResultClaimBinding, TerminalIdentityIndex,
};

#[test]
fn mutable_omission_wire_round_trips_record_and_case_field_occupancy() {
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, ValueId};
    use terminal_psi::{RecordFieldInitializer, RecordFieldValue};
    let fields = vec![
        RecordFieldInitializer {
            field: StructuralFieldId::new(1).unwrap(),
            value: RecordFieldValue::Scalar {
                value: ValueId::new(1).unwrap(),
                range_obligation: None,
            },
        },
        RecordFieldInitializer {
            field: StructuralFieldId::new(2).unwrap(),
            value: RecordFieldValue::Structural(StructuralArgument::whole(
                PlaceId::new(2).unwrap(),
                StructuralAccess::Owned,
            )),
        },
        RecordFieldInitializer {
            field: StructuralFieldId::new(3).unwrap(),
            value: RecordFieldValue::Uninitialized,
        },
    ];
    for (tag, operation) in [
        (
            68,
            OperationKind::EstablishRecord {
                fields: fields.clone(),
            },
        ),
        (
            83,
            OperationKind::EstablishStructuralCase {
                result_case: StructuralCaseId::new(1).unwrap(),
                fields,
            },
        ),
    ] {
        let mut writer = Writer::default();
        super::encode_operation_kind(&mut writer, operation.clone()).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[0], tag);
        assert_eq!(bytes.last(), Some(&3));
        let mut reader = Reader::new(&bytes);
        assert_eq!(
            super::decode_operation_kind(&mut reader).unwrap(),
            operation
        );
        assert_eq!(reader.remaining(), 0);
    }
}

#[test]
fn native_borrow_wire_preserves_address_or_projected_shared_descriptor() {
    let address = semantic_vocabulary::ValueId::new(8).unwrap();
    let descriptor = StructuralArgument {
        place: PlaceId::new(3).unwrap(),
        path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(5))],
        access: StructuralAccess::SharedBorrow,
    };
    for (tag, operation) in [
        (
            145,
            OperationKind::BorrowAt {
                address,
                element_count: None,
            },
        ),
        (
            158,
            OperationKind::BorrowAt {
                address,
                element_count: Some(semantic_vocabulary::ValueId::new(4).unwrap()),
            },
        ),
        (146, OperationKind::UpgradeMutability { source: descriptor }),
    ] {
        let mut writer = Writer::default();
        super::encode_operation_kind(&mut writer, operation.clone()).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[0], tag);
        let mut reader = Reader::new(&bytes);
        assert_eq!(
            super::decode_operation_kind(&mut reader).unwrap(),
            operation
        );
        assert_eq!(reader.remaining(), 0);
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
            path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))],
        },
    };
    let mut writer = Writer::default();
    super::encode_operation_kind(&mut writer, kind.clone()).unwrap();
    let mut bytes = writer.finish();
    assert_eq!(&bytes[..2], &[142, 0]);
    let mut reader = Reader::new(&bytes);
    assert_eq!(super::decode_operation_kind(&mut reader).unwrap(), kind);
    assert_eq!(reader.remaining(), 0);
    bytes[1] = 255;
    assert!(matches!(
        super::decode_operation_kind(&mut Reader::new(&bytes)),
        Err(super::CodecError::InvalidTag(
            "PackedIntegerBinaryOperation",
            255
        ))
    ));
}

#[test]
fn packed_integer_immediates_round_trip_and_invalid_indices_are_refused() {
    use semantic_vocabulary::{PackedIntegerBinaryOperation::*, PackedIntegerUnaryOperation::*};
    let operand =
        StructuralArgument::whole(PlaceId::new(1).unwrap(), StructuralAccess::SharedBorrow);
    let binary = |operation| OperationKind::PackedIntegerBinary {
        operation,
        left: operand.clone(),
        right: operand.clone(),
    };
    let unary = |operation| OperationKind::PackedIntegerUnary {
        operation,
        source: operand.clone(),
    };
    let bytes = |kind| {
        let mut writer = Writer::default();
        super::encode_operation_kind(&mut writer, kind).unwrap();
        writer.finish()
    };
    for kind in [
        binary(WrappingSubI16x8),
        binary(ShuffleI16x8 {
            lanes: [1, 15, 0, 8, 7, 7, 14, 2],
        }),
        unary(ShiftRightArithmeticI16x8 { count: 15 }),
        unary(WidenU8x8ToI16x8),
        unary(NarrowI16x8ToU8x8Saturating),
        unary(LoadI16x4ZeroExtend),
        unary(WidenU8x4ToI16x8),
        unary(NarrowI16x8ToU8x4Saturating),
        unary(AbsI16x8),
        binary(WrappingAddU8x16),
        binary(MinI16x8),
        binary(CmpGtI16x8),
        binary(BitAndI16x8),
        binary(BitAndI32x8),
        binary(PermuteVarI32x8),
        binary(BitAndNotI16x8),
        binary(AbsDiffI16x8),
        binary(WrappingMulI16x8),
        binary(ShuffleBytesU8x16),
        binary(BitOrU8x16),
        binary(WrappingAddI32x4),
        binary(WrappingMulI32x4),
        binary(WrappingSubI32x4),
        binary(PackI32x4PairToI16x8Saturating),
        binary(ConcatU8x8),
        binary(NarrowPairI16x8ToU8x16Saturating),
        binary(CmpEqU8x16),
        binary(CmpGtI8x16),
        binary(BitAndU8x16),
        binary(BitAndU32x4),
        binary(BitAndNotU32x4),
        binary(BitXorU32x4),
        binary(BitOrU32x4),
        binary(UnpackLowDoublewordsU32x4),
        binary(UnpackHighDoublewordsU32x4),
        binary(UnpackLowQuadwordsU32x4),
        binary(UnpackHighQuadwordsU32x4),
        binary(WrappingSubU8x16),
        binary(MinU8x16),
        binary(MaxU8x16),
        binary(CmpEqU32x4),
        binary(CmpGtI32x4),
        binary(MulHighI16x8),
        binary(MulHighRoundScaleI16x8),
        binary(WrappingAddU64x2),
        binary(WrappingSubU64x2),
        binary(MaxI16x8),
        binary(CmpEqI16x8),
        binary(WrappingSubU32x4),
        binary(SaturatingAddU8x16),
        binary(SaturatingSubU8x16),
        binary(SaturatingAddI8x16),
        binary(SaturatingSubI8x16),
        binary(SaturatingAddI16x8),
        binary(SaturatingSubI16x8),
        binary(SaturatingAddU16x8),
        binary(SaturatingSubU16x8),
        binary(MinI8x16),
        binary(MaxI8x16),
        binary(MinU16x8),
        binary(MaxU16x8),
        binary(MinI32x4),
        binary(MaxI32x4),
        binary(MinU32x4),
        binary(MaxU32x4),
        binary(AvgU8x16),
        binary(AvgU8x8),
        binary(AvgU16x8),
        binary(MulHighU16x8),
        binary(MulAddWordsToI32x4),
        binary(CmpEqU64x2),
        binary(CmpGtI64x2),
        binary(UnpackLowDoublewordsI32x4),
        binary(UnpackHighDoublewordsI32x4),
        binary(UnpackLowQuadwordsI32x4),
        binary(UnpackHighQuadwordsI32x4),
        unary(ShiftRightArithmeticI32x4 { count: 15 }),
        unary(RoundingShiftRightArithmeticI32x4 { count: 15 }),
        unary(WidenI16x4ToI32x4),
        unary(WidenLowI16x8ToI32x4),
        unary(WidenHighI16x8ToI32x4),
        unary(NarrowI32x4ToI16x4Saturating),
        unary(Deinterleave3U8x16),
        unary(Interleave3U8x16),
        unary(Deinterleave4U8x16),
        unary(Interleave4U8x16),
        unary(Interleave4U8x8),
        unary(WidenDupU8x4ToI16x8),
        unary(MovemaskU8x16),
        unary(MovemaskU32x4),
        unary(MovemaskU64x2),
        unary(ShiftRightArithmeticI16x16 { count: 6 }),
        unary(ShiftRightArithmeticI32x8 { count: 15 }),
        unary(WidenU8x16ToI16x16),
        unary(WidenI16x8ToI32x8),
        unary(WidenU8x8ToI32x8),
        unary(ShiftLeftU32x4 { count: 31 }),
        unary(ShiftRightLogicalU32x4 { count: 0 }),
        unary(LoadLeU32x4),
        unary(ShiftLeftI16x8 { count: 15 }),
        unary(ShiftRightLogicalI16x8 { count: 15 }),
        unary(ShiftLeftU64x2 { count: 63 }),
        unary(ShiftRightLogicalU64x2 { count: 63 }),
        unary(AbsI8x16),
        unary(AbsI32x4),
        unary(ShiftLeftBytesU8x16 { count: 15 }),
        unary(ShiftRightBytesU8x16 { count: 15 }),
        unary(ShuffleU32x4 { control: 0x1b }),
        unary(ShuffleU32x4 { control: 0xff }),
        unary(ShiftLeftI32x4 { count: 31 }),
        unary(ShiftRightLogicalI32x4 { count: 0 }),
        binary(AlignRightBytesU8x16 { count: 15 }),
        binary(BitAndI32x4),
        binary(BitAndNotI32x4),
        binary(BitOrI32x4),
        binary(BitXorI32x4),
        binary(BitOrI16x8),
        binary(BitXorI16x8),
        binary(BitAndU16x8),
        binary(BitAndNotU16x8),
        binary(BitOrU16x8),
        binary(BitXorU16x8),
        binary(BitAndI8x16),
        binary(BitAndNotI8x16),
        binary(BitOrI8x16),
        binary(BitXorI8x16),
        binary(BitAndNotU8x16),
        binary(AvgU8x8),
        binary(WidenAddU8x8ToI16x8),
        binary(WidenAddLowU8x16ToI16x8),
        binary(WidenAddHighU8x16ToI16x8),
        binary(WidenMulU8x8ToU16x8),
        OperationKind::PackedIntegerUnary {
            operation: semantic_vocabulary::PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count: 6 },
            source: operand.clone(),
        },
        binary(WrappingAddI16x16),
        binary(WrappingSubI16x16),
        binary(MulAddWordsI16x16ToI32x8),
        binary(WrappingAddI32x8),
        binary(WrappingSubI32x8),
        binary(WrappingMulI32x8),
        binary(PackI32x8PairToI16x16Saturating),
        binary(NarrowPairI16x16ToU8x32Saturating),
        binary(WrappingAddU8x32),
        binary(WrappingSubU8x32),
        binary(BitXorU8x32),
        binary(BitAndU8x32),
        binary(BitOrU8x32),
        binary(MinU8x32),
        binary(ShuffleBytesU8x32),
        binary(MaxU8x32),
        binary(EqualU8x32),
        binary(UnpackLowWordsInLanesI16x16),
        binary(UnpackHighWordsInLanesI16x16),
        binary(PackI32x8PairInLanesToI16x16Saturating),
        binary(UnpackLowDoublewordsInLanesI16x16),
        binary(UnpackHighDoublewordsInLanesI16x16),
        binary(UnpackLowQuadwordsInLanesI16x16),
        binary(UnpackHighQuadwordsInLanesI16x16),
        binary(NarrowPairInLanesI16x16ToU8x32Saturating),
        binary(CmpGeU16x8),
        binary(CmpGtU16x8),
        binary(SubHalvingU16x8),
        binary(ShiftLanesI16x8),
        binary(ShiftLanesU16x8),
        binary(BroadcastPairI16x4ToI16x16),
        binary(ConcatPairU8x16ToU8x32),
        binary(ConcatPairI16x8ToI16x16),
        binary(WrappingMulI16x16),
        binary(MulHighI16x16),
        binary(MulHighRoundScaleI16x16),
        binary(MulAddBytesU8x16I8x16SaturatingToI16x8),
        binary(MulAddBytesU8x32I8x32SaturatingToI16x16),
        binary(AlignRightBytesU8x32 { count: 15 }),
        binary(Permute2x128I16x16 { imm: 0x31 }),
        binary(UnpackLowDwordsInLanesI32x8),
        binary(UnpackHighDwordsInLanesI32x8),
        binary(UnpackLowBytesInLanesU8x32),
        binary(UnpackHighBytesInLanesU8x32),
        binary(UnpackLowWordsInLanesU8x32),
        binary(UnpackHighWordsInLanesU8x32),
        unary(RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count: 6 }),
        unary(ReduceAddU8x16),
        unary(ReduceMinU8x16),
        unary(ReduceMaxU8x16),
        unary(ReduceAddI16x8),
        unary(ReduceMinI16x8),
        unary(ReduceMaxI16x8),
        unary(ReduceMinU16x8),
        unary(ReduceMaxU16x8),
        unary(ReduceAddI32x4),
        unary(ReduceMinI32x4),
        unary(ReduceMaxI32x4),
        unary(ReduceMinU32x4),
        unary(ReduceMaxU32x4),
        unary(LoadLeI16x8),
        unary(StoreLeI16x8),
        unary(LoadLeU16x8),
        unary(StoreLeU16x8),
        unary(LoadLeI32x4),
        unary(StoreLeI32x4),
        unary(StoreLeU32x4),
        unary(CastU16x8ToI16x8),
        unary(CastI16x8ToU16x8),
        unary(CastU32x4ToI32x4),
        unary(CastI32x4ToU32x4),
        unary(CastU64x2ToU8x16),
        unary(CastU8x16ToU64x2),
        binary(UnpackLowBytesU8x16),
        binary(UnpackHighBytesU8x16),
        binary(UnpackLowWordsU8x16),
        binary(UnpackHighWordsU8x16),
        binary(UnpackLowDoublewordsU8x16),
        binary(UnpackHighDoublewordsU8x16),
        binary(UnpackLowQuadwordsU8x16),
        binary(UnpackHighQuadwordsU8x16),
        unary(WidenLowInLanesU8x32ToI16x16),
        unary(WidenHighInLanesU8x32ToI16x16),
        unary(LowHalfU8x32),
        unary(HighHalfU8x32),
        unary(LowHalfI16x16),
        unary(HighHalfI16x16),
        unary(LowHalfI32x8),
        unary(HighHalfI32x8),
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::AbsF32x4,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::AbsF64x2,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::NegF64x2,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x4,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::HminF32x4,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::HmaxF32x4,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::HsumF64x2,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::HminF64x2,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::HmaxF64x2,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF32x4,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF32x4,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF64x2,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF64x2,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating,
            source: operand.clone(),
        },
        OperationKind::PackedFloatUnary {
            operation: semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x8ToF32x8,
            source: operand.clone(),
        },
        OperationKind::PackedIntegerTernary {
            operation: semantic_vocabulary::PackedIntegerTernaryOperation::TableLookup2U8x16,
            a: operand.clone(),
            b: operand.clone(),
            c: operand.clone(),
        },
        OperationKind::PackedIntegerTernary {
            operation: semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8,
            a: operand.clone(),
            b: operand.clone(),
            c: operand.clone(),
        },
        OperationKind::PackedIntegerTernary {
            operation: semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8,
            a: operand.clone(),
            b: operand.clone(),
            c: operand.clone(),
        },
        OperationKind::PackedIntegerTernary {
            operation: semantic_vocabulary::PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8,
            a: operand.clone(),
            b: operand.clone(),
            c: operand.clone(),
        },
        OperationKind::PackedIntegerTernary {
            operation: semantic_vocabulary::PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4,
            a: operand.clone(),
            b: operand.clone(),
            c: operand.clone(),
        },
        OperationKind::PackedIntegerTernary {
            operation: semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4,
            a: operand.clone(),
            b: operand.clone(),
            c: operand.clone(),
        },
        OperationKind::PackedFloatTernary {
            operation: semantic_vocabulary::PackedFloatTernaryOperation::FmaF64x2,
            a: operand.clone(),
            b: operand.clone(),
            c: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::DivF32x4,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::AddF64x2,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::SubF64x2,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::MulF64x2,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::DivF64x2,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF32x4,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF32x4,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF32x4,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF64x2,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF64x2,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF64x2,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::MinF32x4,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x4,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::MinF64x2,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::MaxF64x2,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::MinF32x8,
            left: operand.clone(),
            right: operand.clone(),
        },
        OperationKind::PackedFloatBinary {
            operation: semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x8,
            left: operand.clone(),
            right: operand.clone(),
        },
    ] {
        let encoded = bytes(kind.clone());
        assert_eq!(
            super::decode_operation_kind(&mut Reader::new(&encoded)).unwrap(),
            kind
        );
    }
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
        assert!(super::decode_operation_kind(&mut Reader::new(&bytes(kind))).is_err());
    }
    for op in [
        semantic_vocabulary::PackedFloatUnaryOperation::SqrtF32x4,
        semantic_vocabulary::PackedFloatUnaryOperation::SqrtF64x2,
        semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x4ToF32x4,
        semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating,
        semantic_vocabulary::PackedFloatUnaryOperation::NegF32x4,
        semantic_vocabulary::PackedFloatUnaryOperation::ShuffleF32x4 { control: 0x1b },
    ] {
        let kind = OperationKind::PackedFloatUnary {
            operation: op,
            source: operand.clone(),
        };
        let encoded = bytes(kind.clone());
        assert_eq!(encoded[0], 153);
        assert_eq!(
            super::decode_operation_kind(&mut Reader::new(&encoded)).unwrap(),
            kind
        );
    }
}

#[test]
fn empty_observation_wire_retains_exact_source_and_payload_namespace() {
    use semantic_vocabulary::{EdgeId, StructuralCaseId};
    use terminal_psi::Terminator;
    let terminal = Terminator::EliminateEmpty {
        edge: EdgeId::new(1).unwrap(),
        source: PlaceId::new(2).unwrap(),
        path: vec![
            StructuralPathSegment::Field(TerminalIdentityIndex(4)),
            StructuralPathSegment::Case(StructuralCaseId::new(3).unwrap()),
        ],
    };
    let mut writer = Writer::default();
    super::terminator_wire::encode_terminator(&mut writer, &terminal).unwrap();
    let bytes = writer.finish();
    assert_eq!(bytes[0], 20);
    let mut reader = Reader::new(&bytes);
    assert_eq!(
        super::terminator_wire::decode_terminator(&mut reader).unwrap(),
        terminal
    );
    assert_eq!(reader.remaining(), 0);
    let mut changed = terminal;
    let Terminator::EliminateEmpty { source, .. } = &mut changed else {
        unreachable!()
    };
    *source = PlaceId::new(5).unwrap();
    let mut writer = Writer::default();
    super::terminator_wire::encode_terminator(&mut writer, &changed).unwrap();
    assert_ne!(
        bytes,
        writer.finish(),
        "source identity participates in the artifact's meaning"
    );
}

#[test]
fn placed_reference_wire_preserves_owner_roles_and_backing_kind() {
    let source = StructuralArgument {
        place: PlaceId::new(2).unwrap(),
        access: StructuralAccess::MutableBorrow,
        path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))],
    };
    let resident = terminal_psi::ResidentReferenceSource {
        base: semantic_vocabulary::StructuralFieldId::new(7).unwrap(),
        length: semantic_vocabulary::StructuralFieldId::new(8).unwrap(),
        granted: StructuralDomainId::new(9).unwrap(),
        resident: StructuralDomainId::new(10).unwrap(),
    };
    let mut encodings = Vec::new();
    for roles in [
        None,
        Some(resident),
        Some(terminal_psi::ResidentReferenceSource {
            base: resident.length,
            length: resident.base,
            ..resident
        }),
    ] {
        let kind = OperationKind::EstablishAccessReference {
            source: source.clone(),
            resident: roles,
        };
        let mut writer = Writer::default();
        super::encode_operation_kind(&mut writer, kind.clone()).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[0], 120);
        let mut reader = Reader::new(&bytes);
        assert_eq!(super::decode_operation_kind(&mut reader).unwrap(), kind);
        assert_eq!(reader.remaining(), 0);
        encodings.push(bytes);
    }
    assert_ne!(encodings[0], encodings[1]);
    assert_ne!(encodings[1], encodings[2]);
}

#[test]
fn consuming_decomposition_has_its_own_tag_and_exact_subject() {
    let mut encodings = Vec::new();
    for path in [
        Vec::new(),
        vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))],
    ] {
        let subject = StructuralArgument {
            place: PlaceId::new(2).unwrap(),
            path,
            access: StructuralAccess::Owned,
        };
        let kind = OperationKind::DecomposeStructuralValue {
            subject: subject.clone(),
        };
        let mut writer = Writer::default();
        super::encode_operation_kind(&mut writer, kind.clone()).unwrap();
        let bytes = writer.finish();
        assert_eq!(bytes[0], 140);
        let mut reader = Reader::new(&bytes);
        assert_eq!(super::decode_operation_kind(&mut reader).unwrap(), kind);
        assert_eq!(reader.remaining(), 0);
        let mut moved = Writer::default();
        super::encode_operation_kind(
            &mut moved,
            OperationKind::MoveStructuralValue { source: subject },
        )
        .unwrap();
        assert_ne!(bytes, moved.finish());
        assert!(!encodings.contains(&bytes));
        encodings.push(bytes);
    }
}

#[test]
fn owned_value_wire_preserves_projected_source_and_claim_identity() {
    let path = vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))];
    let operation = Operation {
        id: OperationId::new(9).unwrap(),
        static_reach_binding: None,
        required_contract: None,
        suspension_crossing: None,
        kind: OperationKind::MoveStructuralValue {
            source: StructuralArgument {
                place: PlaceId::new(2).unwrap(),
                path,
                access: StructuralAccess::Owned,
            },
        },
        result: OperationResult::Structural(Box::new(StructuralOperationResult {
            place: PlaceId::new(3).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: vec![StructuralDomainId::new(5).unwrap()],
            projected_qualifications: vec![StructuralPathQualification {
                path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(6))],
                domain: StructuralDomainId::new(7).unwrap(),
            }],
            additional_input_qualifications: Vec::new(),
            qualification_establishments: Vec::new(),
            claims: vec![StructuralResultClaimBinding {
                claim: ClaimId::new(8).unwrap(),
                path: Vec::new(),
            }],
        })),
    };
    let mut writer = Writer::default();
    encode_operation(&mut writer, &operation).unwrap();
    let bytes = writer.finish();
    let mut reader = Reader::new(&bytes);
    assert_eq!(decode_operation(&mut reader).unwrap(), operation);
    assert_eq!(reader.remaining(), 0);

    let mut copy = operation.clone();
    copy.kind = OperationKind::StructuralLeafCopy {
        source: PlaceId::new(2).unwrap(),
        path: vec![StructuralPathSegment::Field(TerminalIdentityIndex(4))],
    };
    let mut writer = Writer::default();
    encode_operation(&mut writer, &copy).unwrap();
    assert_ne!(
        bytes,
        writer.finish(),
        "copy and move must have distinct wire meanings"
    );
}
