// Entry point for the `read` module consumed by `side_table_lowering`: wires
// the read-side submodules (`access_views`, `families`, `field_openings`,
// `services`, `signature`) and hosts the `Program` packed-integer/SIMD
// lowering catalog (`packed_integer_immediate_limit`,
// `lower_packed_integer_operation`), shared wrappers (`ConstBinding`,
// `DeclarationContract`), and the `unavailable` refusal helper.

// Scope boundary: this module does not walk ASTs or emit Terminal Psi blocks
// itself; it provides the shared read-side data types, packed-operation
// mapping, and submodule entry points consumed by lowering.

#[path = "access_views/access_views.rs"]
pub(crate) mod access_views;
#[path = "typing/families.rs"]
pub(crate) mod families;
#[path = "storage/field_openings.rs"]
pub(crate) mod field_openings;
#[path = "supply/services/services.rs"]
pub(crate) mod services;
#[path = "typing/signature/signature.rs"]
pub(crate) mod signature;

pub(crate) use signature::IndexedDeclarations;

use crate::SourceOrigin;
use semantic_vocabulary::MachineId;
use terminal_check_tables::Checked;

fn identity(id: MachineId, message: &'static str) -> terminal_check_tables::Refusal {
    crate::publication::identity(id, message)
}

pub(crate) struct Program;

impl Program {
    pub(crate) fn packed_integer_immediate_limit(
        primitive: language_core::sealed_intrinsics::PackedIntegerPrimitive,
    ) -> u16 {
        use language_core::sealed_intrinsics::PackedIntegerPrimitive;
        if matches!(
            primitive,
            PackedIntegerPrimitive::Pclmulqdq
                | PackedIntegerPrimitive::ShuffleU32x4
                | PackedIntegerPrimitive::ShuffleF32x4
                | PackedIntegerPrimitive::Permute2x128I16x16
        ) {
            256
        } else if matches!(
            primitive,
            PackedIntegerPrimitive::ShiftLeftU64x2 | PackedIntegerPrimitive::ShiftRightLogicalU64x2
        ) {
            64
        } else if matches!(
            primitive,
            PackedIntegerPrimitive::ShiftRightI32x4
                | PackedIntegerPrimitive::RoundingShiftRightI32x4
                | PackedIntegerPrimitive::ShiftLeftU32x4
                | PackedIntegerPrimitive::ShiftRightLogicalU32x4
                | PackedIntegerPrimitive::ShiftLeftI32x4
                | PackedIntegerPrimitive::ShiftRightLogicalI32x4
                | PackedIntegerPrimitive::ShiftRightI32x8
                | PackedIntegerPrimitive::ShiftRightLogicalI32x8
        ) {
            32
        } else if matches!(
            primitive,
            PackedIntegerPrimitive::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating
        ) {
            9
        } else {
            16
        }
    }

    pub(crate) fn lower_packed_integer_operation(
        id: MachineId,
        source: SourceOrigin,
        primitive: language_core::sealed_intrinsics::PackedIntegerPrimitive,
        indices: &[u8],
    ) -> Checked<crate::body::PackedIntegerOperation> {
        use crate::body::PackedIntegerOperation;
        use language_core::sealed_intrinsics::PackedIntegerPrimitive;

        let shift_count = |what: &str| -> Checked<u8> {
            let [count] = indices else {
                return Err(crate::reject(
                    id,
                    source,
                    format!("{what} requires 1 immediate shift count"),
                ));
            };
            Ok(*count)
        };

        // Most primitives lower to the identically named operation. Group those
        // by result variant and keep the immediate field and diagnostic explicit
        // for operations with a payload. One exhaustive match covers both.
        macro_rules! lower_packed {
            (
                $($family:ident($operation:ident) { $($direct:ident,)+ })+
                @immediates
                $($with_operand:ident($kind:ident) {
                    $($input:ident => $target:ident { $field:ident: $diagnostic:literal },)+
                })+
            ) => {
                match primitive {
                    $($(
                        PackedIntegerPrimitive::$direct => PackedIntegerOperation::$family(
                            semantic_vocabulary::$operation::$direct,
                        ),
                    )+)+
                    $($(
                        PackedIntegerPrimitive::$input => PackedIntegerOperation::$with_operand(
                            semantic_vocabulary::$kind::$target {
                                $field: shift_count($diagnostic)?,
                            },
                        ),
                    )+)+
                    PackedIntegerPrimitive::Sha256Schedule0 => PackedIntegerOperation::Binary(
                        semantic_vocabulary::PackedIntegerBinaryOperation::Sha256Message1,
                    ),
                    PackedIntegerPrimitive::Pclmulqdq
                    | PackedIntegerPrimitive::Pmull
                    | PackedIntegerPrimitive::Pmull2 => {
                        let lanes = match (primitive, indices) {
                            // ISA imm8 bits 0 and 4 become adjacent bits in Psi.
                            (PackedIntegerPrimitive::Pclmulqdq, [control]) => (control & 1) | ((control >> 3) & 2),
                            (PackedIntegerPrimitive::Pmull, []) => 0,
                            (PackedIntegerPrimitive::Pmull2, []) => 3,
                            _ => return Err(crate::reject(id, source, "invalid carryless product selector")),
                        };
                        PackedIntegerOperation::Binary(semantic_vocabulary::PackedIntegerBinaryOperation::ClmulProductU64x2 { lanes })
                    }
                    PackedIntegerPrimitive::UnpackLowWords
                    | PackedIntegerPrimitive::UnpackHighWords
                    | PackedIntegerPrimitive::UnpackLowDoublewords
                    | PackedIntegerPrimitive::UnpackHighDoublewords
                    | PackedIntegerPrimitive::UnpackLowQuadwords
                    | PackedIntegerPrimitive::UnpackHighQuadwords => {
                        let lanes = primitive.interleaved_lanes().ok_or_else(|| {
                            identity(id, "packed interleave has no lane selection")
                        })?;
                        PackedIntegerOperation::Binary(
                            semantic_vocabulary::PackedIntegerBinaryOperation::ShuffleI16x8 {
                                lanes,
                            },
                        )
                    }
                }
            };
        }

        let operation = lower_packed! {
            Binary(PackedIntegerBinaryOperation) {
                WrappingAddI16x8,
                AesEncryptRound,
                AesEncryptLastRound,
                AesDecryptRound,
                AesDecryptLastRound,
                AesEncryptAfterKey,
                AesDecryptAfterKey,
                Sha256Message1,
                Sha256Message2,
                RotateAndExclusiveOr1,
                WrappingSubI16x8,
                WrappingAddU8x16,
                MinI16x8,
                CmpGtI16x8,
                BitAndI16x8,
                BitAndNotI16x8,
                AbsDiffI16x8,
                WrappingMulI16x8,
                ShuffleBytesU8x16,
                WidenAddU8x8ToI16x8,
                WidenAddLowU8x16ToI16x8,
                WidenAddHighU8x16ToI16x8,
                WidenMulU8x8ToU16x8,
                WrappingAddI16x16,
                WrappingSubI16x16,
                MulAddWordsI16x16ToI32x8,
                WrappingAddI32x8,
                WrappingSubI32x8,
                WrappingMulI32x8,
                PackI32x8PairToI16x16Saturating,
                NarrowPairI16x16ToU8x32Saturating,
                MinI32x8,
                MaxI32x8,
                BitAndI32x8,
                BitOrI32x8,
                PermuteVarI32x8,
                MinI16x16,
                MaxI16x16,
                BitOrI16x16,
                CmpGtI16x16,
                BitAndI16x16,
                BitAndNotI16x16,
                AbsDiffI16x16,
                UnpackLowBytesInLanesU8x32,
                UnpackHighBytesInLanesU8x32,
                UnpackLowWordsInLanesU8x32,
                UnpackHighWordsInLanesU8x32,
                WrappingAddU8x32,
                WrappingSubU8x32,
                SaturatingAddI8x32,
                WrappingAddU16x16,
                WrappingSubU16x16,
                WrappingMulU16x16,
                SaturatingAddU16x16,
                SaturatingSubU16x16,
                MinU16x16,
                MaxU16x16,
                CmpEqU16x16,
                BitAndU16x16,
                BitOrU16x16,
                BitXorU16x16,
                WrappingAddI64x4,
                WrappingSubI64x4,
                CmpEqI64x4,
                CmpGtI64x4,
                BitAndI64x4,
                BitOrI64x4,
                BitXorI64x4,
                WrappingAddU16x32,
                WrappingSubU16x32,
                WrappingMulU16x32,
                SaturatingAddU16x32,
                SaturatingSubU16x32,
                MinU16x32,
                MaxU16x32,
                BitAndU16x32,
                BitOrU16x32,
                BitXorU16x32,
                WrappingAddI64x8,
                WrappingSubI64x8,
                BitAndI64x8,
                BitOrI64x8,
                BitXorI64x8,
                WrappingAddI8x64,
                WrappingSubI8x64,
                SaturatingAddI8x64,
                SaturatingSubI8x64,
                MinI8x64,
                MaxI8x64,
                BitAndI8x64,
                BitOrI8x64,
                BitXorI8x64,
                SaturatingSubI8x32,
                MinI8x32,
                MaxI8x32,
                CmpGtI8x32,
                BitAndNotU8x32,
                SaturatingAddU8x32,
                SaturatingSubU8x32,
                BitXorU8x32,
                BitAndU8x32,
                BitOrU8x32,
                MinU8x32,
                ShuffleBytesU8x32,
                MaxU8x32,
                EqualU8x32,
                UnpackLowWordsInLanesI16x16,
                UnpackHighWordsInLanesI16x16,
                PackI32x8PairInLanesToI16x16Saturating,
                UnpackLowDoublewordsInLanesI16x16,
                UnpackHighDoublewordsInLanesI16x16,
                WrappingMulI16x16,
                MulHighRoundScaleI16x16,
                MulHighI16x16,
                MulAddBytesU8x16I8x16SaturatingToI16x8,
                MulAddBytesU8x32I8x32SaturatingToI16x16,
                UnpackLowDwordsInLanesI32x8,
                UnpackHighDwordsInLanesI32x8,
                UnpackLowQuadwordsInLanesI16x16,
                UnpackHighQuadwordsInLanesI16x16,
                NarrowPairInLanesI16x16ToU8x32Saturating,
                BroadcastPairI16x4ToI16x16,
                ConcatPairU8x16ToU8x32,
                ConcatPairI16x8ToI16x16,
                ConcatPairI32x4ToI32x8,
                BitOrU8x16,
                WrappingAddI32x4,
                WrappingMulI32x4,
                WrappingSubI32x4,
                PackI32x4PairToI16x8Saturating,
                ConcatU8x8,
                NarrowPairI16x8ToU8x16Saturating,
                WrappingAddU32x4,
                UdotU8x16ToU32x4,
                BitXorU64x2,
                ClmulStepU64x2,
                CmpEqU8x16,
                CmpGtI8x16,
                BitAndU8x16,
                UnpackLowDoublewordsU32x4,
                UnpackHighDoublewordsU32x4,
                UnpackLowQuadwordsU32x4,
                UnpackHighQuadwordsU32x4,
                UnpackLowDoublewordsI32x4,
                UnpackHighDoublewordsI32x4,
                UnpackLowQuadwordsI32x4,
                UnpackHighQuadwordsI32x4,
                BitAndU32x4,
                BitAndNotU32x4,
                BitXorU32x4,
                BitOrU32x4,
                BitAndI32x4,
                BitAndNotI32x4,
                BitOrI32x4,
                BitXorI32x4,
                BitOrI16x8,
                BitXorI16x8,
                BitAndU16x8,
                BitAndNotU16x8,
                BitOrU16x8,
                BitXorU16x8,
                BitAndI8x16,
                BitAndNotI8x16,
                BitOrI8x16,
                BitXorI8x16,
                BitAndNotU8x16,
                WrappingSubU8x16,
                MinU8x16,
                MaxU8x16,
                CmpEqU32x4,
                CmpGtI32x4,
                MulHighI16x8,
                MulHighRoundScaleI16x8,
                WrappingAddU64x2,
                WrappingSubU64x2,
                MaxI16x8,
                CmpEqI16x8,
                WrappingSubU32x4,
                SaturatingAddU8x16,
                SaturatingSubU8x16,
                SaturatingAddI8x16,
                SaturatingSubI8x16,
                SaturatingAddI16x8,
                SaturatingSubI16x8,
                SaturatingAddU16x8,
                SaturatingSubU16x8,
                MinI8x16,
                MaxI8x16,
                MinU16x8,
                MaxU16x8,
                MinI32x4,
                MaxI32x4,
                MinU32x4,
                MaxU32x4,
                AvgU8x16,
                AvgU8x8,
                AvgU16x8,
                MulHighU16x8,
                MulAddWordsToI32x4,
                CmpEqU64x2,
                CmpGtI64x2,
                CmpGeU16x8,
                CmpGtU16x8,
                SubHalvingU16x8,
                ShiftLanesI16x8,
                ShiftLanesU16x8,
                UnpackLowBytesU8x16,
                UnpackHighBytesU8x16,
                UnpackLowWordsU8x16,
                UnpackHighWordsU8x16,
                UnpackLowDoublewordsU8x16,
                UnpackHighDoublewordsU8x16,
                UnpackLowQuadwordsU8x16,
                UnpackHighQuadwordsU8x16,
            }
            Unary(PackedIntegerUnaryOperation) {
                WidenU8x8ToI16x8,
                AesMixColumns,
                AesInverseMixColumns,
                NarrowI16x8ToU8x8Saturating,
                WidenU8x4ToI16x8,
                NarrowI16x8ToU8x4Saturating,
                LoadI16x4ZeroExtend,
                LoadLeI32x8,
                BitcastI32x8ToU8x32,
                BitcastI16x16ToU8x32,
                BitcastU8x32ToI16x16,
                MovemaskU8x32,
                WidenU8x16ToI16x16,
                WidenI16x8ToI32x8,
                WidenU8x8ToI32x8,
                AbsI8x32,
                BitcastI8x32ToU8x32,
                BitcastU8x32ToI8x32,
                WidenLowInLanesU8x32ToI16x16,
                WidenHighInLanesU8x32ToI16x16,
                LowHalfU8x32,
                HighHalfU8x32,
                LowHalfI16x16,
                HighHalfI16x16,
                LowHalfI32x8,
                HighHalfI32x8,
                WidenI16x4ToI32x4,
                NarrowI32x4ToI16x4Saturating,
                Deinterleave3U8x16,
                Interleave3U8x16,
                Deinterleave4U8x16,
                Interleave4U8x16,
                Interleave4U8x8,
                WidenDupU8x4ToI16x8,
                WidenLowI16x8ToI32x4,
                WidenHighI16x8ToI32x4,
                AbsI16x8,
                AbsI8x16,
                AbsI32x4,
                MovemaskU8x16,
                MovemaskU32x4,
                MovemaskU64x2,
                LoadLeU32x4,
                ReduceAddU8x16,
                ReduceMinU8x16,
                ReduceMaxU8x16,
                ReduceAddI16x8,
                ReduceMinI16x8,
                ReduceMaxI16x8,
                ReduceMinU16x8,
                ReduceMaxU16x8,
                ReduceAddI32x4,
                ReduceMinI32x4,
                ReduceMaxI32x4,
                ReduceMinU32x4,
                ReduceMaxU32x4,
                LoadLeI16x8,
                StoreLeI16x8,
                LoadLeU16x8,
                StoreLeU16x8,
                LoadLeI32x4,
                StoreLeI32x4,
                StoreLeU32x4,
                CastU16x8ToI16x8,
                CastI16x8ToU16x8,
                CastU32x4ToI32x4,
                CastI32x4ToU32x4,
                CastU64x2ToU8x16,
                CastU8x16ToU64x2,
            }
            Ternary(PackedIntegerTernaryOperation) {
                TableLookup2U8x16,
                Sha256Rounds2,
                Sha256HashUpper,
                Sha256HashLower,
                Sha256Schedule1,
                ExclusiveOr3,
                BitClearExclusiveOr,
                MulAddI16x8,
                MulSubI16x8,
                WidenMulAddU8x8ToU16x8,
                UdotAddU8x16ToU32x4,
                SdotAddI8x16ToI32x4,
                SdotAddI8x32ToI32x8,
                UsdotAddU8I8x16ToI32x4,
                UsdotAddU8I8x32ToI32x8,
                UsdotAddU8I8x64ToI32x16,
            }
            FloatBinary(PackedFloatBinaryOperation) {
                AddF32x4,
                SubF32x4,
                MulF32x4,
                AddF32x8,
                AddF32x16,
                SubF32x8,
                MulF32x8,
                MulF32x16,
                MinF32x8,
                MaxF32x8,
                ConcatPairF32x4ToF32x8,
                CmpEqF32x8,
                CmpLtF32x8,
                CmpLeF32x8,
                DivF32x4,
                AddF64x2,
                SubF64x2,
                MulF64x2,
                DivF64x2,
                CmpEqF32x4,
                CmpLtF32x4,
                CmpLeF32x4,
                CmpEqF64x2,
                CmpLtF64x2,
                CmpLeF64x2,
                MinF32x4,
                MaxF32x4,
                MinF64x2,
                MaxF64x2,
            }
            FloatTernary(PackedFloatTernaryOperation) {
                FmaF32x4,
                FmaF64x2,
                BitSelectF32x4,
                BitSelectF32x8,
                FmaF32x8,
                FmaF32x16,
            }
            FloatUnary(PackedFloatUnaryOperation) {
                ConvertF32x8ToI32x8Saturating,
                ConvertI32x8ToF32x8,
                LowHalfF32x8,
                HighHalfF32x8,
                NegF32x8,
                SplatF32x8,
                HsumF32x8,
                SqrtF32x4,
                NegF32x4,
                SqrtF64x2,
                ConvertI32x4ToF32x4,
                ConvertF32x4ToI32x4Saturating,
                ConvertF16x4ToF32x4,
                ConvertF16x8ToF32x8,
                ConvertF32x4ToF16x4,
                ConvertF32x8ToF16x8,
                AbsF32x4,
                AbsF64x2,
                NegF64x2,
                HsumF32x4,
                HminF32x4,
                HmaxF32x4,
                HsumF64x2,
                HminF64x2,
                HmaxF64x2,
                LoadLeF32x4,
                StoreLeF32x4,
                LoadLeF64x2,
                StoreLeF64x2,
            }

            @immediates
            Binary(PackedIntegerBinaryOperation) {
                AlignRightBytesU8x16 => AlignRightBytesU8x16 { count: "vpalignr" },
                AlignRightBytesU8x32 => AlignRightBytesU8x32 { count: "vpalignr_u8x32" },
                Permute2x128I16x16 => Permute2x128I16x16 { imm: "vperm2i128_i16x16" },
            }
            Unary(PackedIntegerUnaryOperation) {
                ShiftRightI16x8 => ShiftRightArithmeticI16x8 { count: "packed shift" },
                RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating =>
                    RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
                        count: "packed rounding narrowing shift"
                    },
                ShiftRightI16x16 => ShiftRightArithmeticI16x16 { count: "packed shift" },
                ShiftRightI32x8 => ShiftRightArithmeticI32x8 { count: "packed shift" },
                ShiftRightLogicalI32x8 => ShiftRightLogicalI32x8 { count: "packed shift" },
                ShiftLeftI16x16 => ShiftLeftI16x16 { count: "packed shift" },
                ShiftRightLogicalI16x16 => ShiftRightLogicalI16x16 { count: "packed shift" },
                ShiftRightI32x4 => ShiftRightArithmeticI32x4 { count: "packed shift" },
                RoundingShiftRightI32x4 =>
                    RoundingShiftRightArithmeticI32x4 { count: "packed rounding shift" },
                ShiftLeftU32x4 => ShiftLeftU32x4 { count: "packed shift" },
                ShiftRightLogicalU32x4 => ShiftRightLogicalU32x4 { count: "packed shift" },
                ShiftLeftI32x4 => ShiftLeftI32x4 { count: "packed shift" },
                ShiftRightLogicalI32x4 => ShiftRightLogicalI32x4 { count: "packed shift" },
                ShiftLeftI16x8 => ShiftLeftI16x8 { count: "vpsllw" },
                ShiftRightLogicalI16x8 => ShiftRightLogicalI16x8 { count: "vpsrlw" },
                ShiftLeftU64x2 => ShiftLeftU64x2 { count: "vpsllq" },
                ShiftRightLogicalU64x2 => ShiftRightLogicalU64x2 { count: "vpsrlq" },
                ShiftLeftBytesU8x16 => ShiftLeftBytesU8x16 { count: "vpslldq" },
                ShiftRightBytesU8x16 => ShiftRightBytesU8x16 { count: "vpsrldq" },
                ShuffleU32x4 => ShuffleU32x4 { control: "vpshufd" },
                RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating =>
                    RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating {
                        count: "vsqrshrun_i16x8"
                    },
            }
            FloatUnary(PackedFloatUnaryOperation) {
                ShuffleF32x4 => ShuffleF32x4 { control: "vpshufd_f32x4" },
            }
        };
        Ok(operation)
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct ConstBinding {
    pub(crate) value: semantic_vocabulary::ValueId,
}

pub(crate) struct DeclarationContract {
    pub signature: crate::body::Signature,
}

pub(crate) fn unavailable(
    machine: MachineId,
    detail: impl Into<String>,
) -> terminal_check_tables::Refusal {
    terminal_check_tables::Refusal {
        reason: terminal_check_tables::RefusalReason::Unsupported,
        site: terminal_check_tables::RefusalSite::Machine(
            machine,
            terminal_check_tables::Construct::Machine,
        ),
        source_span: None,
        detail: detail.into().into_boxed_str(),
        obligation: None,
    }
}
