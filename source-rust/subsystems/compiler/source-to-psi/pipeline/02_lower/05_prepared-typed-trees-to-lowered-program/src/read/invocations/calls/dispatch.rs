use super::*;

impl<'t> Program<'t> {
    pub(super) fn check_lent_actuals(
        &self,
        id: MachineId,
        slots: &[Slot],
        read: &[Expression],
    ) -> Checked<()> {
        lent_storage_is_untouched(
            id,
            read,
            &self.captures,
            |place| place.result.is_some_and(|held| self.is_borrowed_view(held)),
            |actual| {
                let Some(ValueType::Record(row, _, _)) = actual.result else {
                    return false;
                };
                self.records.get(row).is_some_and(|record| {
                    matches!(
                        record.shape,
                        crate::StorageShape::Record(_) | crate::StorageShape::Sum(_)
                    )
                })
            },
            |slot| {
                slots
                    .get(slot)
                    .is_some_and(|held| held.borrowed == Some(ReferenceAccess::Shared))
            },
            |record, field| match record {
                ValueType::Record(row, _, _) => match &self.data_type(id, row).ok()?.shape {
                    crate::StorageShape::Record(fields) => fields.get(field).map(|field| field.id),
                    _ => None,
                },
                _ => None,
            },
        )
    }

    pub(super) fn packed_integer(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        primitive: language_core::sealed_intrinsics::PackedIntegerPrimitive,
        immediates: &[semantic_vocabulary::ScalarTerm],
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use semantic_vocabulary::{IntegerValue, ScalarTerm};
        let (checked_primitive, signature) =
            self.packed_integer_signature(id, target, immediates)?;
        if checked_primitive != primitive || arguments.len() != primitive.inputs() {
            return Err(crate::reject(
                id,
                source,
                format!(
                    "packed operation expects {} argument(s), got {}",
                    primitive.inputs(),
                    arguments.len(),
                ),
            ));
        }
        let mut indices = Vec::with_capacity(immediates.len());
        for term in immediates {
            let ScalarTerm::Integer {
                value: IntegerValue::Unsigned(value),
                ..
            } = term
            else {
                return Err(crate::reject(
                    id,
                    source,
                    "packed operation immediate must be a concrete unsigned constant",
                ));
            };
            let index = u8::try_from(*value)
                .ok()
                .filter(|&index| u16::from(index) < Self::packed_integer_immediate_limit(primitive))
                .ok_or_else(|| {
                    crate::reject(id, source, "packed operation immediate out of range")
                })?;
            indices.push(index);
        }
        let operation = Self::lower_packed_integer_operation(id, source, primitive, &indices)?;
        let operands =
            self.read_primitive_loans(id, slots, target, &signature, arguments, source)?;
        Ok(Expression {
            source,
            call_context: None,
            result: signature.result,
            kind: ExpressionKind::PackedInteger {
                obligations: self.shared.packed_obligations(primitive),
                operation,
                operands,
            },
        })
    }

    pub(crate) fn packed_integer_immediate_limit(
        primitive: language_core::sealed_intrinsics::PackedIntegerPrimitive,
    ) -> u16 {
        use language_core::sealed_intrinsics::PackedIntegerPrimitive;
        if matches!(
            primitive,
            PackedIntegerPrimitive::ShuffleU32x4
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
        use language_core::sealed_intrinsics::PackedIntegerPrimitive;
        use semantic_vocabulary::{PackedIntegerBinaryOperation, PackedIntegerUnaryOperation};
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
        let operation = match primitive {
            PackedIntegerPrimitive::WrappingAddI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddI16x8,
                )
            }
            PackedIntegerPrimitive::WrappingSubI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubI16x8,
                )
            }
            PackedIntegerPrimitive::UnpackLowWords
            | PackedIntegerPrimitive::UnpackHighWords
            | PackedIntegerPrimitive::UnpackLowDoublewords
            | PackedIntegerPrimitive::UnpackHighDoublewords
            | PackedIntegerPrimitive::UnpackLowQuadwords
            | PackedIntegerPrimitive::UnpackHighQuadwords => {
                let lanes = primitive
                    .interleaved_lanes()
                    .ok_or_else(|| identity(id, "packed interleave has no lane selection"))?;
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::ShuffleI16x8 { lanes },
                )
            }
            PackedIntegerPrimitive::ShiftRightI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 {
                    count: shift_count("packed shift")?,
                },
            ),
            PackedIntegerPrimitive::WidenU8x8ToI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::WidenU8x8ToI16x8,
            ),
            PackedIntegerPrimitive::NarrowI16x8ToU8x8Saturating => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating,
                )
            }
            PackedIntegerPrimitive::WidenU8x4ToI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::WidenU8x4ToI16x8,
            ),
            PackedIntegerPrimitive::NarrowI16x8ToU8x4Saturating => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating,
                )
            }
            PackedIntegerPrimitive::LoadI16x4ZeroExtend => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::LoadI16x4ZeroExtend,
                )
            }
            PackedIntegerPrimitive::WrappingAddU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddU8x16,
                )
            }
            PackedIntegerPrimitive::MinI16x8 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MinI16x8)
            }
            PackedIntegerPrimitive::CmpGtI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpGtI16x8,
            ),
            PackedIntegerPrimitive::BitAndI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndI16x8,
            ),
            PackedIntegerPrimitive::BitAndNotI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndNotI16x8,
            ),
            PackedIntegerPrimitive::AbsDiffI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::AbsDiffI16x8,
            ),
            PackedIntegerPrimitive::WrappingMulI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingMulI16x8,
                )
            }
            PackedIntegerPrimitive::ShuffleBytesU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::ShuffleBytesU8x16,
                )
            }
            PackedIntegerPrimitive::TableLookup2U8x16 => {
                crate::body::PackedIntegerOperation::Ternary(
                    semantic_vocabulary::PackedIntegerTernaryOperation::TableLookup2U8x16,
                )
            }
            PackedIntegerPrimitive::MulAddI16x8 => crate::body::PackedIntegerOperation::Ternary(
                semantic_vocabulary::PackedIntegerTernaryOperation::MulAddI16x8,
            ),
            PackedIntegerPrimitive::MulSubI16x8 => crate::body::PackedIntegerOperation::Ternary(
                semantic_vocabulary::PackedIntegerTernaryOperation::MulSubI16x8,
            ),
            PackedIntegerPrimitive::WidenAddU8x8ToI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WidenAddU8x8ToI16x8,
                )
            }
            PackedIntegerPrimitive::WidenAddLowU8x16ToI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WidenAddLowU8x16ToI16x8,
                )
            }
            PackedIntegerPrimitive::WidenAddHighU8x16ToI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WidenAddHighU8x16ToI16x8,
                )
            }
            PackedIntegerPrimitive::WidenMulU8x8ToU16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WidenMulU8x8ToU16x8,
                )
            }
            PackedIntegerPrimitive::WidenMulAddU8x8ToU16x8 => {
                crate::body::PackedIntegerOperation::Ternary(
                    semantic_vocabulary::PackedIntegerTernaryOperation::WidenMulAddU8x8ToU16x8,
                )
            }
            PackedIntegerPrimitive::UdotAddU8x16ToU32x4 => {
                crate::body::PackedIntegerOperation::Ternary(
                    semantic_vocabulary::PackedIntegerTernaryOperation::UdotAddU8x16ToU32x4,
                )
            }
            PackedIntegerPrimitive::SdotAddI8x16ToI32x4 => {
                crate::body::PackedIntegerOperation::Ternary(
                    semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x16ToI32x4,
                )
            }
            PackedIntegerPrimitive::SdotAddI8x32ToI32x8 => {
                crate::body::PackedIntegerOperation::Ternary(
                    semantic_vocabulary::PackedIntegerTernaryOperation::SdotAddI8x32ToI32x8,
                )
            }
            PackedIntegerPrimitive::UsdotAddU8I8x16ToI32x4 => {
                crate::body::PackedIntegerOperation::Ternary(
                    semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x16ToI32x4,
                )
            }
            PackedIntegerPrimitive::UsdotAddU8I8x32ToI32x8 => {
                crate::body::PackedIntegerOperation::Ternary(
                    semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x32ToI32x8,
                )
            }
            PackedIntegerPrimitive::UsdotAddU8I8x64ToI32x16 => {
                crate::body::PackedIntegerOperation::Ternary(
                    semantic_vocabulary::PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16,
                )
            }
            PackedIntegerPrimitive::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating {
                        count: shift_count("packed rounding narrowing shift")?,
                    },
                )
            }
            PackedIntegerPrimitive::WrappingAddI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddI16x16,
                )
            }
            PackedIntegerPrimitive::WrappingSubI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubI16x16,
                )
            }
            PackedIntegerPrimitive::MulAddWordsI16x16ToI32x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::MulAddWordsI16x16ToI32x8,
                )
            }
            PackedIntegerPrimitive::WrappingAddI32x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddI32x8,
                )
            }
            PackedIntegerPrimitive::WrappingSubI32x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubI32x8,
                )
            }
            PackedIntegerPrimitive::WrappingMulI32x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingMulI32x8,
                )
            }
            PackedIntegerPrimitive::PackI32x8PairToI16x16Saturating => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::PackI32x8PairToI16x16Saturating,
                )
            }
            PackedIntegerPrimitive::NarrowPairI16x16ToU8x32Saturating => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::NarrowPairI16x16ToU8x32Saturating,
                )
            }
            PackedIntegerPrimitive::ShiftRightI16x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ShiftRightArithmeticI16x16 {
                    count: shift_count("packed shift")?,
                },
            ),
            PackedIntegerPrimitive::ShiftRightI32x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x8 {
                    count: shift_count("packed shift")?,
                },
            ),
            PackedIntegerPrimitive::ShiftRightLogicalI32x8 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftRightLogicalI32x8 {
                        count: shift_count("packed shift")?,
                    },
                )
            }
            PackedIntegerPrimitive::LoadLeI32x8 => crate::body::PackedIntegerOperation::Unary(PackedIntegerUnaryOperation::LoadLeI32x8),
            PackedIntegerPrimitive::BitcastI32x8ToU8x32 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::BitcastI32x8ToU8x32,
                )
            }
            PackedIntegerPrimitive::MinI32x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::MinI32x8,
            ),
            PackedIntegerPrimitive::MaxI32x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::MaxI32x8,
            ),
            PackedIntegerPrimitive::BitAndI32x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndI32x8,
            ),
            PackedIntegerPrimitive::BitOrI32x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrI32x8,
            ),
            PackedIntegerPrimitive::PermuteVarI32x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::PermuteVarI32x8,
            ),
            PackedIntegerPrimitive::MinI16x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::MinI16x16,
            ),
            PackedIntegerPrimitive::MaxI16x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::MaxI16x16,
            ),
            PackedIntegerPrimitive::BitOrI16x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrI16x16,
            ),
            PackedIntegerPrimitive::CmpGtI16x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpGtI16x16,
            ),
            PackedIntegerPrimitive::BitAndI16x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndI16x16,
            ),
            PackedIntegerPrimitive::BitAndNotI16x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndNotI16x16,
            ),
            PackedIntegerPrimitive::AbsDiffI16x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::AbsDiffI16x16,
            ),
            PackedIntegerPrimitive::ShiftLeftI16x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ShiftLeftI16x16 {
                    count: shift_count("packed shift")?,
                },
            ),
            PackedIntegerPrimitive::BitcastI16x16ToU8x32 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::BitcastI16x16ToU8x32,
                )
            }
            PackedIntegerPrimitive::WidenU8x16ToI16x16 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenU8x16ToI16x16,
                )
            }
            PackedIntegerPrimitive::WidenI16x8ToI32x8 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenI16x8ToI32x8,
                )
            }
            PackedIntegerPrimitive::WidenU8x8ToI32x8 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenU8x8ToI32x8,
                )
            }
            PackedIntegerPrimitive::UnpackLowBytesInLanesU8x32 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowBytesInLanesU8x32,
                )
            }
            PackedIntegerPrimitive::UnpackHighBytesInLanesU8x32 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighBytesInLanesU8x32,
                )
            }
            PackedIntegerPrimitive::UnpackLowWordsInLanesU8x32 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowWordsInLanesU8x32,
                )
            }
            PackedIntegerPrimitive::UnpackHighWordsInLanesU8x32 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighWordsInLanesU8x32,
                )
            }
            PackedIntegerPrimitive::WrappingAddU8x32 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddU8x32,
                )
            }
            PackedIntegerPrimitive::WrappingSubU8x32 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubU8x32,
                )
            }
            PackedIntegerPrimitive::BitXorU8x32 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitXorU8x32,
            ),
            PackedIntegerPrimitive::BitAndU8x32 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndU8x32,
            ),
            PackedIntegerPrimitive::BitOrU8x32 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrU8x32,
            ),
            PackedIntegerPrimitive::MinU8x32 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::MinU8x32,
            ),
            PackedIntegerPrimitive::ShuffleBytesU8x32 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::ShuffleBytesU8x32,
            ),
            PackedIntegerPrimitive::MaxU8x32 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::MaxU8x32,
            ),
            PackedIntegerPrimitive::EqualU8x32 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::EqualU8x32,
            ),
            PackedIntegerPrimitive::UnpackLowWordsInLanesI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowWordsInLanesI16x16,
                )
            }
            PackedIntegerPrimitive::UnpackHighWordsInLanesI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighWordsInLanesI16x16,
                )
            }
            PackedIntegerPrimitive::PackI32x8PairInLanesToI16x16Saturating => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::PackI32x8PairInLanesToI16x16Saturating,
                )
            }
            PackedIntegerPrimitive::UnpackLowDoublewordsInLanesI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowDoublewordsInLanesI16x16,
                )
            }
            PackedIntegerPrimitive::UnpackHighDoublewordsInLanesI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighDoublewordsInLanesI16x16,
                )
            }
            PackedIntegerPrimitive::WrappingMulI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingMulI16x16,
                )
            }
            PackedIntegerPrimitive::MulHighRoundScaleI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::MulHighRoundScaleI16x16,
                )
            }
            PackedIntegerPrimitive::MulHighI16x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::MulHighI16x16,
            ),
            PackedIntegerPrimitive::MulAddBytesU8x16I8x16SaturatingToI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::MulAddBytesU8x16I8x16SaturatingToI16x8,
                )
            }
            PackedIntegerPrimitive::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::MulAddBytesU8x32I8x32SaturatingToI16x16,
                )
            }
            PackedIntegerPrimitive::UnpackLowDwordsInLanesI32x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowDwordsInLanesI32x8,
                )
            }
            PackedIntegerPrimitive::UnpackHighDwordsInLanesI32x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighDwordsInLanesI32x8,
                )
            }
            PackedIntegerPrimitive::UnpackLowQuadwordsInLanesI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowQuadwordsInLanesI16x16,
                )
            }
            PackedIntegerPrimitive::UnpackHighQuadwordsInLanesI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighQuadwordsInLanesI16x16,
                )
            }
            PackedIntegerPrimitive::NarrowPairInLanesI16x16ToU8x32Saturating => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::NarrowPairInLanesI16x16ToU8x32Saturating,
                )
            }
            PackedIntegerPrimitive::BroadcastPairI16x4ToI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::BroadcastPairI16x4ToI16x16,
                )
            }
            PackedIntegerPrimitive::ConcatPairU8x16ToU8x32 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::ConcatPairU8x16ToU8x32,
                )
            }
            PackedIntegerPrimitive::ConcatPairI16x8ToI16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::ConcatPairI16x8ToI16x16,
                )
            }
            PackedIntegerPrimitive::WidenLowInLanesU8x32ToI16x16 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenLowInLanesU8x32ToI16x16,
                )
            }
            PackedIntegerPrimitive::WidenHighInLanesU8x32ToI16x16 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenHighInLanesU8x32ToI16x16,
                )
            }
            PackedIntegerPrimitive::LowHalfU8x32 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::LowHalfU8x32,
            ),
            PackedIntegerPrimitive::HighHalfU8x32 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::HighHalfU8x32,
            ),
            PackedIntegerPrimitive::LowHalfI16x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::LowHalfI16x16,
            ),
            PackedIntegerPrimitive::HighHalfI16x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::HighHalfI16x16,
            ),
            PackedIntegerPrimitive::LowHalfI32x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::LowHalfI32x8,
            ),
            PackedIntegerPrimitive::HighHalfI32x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::HighHalfI32x8,
            ),
            PackedIntegerPrimitive::BitOrU8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrU8x16,
            ),
            PackedIntegerPrimitive::WrappingAddI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddI32x4,
                )
            }
            PackedIntegerPrimitive::WrappingMulI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingMulI32x4,
                )
            }
            PackedIntegerPrimitive::ShiftRightI32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 {
                    count: shift_count("packed shift")?,
                },
            ),
            PackedIntegerPrimitive::WidenI16x4ToI32x4 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenI16x4ToI32x4,
                )
            }
            PackedIntegerPrimitive::NarrowI32x4ToI16x4Saturating => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating,
                )
            }
            PackedIntegerPrimitive::WrappingSubI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubI32x4,
                )
            }
            PackedIntegerPrimitive::PackI32x4PairToI16x8Saturating => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating,
                )
            }
            PackedIntegerPrimitive::Deinterleave3U8x16 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::Deinterleave3U8x16,
                )
            }
            PackedIntegerPrimitive::Interleave3U8x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::Interleave3U8x16,
            ),
            PackedIntegerPrimitive::Deinterleave4U8x16 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::Deinterleave4U8x16,
                )
            }
            PackedIntegerPrimitive::Interleave4U8x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::Interleave4U8x16,
            ),
            PackedIntegerPrimitive::Interleave4U8x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::Interleave4U8x8,
            ),
            PackedIntegerPrimitive::ConcatU8x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::ConcatU8x8,
            ),
            PackedIntegerPrimitive::NarrowPairI16x8ToU8x16Saturating => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating,
                )
            }
            PackedIntegerPrimitive::WidenDupU8x4ToI16x8 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8,
                )
            }
            PackedIntegerPrimitive::RoundingShiftRightI32x4 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 {
                        count: shift_count("packed rounding shift")?,
                    },
                )
            }
            PackedIntegerPrimitive::WidenLowI16x8ToI32x4 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4,
                )
            }
            PackedIntegerPrimitive::WidenHighI16x8ToI32x4 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4,
                )
            }
            PackedIntegerPrimitive::AbsI16x8 => {
                crate::body::PackedIntegerOperation::Unary(PackedIntegerUnaryOperation::AbsI16x8)
            }
            PackedIntegerPrimitive::AbsI8x16 => {
                crate::body::PackedIntegerOperation::Unary(PackedIntegerUnaryOperation::AbsI8x16)
            }
            PackedIntegerPrimitive::AbsI32x4 => {
                crate::body::PackedIntegerOperation::Unary(PackedIntegerUnaryOperation::AbsI32x4)
            }
            PackedIntegerPrimitive::WrappingAddU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddU32x4,
                )
            }
            PackedIntegerPrimitive::UdotU8x16ToU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UdotU8x16ToU32x4,
                )
            }
            PackedIntegerPrimitive::BitXorU64x2 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitXorU64x2,
            ),
            PackedIntegerPrimitive::ClmulStepU64x2 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::ClmulStepU64x2,
            ),
            PackedIntegerPrimitive::AddF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x4,
            ),
            PackedIntegerPrimitive::SubF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::SubF32x4,
            ),
            PackedIntegerPrimitive::MulF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MulF32x4,
            ),
            PackedIntegerPrimitive::FmaF32x4 => crate::body::PackedIntegerOperation::FloatTernary(
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x4,
            ),
            PackedIntegerPrimitive::FmaF64x2 => crate::body::PackedIntegerOperation::FloatTernary(
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF64x2,
            ),
            PackedIntegerPrimitive::BitSelectF32x4 => {
                crate::body::PackedIntegerOperation::FloatTernary(
                    semantic_vocabulary::PackedFloatTernaryOperation::BitSelectF32x4,
                )
            }
            PackedIntegerPrimitive::CmpEqU8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpEqU8x16,
            ),
            PackedIntegerPrimitive::CmpGtI8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpGtI8x16,
            ),
            PackedIntegerPrimitive::BitAndU8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndU8x16,
            ),
            PackedIntegerPrimitive::MovemaskU8x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::MovemaskU8x16,
            ),
            PackedIntegerPrimitive::MovemaskU32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::MovemaskU32x4,
            ),
            PackedIntegerPrimitive::MovemaskU64x2 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::MovemaskU64x2,
            ),
            PackedIntegerPrimitive::LoadLeU32x4 => {
                crate::body::PackedIntegerOperation::Unary(PackedIntegerUnaryOperation::LoadLeU32x4)
            }
            PackedIntegerPrimitive::UnpackLowDoublewordsU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4,
                )
            }
            PackedIntegerPrimitive::UnpackHighDoublewordsU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4,
                )
            }
            PackedIntegerPrimitive::UnpackLowQuadwordsU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4,
                )
            }
            PackedIntegerPrimitive::UnpackHighQuadwordsU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4,
                )
            }
            PackedIntegerPrimitive::UnpackLowDoublewordsI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowDoublewordsI32x4,
                )
            }
            PackedIntegerPrimitive::UnpackHighDoublewordsI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighDoublewordsI32x4,
                )
            }
            PackedIntegerPrimitive::UnpackLowQuadwordsI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowQuadwordsI32x4,
                )
            }
            PackedIntegerPrimitive::UnpackHighQuadwordsI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighQuadwordsI32x4,
                )
            }
            PackedIntegerPrimitive::ShiftLeftU32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ShiftLeftU32x4 {
                    count: shift_count("packed shift")?,
                },
            ),
            PackedIntegerPrimitive::ShiftRightLogicalU32x4 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 {
                        count: shift_count("packed shift")?,
                    },
                )
            }
            PackedIntegerPrimitive::ShiftLeftI32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ShiftLeftI32x4 {
                    count: shift_count("packed shift")?,
                },
            ),
            PackedIntegerPrimitive::ShiftRightLogicalI32x4 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftRightLogicalI32x4 {
                        count: shift_count("packed shift")?,
                    },
                )
            }
            PackedIntegerPrimitive::BitAndU32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndU32x4,
            ),
            PackedIntegerPrimitive::BitAndNotU32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndNotU32x4,
            ),
            PackedIntegerPrimitive::BitXorU32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitXorU32x4,
            ),
            PackedIntegerPrimitive::BitOrU32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrU32x4,
            ),
            PackedIntegerPrimitive::BitAndI32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndI32x4,
            ),
            PackedIntegerPrimitive::BitAndNotI32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndNotI32x4,
            ),
            PackedIntegerPrimitive::BitOrI32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrI32x4,
            ),
            PackedIntegerPrimitive::BitXorI32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitXorI32x4,
            ),
            PackedIntegerPrimitive::BitOrI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrI16x8,
            ),
            PackedIntegerPrimitive::BitXorI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitXorI16x8,
            ),
            PackedIntegerPrimitive::BitAndU16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndU16x8,
            ),
            PackedIntegerPrimitive::BitAndNotU16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndNotU16x8,
            ),
            PackedIntegerPrimitive::BitOrU16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrU16x8,
            ),
            PackedIntegerPrimitive::BitXorU16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitXorU16x8,
            ),
            PackedIntegerPrimitive::BitAndI8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndI8x16,
            ),
            PackedIntegerPrimitive::BitAndNotI8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndNotI8x16,
            ),
            PackedIntegerPrimitive::BitOrI8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrI8x16,
            ),
            PackedIntegerPrimitive::BitXorI8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitXorI8x16,
            ),
            PackedIntegerPrimitive::BitAndNotU8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndNotU8x16,
            ),
            PackedIntegerPrimitive::AddF32x8 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x8,
            ),
            PackedIntegerPrimitive::AddF32x16 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x16,
            ),
            PackedIntegerPrimitive::SubF32x8 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::SubF32x8,
            ),
            PackedIntegerPrimitive::MulF32x8 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MulF32x8,
            ),
            PackedIntegerPrimitive::MulF32x16 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MulF32x16,
            ),
            PackedIntegerPrimitive::MinF32x8 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MinF32x8,
            ),
            PackedIntegerPrimitive::MaxF32x8 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x8,
            ),
            PackedIntegerPrimitive::ConvertF32x8ToI32x8Saturating => {
                crate::body::PackedIntegerOperation::FloatUnary(
                    semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToI32x8Saturating,
                )
            }
            PackedIntegerPrimitive::ConvertI32x8ToF32x8 => {
                crate::body::PackedIntegerOperation::FloatUnary(
                    semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x8ToF32x8,
                )
            }
            PackedIntegerPrimitive::FmaF32x8 => crate::body::PackedIntegerOperation::FloatTernary(
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x8,
            ),
            PackedIntegerPrimitive::FmaF32x16 => crate::body::PackedIntegerOperation::FloatTernary(
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x16,
            ),
            PackedIntegerPrimitive::SplatF32x8 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::SplatF32x8,
            ),
            PackedIntegerPrimitive::HsumF32x8 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x8,
            ),
            PackedIntegerPrimitive::WrappingSubU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubU8x16,
                )
            }
            PackedIntegerPrimitive::MinU8x16 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MinU8x16)
            }
            PackedIntegerPrimitive::MaxU8x16 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MaxU8x16)
            }
            PackedIntegerPrimitive::CmpEqU32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpEqU32x4,
            ),
            PackedIntegerPrimitive::CmpGtI32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpGtI32x4,
            ),
            PackedIntegerPrimitive::DivF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::DivF32x4,
            ),
            PackedIntegerPrimitive::AddF64x2 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::AddF64x2,
            ),
            PackedIntegerPrimitive::SubF64x2 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::SubF64x2,
            ),
            PackedIntegerPrimitive::MulF64x2 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MulF64x2,
            ),
            PackedIntegerPrimitive::DivF64x2 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::DivF64x2,
            ),
            PackedIntegerPrimitive::CmpEqF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF32x4,
            ),
            PackedIntegerPrimitive::CmpLtF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF32x4,
            ),
            PackedIntegerPrimitive::CmpLeF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF32x4,
            ),
            PackedIntegerPrimitive::CmpEqF64x2 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::CmpEqF64x2,
            ),
            PackedIntegerPrimitive::CmpLtF64x2 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLtF64x2,
            ),
            PackedIntegerPrimitive::CmpLeF64x2 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::CmpLeF64x2,
            ),
            PackedIntegerPrimitive::MinF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MinF32x4,
            ),
            PackedIntegerPrimitive::MaxF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MaxF32x4,
            ),
            PackedIntegerPrimitive::MinF64x2 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MinF64x2,
            ),
            PackedIntegerPrimitive::MaxF64x2 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MaxF64x2,
            ),
            PackedIntegerPrimitive::SqrtF32x4 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::SqrtF32x4,
            ),
            PackedIntegerPrimitive::NegF32x4 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::NegF32x4,
            ),
            PackedIntegerPrimitive::ShuffleF32x4 => {
                crate::body::PackedIntegerOperation::FloatUnary(
                    semantic_vocabulary::PackedFloatUnaryOperation::ShuffleF32x4 {
                        control: shift_count("vpshufd_f32x4")?,
                    },
                )
            }
            PackedIntegerPrimitive::SqrtF64x2 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::SqrtF64x2,
            ),
            PackedIntegerPrimitive::ConvertI32x4ToF32x4 => {
                crate::body::PackedIntegerOperation::FloatUnary(
                    semantic_vocabulary::PackedFloatUnaryOperation::ConvertI32x4ToF32x4,
                )
            }
            PackedIntegerPrimitive::ConvertF32x4ToI32x4Saturating => {
                crate::body::PackedIntegerOperation::FloatUnary(
                    semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToI32x4Saturating,
                )
            }
            PackedIntegerPrimitive::ShiftLeftI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ShiftLeftI16x8 {
                    count: shift_count("vpsllw")?,
                },
            ),
            PackedIntegerPrimitive::ConvertF16x4ToF32x4 => {
                crate::body::PackedIntegerOperation::FloatUnary(
                    semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x4ToF32x4,
                )
            }
            PackedIntegerPrimitive::ConvertF16x8ToF32x8 => {
                crate::body::PackedIntegerOperation::FloatUnary(
                    semantic_vocabulary::PackedFloatUnaryOperation::ConvertF16x8ToF32x8,
                )
            }
            PackedIntegerPrimitive::ConvertF32x4ToF16x4 => {
                crate::body::PackedIntegerOperation::FloatUnary(
                    semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x4ToF16x4,
                )
            }
            PackedIntegerPrimitive::ConvertF32x8ToF16x8 => {
                crate::body::PackedIntegerOperation::FloatUnary(
                    semantic_vocabulary::PackedFloatUnaryOperation::ConvertF32x8ToF16x8,
                )
            }
            PackedIntegerPrimitive::ShiftRightLogicalI16x8 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftRightLogicalI16x8 {
                        count: shift_count("vpsrlw")?,
                    },
                )
            }
            PackedIntegerPrimitive::ShiftLeftU64x2 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ShiftLeftU64x2 {
                    count: shift_count("vpsllq")?,
                },
            ),
            PackedIntegerPrimitive::ShiftRightLogicalU64x2 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftRightLogicalU64x2 {
                        count: shift_count("vpsrlq")?,
                    },
                )
            }
            PackedIntegerPrimitive::ShiftLeftBytesU8x16 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftLeftBytesU8x16 {
                        count: shift_count("vpslldq")?,
                    },
                )
            }
            PackedIntegerPrimitive::ShiftRightBytesU8x16 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftRightBytesU8x16 {
                        count: shift_count("vpsrldq")?,
                    },
                )
            }
            PackedIntegerPrimitive::AlignRightBytesU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::AlignRightBytesU8x16 {
                        count: shift_count("vpalignr")?,
                    },
                )
            }
            PackedIntegerPrimitive::AlignRightBytesU8x32 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::AlignRightBytesU8x32 {
                        count: shift_count("vpalignr_u8x32")?,
                    },
                )
            }
            PackedIntegerPrimitive::Permute2x128I16x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::Permute2x128I16x16 {
                        imm: shift_count("vperm2i128_i16x16")?,
                    },
                )
            }
            PackedIntegerPrimitive::ShuffleU32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ShuffleU32x4 {
                    control: shift_count("vpshufd")?,
                },
            ),
            PackedIntegerPrimitive::MulHighI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::MulHighI16x8,
            ),
            PackedIntegerPrimitive::MulHighRoundScaleI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::MulHighRoundScaleI16x8,
                )
            }
            PackedIntegerPrimitive::WrappingAddU64x2 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddU64x2,
                )
            }
            PackedIntegerPrimitive::WrappingSubU64x2 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubU64x2,
                )
            }
            PackedIntegerPrimitive::MaxI16x8 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MaxI16x8)
            }
            PackedIntegerPrimitive::CmpEqI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpEqI16x8,
            ),
            PackedIntegerPrimitive::WrappingSubU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubU32x4,
                )
            }
            PackedIntegerPrimitive::SaturatingAddU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::SaturatingAddU8x16,
                )
            }
            PackedIntegerPrimitive::SaturatingSubU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::SaturatingSubU8x16,
                )
            }
            PackedIntegerPrimitive::SaturatingAddI8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::SaturatingAddI8x16,
                )
            }
            PackedIntegerPrimitive::SaturatingSubI8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::SaturatingSubI8x16,
                )
            }
            PackedIntegerPrimitive::SaturatingAddI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::SaturatingAddI16x8,
                )
            }
            PackedIntegerPrimitive::SaturatingSubI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::SaturatingSubI16x8,
                )
            }
            PackedIntegerPrimitive::SaturatingAddU16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::SaturatingAddU16x8,
                )
            }
            PackedIntegerPrimitive::SaturatingSubU16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::SaturatingSubU16x8,
                )
            }
            PackedIntegerPrimitive::MinI8x16 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MinI8x16)
            }
            PackedIntegerPrimitive::MaxI8x16 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MaxI8x16)
            }
            PackedIntegerPrimitive::MinU16x8 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MinU16x8)
            }
            PackedIntegerPrimitive::MaxU16x8 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MaxU16x8)
            }
            PackedIntegerPrimitive::MinI32x4 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MinI32x4)
            }
            PackedIntegerPrimitive::MaxI32x4 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MaxI32x4)
            }
            PackedIntegerPrimitive::MinU32x4 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MinU32x4)
            }
            PackedIntegerPrimitive::MaxU32x4 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MaxU32x4)
            }
            PackedIntegerPrimitive::AvgU8x16 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::AvgU8x16)
            }
            PackedIntegerPrimitive::AvgU8x8 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::AvgU8x8)
            }
            PackedIntegerPrimitive::AvgU16x8 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::AvgU16x8)
            }
            PackedIntegerPrimitive::MulHighU16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::MulHighU16x8,
            ),
            PackedIntegerPrimitive::MulAddWordsToI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::MulAddWordsToI32x4,
                )
            }
            PackedIntegerPrimitive::CmpEqU64x2 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpEqU64x2,
            ),
            PackedIntegerPrimitive::CmpGtI64x2 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpGtI64x2,
            ),
            PackedIntegerPrimitive::CmpGeU16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpGeU16x8,
            ),
            PackedIntegerPrimitive::CmpGtU16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpGtU16x8,
            ),
            PackedIntegerPrimitive::SubHalvingU16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::SubHalvingU16x8,
            ),
            PackedIntegerPrimitive::ShiftLanesI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::ShiftLanesI16x8,
            ),
            PackedIntegerPrimitive::ShiftLanesU16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::ShiftLanesU16x8,
            ),
            PackedIntegerPrimitive::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating {
                        count: shift_count("vsqrshrun_i16x8")?,
                    },
                )
            }
            PackedIntegerPrimitive::ReduceAddU8x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceAddU8x16,
            ),
            PackedIntegerPrimitive::ReduceMinU8x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceMinU8x16,
            ),
            PackedIntegerPrimitive::ReduceMaxU8x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceMaxU8x16,
            ),
            PackedIntegerPrimitive::ReduceAddI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceAddI16x8,
            ),
            PackedIntegerPrimitive::ReduceMinI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceMinI16x8,
            ),
            PackedIntegerPrimitive::ReduceMaxI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceMaxI16x8,
            ),
            PackedIntegerPrimitive::ReduceMinU16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceMinU16x8,
            ),
            PackedIntegerPrimitive::ReduceMaxU16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceMaxU16x8,
            ),
            PackedIntegerPrimitive::ReduceAddI32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceAddI32x4,
            ),
            PackedIntegerPrimitive::ReduceMinI32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceMinI32x4,
            ),
            PackedIntegerPrimitive::ReduceMaxI32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceMaxI32x4,
            ),
            PackedIntegerPrimitive::ReduceMinU32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceMinU32x4,
            ),
            PackedIntegerPrimitive::ReduceMaxU32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::ReduceMaxU32x4,
            ),
            PackedIntegerPrimitive::LoadLeI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::LoadLeI16x8,
            ),
            PackedIntegerPrimitive::StoreLeI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::StoreLeI16x8,
            ),
            PackedIntegerPrimitive::LoadLeU16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::LoadLeU16x8,
            ),
            PackedIntegerPrimitive::StoreLeU16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::StoreLeU16x8,
            ),
            PackedIntegerPrimitive::LoadLeI32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::LoadLeI32x4,
            ),
            PackedIntegerPrimitive::StoreLeI32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::StoreLeI32x4,
            ),
            PackedIntegerPrimitive::StoreLeU32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::StoreLeU32x4,
            ),
            PackedIntegerPrimitive::CastU16x8ToI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::CastU16x8ToI16x8,
            ),
            PackedIntegerPrimitive::CastI16x8ToU16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::CastI16x8ToU16x8,
            ),
            PackedIntegerPrimitive::CastU32x4ToI32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::CastU32x4ToI32x4,
            ),
            PackedIntegerPrimitive::CastI32x4ToU32x4 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::CastI32x4ToU32x4,
            ),
            PackedIntegerPrimitive::CastU64x2ToU8x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::CastU64x2ToU8x16,
            ),
            PackedIntegerPrimitive::CastU8x16ToU64x2 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::CastU8x16ToU64x2,
            ),
            PackedIntegerPrimitive::UnpackLowBytesU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowBytesU8x16,
                )
            }
            PackedIntegerPrimitive::UnpackHighBytesU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighBytesU8x16,
                )
            }
            PackedIntegerPrimitive::UnpackLowWordsU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowWordsU8x16,
                )
            }
            PackedIntegerPrimitive::UnpackHighWordsU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighWordsU8x16,
                )
            }
            PackedIntegerPrimitive::UnpackLowDoublewordsU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowDoublewordsU8x16,
                )
            }
            PackedIntegerPrimitive::UnpackHighDoublewordsU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighDoublewordsU8x16,
                )
            }
            PackedIntegerPrimitive::UnpackLowQuadwordsU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowQuadwordsU8x16,
                )
            }
            PackedIntegerPrimitive::UnpackHighQuadwordsU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighQuadwordsU8x16,
                )
            }
            PackedIntegerPrimitive::AbsF32x4 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::AbsF32x4,
            ),
            PackedIntegerPrimitive::AbsF64x2 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::AbsF64x2,
            ),
            PackedIntegerPrimitive::NegF64x2 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::NegF64x2,
            ),
            PackedIntegerPrimitive::HsumF32x4 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::HsumF32x4,
            ),
            PackedIntegerPrimitive::HminF32x4 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::HminF32x4,
            ),
            PackedIntegerPrimitive::HmaxF32x4 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::HmaxF32x4,
            ),
            PackedIntegerPrimitive::HsumF64x2 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::HsumF64x2,
            ),
            PackedIntegerPrimitive::HminF64x2 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::HminF64x2,
            ),
            PackedIntegerPrimitive::HmaxF64x2 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::HmaxF64x2,
            ),
            PackedIntegerPrimitive::LoadLeF32x4 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF32x4,
            ),
            PackedIntegerPrimitive::StoreLeF32x4 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF32x4,
            ),
            PackedIntegerPrimitive::LoadLeF64x2 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::LoadLeF64x2,
            ),
            PackedIntegerPrimitive::StoreLeF64x2 => crate::body::PackedIntegerOperation::FloatUnary(
                semantic_vocabulary::PackedFloatUnaryOperation::StoreLeF64x2,
            ),
        };
        Ok(operation)
    }

    pub(super) fn read_primitive_loans(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        signature: &crate::body::Signature,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<Vec<Expression>> {
        if arguments.len() != signature.parameters.len()
            || signature.borrowed.len() != signature.parameters.len()
        {
            return Err(crate::reject(
                id,
                source,
                "primitive operand count mismatch",
            ));
        }
        let free = self.machine_lifetimes(target);
        let mut bound = crate::read::regions::Substitution::new();
        let mut operands = Vec::with_capacity(arguments.len());
        for (position, argument) in arguments.iter().enumerate() {
            let declared = signature.parameters[position];
            let borrowed = &signature.borrowed[position];
            let contextual = self.argument_context(declared, &free, &bound);
            let (mut lent, _) = self.lent(id, slots, *argument, borrowed, contextual)?;
            lent.result = self.borrowed_argument_type(id, slots, &lent, contextual, borrowed)?;
            let ExpressionKind::Borrow { place, .. } = &lent.kind else {
                return Err(crate::reject(
                    id,
                    argument_source(&lent),
                    "primitive operand must borrow its declared storage",
                ));
            };
            let actual = self.loan_regions(id, slots, place)?;
            let site = Some(crate::read::regions::CallRegionSite {
                origin: argument_source(&lent),
                fixed: &[],
            });
            self.unify_regions(id, site, &free, borrowed.regions, actual, &mut bound)?;
            if let Some(actual) = lent.result {
                self.unify(id, site, &free, declared, actual, &mut bound)?;
            }
            let expected = self.substitute(declared, &bound);
            if !self.call_argument_agrees(id, lent.result, expected, false) {
                return Err(self.mistyped(
                    id,
                    argument_source(&lent),
                    crate::read::rejections::Destination::Parameter,
                    Some(expected),
                    lent.result,
                    "primitive operand",
                ));
            }
            operands.push(lent);
        }
        self.check_lent_actuals(id, slots, &operands)?;
        Ok(operands)
    }

    /// A lexical helper uses its enclosing declaration's exact static binders.
    /// The same tuple reader handles both explicit and inherited applications.
    pub(super) fn inherited_application_arguments(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<Option<crate::read::applications::ApplicationArguments<'t>>> {
        if !self.checking_generic_entry(id) {
            return Ok(None);
        }
        let Some(caller) = self.symbols.get(id).copied() else {
            return Ok(None);
        };
        let Some(machine) = self.typed.machine_by_symbol(target) else {
            return Ok(None);
        };
        let parameters = self.typed.machine_type_parameters(machine);
        // Siblings and recursive helpers inherit the same declarations too.
        // Match those declarations, rather than requiring the caller to own
        // the callee; ordinary visibility still controls which helper is callable.
        if (parameters.is_empty() && !self.shares_enclosing_map(id, target))
            || !machine.conformance_bounds.is_empty()
            || !parameters.iter().all(|parameter| {
                self.typed.symbols.get(parameter.symbol).parent != target
                    && self
                        .typed
                        .declaration_type_parameters(caller)
                        .iter()
                        .any(|actual| actual == parameter)
            })
        {
            return Ok(None);
        }
        // The theorem and this lexical step share the very same mathematical
        // binders. Its open declaration checks the step at those binders.
        if self.open_type_template(machine) && self.in_named_law(machine) {
            return Ok(None);
        }
        self.application_arguments(
            id,
            caller,
            target,
            StaticMachineApplicationHandle::invalid(),
            &[],
        )
        .map(Some)
    }

    /// Resolve the same exact entry identity for direct and selected calls.
    /// Selection decides which contract is exposed; it does not change which
    /// source machine owns this entry state.
    pub(in crate::read) fn call_target_symbol(
        &self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<SymbolHandle> {
        Ok(match self.typed.symbols.get(target).kind {
            SymbolKind::Machine => target,
            SymbolKind::State => {
                let parent = self.typed.symbols.get(target).parent;
                let (_, state) = self.declaration(id, parent)?;
                if state.symbol != target {
                    return Err(crate::read::rejections::call_inside_a_machine_body(id));
                }
                parent
            }
            other => {
                return Err(identity(
                    id,
                    format!(
                        "call target has unexpected symbol kind `{}`",
                        symbol_kind(other)
                    ),
                ));
            }
        })
    }
}
