use semantic_vocabulary::{PackedIntegerBinaryOperation as BinaryOp, PlaceId};
use terminal_psi::StructuralArgument;

use super::super::integer::BitwiseOp;
use super::super::{
    AUXILIARY, Instruction, RIGHT_SCRATCH, SCRATCH, STRIDE, Selector, TEMP1, TEMP2, TEMP3, TEMP5,
    TEMP6, TEMP7,
};
use super::{P0, P1, P2, P3, P4, P5, P6, P7, P8, P9, PackedLaneBinOp};

impl Selector<'_> {
    pub(in super::super) fn packed_integer_binary(
        &mut self,
        result_place: PlaceId,
        operation: BinaryOp,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), String> {
        match operation {
            BinaryOp::BitOrU8x16
            | BinaryOp::BitOrI8x16
            | BinaryOp::BitOrU16x8
            | BinaryOp::BitOrI16x8
            | BinaryOp::BitOrU32x4
            | BinaryOp::BitOrI32x4 => {
                self.emit_packed_bitwise_words(result_place, left, right, 2, BitwiseOp::Or, false)
            }
            BinaryOp::BitAndU8x16
            | BinaryOp::BitAndI8x16
            | BinaryOp::BitAndU16x8
            | BinaryOp::BitAndI16x8
            | BinaryOp::BitAndU32x4
            | BinaryOp::BitAndI32x4 => {
                self.emit_packed_bitwise_words(result_place, left, right, 2, BitwiseOp::And, false)
            }
            BinaryOp::BitXorI8x16
            | BinaryOp::BitXorU16x8
            | BinaryOp::BitXorI16x8
            | BinaryOp::BitXorU32x4
            | BinaryOp::BitXorI32x4
            | BinaryOp::BitXorU64x2 => {
                self.emit_packed_bitwise_words(result_place, left, right, 2, BitwiseOp::Xor, false)
            }
            BinaryOp::BitAndNotU8x16
            | BinaryOp::BitAndNotI8x16
            | BinaryOp::BitAndNotU16x8
            | BinaryOp::BitAndNotI16x8
            | BinaryOp::BitAndNotU32x4
            | BinaryOp::BitAndNotI32x4 => {
                self.emit_packed_bitwise_words(result_place, left, right, 2, BitwiseOp::And, true)
            }
            BinaryOp::BitOrU8x32
            | BinaryOp::BitOrU16x16
            | BinaryOp::BitOrI16x16
            | BinaryOp::BitOrI32x8
            | BinaryOp::BitOrI64x4 => {
                self.emit_packed_bitwise_words(result_place, left, right, 4, BitwiseOp::Or, false)
            }
            BinaryOp::BitAndU8x32
            | BinaryOp::BitAndU16x16
            | BinaryOp::BitAndI16x16
            | BinaryOp::BitAndI32x8
            | BinaryOp::BitAndI64x4 => {
                self.emit_packed_bitwise_words(result_place, left, right, 4, BitwiseOp::And, false)
            }
            BinaryOp::BitXorU8x32 | BinaryOp::BitXorU16x16 | BinaryOp::BitXorI64x4 => {
                self.emit_packed_bitwise_words(result_place, left, right, 4, BitwiseOp::Xor, false)
            }
            BinaryOp::BitAndNotU8x32 | BinaryOp::BitAndNotI16x16 => {
                self.emit_packed_bitwise_words(result_place, left, right, 4, BitwiseOp::And, true)
            }
            BinaryOp::BitOrI8x64 | BinaryOp::BitOrU16x32 | BinaryOp::BitOrI64x8 => {
                self.emit_packed_bitwise_words(result_place, left, right, 8, BitwiseOp::Or, false)
            }
            BinaryOp::BitAndI8x64 | BinaryOp::BitAndU16x32 | BinaryOp::BitAndI64x8 => {
                self.emit_packed_bitwise_words(result_place, left, right, 8, BitwiseOp::And, false)
            }
            BinaryOp::BitXorI8x64 | BinaryOp::BitXorU16x32 | BinaryOp::BitXorI64x8 => {
                self.emit_packed_bitwise_words(result_place, left, right, 8, BitwiseOp::Xor, false)
            }
            BinaryOp::ConcatPairU8x16ToU8x32
            | BinaryOp::ConcatPairI16x8ToI16x16
            | BinaryOp::ConcatPairI32x4ToI32x8 => {
                self.resolve_packed_argument(left)?;
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Load(P0, TEMP1),
                    Instruction::Add(TEMP1, STRIDE),
                    Instruction::Load(P1, TEMP1),
                ]);
                self.resolve_packed_argument(right)?;
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Load(P2, TEMP1),
                    Instruction::Add(TEMP1, STRIDE),
                    Instruction::Load(P3, TEMP1),
                ]);
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Store(SCRATCH, P0),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P1),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P2),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P3),
                ]);
                Ok(())
            }
            BinaryOp::UnpackLowQuadwordsU8x16
            | BinaryOp::UnpackHighQuadwordsU8x16
            | BinaryOp::UnpackLowQuadwordsU32x4
            | BinaryOp::UnpackHighQuadwordsU32x4
            | BinaryOp::UnpackLowQuadwordsI32x4
            | BinaryOp::UnpackHighQuadwordsI32x4 => {
                let high = matches!(
                    operation,
                    BinaryOp::UnpackHighQuadwordsU8x16
                        | BinaryOp::UnpackHighQuadwordsU32x4
                        | BinaryOp::UnpackHighQuadwordsI32x4
                );
                self.resolve_packed_argument(left)?;
                if high {
                    self.code.push(Instruction::Add(SCRATCH, STRIDE));
                }
                self.code.push(Instruction::Load(P0, SCRATCH));
                self.resolve_packed_argument(right)?;
                if high {
                    self.code.push(Instruction::Add(SCRATCH, STRIDE));
                }
                self.code.push(Instruction::Load(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Store(SCRATCH, P0),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P1),
                ]);
                Ok(())
            }
            BinaryOp::WrappingAddU8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                false,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddU8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                false,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddI8x64 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                64,
                true,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddU16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                false,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddI16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                true,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddU16x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                32,
                false,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddU32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                false,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddI32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                true,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddI32x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                8,
                true,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddU64x2 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                8,
                2,
                false,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddI64x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                8,
                4,
                true,
                PackedLaneBinOp::WrappingAdd,
            ),
            BinaryOp::WrappingAddI64x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                8,
                8,
                true,
                PackedLaneBinOp::WrappingAdd,
            ),

            BinaryOp::WrappingSubU8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                false,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubU8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                false,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubI8x64 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                64,
                true,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubU16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                false,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubI16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                true,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubU16x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                32,
                false,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubU32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                false,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubI32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                true,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubI32x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                8,
                true,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubU64x2 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                8,
                2,
                false,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubI64x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                8,
                4,
                true,
                PackedLaneBinOp::WrappingSub,
            ),
            BinaryOp::WrappingSubI64x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                8,
                8,
                true,
                PackedLaneBinOp::WrappingSub,
            ),

            BinaryOp::WrappingMulI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::WrappingMul,
            ),
            BinaryOp::WrappingMulU16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                false,
                PackedLaneBinOp::WrappingMul,
            ),
            BinaryOp::WrappingMulI16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                true,
                PackedLaneBinOp::WrappingMul,
            ),
            BinaryOp::WrappingMulU16x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                32,
                false,
                PackedLaneBinOp::WrappingMul,
            ),
            BinaryOp::WrappingMulI32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                true,
                PackedLaneBinOp::WrappingMul,
            ),
            BinaryOp::WrappingMulI32x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                8,
                true,
                PackedLaneBinOp::WrappingMul,
            ),

            BinaryOp::SaturatingAddU8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                false,
                PackedLaneBinOp::SaturatingAdd,
            ),
            BinaryOp::SaturatingAddI8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                true,
                PackedLaneBinOp::SaturatingAdd,
            ),
            BinaryOp::SaturatingAddU8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                false,
                PackedLaneBinOp::SaturatingAdd,
            ),
            BinaryOp::SaturatingAddI8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                true,
                PackedLaneBinOp::SaturatingAdd,
            ),
            BinaryOp::SaturatingAddI8x64 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                64,
                true,
                PackedLaneBinOp::SaturatingAdd,
            ),
            BinaryOp::SaturatingAddU16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                false,
                PackedLaneBinOp::SaturatingAdd,
            ),
            BinaryOp::SaturatingAddI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::SaturatingAdd,
            ),
            BinaryOp::SaturatingAddU16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                false,
                PackedLaneBinOp::SaturatingAdd,
            ),
            BinaryOp::SaturatingAddU16x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                32,
                false,
                PackedLaneBinOp::SaturatingAdd,
            ),

            BinaryOp::SaturatingSubU8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                false,
                PackedLaneBinOp::SaturatingSub,
            ),
            BinaryOp::SaturatingSubI8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                true,
                PackedLaneBinOp::SaturatingSub,
            ),
            BinaryOp::SaturatingSubU8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                false,
                PackedLaneBinOp::SaturatingSub,
            ),
            BinaryOp::SaturatingSubI8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                true,
                PackedLaneBinOp::SaturatingSub,
            ),
            BinaryOp::SaturatingSubI8x64 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                64,
                true,
                PackedLaneBinOp::SaturatingSub,
            ),
            BinaryOp::SaturatingSubU16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                false,
                PackedLaneBinOp::SaturatingSub,
            ),
            BinaryOp::SaturatingSubI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::SaturatingSub,
            ),
            BinaryOp::SaturatingSubU16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                false,
                PackedLaneBinOp::SaturatingSub,
            ),
            BinaryOp::SaturatingSubU16x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                32,
                false,
                PackedLaneBinOp::SaturatingSub,
            ),

            BinaryOp::MinU8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                false,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinI8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                true,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinU8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                false,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinI8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                true,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinI8x64 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                64,
                true,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinU16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                false,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinU16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                false,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinI16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                true,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinU16x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                32,
                false,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinU32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                false,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinI32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                true,
                PackedLaneBinOp::Min,
            ),
            BinaryOp::MinI32x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                8,
                true,
                PackedLaneBinOp::Min,
            ),

            BinaryOp::MaxU8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                false,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxI8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                true,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxU8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                false,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxI8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                true,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxI8x64 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                64,
                true,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxU16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                false,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxU16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                false,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxI16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                true,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxU16x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                32,
                false,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxU32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                false,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxI32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                true,
                PackedLaneBinOp::Max,
            ),
            BinaryOp::MaxI32x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                8,
                true,
                PackedLaneBinOp::Max,
            ),

            BinaryOp::CmpEqU8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                false,
                PackedLaneBinOp::CmpEq,
            ),
            BinaryOp::EqualU8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                false,
                PackedLaneBinOp::CmpEq,
            ),
            BinaryOp::CmpEqI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::CmpEq,
            ),
            BinaryOp::CmpEqU16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                false,
                PackedLaneBinOp::CmpEq,
            ),
            BinaryOp::CmpEqU32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                false,
                PackedLaneBinOp::CmpEq,
            ),
            BinaryOp::CmpEqU64x2 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                8,
                2,
                false,
                PackedLaneBinOp::CmpEq,
            ),
            BinaryOp::CmpEqI64x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                8,
                4,
                true,
                PackedLaneBinOp::CmpEq,
            ),

            BinaryOp::CmpGtI8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                true,
                PackedLaneBinOp::CmpGt,
            ),
            BinaryOp::CmpGtI8x32 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                32,
                true,
                PackedLaneBinOp::CmpGt,
            ),
            BinaryOp::CmpGtU16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                false,
                PackedLaneBinOp::CmpGt,
            ),
            BinaryOp::CmpGtI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::CmpGt,
            ),
            BinaryOp::CmpGtI16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                true,
                PackedLaneBinOp::CmpGt,
            ),
            BinaryOp::CmpGtI32x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                4,
                4,
                true,
                PackedLaneBinOp::CmpGt,
            ),
            BinaryOp::CmpGtI64x2 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                8,
                2,
                true,
                PackedLaneBinOp::CmpGt,
            ),
            BinaryOp::CmpGtI64x4 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                8,
                4,
                true,
                PackedLaneBinOp::CmpGt,
            ),

            BinaryOp::CmpGeU16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                false,
                PackedLaneBinOp::CmpGe,
            ),

            BinaryOp::AbsDiffI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::AbsDiff,
            ),
            BinaryOp::AbsDiffI16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                true,
                PackedLaneBinOp::AbsDiff,
            ),

            BinaryOp::AvgU8x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                8,
                false,
                PackedLaneBinOp::Avg,
            ),
            BinaryOp::AvgU8x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                1,
                16,
                false,
                PackedLaneBinOp::Avg,
            ),
            BinaryOp::AvgU16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                false,
                PackedLaneBinOp::Avg,
            ),

            BinaryOp::ShuffleBytesU8x16 => {
                // `out[i] = if right[i] < 16 { left[right[i]] } else { 0 }`.
                self.resolve_packed_argument(left)?;
                self.code.push(Instruction::Mov(P0, SCRATCH));
                self.resolve_packed_argument(right)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Mov(TEMP5, P0),      // left base (stays fixed)
                    Instruction::Mov(TEMP6, P1),      // right ptr
                    Instruction::Mov(TEMP7, SCRATCH), // dst ptr
                ]);

                let loop_head = self.label();
                let in_range = self.label();
                let store_label = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(TEMP1, 16), // remaining count
                    Instruction::Imm(TEMP2, 1),  // step 1
                    Instruction::Imm(TEMP3, 16), // bound 16
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(TEMP1, done),
                    Instruction::LoadByte(SCRATCH, TEMP6),
                    Instruction::JumpLess(SCRATCH, TEMP3, in_range),
                    Instruction::Imm(AUXILIARY, 0),
                    Instruction::Jump(store_label),
                    Instruction::Label(in_range),
                    Instruction::Add(SCRATCH, TEMP5),
                    Instruction::LoadByte(AUXILIARY, SCRATCH),
                    Instruction::Label(store_label),
                    Instruction::StoreByte(TEMP7, AUXILIARY),
                    Instruction::Add(TEMP6, TEMP2),
                    Instruction::Add(TEMP7, TEMP2),
                    Instruction::Sub(TEMP1, TEMP2),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            BinaryOp::ConcatU8x8 => {
                self.resolve_packed_argument(left)?;
                self.code.push(Instruction::Load(P0, SCRATCH));
                self.resolve_packed_argument(right)?;
                self.code.push(Instruction::Load(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Store(SCRATCH, P0),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P1),
                ]);
                Ok(())
            }
            BinaryOp::UnpackLowBytesU8x16 => {
                self.emit_packed_unpack(result_place, left, right, 1, false, 1)
            }
            BinaryOp::UnpackHighBytesU8x16 => {
                self.emit_packed_unpack(result_place, left, right, 1, true, 1)
            }
            BinaryOp::UnpackLowWordsU8x16 => {
                self.emit_packed_unpack(result_place, left, right, 2, false, 1)
            }
            BinaryOp::UnpackHighWordsU8x16 => {
                self.emit_packed_unpack(result_place, left, right, 2, true, 1)
            }
            BinaryOp::UnpackLowDoublewordsU8x16
            | BinaryOp::UnpackLowDoublewordsU32x4
            | BinaryOp::UnpackLowDoublewordsI32x4 => {
                self.emit_packed_unpack(result_place, left, right, 4, false, 1)
            }
            BinaryOp::UnpackHighDoublewordsU8x16
            | BinaryOp::UnpackHighDoublewordsU32x4
            | BinaryOp::UnpackHighDoublewordsI32x4 => {
                self.emit_packed_unpack(result_place, left, right, 4, true, 1)
            }
            BinaryOp::UnpackLowBytesInLanesU8x32 => {
                self.emit_packed_unpack(result_place, left, right, 1, false, 2)
            }
            BinaryOp::UnpackHighBytesInLanesU8x32 => {
                self.emit_packed_unpack(result_place, left, right, 1, true, 2)
            }
            BinaryOp::UnpackLowWordsInLanesU8x32 | BinaryOp::UnpackLowWordsInLanesI16x16 => {
                self.emit_packed_unpack(result_place, left, right, 2, false, 2)
            }
            BinaryOp::UnpackHighWordsInLanesU8x32 | BinaryOp::UnpackHighWordsInLanesI16x16 => {
                self.emit_packed_unpack(result_place, left, right, 2, true, 2)
            }
            BinaryOp::UnpackLowDoublewordsInLanesI16x16 | BinaryOp::UnpackLowDwordsInLanesI32x8 => {
                self.emit_packed_unpack(result_place, left, right, 4, false, 2)
            }
            BinaryOp::UnpackHighDoublewordsInLanesI16x16
            | BinaryOp::UnpackHighDwordsInLanesI32x8 => {
                self.emit_packed_unpack(result_place, left, right, 4, true, 2)
            }
            BinaryOp::UnpackLowQuadwordsInLanesI16x16 => {
                self.emit_packed_unpack(result_place, left, right, 8, false, 2)
            }
            BinaryOp::UnpackHighQuadwordsInLanesI16x16 => {
                self.emit_packed_unpack(result_place, left, right, 8, true, 2)
            }
            BinaryOp::MulHighI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::MulHigh,
            ),
            BinaryOp::MulHighU16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                false,
                PackedLaneBinOp::MulHigh,
            ),
            BinaryOp::MulHighI16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                true,
                PackedLaneBinOp::MulHigh,
            ),
            BinaryOp::MulHighRoundScaleI16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                true,
                PackedLaneBinOp::MulHighRoundScale,
            ),
            BinaryOp::MulHighRoundScaleI16x16 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                16,
                true,
                PackedLaneBinOp::MulHighRoundScale,
            ),
            BinaryOp::SubHalvingU16x8 => self.emit_packed_lane_binary(
                result_place,
                left,
                right,
                2,
                8,
                false,
                PackedLaneBinOp::SubHalving,
            ),
            BinaryOp::WidenAddU8x8ToI16x8 | BinaryOp::WidenAddLowU8x16ToI16x8 => {
                self.emit_packed_widen_binary_u8x8(result_place, left, right, 0, false)
            }
            BinaryOp::WidenAddHighU8x16ToI16x8 => {
                self.emit_packed_widen_binary_u8x8(result_place, left, right, 8, false)
            }
            BinaryOp::WidenMulU8x8ToU16x8 => {
                self.emit_packed_widen_binary_u8x8(result_place, left, right, 0, true)
            }
            BinaryOp::PackI32x4PairToI16x8Saturating => self.emit_packed_pair_narrow_saturating(
                result_place,
                left,
                right,
                4,
                2,
                4,
                i64::from(i16::MIN) as u64,
                i16::MAX as u64,
                1,
            ),
            BinaryOp::NarrowPairI16x8ToU8x16Saturating => self.emit_packed_pair_narrow_saturating(
                result_place,
                left,
                right,
                2,
                1,
                8,
                0,
                255,
                1,
            ),
            BinaryOp::PackI32x8PairToI16x16Saturating => self.emit_packed_pair_narrow_saturating(
                result_place,
                left,
                right,
                4,
                2,
                8,
                i64::from(i16::MIN) as u64,
                i16::MAX as u64,
                1,
            ),
            BinaryOp::NarrowPairI16x16ToU8x32Saturating => self.emit_packed_pair_narrow_saturating(
                result_place,
                left,
                right,
                2,
                1,
                16,
                0,
                255,
                1,
            ),
            BinaryOp::PackI32x8PairInLanesToI16x16Saturating => self
                .emit_packed_pair_narrow_saturating(
                    result_place,
                    left,
                    right,
                    4,
                    2,
                    4,
                    i64::from(i16::MIN) as u64,
                    i16::MAX as u64,
                    2,
                ),
            BinaryOp::NarrowPairInLanesI16x16ToU8x32Saturating => self
                .emit_packed_pair_narrow_saturating(result_place, left, right, 2, 1, 8, 0, 255, 2),
            BinaryOp::MulAddWordsToI32x4 => {
                self.emit_packed_mul_add_words(result_place, left, right, 4)
            }
            BinaryOp::MulAddWordsI16x16ToI32x8 => {
                self.emit_packed_mul_add_words(result_place, left, right, 8)
            }
            BinaryOp::ShuffleBytesU8x32 => {
                // Two independent 128-bit lanes of ShuffleBytesU8x16.
                self.resolve_packed_argument(left)?;
                self.code.push(Instruction::Mov(P0, SCRATCH));
                self.resolve_packed_argument(right)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                for lane in 0..2u64 {
                    let off = lane * 16;
                    let loop_head = self.label();
                    let in_range = self.label();
                    let store_label = self.label();
                    let done = self.label();
                    self.code.extend([
                        Instruction::Imm(SCRATCH, off),
                        Instruction::Mov(TEMP5, P0),
                        Instruction::Add(TEMP5, SCRATCH),
                        Instruction::Mov(TEMP6, P1),
                        Instruction::Add(TEMP6, SCRATCH),
                        Instruction::Mov(TEMP7, P2),
                        Instruction::Add(TEMP7, SCRATCH),
                        Instruction::Imm(TEMP1, 16),
                        Instruction::Imm(TEMP2, 1),
                        Instruction::Imm(TEMP3, 16),
                        Instruction::Label(loop_head),
                        Instruction::JumpZero(TEMP1, done),
                        Instruction::LoadByte(SCRATCH, TEMP6),
                        Instruction::JumpLess(SCRATCH, TEMP3, in_range),
                        Instruction::Imm(AUXILIARY, 0),
                        Instruction::Jump(store_label),
                        Instruction::Label(in_range),
                        Instruction::Add(SCRATCH, TEMP5),
                        Instruction::LoadByte(AUXILIARY, SCRATCH),
                        Instruction::Label(store_label),
                        Instruction::StoreByte(TEMP7, AUXILIARY),
                        Instruction::Add(TEMP6, TEMP2),
                        Instruction::Add(TEMP7, TEMP2),
                        Instruction::Sub(TEMP1, TEMP2),
                        Instruction::Jump(loop_head),
                        Instruction::Label(done),
                    ]);
                }
                Ok(())
            }
            BinaryOp::UdotU8x16ToU32x4 => {
                self.resolve_packed_argument(left)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.resolve_packed_argument(right)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P3, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, 4),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::Imm(P4, 0),
                ]);
                for _ in 0..4 {
                    self.code.extend([
                        Instruction::LoadByte(SCRATCH, P1),
                        Instruction::LoadByte(RIGHT_SCRATCH, P2),
                        Instruction::Mul(SCRATCH, RIGHT_SCRATCH),
                        Instruction::Add(P4, SCRATCH),
                        Instruction::Imm(SCRATCH, 1),
                        Instruction::Add(P1, SCRATCH),
                        Instruction::Add(P2, SCRATCH),
                    ]);
                }
                self.code.push(Instruction::Mov(SCRATCH, P3));
                self.store_le_bytes(P4, 4)?;
                self.code.extend([
                    Instruction::Imm(SCRATCH, 4),
                    Instruction::Add(P3, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(P0, RIGHT_SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            BinaryOp::MulAddBytesU8x16I8x16SaturatingToI16x8 => {
                self.emit_packed_mul_add_bytes_sat(result_place, left, right, 8)
            }
            BinaryOp::MulAddBytesU8x32I8x32SaturatingToI16x16 => {
                self.emit_packed_mul_add_bytes_sat(result_place, left, right, 16)
            }
            BinaryOp::PermuteVarI32x8 => {
                self.resolve_packed_argument(left)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.resolve_packed_argument(right)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P3, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, 8),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    // Low byte of right[i] mod 8 gives (right[i] as u32) & 7 directly!
                    Instruction::LoadByte(P4, P2),
                    Instruction::Imm(SCRATCH, 8),
                    Instruction::Mod(P4, SCRATCH),
                    Instruction::Imm(SCRATCH, 4),
                    Instruction::Mul(P4, SCRATCH),
                    Instruction::Mov(SCRATCH, P1),
                    Instruction::Add(SCRATCH, P4),
                ]);
                self.load_le_bytes_to(P5, 4, false)?;
                self.code.push(Instruction::Mov(SCRATCH, P3));
                self.store_le_bytes(P5, 4)?;
                self.code.extend([
                    Instruction::Imm(SCRATCH, 4),
                    Instruction::Add(P2, SCRATCH),
                    Instruction::Add(P3, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(P0, RIGHT_SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            BinaryOp::ShuffleI16x8 { lanes } => {
                for lane_idx in lanes {
                    if lane_idx >= 16 {
                        return Err(format!(
                            "unsupported Alpha ShuffleI16x8 lane index {lane_idx}"
                        ));
                    }
                }
                self.resolve_packed_argument(left)?;
                self.code.push(Instruction::Mov(P8, SCRATCH));
                self.resolve_packed_argument(right)?;
                self.code.push(Instruction::Mov(P9, SCRATCH));
                let dst_regs = [P0, P1, P2, P3, P4, P5, P6, P7];
                for (&lane_idx, &dst_reg) in lanes.iter().zip(dst_regs.iter()) {
                    let (base_reg, elem_idx) = if lane_idx < 8 {
                        (P8, u64::from(lane_idx))
                    } else {
                        (P9, u64::from(lane_idx - 8))
                    };
                    self.code.push(Instruction::Mov(SCRATCH, base_reg));
                    if elem_idx > 0 {
                        self.code.extend([
                            Instruction::Imm(RIGHT_SCRATCH, elem_idx * 2),
                            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                        ]);
                    }
                    self.load_le_bytes_to(dst_reg, 2, false)?;
                }
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P8, SCRATCH));
                for (i, &dst_reg) in dst_regs.iter().enumerate() {
                    self.code.push(Instruction::Mov(SCRATCH, P8));
                    if i > 0 {
                        self.code.extend([
                            Instruction::Imm(RIGHT_SCRATCH, (i * 2) as u64),
                            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                        ]);
                    }
                    self.store_le_bytes(dst_reg, 2)?;
                }
                Ok(())
            }
            BinaryOp::ClmulStepU64x2 => {
                // product = clmul64(left_lo, right_lo) ^ clmul64(left_hi, right_hi).
                self.resolve_packed_argument(left)?;
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Load(P1, TEMP1),
                    Instruction::Add(TEMP1, STRIDE),
                    Instruction::Load(P2, TEMP1),
                ]);
                self.resolve_packed_argument(right)?;
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Load(P3, TEMP1),
                    Instruction::Add(TEMP1, STRIDE),
                    Instruction::Load(P8, TEMP1),
                ]);
                self.code
                    .extend([Instruction::Imm(P6, 0), Instruction::Imm(P7, 0)]);
                self.emit_clmul64_xor_into(P1, P3, P6, P7);
                self.emit_clmul64_xor_into(P2, P8, P6, P7);
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Store(SCRATCH, P6),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P7),
                ]);
                Ok(())
            }
            BinaryOp::AlignRightBytesU8x16 { count } => {
                self.emit_packed_align_right_bytes(result_place, left, right, count, 1)
            }
            BinaryOp::AlignRightBytesU8x32 { count } => {
                self.emit_packed_align_right_bytes(result_place, left, right, count, 2)
            }
            BinaryOp::BroadcastPairI16x4ToI16x16 => {
                self.resolve_packed_argument(left)?;
                self.code.push(Instruction::Load(P0, SCRATCH));
                self.resolve_packed_argument(right)?;
                self.code.push(Instruction::Load(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Store(SCRATCH, P0),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P0),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P1),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P1),
                ]);
                Ok(())
            }
            BinaryOp::ShiftLanesI16x8 => {
                self.emit_packed_shift_lanes_16x8(result_place, left, right, true)
            }
            BinaryOp::ShiftLanesU16x8 => {
                self.emit_packed_shift_lanes_16x8(result_place, left, right, false)
            }
            BinaryOp::Permute2x128I16x16 { imm } => {
                self.resolve_packed_argument(left)?;
                self.code.push(Instruction::Mov(P0, SCRATCH));
                self.resolve_packed_argument(right)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                let selectors = [imm & 0x0f, (imm >> 4) & 0x0f];
                let out_pairs = [(P4, P5), (P6, P7)];
                for (&selector, &(lo_reg, hi_reg)) in selectors.iter().zip(out_pairs.iter()) {
                    if (selector & 8) != 0 {
                        self.code
                            .extend([Instruction::Imm(lo_reg, 0), Instruction::Imm(hi_reg, 0)]);
                    } else {
                        let (base_reg, high_half) = match selector & 3 {
                            0 => (P0, false),
                            1 => (P0, true),
                            2 => (P1, false),
                            _ => (P1, true),
                        };
                        self.code.push(Instruction::Mov(TEMP1, base_reg));
                        if high_half {
                            self.code.extend([
                                Instruction::Add(TEMP1, STRIDE),
                                Instruction::Add(TEMP1, STRIDE),
                            ]);
                        }
                        self.code.extend([
                            Instruction::Load(lo_reg, TEMP1),
                            Instruction::Add(TEMP1, STRIDE),
                            Instruction::Load(hi_reg, TEMP1),
                        ]);
                    }
                }
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Store(SCRATCH, P4),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P5),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P6),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P7),
                ]);
                Ok(())
            }
        }
    }
}
