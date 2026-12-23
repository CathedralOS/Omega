// Software scalar fallbacks for 128-bit `PackedInteger` operations on Alpha,
// matching the Terminal Psi interpreter's bit-exact lane semantics.

use semantic_vocabulary::{
    PackedIntegerBinaryOperation as BinaryOp, PackedIntegerUnaryOperation as UnaryOp, PlaceId,
};
use terminal_psi::StructuralArgument;

use super::integer::BitwiseOp;
use super::{
    AUXILIARY, FIRST_STAGING, Fixed, Instruction, RIGHT_SCRATCH, Register, SCRATCH, STRIDE,
    Selector, TEMP1, TEMP2, TEMP3, TEMP4, TEMP5, TEMP6, TEMP7,
};

const P0: Register = Fixed(FIRST_STAGING);
const P1: Register = Fixed(FIRST_STAGING + 1);
const P2: Register = Fixed(FIRST_STAGING + 2);
const P3: Register = Fixed(FIRST_STAGING + 3);
const P4: Register = Fixed(FIRST_STAGING + 4);
const P5: Register = Fixed(FIRST_STAGING + 5);

impl Selector<'_> {
    fn resolve_packed_argument(&mut self, argument: &StructuralArgument) -> Result<(), String> {
        let leaf_ty = if argument.path.is_empty() {
            self.local_address(argument.place)?;
            self.place_type(argument.place).ok()
        } else {
            self.resolve_local_path(argument.place, &argument.path, &[])?
                .leaf_type
        };
        if let Some(ty) = leaf_ty
            && let Some(resolver) = self.resolver.as_ref()
            && let Ok(decl) = resolver.declaration(ty)
            && matches!(
                decl.shape,
                terminal_psi::StructuralTypeShape::Reference { .. }
            )
        {
            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
        }
        Ok(())
    }

    pub(super) fn packed_integer_unary(
        &mut self,
        result_place: PlaceId,
        operation: UnaryOp,
        source: &StructuralArgument,
    ) -> Result<(), String> {
        match operation {
            UnaryOp::CastU16x8ToI16x8
            | UnaryOp::CastI16x8ToU16x8
            | UnaryOp::LoadLeU16x8
            | UnaryOp::StoreLeU16x8 => {
                // On little-endian Alpha, `[u8; 16]`, `[u16; 8]`, and `[i16; 8]` share
                // an identical 16-byte layout.
                self.resolve_packed_argument(source)?;
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH),
                    Instruction::Load(TEMP2, TEMP1),
                    Instruction::Add(TEMP1, STRIDE),
                    Instruction::Load(TEMP3, TEMP1),
                ]);
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Store(SCRATCH, TEMP2),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, TEMP3),
                ]);
                Ok(())
            }
            UnaryOp::MovemaskU8x16 => {
                // For i = 15 down to 0: mask = (mask << 1) | ((src[i] >= 128) ? 1 : 0).
                // Stores the 16-bit mask as a 4-byte little-endian `u32` in `result_place`.
                self.resolve_packed_argument(source)?;
                let loop_head = self.label();
                let bit_set = self.label();
                let bit_clear = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Mov(TEMP1, SCRATCH), // src base
                    Instruction::Imm(P0, 0),          // mask accumulator
                    Instruction::Imm(TEMP3, 16),      // remaining count (index = count - 1)
                    Instruction::Imm(TEMP4, 1),       // constant 1
                    Instruction::Imm(TEMP5, 127),     // threshold: byte > 127 iff bit 7 set
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(TEMP3, done),
                    Instruction::Sub(TEMP3, TEMP4), // i = 15 .. 0
                    Instruction::Mov(SCRATCH, TEMP1),
                    Instruction::Add(SCRATCH, TEMP3),
                    Instruction::LoadByte(RIGHT_SCRATCH, SCRATCH),
                    Instruction::Add(P0, P0), // mask <<= 1
                    Instruction::JumpLess(TEMP5, RIGHT_SCRATCH, bit_set),
                    Instruction::Jump(bit_clear),
                    Instruction::Label(bit_set),
                    Instruction::Add(P0, TEMP4),
                    Instruction::Label(bit_clear),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                self.local_address(result_place)?;
                self.store_le_bytes(P0, 4)
            }
            UnaryOp::ShiftRightLogicalI16x8 { count } => {
                if count > 15 {
                    return Err(format!(
                        "unsupported Alpha ShiftRightLogicalI16x8 shift count {count}"
                    ));
                }
                let divisor = 1u64 << count;
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P0, SCRATCH)); // src ptr
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Mov(TEMP6, P0),
                    Instruction::Mov(TEMP7, SCRATCH), // dst ptr
                ]);

                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(TEMP1, 8),       // 8 lanes
                    Instruction::Imm(TEMP2, 1),       // constant 1
                    Instruction::Imm(TEMP3, 256),     // byte multiplier / divisor
                    Instruction::Imm(TEMP4, divisor), // 2^count
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(TEMP1, done),
                    // Load unsigned 16-bit lane: lo + hi * 256 (always in 0..=65535).
                    Instruction::LoadByte(SCRATCH, TEMP6),
                    Instruction::Add(TEMP6, TEMP2),
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP6),
                    Instruction::Add(TEMP6, TEMP2),
                    Instruction::Mul(RIGHT_SCRATCH, TEMP3),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    // Logical right shift: exact since SCRATCH >= 0.
                    Instruction::Div(SCRATCH, TEMP4),
                    // Store little-endian 16-bit lane.
                    Instruction::StoreByte(TEMP7, SCRATCH),
                    Instruction::Add(TEMP7, TEMP2),
                    Instruction::Div(SCRATCH, TEMP3),
                    Instruction::StoreByte(TEMP7, SCRATCH),
                    Instruction::Add(TEMP7, TEMP2),
                    Instruction::Sub(TEMP1, TEMP2),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            UnaryOp::ShiftRightArithmeticI16x8 { .. }
            | UnaryOp::WidenU8x8ToI16x8
            | UnaryOp::NarrowI16x8ToU8x8Saturating
            | UnaryOp::LoadI16x4ZeroExtend
            | UnaryOp::WidenU8x4ToI16x8
            | UnaryOp::NarrowI16x8ToU8x4Saturating
            | UnaryOp::AbsI16x8
            | UnaryOp::ShiftRightArithmeticI32x4 { .. }
            | UnaryOp::WidenI16x4ToI32x4
            | UnaryOp::NarrowI32x4ToI16x4Saturating
            | UnaryOp::Deinterleave3U8x16
            | UnaryOp::Interleave3U8x16
            | UnaryOp::Deinterleave4U8x16
            | UnaryOp::Interleave4U8x16
            | UnaryOp::Interleave4U8x8
            | UnaryOp::WidenDupU8x4ToI16x8
            | UnaryOp::RoundingShiftRightArithmeticI32x4 { .. }
            | UnaryOp::WidenLowI16x8ToI32x4
            | UnaryOp::WidenHighI16x8ToI32x4
            | UnaryOp::MovemaskU32x4
            | UnaryOp::MovemaskU64x2
            | UnaryOp::ShiftLeftU32x4 { .. }
            | UnaryOp::ShiftRightLogicalU32x4 { .. }
            | UnaryOp::LoadLeU32x4
            | UnaryOp::ShiftLeftI16x8 { .. }
            | UnaryOp::ShiftLeftU64x2 { .. }
            | UnaryOp::ShiftRightLogicalU64x2 { .. }
            | UnaryOp::AbsI8x16
            | UnaryOp::AbsI32x4
            | UnaryOp::ShiftLeftBytesU8x16 { .. }
            | UnaryOp::ShiftRightBytesU8x16 { .. }
            | UnaryOp::ShuffleU32x4 { .. }
            | UnaryOp::ShiftLeftI32x4 { .. }
            | UnaryOp::ShiftRightLogicalI32x4 { .. }
            | UnaryOp::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { .. }
            | UnaryOp::ShiftRightArithmeticI16x16 { .. }
            | UnaryOp::ShiftRightArithmeticI32x8 { .. }
            | UnaryOp::WidenU8x16ToI16x16
            | UnaryOp::WidenI16x8ToI32x8
            | UnaryOp::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { .. }
            | UnaryOp::ReduceAddU8x16
            | UnaryOp::ReduceMinU8x16
            | UnaryOp::ReduceMaxU8x16
            | UnaryOp::ReduceAddI16x8
            | UnaryOp::ReduceMinI16x8
            | UnaryOp::ReduceMaxI16x8
            | UnaryOp::ReduceMinU16x8
            | UnaryOp::ReduceMaxU16x8
            | UnaryOp::ReduceAddI32x4
            | UnaryOp::ReduceMinI32x4
            | UnaryOp::ReduceMaxI32x4
            | UnaryOp::ReduceMinU32x4
            | UnaryOp::ReduceMaxU32x4
            | UnaryOp::LoadLeI16x8
            | UnaryOp::StoreLeI16x8
            | UnaryOp::LoadLeI32x4
            | UnaryOp::StoreLeI32x4
            | UnaryOp::StoreLeU32x4
            | UnaryOp::CastU32x4ToI32x4
            | UnaryOp::CastI32x4ToU32x4
            | UnaryOp::WidenLowInLanesU8x32ToI16x16
            | UnaryOp::WidenHighInLanesU8x32ToI16x16
            | UnaryOp::LowHalfU8x32
            | UnaryOp::HighHalfU8x32
            | UnaryOp::LowHalfI16x16
            | UnaryOp::HighHalfI16x16
            | UnaryOp::LowHalfI32x8
            | UnaryOp::HighHalfI32x8
            | UnaryOp::WidenU8x8ToI32x8
            | UnaryOp::ShiftRightLogicalI32x8 { .. }
            | UnaryOp::BitcastI32x8ToU8x32
            | UnaryOp::ShiftLeftI16x16 { .. }
            | UnaryOp::ShiftRightLogicalI16x16 { .. }
            | UnaryOp::BitcastI16x16ToU8x32
            | UnaryOp::BitcastU8x32ToI16x16
            | UnaryOp::MovemaskU8x32
            | UnaryOp::AbsI8x32
            | UnaryOp::BitcastI8x32ToU8x32
            | UnaryOp::BitcastU8x32ToI8x32
            | UnaryOp::LoadLeI32x8
            | UnaryOp::CastU64x2ToU8x16
            | UnaryOp::CastU8x16ToU64x2 => Err(format!(
                "unsupported Alpha PackedIntegerUnary operation {operation:?}"
            )),
        }
    }

    pub(super) fn packed_integer_binary(
        &mut self,
        result_place: PlaceId,
        operation: BinaryOp,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), String> {
        match operation {
            BinaryOp::BitOrU8x16 | BinaryOp::BitAndU8x16 | BinaryOp::BitAndNotU8x16 => {
                // Operate on two 64-bit words in P0..P5 (outside bitwise_regs's scratch set).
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
                let bit_op = match operation {
                    BinaryOp::BitOrU8x16 => BitwiseOp::Or,
                    BinaryOp::BitAndU8x16 => BitwiseOp::And,
                    BinaryOp::BitAndNotU8x16 => {
                        // `BitAndNot(l, r)` is `(!l) & r` (`-1 - l` in two's complement).
                        self.code.extend([
                            Instruction::Imm(SCRATCH, u64::MAX),
                            Instruction::Sub(SCRATCH, P0),
                            Instruction::Mov(P0, SCRATCH),
                            Instruction::Imm(SCRATCH, u64::MAX),
                            Instruction::Sub(SCRATCH, P1),
                            Instruction::Mov(P1, SCRATCH),
                        ]);
                        BitwiseOp::And
                    }
                    BinaryOp::WrappingAddI16x8
                    | BinaryOp::WrappingSubI16x8
                    | BinaryOp::ShuffleI16x8 { .. }
                    | BinaryOp::WrappingAddU8x16
                    | BinaryOp::MinI16x8
                    | BinaryOp::CmpGtI16x8
                    | BinaryOp::BitAndI16x8
                    | BinaryOp::BitAndNotI16x8
                    | BinaryOp::WrappingAddU32x4
                    | BinaryOp::UdotU8x16ToU32x4
                    | BinaryOp::BitXorU64x2
                    | BinaryOp::ClmulStepU64x2
                    | BinaryOp::AbsDiffI16x8
                    | BinaryOp::WrappingMulI16x8
                    | BinaryOp::ShuffleBytesU8x16
                    | BinaryOp::WrappingAddI32x4
                    | BinaryOp::WrappingMulI32x4
                    | BinaryOp::WrappingSubI32x4
                    | BinaryOp::PackI32x4PairToI16x8Saturating
                    | BinaryOp::ConcatU8x8
                    | BinaryOp::NarrowPairI16x8ToU8x16Saturating
                    | BinaryOp::CmpEqU8x16
                    | BinaryOp::CmpGtI8x16
                    | BinaryOp::BitAndU32x4
                    | BinaryOp::BitAndNotU32x4
                    | BinaryOp::BitXorU32x4
                    | BinaryOp::BitOrU32x4
                    | BinaryOp::UnpackLowDoublewordsU32x4
                    | BinaryOp::UnpackHighDoublewordsU32x4
                    | BinaryOp::UnpackLowQuadwordsU32x4
                    | BinaryOp::UnpackHighQuadwordsU32x4
                    | BinaryOp::WrappingSubU8x16
                    | BinaryOp::MinU8x16
                    | BinaryOp::MaxU8x16
                    | BinaryOp::CmpEqU32x4
                    | BinaryOp::CmpGtI32x4
                    | BinaryOp::MulHighI16x8
                    | BinaryOp::MulHighRoundScaleI16x8
                    | BinaryOp::WrappingAddU64x2
                    | BinaryOp::WrappingSubU64x2
                    | BinaryOp::MaxI16x8
                    | BinaryOp::CmpEqI16x8
                    | BinaryOp::WrappingSubU32x4
                    | BinaryOp::SaturatingAddU8x16
                    | BinaryOp::SaturatingSubU8x16
                    | BinaryOp::SaturatingAddI8x16
                    | BinaryOp::SaturatingSubI8x16
                    | BinaryOp::SaturatingAddI16x8
                    | BinaryOp::SaturatingSubI16x8
                    | BinaryOp::SaturatingAddU16x8
                    | BinaryOp::SaturatingSubU16x8
                    | BinaryOp::MinI8x16
                    | BinaryOp::MaxI8x16
                    | BinaryOp::MinU16x8
                    | BinaryOp::MaxU16x8
                    | BinaryOp::MinI32x4
                    | BinaryOp::MaxI32x4
                    | BinaryOp::MinU32x4
                    | BinaryOp::MaxU32x4
                    | BinaryOp::AvgU8x16
                    | BinaryOp::AvgU8x8
                    | BinaryOp::AvgU16x8
                    | BinaryOp::MulHighU16x8
                    | BinaryOp::MulAddWordsToI32x4
                    | BinaryOp::CmpEqU64x2
                    | BinaryOp::CmpGtI64x2
                    | BinaryOp::AlignRightBytesU8x16 { .. }
                    | BinaryOp::UnpackLowDoublewordsI32x4
                    | BinaryOp::UnpackHighDoublewordsI32x4
                    | BinaryOp::UnpackLowQuadwordsI32x4
                    | BinaryOp::UnpackHighQuadwordsI32x4
                    | BinaryOp::BitAndI32x4
                    | BinaryOp::BitAndNotI32x4
                    | BinaryOp::BitOrI32x4
                    | BinaryOp::BitXorI32x4
                    | BinaryOp::BitOrI16x8
                    | BinaryOp::BitXorI16x8
                    | BinaryOp::BitAndU16x8
                    | BinaryOp::BitAndNotU16x8
                    | BinaryOp::BitOrU16x8
                    | BinaryOp::BitXorU16x8
                    | BinaryOp::BitAndI8x16
                    | BinaryOp::BitAndNotI8x16
                    | BinaryOp::BitOrI8x16
                    | BinaryOp::BitXorI8x16
                    | BinaryOp::WidenAddU8x8ToI16x8
                    | BinaryOp::WidenAddLowU8x16ToI16x8
                    | BinaryOp::WidenAddHighU8x16ToI16x8
                    | BinaryOp::WidenMulU8x8ToU16x8
                    | BinaryOp::WrappingAddI16x16
                    | BinaryOp::WrappingSubI16x16
                    | BinaryOp::MulAddWordsI16x16ToI32x8
                    | BinaryOp::WrappingAddI32x8
                    | BinaryOp::WrappingSubI32x8
                    | BinaryOp::WrappingMulI32x8
                    | BinaryOp::PackI32x8PairToI16x16Saturating
                    | BinaryOp::NarrowPairI16x16ToU8x32Saturating
                    | BinaryOp::WrappingAddU8x32
                    | BinaryOp::WrappingSubU8x32
                    | BinaryOp::SaturatingAddU8x32
                    | BinaryOp::SaturatingAddI8x32
                    | BinaryOp::WrappingAddU16x16
                    | BinaryOp::WrappingSubU16x16
                    | BinaryOp::WrappingMulU16x16
                    | BinaryOp::SaturatingAddU16x16
                    | BinaryOp::SaturatingSubU16x16
                    | BinaryOp::MinU16x16
                    | BinaryOp::MaxU16x16
                    | BinaryOp::CmpEqU16x16
                    | BinaryOp::BitAndU16x16
                    | BinaryOp::BitOrU16x16
                    | BinaryOp::BitXorU16x16
                    | BinaryOp::WrappingAddI64x4
                    | BinaryOp::WrappingSubI64x4
                    | BinaryOp::CmpEqI64x4
                    | BinaryOp::CmpGtI64x4
                    | BinaryOp::BitAndI64x4
                    | BinaryOp::BitOrI64x4
                    | BinaryOp::BitXorI64x4
                    | BinaryOp::WrappingAddU16x32
                    | BinaryOp::WrappingSubU16x32
                    | BinaryOp::WrappingMulU16x32
                    | BinaryOp::SaturatingAddU16x32
                    | BinaryOp::SaturatingSubU16x32
                    | BinaryOp::MinU16x32
                    | BinaryOp::MaxU16x32
                    | BinaryOp::BitAndU16x32
                    | BinaryOp::BitOrU16x32
                    | BinaryOp::BitXorU16x32
                    | BinaryOp::WrappingAddI64x8
                    | BinaryOp::WrappingSubI64x8
                    | BinaryOp::BitAndI64x8
                    | BinaryOp::BitOrI64x8
                    | BinaryOp::BitXorI64x8
                    | BinaryOp::WrappingAddI8x64
                    | BinaryOp::WrappingSubI8x64
                    | BinaryOp::SaturatingAddI8x64
                    | BinaryOp::SaturatingSubI8x64
                    | BinaryOp::MinI8x64
                    | BinaryOp::MaxI8x64
                    | BinaryOp::BitAndI8x64
                    | BinaryOp::BitOrI8x64
                    | BinaryOp::BitXorI8x64
                    | BinaryOp::SaturatingSubI8x32
                    | BinaryOp::MinI8x32
                    | BinaryOp::MaxI8x32
                    | BinaryOp::CmpGtI8x32
                    | BinaryOp::BitAndNotU8x32
                    | BinaryOp::SaturatingSubU8x32
                    | BinaryOp::BitXorU8x32
                    | BinaryOp::BitAndU8x32
                    | BinaryOp::BitOrU8x32
                    | BinaryOp::MinU8x32
                    | BinaryOp::ShuffleBytesU8x32
                    | BinaryOp::MaxU8x32
                    | BinaryOp::EqualU8x32
                    | BinaryOp::UnpackLowWordsInLanesI16x16
                    | BinaryOp::UnpackHighWordsInLanesI16x16
                    | BinaryOp::PackI32x8PairInLanesToI16x16Saturating
                    | BinaryOp::UnpackLowDoublewordsInLanesI16x16
                    | BinaryOp::UnpackHighDoublewordsInLanesI16x16
                    | BinaryOp::UnpackLowQuadwordsInLanesI16x16
                    | BinaryOp::UnpackHighQuadwordsInLanesI16x16
                    | BinaryOp::NarrowPairInLanesI16x16ToU8x32Saturating
                    | BinaryOp::BroadcastPairI16x4ToI16x16
                    | BinaryOp::ConcatPairU8x16ToU8x32
                    | BinaryOp::CmpGeU16x8
                    | BinaryOp::CmpGtU16x8
                    | BinaryOp::SubHalvingU16x8
                    | BinaryOp::ShiftLanesI16x8
                    | BinaryOp::ShiftLanesU16x8
                    | BinaryOp::WrappingMulI16x16
                    | BinaryOp::MulHighRoundScaleI16x16
                    | BinaryOp::UnpackLowDwordsInLanesI32x8
                    | BinaryOp::UnpackHighDwordsInLanesI32x8
                    | BinaryOp::UnpackLowBytesInLanesU8x32
                    | BinaryOp::UnpackHighBytesInLanesU8x32
                    | BinaryOp::UnpackLowWordsInLanesU8x32
                    | BinaryOp::UnpackHighWordsInLanesU8x32
                    | BinaryOp::MinI32x8
                    | BinaryOp::MaxI32x8
                    | BinaryOp::BitAndI32x8
                    | BinaryOp::BitOrI32x8
                    | BinaryOp::PermuteVarI32x8
                    | BinaryOp::MinI16x16
                    | BinaryOp::MaxI16x16
                    | BinaryOp::BitOrI16x16
                    | BinaryOp::CmpGtI16x16
                    | BinaryOp::BitAndI16x16
                    | BinaryOp::BitAndNotI16x16
                    | BinaryOp::AbsDiffI16x16
                    | BinaryOp::ConcatPairI16x8ToI16x16
                    | BinaryOp::ConcatPairI32x4ToI32x8
                    | BinaryOp::MulHighI16x16
                    | BinaryOp::MulAddBytesU8x16I8x16SaturatingToI16x8
                    | BinaryOp::MulAddBytesU8x32I8x32SaturatingToI16x16
                    | BinaryOp::AlignRightBytesU8x32 { .. }
                    | BinaryOp::Permute2x128I16x16 { .. }
                    | BinaryOp::UnpackLowBytesU8x16
                    | BinaryOp::UnpackHighBytesU8x16
                    | BinaryOp::UnpackLowWordsU8x16
                    | BinaryOp::UnpackHighWordsU8x16
                    | BinaryOp::UnpackLowDoublewordsU8x16
                    | BinaryOp::UnpackHighDoublewordsU8x16
                    | BinaryOp::UnpackLowQuadwordsU8x16
                    | BinaryOp::UnpackHighQuadwordsU8x16 => unreachable!(),
                };
                self.bitwise_regs(bit_op, P4, P0, P2);
                self.bitwise_regs(bit_op, P5, P1, P3);
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Store(SCRATCH, P4),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P5),
                ]);
                Ok(())
            }
            BinaryOp::UnpackLowQuadwordsU8x16 | BinaryOp::UnpackHighQuadwordsU8x16 => {
                let high = operation == BinaryOp::UnpackHighQuadwordsU8x16;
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
            BinaryOp::WrappingAddU8x16 => {
                self.resolve_packed_argument(left)?;
                self.code.push(Instruction::Mov(P0, SCRATCH));
                self.resolve_packed_argument(right)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Mov(TEMP5, P0),
                    Instruction::Mov(TEMP6, P1),
                    Instruction::Mov(TEMP7, SCRATCH),
                ]);

                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(TEMP1, 16),
                    Instruction::Imm(TEMP2, 1),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(TEMP1, done),
                    Instruction::LoadByte(SCRATCH, TEMP5),
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP6),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    Instruction::StoreByte(TEMP7, SCRATCH),
                    Instruction::Add(TEMP5, TEMP2),
                    Instruction::Add(TEMP6, TEMP2),
                    Instruction::Add(TEMP7, TEMP2),
                    Instruction::Sub(TEMP1, TEMP2),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            BinaryOp::CmpEqU8x16 => {
                self.resolve_packed_argument(left)?;
                self.code.push(Instruction::Mov(P0, SCRATCH));
                self.resolve_packed_argument(right)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Mov(TEMP5, P0),
                    Instruction::Mov(TEMP6, P1),
                    Instruction::Mov(TEMP7, SCRATCH),
                ]);

                let loop_head = self.label();
                let store_label = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(TEMP1, 16),
                    Instruction::Imm(TEMP2, 1),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(TEMP1, done),
                    Instruction::LoadByte(SCRATCH, TEMP5),
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP6),
                    Instruction::Imm(AUXILIARY, 0xff),
                    Instruction::JumpEqual(SCRATCH, RIGHT_SCRATCH, store_label),
                    Instruction::Imm(AUXILIARY, 0),
                    Instruction::Label(store_label),
                    Instruction::StoreByte(TEMP7, AUXILIARY),
                    Instruction::Add(TEMP5, TEMP2),
                    Instruction::Add(TEMP6, TEMP2),
                    Instruction::Add(TEMP7, TEMP2),
                    Instruction::Sub(TEMP1, TEMP2),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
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
            BinaryOp::WrappingAddI16x8
            | BinaryOp::WrappingSubI16x8
            | BinaryOp::ShuffleI16x8 { .. }
            | BinaryOp::MinI16x8
            | BinaryOp::CmpGtI16x8
            | BinaryOp::BitAndI16x8
            | BinaryOp::BitAndNotI16x8
            | BinaryOp::WrappingAddU32x4
            | BinaryOp::UdotU8x16ToU32x4
            | BinaryOp::BitXorU64x2
            | BinaryOp::ClmulStepU64x2
            | BinaryOp::AbsDiffI16x8
            | BinaryOp::WrappingMulI16x8
            | BinaryOp::WrappingAddI32x4
            | BinaryOp::WrappingMulI32x4
            | BinaryOp::WrappingSubI32x4
            | BinaryOp::PackI32x4PairToI16x8Saturating
            | BinaryOp::ConcatU8x8
            | BinaryOp::NarrowPairI16x8ToU8x16Saturating
            | BinaryOp::CmpGtI8x16
            | BinaryOp::BitAndU32x4
            | BinaryOp::BitAndNotU32x4
            | BinaryOp::BitXorU32x4
            | BinaryOp::BitOrU32x4
            | BinaryOp::UnpackLowDoublewordsU32x4
            | BinaryOp::UnpackHighDoublewordsU32x4
            | BinaryOp::UnpackLowQuadwordsU32x4
            | BinaryOp::UnpackHighQuadwordsU32x4
            | BinaryOp::WrappingSubU8x16
            | BinaryOp::MinU8x16
            | BinaryOp::MaxU8x16
            | BinaryOp::CmpEqU32x4
            | BinaryOp::CmpGtI32x4
            | BinaryOp::MulHighI16x8
            | BinaryOp::MulHighRoundScaleI16x8
            | BinaryOp::WrappingAddU64x2
            | BinaryOp::WrappingSubU64x2
            | BinaryOp::MaxI16x8
            | BinaryOp::CmpEqI16x8
            | BinaryOp::WrappingSubU32x4
            | BinaryOp::SaturatingAddU8x16
            | BinaryOp::SaturatingSubU8x16
            | BinaryOp::SaturatingAddI8x16
            | BinaryOp::SaturatingSubI8x16
            | BinaryOp::SaturatingAddI16x8
            | BinaryOp::SaturatingSubI16x8
            | BinaryOp::SaturatingAddU16x8
            | BinaryOp::SaturatingSubU16x8
            | BinaryOp::MinI8x16
            | BinaryOp::MaxI8x16
            | BinaryOp::MinU16x8
            | BinaryOp::MaxU16x8
            | BinaryOp::MinI32x4
            | BinaryOp::MaxI32x4
            | BinaryOp::MinU32x4
            | BinaryOp::MaxU32x4
            | BinaryOp::AvgU8x16
            | BinaryOp::AvgU8x8
            | BinaryOp::AvgU16x8
            | BinaryOp::MulHighU16x8
            | BinaryOp::MulAddWordsToI32x4
            | BinaryOp::CmpEqU64x2
            | BinaryOp::CmpGtI64x2
            | BinaryOp::AlignRightBytesU8x16 { .. }
            | BinaryOp::UnpackLowDoublewordsI32x4
            | BinaryOp::UnpackHighDoublewordsI32x4
            | BinaryOp::UnpackLowQuadwordsI32x4
            | BinaryOp::UnpackHighQuadwordsI32x4
            | BinaryOp::BitAndI32x4
            | BinaryOp::BitAndNotI32x4
            | BinaryOp::BitOrI32x4
            | BinaryOp::BitXorI32x4
            | BinaryOp::BitOrI16x8
            | BinaryOp::BitXorI16x8
            | BinaryOp::BitAndU16x8
            | BinaryOp::BitAndNotU16x8
            | BinaryOp::BitOrU16x8
            | BinaryOp::BitXorU16x8
            | BinaryOp::BitAndI8x16
            | BinaryOp::BitAndNotI8x16
            | BinaryOp::BitOrI8x16
            | BinaryOp::BitXorI8x16
            | BinaryOp::WidenAddU8x8ToI16x8
            | BinaryOp::WidenAddLowU8x16ToI16x8
            | BinaryOp::WidenAddHighU8x16ToI16x8
            | BinaryOp::WidenMulU8x8ToU16x8
            | BinaryOp::WrappingAddI16x16
            | BinaryOp::WrappingSubI16x16
            | BinaryOp::MulAddWordsI16x16ToI32x8
            | BinaryOp::WrappingAddI32x8
            | BinaryOp::WrappingSubI32x8
            | BinaryOp::WrappingMulI32x8
            | BinaryOp::PackI32x8PairToI16x16Saturating
            | BinaryOp::NarrowPairI16x16ToU8x32Saturating
            | BinaryOp::WrappingAddU8x32
            | BinaryOp::WrappingSubU8x32
            | BinaryOp::SaturatingAddU8x32
            | BinaryOp::SaturatingAddI8x32
            | BinaryOp::WrappingAddU16x16
            | BinaryOp::WrappingSubU16x16
            | BinaryOp::WrappingMulU16x16
            | BinaryOp::SaturatingAddU16x16
            | BinaryOp::SaturatingSubU16x16
            | BinaryOp::MinU16x16
            | BinaryOp::MaxU16x16
            | BinaryOp::CmpEqU16x16
            | BinaryOp::BitAndU16x16
            | BinaryOp::BitOrU16x16
            | BinaryOp::BitXorU16x16
            | BinaryOp::WrappingAddI64x4
            | BinaryOp::WrappingSubI64x4
            | BinaryOp::CmpEqI64x4
            | BinaryOp::CmpGtI64x4
            | BinaryOp::BitAndI64x4
            | BinaryOp::BitOrI64x4
            | BinaryOp::BitXorI64x4
            | BinaryOp::WrappingAddU16x32
            | BinaryOp::WrappingSubU16x32
            | BinaryOp::WrappingMulU16x32
            | BinaryOp::SaturatingAddU16x32
            | BinaryOp::SaturatingSubU16x32
            | BinaryOp::MinU16x32
            | BinaryOp::MaxU16x32
            | BinaryOp::BitAndU16x32
            | BinaryOp::BitOrU16x32
            | BinaryOp::BitXorU16x32
            | BinaryOp::WrappingAddI64x8
            | BinaryOp::WrappingSubI64x8
            | BinaryOp::BitAndI64x8
            | BinaryOp::BitOrI64x8
            | BinaryOp::BitXorI64x8
            | BinaryOp::WrappingAddI8x64
            | BinaryOp::WrappingSubI8x64
            | BinaryOp::SaturatingAddI8x64
            | BinaryOp::SaturatingSubI8x64
            | BinaryOp::MinI8x64
            | BinaryOp::MaxI8x64
            | BinaryOp::BitAndI8x64
            | BinaryOp::BitOrI8x64
            | BinaryOp::BitXorI8x64
            | BinaryOp::SaturatingSubI8x32
            | BinaryOp::MinI8x32
            | BinaryOp::MaxI8x32
            | BinaryOp::CmpGtI8x32
            | BinaryOp::BitAndNotU8x32
            | BinaryOp::SaturatingSubU8x32
            | BinaryOp::BitXorU8x32
            | BinaryOp::BitAndU8x32
            | BinaryOp::BitOrU8x32
            | BinaryOp::MinU8x32
            | BinaryOp::ShuffleBytesU8x32
            | BinaryOp::MaxU8x32
            | BinaryOp::EqualU8x32
            | BinaryOp::UnpackLowWordsInLanesI16x16
            | BinaryOp::UnpackHighWordsInLanesI16x16
            | BinaryOp::PackI32x8PairInLanesToI16x16Saturating
            | BinaryOp::UnpackLowDoublewordsInLanesI16x16
            | BinaryOp::UnpackHighDoublewordsInLanesI16x16
            | BinaryOp::UnpackLowQuadwordsInLanesI16x16
            | BinaryOp::UnpackHighQuadwordsInLanesI16x16
            | BinaryOp::NarrowPairInLanesI16x16ToU8x32Saturating
            | BinaryOp::BroadcastPairI16x4ToI16x16
            | BinaryOp::ConcatPairU8x16ToU8x32
            | BinaryOp::CmpGeU16x8
            | BinaryOp::CmpGtU16x8
            | BinaryOp::SubHalvingU16x8
            | BinaryOp::ShiftLanesI16x8
            | BinaryOp::ShiftLanesU16x8
            | BinaryOp::WrappingMulI16x16
            | BinaryOp::MulHighRoundScaleI16x16
            | BinaryOp::UnpackLowDwordsInLanesI32x8
            | BinaryOp::UnpackHighDwordsInLanesI32x8
            | BinaryOp::UnpackLowBytesInLanesU8x32
            | BinaryOp::UnpackHighBytesInLanesU8x32
            | BinaryOp::UnpackLowWordsInLanesU8x32
            | BinaryOp::UnpackHighWordsInLanesU8x32
            | BinaryOp::MinI32x8
            | BinaryOp::MaxI32x8
            | BinaryOp::BitAndI32x8
            | BinaryOp::BitOrI32x8
            | BinaryOp::PermuteVarI32x8
            | BinaryOp::MinI16x16
            | BinaryOp::MaxI16x16
            | BinaryOp::BitOrI16x16
            | BinaryOp::CmpGtI16x16
            | BinaryOp::BitAndI16x16
            | BinaryOp::BitAndNotI16x16
            | BinaryOp::AbsDiffI16x16
            | BinaryOp::ConcatPairI16x8ToI16x16
            | BinaryOp::ConcatPairI32x4ToI32x8
            | BinaryOp::MulHighI16x16
            | BinaryOp::MulAddBytesU8x16I8x16SaturatingToI16x8
            | BinaryOp::MulAddBytesU8x32I8x32SaturatingToI16x16
            | BinaryOp::AlignRightBytesU8x32 { .. }
            | BinaryOp::Permute2x128I16x16 { .. }
            | BinaryOp::UnpackLowBytesU8x16
            | BinaryOp::UnpackHighBytesU8x16
            | BinaryOp::UnpackLowWordsU8x16
            | BinaryOp::UnpackHighWordsU8x16
            | BinaryOp::UnpackLowDoublewordsU8x16
            | BinaryOp::UnpackHighDoublewordsU8x16 => Err(format!(
                "unsupported Alpha PackedIntegerBinary operation {operation:?}"
            )),
        }
    }
}
