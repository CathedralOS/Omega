use semantic_vocabulary::{PackedIntegerUnaryOperation as UnaryOp, PlaceId};
use terminal_psi::StructuralArgument;

use super::super::{Instruction, RIGHT_SCRATCH, SCRATCH, Selector, TEMP6, TEMP7};
use super::{P0, P1, P2, P3, P4, PackedLaneReduceOp, PackedLaneUnaryOp};

impl Selector<'_> {
    pub(in super::super) fn packed_integer_unary(
        &mut self,
        result_place: PlaceId,
        operation: UnaryOp,
        source: &StructuralArgument,
    ) -> Result<(), String> {
        match operation {
            UnaryOp::AesMixColumns | UnaryOp::AesInverseMixColumns => {
                Err("this vector round requires a matching x86-64 or AArch64 target".to_owned())
            }
            UnaryOp::CastU16x8ToI16x8
            | UnaryOp::CastI16x8ToU16x8
            | UnaryOp::LoadLeU16x8
            | UnaryOp::StoreLeU16x8
            | UnaryOp::LoadLeI16x8
            | UnaryOp::StoreLeI16x8
            | UnaryOp::LoadLeU32x4
            | UnaryOp::StoreLeU32x4
            | UnaryOp::LoadLeI32x4
            | UnaryOp::StoreLeI32x4
            | UnaryOp::CastU32x4ToI32x4
            | UnaryOp::CastI32x4ToU32x4
            | UnaryOp::CastU64x2ToU8x16
            | UnaryOp::CastU8x16ToU64x2
            | UnaryOp::LowHalfU8x32
            | UnaryOp::LowHalfI16x16
            | UnaryOp::LowHalfI32x8 => self.emit_packed_copy_words(result_place, source, 0, 2),
            UnaryOp::HighHalfU8x32 | UnaryOp::HighHalfI16x16 | UnaryOp::HighHalfI32x8 => {
                self.emit_packed_copy_words(result_place, source, 2, 2)
            }
            UnaryOp::BitcastI32x8ToU8x32
            | UnaryOp::BitcastI16x16ToU8x32
            | UnaryOp::BitcastU8x32ToI16x16
            | UnaryOp::BitcastI8x32ToU8x32
            | UnaryOp::BitcastU8x32ToI8x32
            | UnaryOp::LoadLeI32x8 => self.emit_packed_copy_words(result_place, source, 0, 4),
            UnaryOp::MovemaskU8x16 => self.emit_packed_movemask(result_place, source, 1, 16),
            UnaryOp::MovemaskU8x32 => self.emit_packed_movemask(result_place, source, 1, 32),
            UnaryOp::MovemaskU32x4 => self.emit_packed_movemask(result_place, source, 4, 4),
            UnaryOp::MovemaskU64x2 => self.emit_packed_movemask(result_place, source, 8, 2),

            UnaryOp::AbsI8x16 => {
                self.emit_packed_lane_unary(result_place, source, 1, 16, PackedLaneUnaryOp::Abs)
            }
            UnaryOp::AbsI8x32 => {
                self.emit_packed_lane_unary(result_place, source, 1, 32, PackedLaneUnaryOp::Abs)
            }
            UnaryOp::AbsI16x8 => {
                self.emit_packed_lane_unary(result_place, source, 2, 8, PackedLaneUnaryOp::Abs)
            }
            UnaryOp::AbsI32x4 => {
                self.emit_packed_lane_unary(result_place, source, 4, 4, PackedLaneUnaryOp::Abs)
            }

            UnaryOp::ShiftLeftI16x8 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                2,
                8,
                PackedLaneUnaryOp::ShiftLeft(count),
            ),
            UnaryOp::ShiftLeftI16x16 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                2,
                16,
                PackedLaneUnaryOp::ShiftLeft(count),
            ),
            UnaryOp::ShiftLeftU32x4 { count } | UnaryOp::ShiftLeftI32x4 { count } => self
                .emit_packed_lane_unary(
                    result_place,
                    source,
                    4,
                    4,
                    PackedLaneUnaryOp::ShiftLeft(count),
                ),
            UnaryOp::ShiftLeftU64x2 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                8,
                2,
                PackedLaneUnaryOp::ShiftLeft(count),
            ),

            UnaryOp::ShiftRightLogicalI16x8 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                2,
                8,
                PackedLaneUnaryOp::ShiftRightLogical(count),
            ),
            UnaryOp::ShiftRightLogicalI16x16 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                2,
                16,
                PackedLaneUnaryOp::ShiftRightLogical(count),
            ),
            UnaryOp::ShiftRightLogicalU32x4 { count }
            | UnaryOp::ShiftRightLogicalI32x4 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                4,
                4,
                PackedLaneUnaryOp::ShiftRightLogical(count),
            ),
            UnaryOp::ShiftRightLogicalI32x8 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                4,
                8,
                PackedLaneUnaryOp::ShiftRightLogical(count),
            ),
            UnaryOp::ShiftRightLogicalU64x2 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                8,
                2,
                PackedLaneUnaryOp::ShiftRightLogical(count),
            ),

            UnaryOp::ShiftRightArithmeticI16x8 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                2,
                8,
                PackedLaneUnaryOp::ShiftRightArithmetic(count),
            ),
            UnaryOp::ShiftRightArithmeticI16x16 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                2,
                16,
                PackedLaneUnaryOp::ShiftRightArithmetic(count),
            ),
            UnaryOp::ShiftRightArithmeticI32x4 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                4,
                4,
                PackedLaneUnaryOp::ShiftRightArithmetic(count),
            ),
            UnaryOp::ShiftRightArithmeticI32x8 { count } => self.emit_packed_lane_unary(
                result_place,
                source,
                4,
                8,
                PackedLaneUnaryOp::ShiftRightArithmetic(count),
            ),

            UnaryOp::ReduceAddU8x16 => self.emit_packed_lane_reduce(
                result_place,
                source,
                1,
                16,
                false,
                PackedLaneReduceOp::Add,
            ),
            UnaryOp::ReduceMinU8x16 => self.emit_packed_lane_reduce(
                result_place,
                source,
                1,
                16,
                false,
                PackedLaneReduceOp::Min,
            ),
            UnaryOp::ReduceMaxU8x16 => self.emit_packed_lane_reduce(
                result_place,
                source,
                1,
                16,
                false,
                PackedLaneReduceOp::Max,
            ),
            UnaryOp::ReduceAddI16x8 => self.emit_packed_lane_reduce(
                result_place,
                source,
                2,
                8,
                true,
                PackedLaneReduceOp::Add,
            ),
            UnaryOp::ReduceMinI16x8 => self.emit_packed_lane_reduce(
                result_place,
                source,
                2,
                8,
                true,
                PackedLaneReduceOp::Min,
            ),
            UnaryOp::ReduceMaxI16x8 => self.emit_packed_lane_reduce(
                result_place,
                source,
                2,
                8,
                true,
                PackedLaneReduceOp::Max,
            ),
            UnaryOp::ReduceMinU16x8 => self.emit_packed_lane_reduce(
                result_place,
                source,
                2,
                8,
                false,
                PackedLaneReduceOp::Min,
            ),
            UnaryOp::ReduceMaxU16x8 => self.emit_packed_lane_reduce(
                result_place,
                source,
                2,
                8,
                false,
                PackedLaneReduceOp::Max,
            ),
            UnaryOp::ReduceAddI32x4 => self.emit_packed_lane_reduce(
                result_place,
                source,
                4,
                4,
                true,
                PackedLaneReduceOp::Add,
            ),
            UnaryOp::ReduceMinI32x4 => self.emit_packed_lane_reduce(
                result_place,
                source,
                4,
                4,
                true,
                PackedLaneReduceOp::Min,
            ),
            UnaryOp::ReduceMaxI32x4 => self.emit_packed_lane_reduce(
                result_place,
                source,
                4,
                4,
                true,
                PackedLaneReduceOp::Max,
            ),
            UnaryOp::ReduceMinU32x4 => self.emit_packed_lane_reduce(
                result_place,
                source,
                4,
                4,
                false,
                PackedLaneReduceOp::Min,
            ),
            UnaryOp::ReduceMaxU32x4 => self.emit_packed_lane_reduce(
                result_place,
                source,
                4,
                4,
                false,
                PackedLaneReduceOp::Max,
            ),
            UnaryOp::WidenU8x8ToI16x8 => self.emit_packed_widen(
                result_place,
                source,
                super::shuffles_and_widen::PackedWidenSpec {
                    src_bytes: 1,
                    dst_bytes: 2,
                    count: 8,
                    src_offset_bytes: 0,
                    signed: false,
                    zero_pad_lanes: 0,
                },
            ),
            UnaryOp::WidenU8x4ToI16x8 => self.emit_packed_widen(
                result_place,
                source,
                super::shuffles_and_widen::PackedWidenSpec {
                    src_bytes: 1,
                    dst_bytes: 2,
                    count: 4,
                    src_offset_bytes: 0,
                    signed: false,
                    zero_pad_lanes: 4,
                },
            ),
            UnaryOp::LoadI16x4ZeroExtend => self.emit_packed_widen(
                result_place,
                source,
                super::shuffles_and_widen::PackedWidenSpec {
                    src_bytes: 2,
                    dst_bytes: 2,
                    count: 4,
                    src_offset_bytes: 0,
                    signed: false,
                    zero_pad_lanes: 4,
                },
            ),
            UnaryOp::WidenI16x4ToI32x4 | UnaryOp::WidenLowI16x8ToI32x4 => self.emit_packed_widen(
                result_place,
                source,
                super::shuffles_and_widen::PackedWidenSpec {
                    src_bytes: 2,
                    dst_bytes: 4,
                    count: 4,
                    src_offset_bytes: 0,
                    signed: true,
                    zero_pad_lanes: 0,
                },
            ),
            UnaryOp::WidenHighI16x8ToI32x4 => self.emit_packed_widen(
                result_place,
                source,
                super::shuffles_and_widen::PackedWidenSpec {
                    src_bytes: 2,
                    dst_bytes: 4,
                    count: 4,
                    src_offset_bytes: 8,
                    signed: true,
                    zero_pad_lanes: 0,
                },
            ),
            UnaryOp::WidenU8x16ToI16x16 => self.emit_packed_widen(
                result_place,
                source,
                super::shuffles_and_widen::PackedWidenSpec {
                    src_bytes: 1,
                    dst_bytes: 2,
                    count: 16,
                    src_offset_bytes: 0,
                    signed: false,
                    zero_pad_lanes: 0,
                },
            ),
            UnaryOp::WidenI16x8ToI32x8 => self.emit_packed_widen(
                result_place,
                source,
                super::shuffles_and_widen::PackedWidenSpec {
                    src_bytes: 2,
                    dst_bytes: 4,
                    count: 8,
                    src_offset_bytes: 0,
                    signed: true,
                    zero_pad_lanes: 0,
                },
            ),
            UnaryOp::WidenU8x8ToI32x8 => self.emit_packed_widen(
                result_place,
                source,
                super::shuffles_and_widen::PackedWidenSpec {
                    src_bytes: 1,
                    dst_bytes: 4,
                    count: 8,
                    src_offset_bytes: 0,
                    signed: false,
                    zero_pad_lanes: 0,
                },
            ),
            UnaryOp::NarrowI16x8ToU8x8Saturating => self.emit_packed_narrow_saturating(
                result_place,
                source,
                super::shuffles_and_widen::PackedNarrowSpec {
                    src_bytes: 2,
                    dst_bytes: 1,
                    count: 8,
                    min_val: 0,
                    max_val: 255,
                },
            ),
            UnaryOp::NarrowI16x8ToU8x4Saturating => self.emit_packed_narrow_saturating(
                result_place,
                source,
                super::shuffles_and_widen::PackedNarrowSpec {
                    src_bytes: 2,
                    dst_bytes: 1,
                    count: 4,
                    min_val: 0,
                    max_val: 255,
                },
            ),
            UnaryOp::NarrowI32x4ToI16x4Saturating => self.emit_packed_narrow_saturating(
                result_place,
                source,
                super::shuffles_and_widen::PackedNarrowSpec {
                    src_bytes: 4,
                    dst_bytes: 2,
                    count: 4,
                    min_val: i64::from(i16::MIN) as u64,
                    max_val: i16::MAX as u64,
                },
            ),
            UnaryOp::ShiftLeftBytesU8x16 { count } => {
                self.emit_packed_shift_bytes_u8x16(result_place, source, count, false)
            }
            UnaryOp::ShiftRightBytesU8x16 { count } => {
                self.emit_packed_shift_bytes_u8x16(result_place, source, count, true)
            }
            UnaryOp::WidenDupU8x4ToI16x8 => {
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, 4),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::LoadByte(P4, P1),
                    Instruction::Mov(SCRATCH, P2),
                ]);
                self.store_le_bytes(P4, 2)?;
                self.code.extend([
                    Instruction::Imm(SCRATCH, 2),
                    Instruction::Add(P2, SCRATCH),
                    Instruction::Mov(SCRATCH, P2),
                ]);
                self.store_le_bytes(P4, 2)?;
                self.code.extend([
                    Instruction::Imm(SCRATCH, 2),
                    Instruction::Add(P2, SCRATCH),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(P1, SCRATCH),
                    Instruction::Sub(P0, SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            UnaryOp::WidenLowInLanesU8x32ToI16x16 | UnaryOp::WidenHighInLanesU8x32ToI16x16 => {
                let half_off = if matches!(operation, UnaryOp::WidenHighInLanesU8x32ToI16x16) {
                    8u64
                } else {
                    0u64
                };
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                for lane in 0..2u64 {
                    let loop_head = self.label();
                    let done = self.label();
                    self.code.extend([
                        Instruction::Imm(P0, 8),
                        Instruction::Mov(TEMP6, P1),
                        Instruction::Imm(SCRATCH, lane * 16 + half_off),
                        Instruction::Add(TEMP6, SCRATCH),
                        Instruction::Mov(TEMP7, P2),
                        Instruction::Imm(SCRATCH, lane * 16),
                        Instruction::Add(TEMP7, SCRATCH),
                        Instruction::Label(loop_head),
                        Instruction::JumpZero(P0, done),
                        Instruction::LoadByte(P4, TEMP6),
                        Instruction::Mov(SCRATCH, TEMP7),
                    ]);
                    self.store_le_bytes(P4, 2)?;
                    self.code.extend([
                        Instruction::Imm(SCRATCH, 1),
                        Instruction::Add(TEMP6, SCRATCH),
                        Instruction::Sub(P0, SCRATCH),
                        Instruction::Imm(SCRATCH, 2),
                        Instruction::Add(TEMP7, SCRATCH),
                        Instruction::Jump(loop_head),
                        Instruction::Label(done),
                    ]);
                }
                Ok(())
            }
            UnaryOp::RoundingShiftRightArithmeticI32x4 { count } => {
                if count > 31 {
                    return Err(format!(
                        "unsupported Alpha RoundingShiftRightArithmeticI32x4 count {count}"
                    ));
                }
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, 4),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::Mov(SCRATCH, P1),
                ]);
                self.load_le_bytes_to(P4, 4, true)?;
                if count > 0 {
                    let round = 1u64 << (count - 1);
                    let divisor = 1u64 << count;
                    let is_neg = self.label();
                    let do_div = self.label();
                    self.code.extend([
                        Instruction::Imm(SCRATCH, round),
                        Instruction::Add(P4, SCRATCH),
                        Instruction::Imm(SCRATCH, 0),
                        Instruction::JumpLess(P4, SCRATCH, is_neg),
                        Instruction::Jump(do_div),
                        Instruction::Label(is_neg),
                        Instruction::Imm(SCRATCH, divisor - 1),
                        Instruction::Sub(P4, SCRATCH),
                        Instruction::Label(do_div),
                        Instruction::Imm(SCRATCH, divisor),
                        Instruction::Div(P4, SCRATCH),
                    ]);
                }
                self.code.push(Instruction::Mov(SCRATCH, P2));
                self.store_le_bytes(P4, 4)?;
                self.code.extend([
                    Instruction::Imm(SCRATCH, 4),
                    Instruction::Add(P1, SCRATCH),
                    Instruction::Add(P2, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(P0, RIGHT_SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            UnaryOp::RoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturating { count } => {
                self.emit_packed_rounding_shift_right_narrow(result_place, source, count, false)
            }
            UnaryOp::RoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturating { count } => {
                self.emit_packed_rounding_shift_right_narrow(result_place, source, count, true)
            }
            UnaryOp::ShuffleU32x4 { control } => {
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P0, SCRATCH));
                let lane_regs = [P1, P2, P3, P4];
                for (lane, &reg) in lane_regs.iter().enumerate() {
                    let source_index = usize::from((control >> (lane * 2)) & 3);
                    self.code.push(Instruction::Mov(SCRATCH, P0));
                    if source_index > 0 {
                        self.code.extend([
                            Instruction::Imm(RIGHT_SCRATCH, (source_index * 4) as u64),
                            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                        ]);
                    }
                    self.load_le_bytes_to(reg, 4, false)?;
                }
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P0, SCRATCH));
                for (lane, &reg) in lane_regs.iter().enumerate() {
                    self.code.push(Instruction::Mov(SCRATCH, P0));
                    if lane > 0 {
                        self.code.extend([
                            Instruction::Imm(RIGHT_SCRATCH, (lane * 4) as u64),
                            Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                        ]);
                    }
                    self.store_le_bytes(reg, 4)?;
                }
                Ok(())
            }
            UnaryOp::Deinterleave3U8x16 => {
                self.emit_packed_interleave(result_place, source, 3, 16, true)
            }
            UnaryOp::Interleave3U8x16 => {
                self.emit_packed_interleave(result_place, source, 3, 16, false)
            }
            UnaryOp::Deinterleave4U8x16 => {
                self.emit_packed_interleave(result_place, source, 4, 16, true)
            }
            UnaryOp::Interleave4U8x16 => {
                self.emit_packed_interleave(result_place, source, 4, 16, false)
            }
            UnaryOp::Interleave4U8x8 => {
                self.emit_packed_interleave(result_place, source, 4, 8, false)
            }
        }
    }
}
