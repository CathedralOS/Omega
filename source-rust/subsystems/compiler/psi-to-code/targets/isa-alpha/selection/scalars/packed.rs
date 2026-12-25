// Software scalar fallbacks for 128-bit `PackedInteger` operations on Alpha,
// matching the Terminal Psi interpreter's bit-exact lane semantics.

use semantic_vocabulary::{
    IeeeFloatComparisonOperation as FloatRelation, IeeeFloatFormat,
    PackedFloatBinaryOperation as FloatBinaryOp, PackedFloatTernaryOperation as FloatTernaryOp,
    PackedFloatUnaryOperation as FloatUnaryOp, PackedIntegerBinaryOperation as BinaryOp,
    PackedIntegerTernaryOperation as TernaryOp, PackedIntegerUnaryOperation as UnaryOp, PlaceId,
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
const P6: Register = Fixed(FIRST_STAGING + 6);
const P7: Register = Fixed(FIRST_STAGING + 7);
const P8: Register = Fixed(FIRST_STAGING + 8);
const P9: Register = Fixed(FIRST_STAGING + 9);

#[derive(Clone, Copy)]
enum PackedLaneBinOp {
    WrappingAdd,
    WrappingSub,
    WrappingMul,
    SaturatingAdd,
    SaturatingSub,
    Min,
    Max,
    CmpEq,
    CmpGt,
    CmpGe,
    AbsDiff,
    Avg,
    MulHigh,
    MulHighRoundScale,
    SubHalving,
}

#[derive(Clone, Copy)]
enum PackedLaneUnaryOp {
    Abs,
    ShiftLeft(u8),
    ShiftRightLogical(u8),
    ShiftRightArithmetic(u8),
}

#[derive(Clone, Copy)]
enum PackedLaneReduceOp {
    Add,
    Min,
    Max,
}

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

    fn emit_packed_copy_words(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        src_word_offset: usize,
        word_count: usize,
    ) -> Result<(), String> {
        debug_assert!(word_count == 2 || word_count == 4);
        self.resolve_packed_argument(source)?;
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        for _ in 0..src_word_offset {
            self.code.push(Instruction::Add(TEMP1, STRIDE));
        }
        let regs = [P0, P1, P2, P3];
        for (index, &reg) in regs[..word_count].iter().enumerate() {
            self.code.push(Instruction::Load(reg, TEMP1));
            if index + 1 < word_count {
                self.code.push(Instruction::Add(TEMP1, STRIDE));
            }
        }
        self.local_address(result_place)?;
        for (index, &reg) in regs[..word_count].iter().enumerate() {
            self.code.push(Instruction::Store(SCRATCH, reg));
            if index + 1 < word_count {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
        }
        Ok(())
    }

    fn emit_packed_bitwise_words(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        word_count: usize,
        bit_op: BitwiseOp,
        invert_left: bool,
    ) -> Result<(), String> {
        if word_count == 2 {
            // Unrolled 128-bit path using P0..P5 (outside bitwise_regs's scratch set).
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
            if invert_left {
                self.code.extend([
                    Instruction::Imm(SCRATCH, u64::MAX),
                    Instruction::Sub(SCRATCH, P0),
                    Instruction::Mov(P0, SCRATCH),
                    Instruction::Imm(SCRATCH, u64::MAX),
                    Instruction::Sub(SCRATCH, P1),
                    Instruction::Mov(P1, SCRATCH),
                ]);
            }
            self.bitwise_regs(bit_op, P4, P0, P2);
            self.bitwise_regs(bit_op, P5, P1, P3);
            self.local_address(result_place)?;
            self.code.extend([
                Instruction::Store(SCRATCH, P4),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, P5),
            ]);
            return Ok(());
        }
        // Word-by-word loop for 256-bit (4 words) and 512-bit (8 words) vectors.
        // P0 = remaining words, P1 = left ptr, P2 = right ptr, P3 = dst ptr, P4/P5 = word temps.
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, word_count as u64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Load(P4, P1),
            Instruction::Load(P5, P2),
        ]);
        if invert_left {
            self.code.extend([
                Instruction::Imm(SCRATCH, u64::MAX),
                Instruction::Sub(SCRATCH, P4),
                Instruction::Mov(P4, SCRATCH),
            ]);
        }
        self.bitwise_regs(bit_op, P4, P4, P5);
        self.code.extend([
            Instruction::Store(P3, P4),
            Instruction::Add(P1, STRIDE),
            Instruction::Add(P2, STRIDE),
            Instruction::Add(P3, STRIDE),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(P0, SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_packed_lane_binary(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        lane_bytes: u8,
        lane_count: usize,
        signed: bool,
        op: PackedLaneBinOp,
    ) -> Result<(), String> {
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));

        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, lane_count as u64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Mov(SCRATCH, P1),
        ]);
        self.load_le_bytes_to(P4, lane_bytes, signed)?;
        self.code.push(Instruction::Mov(SCRATCH, P2));
        self.load_le_bytes_to(P5, lane_bytes, signed)?;

        match op {
            PackedLaneBinOp::WrappingAdd => {
                self.code.push(Instruction::Add(P4, P5));
            }
            PackedLaneBinOp::WrappingSub => {
                self.code.push(Instruction::Sub(P4, P5));
            }
            PackedLaneBinOp::WrappingMul => {
                self.code.push(Instruction::Mul(P4, P5));
            }
            PackedLaneBinOp::SaturatingAdd | PackedLaneBinOp::SaturatingSub => {
                self.code
                    .push(if matches!(op, PackedLaneBinOp::SaturatingAdd) {
                        Instruction::Add(P4, P5)
                    } else {
                        Instruction::Sub(P4, P5)
                    });
                let (min_val, max_val) = match (lane_bytes, signed) {
                    (1, false) => (0u64, 255u64),
                    (1, true) => (-128i64 as u64, 127u64),
                    (2, false) => (0u64, 65535u64),
                    (2, true) => (-32768i64 as u64, 32767u64),
                    _ => unreachable!(),
                };
                let clamp_to_scratch = self.label();
                let clamped = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, min_val),
                    Instruction::JumpLess(P4, SCRATCH, clamp_to_scratch),
                    Instruction::Imm(SCRATCH, max_val),
                    Instruction::JumpLess(SCRATCH, P4, clamp_to_scratch),
                    Instruction::Jump(clamped),
                    Instruction::Label(clamp_to_scratch),
                    Instruction::Mov(P4, SCRATCH),
                    Instruction::Label(clamped),
                ]);
            }
            PackedLaneBinOp::Min => {
                let keep_left = self.label();
                self.code.extend([
                    Instruction::JumpLess(P4, P5, keep_left),
                    Instruction::Mov(P4, P5),
                    Instruction::Label(keep_left),
                ]);
            }
            PackedLaneBinOp::Max => {
                let keep_left = self.label();
                self.code.extend([
                    Instruction::JumpLess(P5, P4, keep_left),
                    Instruction::Mov(P4, P5),
                    Instruction::Label(keep_left),
                ]);
            }
            PackedLaneBinOp::CmpEq => {
                let is_eq = self.label();
                let cmp_done = self.label();
                self.code.extend([
                    Instruction::JumpEqual(P4, P5, is_eq),
                    Instruction::Imm(P4, 0),
                    Instruction::Jump(cmp_done),
                    Instruction::Label(is_eq),
                    Instruction::Imm(P4, u64::MAX),
                    Instruction::Label(cmp_done),
                ]);
            }
            PackedLaneBinOp::CmpGt => {
                let is_gt = self.label();
                let cmp_done = self.label();
                self.code.extend([
                    Instruction::JumpLess(P5, P4, is_gt),
                    Instruction::Imm(P4, 0),
                    Instruction::Jump(cmp_done),
                    Instruction::Label(is_gt),
                    Instruction::Imm(P4, u64::MAX),
                    Instruction::Label(cmp_done),
                ]);
            }
            PackedLaneBinOp::CmpGe => {
                let is_lt = self.label();
                let cmp_done = self.label();
                self.code.extend([
                    Instruction::JumpLess(P4, P5, is_lt),
                    Instruction::Imm(P4, u64::MAX),
                    Instruction::Jump(cmp_done),
                    Instruction::Label(is_lt),
                    Instruction::Imm(P4, 0),
                    Instruction::Label(cmp_done),
                ]);
            }
            PackedLaneBinOp::AbsDiff => {
                let is_neg = self.label();
                let non_neg = self.label();
                self.code.extend([
                    Instruction::Sub(P4, P5),
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(P4, SCRATCH, is_neg),
                    Instruction::Jump(non_neg),
                    Instruction::Label(is_neg),
                    Instruction::Sub(SCRATCH, P4),
                    Instruction::Mov(P4, SCRATCH),
                    Instruction::Label(non_neg),
                ]);
            }
            PackedLaneBinOp::Avg => {
                self.code.extend([
                    Instruction::Add(P4, P5),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(P4, SCRATCH),
                    Instruction::Imm(SCRATCH, 2),
                    Instruction::Div(P4, SCRATCH),
                ]);
            }
            PackedLaneBinOp::MulHigh => {
                self.code.push(Instruction::Mul(P4, P5));
                if signed {
                    let is_neg = self.label();
                    let do_div = self.label();
                    self.code.extend([
                        Instruction::Imm(SCRATCH, 0),
                        Instruction::JumpLess(P4, SCRATCH, is_neg),
                        Instruction::Jump(do_div),
                        Instruction::Label(is_neg),
                        Instruction::Imm(SCRATCH, 65535),
                        Instruction::Sub(P4, SCRATCH),
                        Instruction::Label(do_div),
                    ]);
                }
                self.code.extend([
                    Instruction::Imm(SCRATCH, 65536),
                    Instruction::Div(P4, SCRATCH),
                ]);
            }
            PackedLaneBinOp::MulHighRoundScale => {
                let is_neg = self.label();
                let do_div = self.label();
                let clamp_to_scratch = self.label();
                let clamped = self.label();
                self.code.extend([
                    Instruction::Mul(P4, P5),
                    Instruction::Imm(SCRATCH, 16384),
                    Instruction::Add(P4, SCRATCH),
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(P4, SCRATCH, is_neg),
                    Instruction::Jump(do_div),
                    Instruction::Label(is_neg),
                    Instruction::Imm(SCRATCH, 32767),
                    Instruction::Sub(P4, SCRATCH),
                    Instruction::Label(do_div),
                    Instruction::Imm(SCRATCH, 32768),
                    Instruction::Div(P4, SCRATCH),
                    Instruction::Imm(SCRATCH, i64::from(i16::MIN) as u64),
                    Instruction::JumpLess(P4, SCRATCH, clamp_to_scratch),
                    Instruction::Imm(SCRATCH, i16::MAX as u64),
                    Instruction::JumpLess(SCRATCH, P4, clamp_to_scratch),
                    Instruction::Jump(clamped),
                    Instruction::Label(clamp_to_scratch),
                    Instruction::Mov(P4, SCRATCH),
                    Instruction::Label(clamped),
                ]);
            }
            PackedLaneBinOp::SubHalving => {
                let is_neg = self.label();
                let do_div = self.label();
                self.code.extend([
                    Instruction::Sub(P4, P5),
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(P4, SCRATCH, is_neg),
                    Instruction::Jump(do_div),
                    Instruction::Label(is_neg),
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Sub(P4, SCRATCH),
                    Instruction::Label(do_div),
                    Instruction::Imm(SCRATCH, 2),
                    Instruction::Div(P4, SCRATCH),
                ]);
            }
        }

        self.code.push(Instruction::Mov(SCRATCH, P3));
        self.store_le_bytes(P4, lane_bytes)?;
        let step_reg = if lane_bytes == 8 {
            STRIDE
        } else {
            self.code
                .push(Instruction::Imm(SCRATCH, u64::from(lane_bytes)));
            SCRATCH
        };
        self.code.extend([
            Instruction::Add(P1, step_reg),
            Instruction::Add(P2, step_reg),
            Instruction::Add(P3, step_reg),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    fn emit_packed_movemask(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        lane_bytes: u8,
        lane_count: usize,
    ) -> Result<(), String> {
        // For i = lane_count - 1 down to 0:
        //   mask = (mask << 1) | ((src[i * lane_bytes + (lane_bytes - 1)] >= 128) ? 1 : 0).
        // Stores the bitmask as a 4-byte little-endian `u32` in `result_place`.
        self.resolve_packed_argument(source)?;
        let loop_head = self.label();
        let bit_set = self.label();
        let bit_clear = self.label();
        let done = self.label();
        let last_msb_offset = (lane_count * usize::from(lane_bytes) - 1) as u64;
        self.code.extend([
            Instruction::Mov(P1, SCRATCH),
            Instruction::Imm(SCRATCH, last_msb_offset),
            Instruction::Add(P1, SCRATCH), // points at MSB byte of highest lane
            Instruction::Imm(P0, 0),       // mask accumulator
            Instruction::Imm(TEMP1, lane_count as u64),
            Instruction::Imm(TEMP2, 1),
            Instruction::Imm(TEMP3, u64::from(lane_bytes)),
            Instruction::Imm(TEMP5, 127), // byte > 127 iff bit 7 set
            Instruction::Label(loop_head),
            Instruction::JumpZero(TEMP1, done),
            Instruction::LoadByte(RIGHT_SCRATCH, P1),
            Instruction::Add(P0, P0),
            Instruction::JumpLess(TEMP5, RIGHT_SCRATCH, bit_set),
            Instruction::Jump(bit_clear),
            Instruction::Label(bit_set),
            Instruction::Add(P0, TEMP2),
            Instruction::Label(bit_clear),
            Instruction::Sub(P1, TEMP3),
            Instruction::Sub(TEMP1, TEMP2),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        self.local_address(result_place)?;
        self.store_le_bytes(P0, 4)
    }

    fn emit_packed_lane_unary(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        lane_bytes: u8,
        lane_count: usize,
        op: PackedLaneUnaryOp,
    ) -> Result<(), String> {
        let lane_bits = lane_bytes * 8;
        match op {
            PackedLaneUnaryOp::ShiftLeft(count)
            | PackedLaneUnaryOp::ShiftRightLogical(count)
            | PackedLaneUnaryOp::ShiftRightArithmetic(count) => {
                if count >= lane_bits {
                    return Err(format!(
                        "unsupported Alpha packed shift count {count} for {lane_bits}-bit lane"
                    ));
                }
            }
            PackedLaneUnaryOp::Abs => {}
        }
        let signed_load = matches!(
            op,
            PackedLaneUnaryOp::Abs | PackedLaneUnaryOp::ShiftRightArithmetic(_)
        );
        self.resolve_packed_argument(source)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));

        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, lane_count as u64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Mov(SCRATCH, P1),
        ]);
        self.load_le_bytes_to(P4, lane_bytes, signed_load)?;

        match op {
            PackedLaneUnaryOp::Abs => {
                let is_neg = self.label();
                let non_neg = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(P4, SCRATCH, is_neg),
                    Instruction::Jump(non_neg),
                    Instruction::Label(is_neg),
                    Instruction::Sub(SCRATCH, P4),
                    Instruction::Mov(P4, SCRATCH),
                    Instruction::Label(non_neg),
                ]);
            }
            PackedLaneUnaryOp::ShiftLeft(count) => {
                if count > 0 {
                    if lane_bytes == 8 {
                        self.code.push(Instruction::Mov(SCRATCH, P4));
                        self.shift_left_const(count);
                        self.code.push(Instruction::Mov(P4, SCRATCH));
                    } else {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, 1u64 << count),
                            Instruction::Mul(P4, SCRATCH),
                        ]);
                    }
                }
            }
            PackedLaneUnaryOp::ShiftRightLogical(count) => {
                if count > 0 {
                    if lane_bytes == 8 {
                        self.code.push(Instruction::Mov(SCRATCH, P4));
                        self.shift_right_const(count, false);
                        self.code.push(Instruction::Mov(P4, SCRATCH));
                    } else {
                        self.code.extend([
                            Instruction::Imm(SCRATCH, 1u64 << count),
                            Instruction::Div(P4, SCRATCH),
                        ]);
                    }
                }
            }
            PackedLaneUnaryOp::ShiftRightArithmetic(count) => {
                if count > 0 {
                    // For signed i16/i32 in i64: if x < 0, floor(x / 2^k) = (x - (2^k - 1)) / 2^k.
                    let divisor = 1u64 << count;
                    let bias = divisor - 1;
                    let is_neg = self.label();
                    let do_div = self.label();
                    self.code.extend([
                        Instruction::Imm(SCRATCH, 0),
                        Instruction::JumpLess(P4, SCRATCH, is_neg),
                        Instruction::Jump(do_div),
                        Instruction::Label(is_neg),
                        Instruction::Imm(SCRATCH, bias),
                        Instruction::Sub(P4, SCRATCH),
                        Instruction::Label(do_div),
                        Instruction::Imm(SCRATCH, divisor),
                        Instruction::Div(P4, SCRATCH),
                    ]);
                }
            }
        }

        self.code.push(Instruction::Mov(SCRATCH, P2));
        self.store_le_bytes(P4, lane_bytes)?;
        let step_reg = if lane_bytes == 8 {
            STRIDE
        } else {
            self.code
                .push(Instruction::Imm(SCRATCH, u64::from(lane_bytes)));
            SCRATCH
        };
        self.code.extend([
            Instruction::Add(P1, step_reg),
            Instruction::Add(P2, step_reg),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    fn emit_packed_lane_reduce(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        lane_bytes: u8,
        lane_count: usize,
        signed: bool,
        op: PackedLaneReduceOp,
    ) -> Result<(), String> {
        self.resolve_packed_argument(source)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        // Seed accumulator P4 with lane 0.
        self.code.push(Instruction::Mov(SCRATCH, P1));
        self.load_le_bytes_to(P4, lane_bytes, signed)?;
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, u64::from(lane_bytes)),
            Instruction::Add(P1, SCRATCH),
            Instruction::Imm(P0, (lane_count - 1) as u64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Mov(SCRATCH, P1),
        ]);
        self.load_le_bytes_to(P5, lane_bytes, signed)?;
        match op {
            PackedLaneReduceOp::Add => {
                self.code.push(Instruction::Add(P4, P5));
            }
            PackedLaneReduceOp::Min => {
                let keep = self.label();
                self.code.extend([
                    Instruction::JumpLess(P4, P5, keep),
                    Instruction::Mov(P4, P5),
                    Instruction::Label(keep),
                ]);
            }
            PackedLaneReduceOp::Max => {
                let keep = self.label();
                self.code.extend([
                    Instruction::JumpLess(P5, P4, keep),
                    Instruction::Mov(P4, P5),
                    Instruction::Label(keep),
                ]);
            }
        }
        self.code.extend([
            Instruction::Imm(SCRATCH, u64::from(lane_bytes)),
            Instruction::Add(P1, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        self.local_address(result_place)?;
        self.store_le_bytes(P4, lane_bytes)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_packed_widen(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        src_bytes: u8,
        dst_bytes: u8,
        count: usize,
        src_offset_bytes: u64,
        signed: bool,
        zero_pad_lanes: usize,
    ) -> Result<(), String> {
        self.resolve_packed_argument(source)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        if src_offset_bytes > 0 {
            self.code.extend([
                Instruction::Imm(SCRATCH, src_offset_bytes),
                Instruction::Add(P1, SCRATCH),
            ]);
        }
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, count as u64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Mov(SCRATCH, P1),
        ]);
        self.load_le_bytes_to(P4, src_bytes, signed)?;
        self.code.push(Instruction::Mov(SCRATCH, P2));
        self.store_le_bytes(P4, dst_bytes)?;
        self.code.extend([
            Instruction::Imm(SCRATCH, u64::from(src_bytes)),
            Instruction::Add(P1, SCRATCH),
            Instruction::Imm(SCRATCH, u64::from(dst_bytes)),
            Instruction::Add(P2, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        if zero_pad_lanes > 0 {
            let pad_head = self.label();
            let pad_done = self.label();
            self.code.extend([
                Instruction::Imm(P0, zero_pad_lanes as u64),
                Instruction::Imm(P4, 0),
                Instruction::Label(pad_head),
                Instruction::JumpZero(P0, pad_done),
                Instruction::Mov(SCRATCH, P2),
            ]);
            self.store_le_bytes(P4, dst_bytes)?;
            self.code.extend([
                Instruction::Imm(SCRATCH, u64::from(dst_bytes)),
                Instruction::Add(P2, SCRATCH),
                Instruction::Imm(RIGHT_SCRATCH, 1),
                Instruction::Sub(P0, RIGHT_SCRATCH),
                Instruction::Jump(pad_head),
                Instruction::Label(pad_done),
            ]);
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_packed_narrow_saturating(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        src_bytes: u8,
        dst_bytes: u8,
        count: usize,
        min_val: u64,
        max_val: u64,
    ) -> Result<(), String> {
        self.resolve_packed_argument(source)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, count as u64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Mov(SCRATCH, P1),
        ]);
        self.load_le_bytes_to(P4, src_bytes, true)?;
        let clamp_to_scratch = self.label();
        let clamped = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, min_val),
            Instruction::JumpLess(P4, SCRATCH, clamp_to_scratch),
            Instruction::Imm(SCRATCH, max_val),
            Instruction::JumpLess(SCRATCH, P4, clamp_to_scratch),
            Instruction::Jump(clamped),
            Instruction::Label(clamp_to_scratch),
            Instruction::Mov(P4, SCRATCH),
            Instruction::Label(clamped),
            Instruction::Mov(SCRATCH, P2),
        ]);
        self.store_le_bytes(P4, dst_bytes)?;
        self.code.extend([
            Instruction::Imm(SCRATCH, u64::from(src_bytes)),
            Instruction::Add(P1, SCRATCH),
            Instruction::Imm(SCRATCH, u64::from(dst_bytes)),
            Instruction::Add(P2, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    fn emit_packed_shift_bytes_u8x16(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        count: u8,
        right: bool,
    ) -> Result<(), String> {
        let shift = usize::from(count.min(16));
        self.resolve_packed_argument(source)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        // Stage all 16 source bytes or copy directly with aliasing-safe order:
        // Left shift writes high->low; right shift writes low->high.
        let copy_len = 16 - shift;
        if copy_len > 0 {
            let loop_head = self.label();
            let done = self.label();
            if !right {
                // dst[15..shift] = src[copy_len-1..0]
                self.code.extend([
                    Instruction::Imm(P0, copy_len as u64),
                    Instruction::Imm(SCRATCH, (copy_len - 1) as u64),
                    Instruction::Mov(P4, P1),
                    Instruction::Add(P4, SCRATCH),
                    Instruction::Imm(SCRATCH, 15),
                    Instruction::Mov(P5, P2),
                    Instruction::Add(P5, SCRATCH),
                    Instruction::Imm(TEMP2, 1),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::LoadByte(SCRATCH, P4),
                    Instruction::StoreByte(P5, SCRATCH),
                    Instruction::Sub(P4, TEMP2),
                    Instruction::Sub(P5, TEMP2),
                    Instruction::Sub(P0, TEMP2),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
            } else {
                // dst[0..copy_len] = src[shift..16]
                self.code.extend([
                    Instruction::Imm(P0, copy_len as u64),
                    Instruction::Imm(SCRATCH, shift as u64),
                    Instruction::Mov(P4, P1),
                    Instruction::Add(P4, SCRATCH),
                    Instruction::Mov(P5, P2),
                    Instruction::Imm(TEMP2, 1),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::LoadByte(SCRATCH, P4),
                    Instruction::StoreByte(P5, SCRATCH),
                    Instruction::Add(P4, TEMP2),
                    Instruction::Add(P5, TEMP2),
                    Instruction::Sub(P0, TEMP2),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
            }
        }
        if shift > 0 {
            let zero_offset = if right { copy_len as u64 } else { 0 };
            let z_head = self.label();
            let z_done = self.label();
            self.code.extend([
                Instruction::Imm(P0, shift as u64),
                Instruction::Mov(P5, P2),
                Instruction::Imm(SCRATCH, zero_offset),
                Instruction::Add(P5, SCRATCH),
                Instruction::Imm(TEMP1, 0),
                Instruction::Imm(TEMP2, 1),
                Instruction::Label(z_head),
                Instruction::JumpZero(P0, z_done),
                Instruction::StoreByte(P5, TEMP1),
                Instruction::Add(P5, TEMP2),
                Instruction::Sub(P0, TEMP2),
                Instruction::Jump(z_head),
                Instruction::Label(z_done),
            ]);
        }
        Ok(())
    }

    fn emit_packed_unpack(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        elem_bytes: u8,
        high: bool,
        lanes_128: usize,
    ) -> Result<(), String> {
        let pairs = 8usize / usize::from(elem_bytes);
        let elem_u64 = u64::from(elem_bytes);
        let pair_u64 = elem_u64 * 2;
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        for lane in 0..lanes_128 {
            let lane_base = (lane * 16) as u64;
            let loop_head = self.label();
            let done = self.label();
            // Forward for high half, backward for low half -> aliasing-safe in place.
            let (src_start, dst_start) = if high {
                (lane_base + 8, lane_base)
            } else {
                (
                    lane_base + ((pairs - 1) as u64) * elem_u64,
                    lane_base + ((pairs - 1) as u64) * pair_u64,
                )
            };
            self.code.extend([
                Instruction::Imm(P0, pairs as u64),
                Instruction::Imm(SCRATCH, src_start),
                Instruction::Mov(TEMP5, P1),
                Instruction::Add(TEMP5, SCRATCH),
                Instruction::Mov(TEMP6, P2),
                Instruction::Add(TEMP6, SCRATCH),
                Instruction::Imm(SCRATCH, dst_start),
                Instruction::Mov(TEMP7, P3),
                Instruction::Add(TEMP7, SCRATCH),
                Instruction::Label(loop_head),
                Instruction::JumpZero(P0, done),
                Instruction::Mov(SCRATCH, TEMP5),
            ]);
            self.load_le_bytes_to(P4, elem_bytes, false)?;
            self.code.push(Instruction::Mov(SCRATCH, TEMP6));
            self.load_le_bytes_to(P5, elem_bytes, false)?;
            self.code.push(Instruction::Mov(SCRATCH, TEMP7));
            self.store_le_bytes(P4, elem_bytes)?;
            self.code.extend([
                Instruction::Imm(SCRATCH, elem_u64),
                Instruction::Add(SCRATCH, TEMP7),
            ]);
            self.store_le_bytes(P5, elem_bytes)?;
            if high {
                self.code.extend([
                    Instruction::Imm(SCRATCH, elem_u64),
                    Instruction::Add(TEMP5, SCRATCH),
                    Instruction::Add(TEMP6, SCRATCH),
                    Instruction::Imm(SCRATCH, pair_u64),
                    Instruction::Add(TEMP7, SCRATCH),
                ]);
            } else {
                self.code.extend([
                    Instruction::Imm(SCRATCH, elem_u64),
                    Instruction::Sub(TEMP5, SCRATCH),
                    Instruction::Sub(TEMP6, SCRATCH),
                    Instruction::Imm(SCRATCH, pair_u64),
                    Instruction::Sub(TEMP7, SCRATCH),
                ]);
            }
            self.code.extend([
                Instruction::Imm(RIGHT_SCRATCH, 1),
                Instruction::Sub(P0, RIGHT_SCRATCH),
                Instruction::Jump(loop_head),
                Instruction::Label(done),
            ]);
        }
        Ok(())
    }

    fn emit_packed_widen_binary_u8x8(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        src_offset_bytes: u64,
        is_mul: bool,
    ) -> Result<(), String> {
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        if src_offset_bytes > 0 {
            self.code.extend([
                Instruction::Imm(SCRATCH, src_offset_bytes),
                Instruction::Add(P1, SCRATCH),
                Instruction::Add(P2, SCRATCH),
            ]);
        }
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, 8),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::LoadByte(P4, P1),
            Instruction::LoadByte(P5, P2),
            if is_mul {
                Instruction::Mul(P4, P5)
            } else {
                Instruction::Add(P4, P5)
            },
            Instruction::Mov(SCRATCH, P3),
        ]);
        self.store_le_bytes(P4, 2)?;
        self.code.extend([
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(P1, SCRATCH),
            Instruction::Add(P2, SCRATCH),
            Instruction::Sub(P0, SCRATCH),
            Instruction::Imm(SCRATCH, 2),
            Instruction::Add(P3, SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_packed_pair_narrow_saturating(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        src_bytes: u8,
        dst_bytes: u8,
        half_count: usize,
        min_val: u64,
        max_val: u64,
        lanes_128: usize,
    ) -> Result<(), String> {
        let src_half_bytes = (half_count * usize::from(src_bytes)) as u64;
        let dst_half_bytes = (half_count * usize::from(dst_bytes)) as u64;
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        for lane in 0..lanes_128 {
            let src_base = (lane as u64) * src_half_bytes;
            let dst_base = (lane as u64) * dst_half_bytes * 2;
            for (src_ptr, dst_off) in [(P1, dst_base), (P2, dst_base + dst_half_bytes)] {
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, half_count as u64),
                    Instruction::Mov(TEMP6, src_ptr),
                    Instruction::Imm(SCRATCH, src_base),
                    Instruction::Add(TEMP6, SCRATCH),
                    Instruction::Mov(TEMP7, P3),
                    Instruction::Imm(SCRATCH, dst_off),
                    Instruction::Add(TEMP7, SCRATCH),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::Mov(SCRATCH, TEMP6),
                ]);
                self.load_le_bytes_to(P4, src_bytes, true)?;
                let clamp_to_scratch = self.label();
                let clamped = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, min_val),
                    Instruction::JumpLess(P4, SCRATCH, clamp_to_scratch),
                    Instruction::Imm(SCRATCH, max_val),
                    Instruction::JumpLess(SCRATCH, P4, clamp_to_scratch),
                    Instruction::Jump(clamped),
                    Instruction::Label(clamp_to_scratch),
                    Instruction::Mov(P4, SCRATCH),
                    Instruction::Label(clamped),
                    Instruction::Mov(SCRATCH, TEMP7),
                ]);
                self.store_le_bytes(P4, dst_bytes)?;
                self.code.extend([
                    Instruction::Imm(SCRATCH, u64::from(src_bytes)),
                    Instruction::Add(TEMP6, SCRATCH),
                    Instruction::Imm(SCRATCH, u64::from(dst_bytes)),
                    Instruction::Add(TEMP7, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(P0, RIGHT_SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
            }
        }
        Ok(())
    }

    fn emit_packed_mul_add_words(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        out_lanes: usize,
    ) -> Result<(), String> {
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, out_lanes as u64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            // First product: a[2i] * b[2i] -> TEMP6
            Instruction::Mov(SCRATCH, P1),
        ]);
        self.load_le_bytes_to(P4, 2, true)?;
        self.code.push(Instruction::Mov(SCRATCH, P2));
        self.load_le_bytes_to(P5, 2, true)?;
        self.code.extend([
            Instruction::Mul(P4, P5),
            Instruction::Mov(TEMP6, P4),
            Instruction::Imm(SCRATCH, 2),
            Instruction::Add(P1, SCRATCH),
            Instruction::Add(P2, SCRATCH),
            // Second product: a[2i+1] * b[2i+1]
            Instruction::Mov(SCRATCH, P1),
        ]);
        self.load_le_bytes_to(P4, 2, true)?;
        self.code.push(Instruction::Mov(SCRATCH, P2));
        self.load_le_bytes_to(P5, 2, true)?;
        self.code.extend([
            Instruction::Mul(P4, P5),
            Instruction::Add(P4, TEMP6),
            Instruction::Mov(SCRATCH, P3),
        ]);
        self.store_le_bytes(P4, 4)?;
        self.code.extend([
            Instruction::Imm(SCRATCH, 2),
            Instruction::Add(P1, SCRATCH),
            Instruction::Add(P2, SCRATCH),
            Instruction::Imm(SCRATCH, 4),
            Instruction::Add(P3, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    fn emit_packed_rounding_shift_right_narrow(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        count: u8,
        signed: bool,
    ) -> Result<(), String> {
        if count > 8 {
            return Err(format!(
                "unsupported Alpha rounding-shift-narrow count {count}"
            ));
        }
        self.resolve_packed_argument(source)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, 8),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Mov(SCRATCH, P1),
        ]);
        self.load_le_bytes_to(P4, 2, signed)?;
        if count > 0 {
            let round = 1u64 << (count - 1);
            let divisor = 1u64 << count;
            self.code.extend([
                Instruction::Imm(SCRATCH, round),
                Instruction::Add(P4, SCRATCH),
            ]);
            if signed {
                let is_neg = self.label();
                let do_div = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, 0),
                    Instruction::JumpLess(P4, SCRATCH, is_neg),
                    Instruction::Jump(do_div),
                    Instruction::Label(is_neg),
                    Instruction::Imm(SCRATCH, divisor - 1),
                    Instruction::Sub(P4, SCRATCH),
                    Instruction::Label(do_div),
                ]);
            }
            self.code.extend([
                Instruction::Imm(SCRATCH, divisor),
                Instruction::Div(P4, SCRATCH),
            ]);
        }
        let clamp_to_scratch = self.label();
        let clamped = self.label();
        self.code.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(P4, SCRATCH, clamp_to_scratch),
            Instruction::Imm(SCRATCH, 255),
            Instruction::JumpLess(SCRATCH, P4, clamp_to_scratch),
            Instruction::Jump(clamped),
            Instruction::Label(clamp_to_scratch),
            Instruction::Mov(P4, SCRATCH),
            Instruction::Label(clamped),
            Instruction::StoreByte(P2, P4),
            Instruction::Imm(SCRATCH, 2),
            Instruction::Add(P1, SCRATCH),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(P2, SCRATCH),
            Instruction::Sub(P0, SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    fn emit_packed_mul_add_bytes_sat(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        out_lanes: usize,
    ) -> Result<(), String> {
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, out_lanes as u64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::LoadByte(P4, P1),
            Instruction::Mov(SCRATCH, P2),
        ]);
        self.load_le_bytes_to(P5, 1, true)?;
        self.code.extend([
            Instruction::Mul(P4, P5),
            Instruction::Mov(TEMP6, P4),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(P1, SCRATCH),
            Instruction::Add(P2, SCRATCH),
            Instruction::LoadByte(P4, P1),
            Instruction::Mov(SCRATCH, P2),
        ]);
        self.load_le_bytes_to(P5, 1, true)?;
        let clamp_to_scratch = self.label();
        let clamped = self.label();
        self.code.extend([
            Instruction::Mul(P4, P5),
            Instruction::Add(P4, TEMP6),
            Instruction::Imm(SCRATCH, i64::from(i16::MIN) as u64),
            Instruction::JumpLess(P4, SCRATCH, clamp_to_scratch),
            Instruction::Imm(SCRATCH, i16::MAX as u64),
            Instruction::JumpLess(SCRATCH, P4, clamp_to_scratch),
            Instruction::Jump(clamped),
            Instruction::Label(clamp_to_scratch),
            Instruction::Mov(P4, SCRATCH),
            Instruction::Label(clamped),
            Instruction::Mov(SCRATCH, P3),
        ]);
        self.store_le_bytes(P4, 2)?;
        self.code.extend([
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(P1, SCRATCH),
            Instruction::Add(P2, SCRATCH),
            Instruction::Sub(P0, SCRATCH),
            Instruction::Imm(SCRATCH, 2),
            Instruction::Add(P3, SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    fn emit_packed_interleave(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        channels: u64,
        samples: u64,
        deinterleave: bool,
    ) -> Result<(), String> {
        self.resolve_packed_argument(source)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        let outer_limit = if deinterleave { channels } else { samples };
        let inner_limit = if deinterleave { samples } else { channels };
        let outer_head = self.label();
        let outer_done = self.label();
        let inner_head = self.label();
        let inner_done = self.label();
        // P0 = outer index, P3 = inner index, P2 = advancing dst ptr.
        self.code.extend([
            Instruction::Imm(P0, 0),
            Instruction::Label(outer_head),
            Instruction::Imm(SCRATCH, outer_limit),
            Instruction::JumpEqual(P0, SCRATCH, outer_done),
            Instruction::Imm(P3, 0),
            Instruction::Label(inner_head),
            Instruction::Imm(SCRATCH, inner_limit),
            Instruction::JumpEqual(P3, SCRATCH, inner_done),
            // Deinterleave: src_idx = inner * channels + outer.
            // Interleave:   src_idx = inner * samples + outer.
            Instruction::Mov(P4, P3),
            Instruction::Imm(SCRATCH, outer_limit),
            Instruction::Mul(P4, SCRATCH),
            Instruction::Add(P4, P0),
            Instruction::Add(P4, P1),
            Instruction::LoadByte(P5, P4),
            Instruction::StoreByte(P2, P5),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(P2, SCRATCH),
            Instruction::Add(P3, SCRATCH),
            Instruction::Jump(inner_head),
            Instruction::Label(inner_done),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(P0, SCRATCH),
            Instruction::Jump(outer_head),
            Instruction::Label(outer_done),
        ]);
        Ok(())
    }

    fn emit_packed_align_right_bytes(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        count: u8,
        lanes_128: usize,
    ) -> Result<(), String> {
        if count > 15 {
            return Err(format!(
                "unsupported Alpha AlignRightBytes shift count {count}"
            ));
        }
        let shift = u64::from(count);
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH)); // high
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH)); // low
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        for lane in 0..lanes_128 {
            let base = (lane * 16) as u64;
            let loop_head = self.label();
            let from_high = self.label();
            let store_byte = self.label();
            let done = self.label();
            self.code.extend([
                Instruction::Imm(P0, 0),
                Instruction::Label(loop_head),
                Instruction::Imm(SCRATCH, 16),
                Instruction::JumpEqual(P0, SCRATCH, done),
                // source_index = P0 + shift; if < 16 -> low[base + source_index], else high[base + source_index - 16].
                Instruction::Mov(P4, P0),
                Instruction::Imm(SCRATCH, shift),
                Instruction::Add(P4, SCRATCH),
                Instruction::Imm(SCRATCH, 16),
                Instruction::JumpLess(P4, SCRATCH, store_byte),
                Instruction::Jump(from_high),
                Instruction::Label(store_byte),
                Instruction::Imm(SCRATCH, base),
                Instruction::Add(P4, SCRATCH),
                Instruction::Add(P4, P2),
                Instruction::LoadByte(P5, P4),
                Instruction::Mov(SCRATCH, P3),
                Instruction::Add(SCRATCH, P0),
                Instruction::Imm(RIGHT_SCRATCH, base),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                Instruction::StoreByte(SCRATCH, P5),
                Instruction::Imm(SCRATCH, 1),
                Instruction::Add(P0, SCRATCH),
                Instruction::Jump(loop_head),
                Instruction::Label(from_high),
                Instruction::Sub(P4, SCRATCH),
                Instruction::Imm(SCRATCH, base),
                Instruction::Add(P4, SCRATCH),
                Instruction::Add(P4, P1),
                Instruction::LoadByte(P5, P4),
                Instruction::Mov(SCRATCH, P3),
                Instruction::Add(SCRATCH, P0),
                Instruction::Imm(RIGHT_SCRATCH, base),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                Instruction::StoreByte(SCRATCH, P5),
                Instruction::Imm(SCRATCH, 1),
                Instruction::Add(P0, SCRATCH),
                Instruction::Jump(loop_head),
                Instruction::Label(done),
            ]);
        }
        Ok(())
    }

    fn emit_packed_shift_lanes_16x8(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        signed: bool,
    ) -> Result<(), String> {
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        let is_rshift = self.label();
        let lshift_loop = self.label();
        let lshift_zero = self.label();
        let rshift_loop = self.label();
        let rshift_sat = self.label();
        let lane_done = self.label();
        self.code.extend([
            Instruction::Imm(P0, 8),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Mov(SCRATCH, P1),
        ]);
        self.load_le_bytes_to(P4, 2, signed)?;
        // Shift amount is low byte of right[i] interpreted as signed i8.
        self.code.push(Instruction::Mov(SCRATCH, P2));
        self.load_le_bytes_to(P5, 1, true)?;
        self.code.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(P5, SCRATCH, is_rshift),
            // Left shift by P5 >= 0.
            Instruction::Imm(SCRATCH, 16),
            Instruction::JumpLess(P5, SCRATCH, lshift_loop),
            Instruction::Jump(lshift_zero),
            Instruction::Label(lshift_loop),
            Instruction::JumpZero(P5, lane_done),
            Instruction::Add(P4, P4),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(P5, SCRATCH),
            Instruction::Jump(lshift_loop),
            Instruction::Label(lshift_zero),
            Instruction::Imm(P4, 0),
            Instruction::Jump(lane_done),
            // Right shift by rshift = -P5 > 0.
            Instruction::Label(is_rshift),
            Instruction::Imm(SCRATCH, 0),
            Instruction::Sub(SCRATCH, P5),
            Instruction::Mov(P5, SCRATCH),
            Instruction::Imm(SCRATCH, 16),
            Instruction::JumpLess(P5, SCRATCH, rshift_loop),
            Instruction::Jump(rshift_sat),
            Instruction::Label(rshift_loop),
            Instruction::JumpZero(P5, lane_done),
        ]);
        if signed {
            let neg_step = self.label();
            let div_step = self.label();
            self.code.extend([
                Instruction::Imm(SCRATCH, 0),
                Instruction::JumpLess(P4, SCRATCH, neg_step),
                Instruction::Jump(div_step),
                Instruction::Label(neg_step),
                Instruction::Imm(SCRATCH, 1),
                Instruction::Sub(P4, SCRATCH),
                Instruction::Label(div_step),
            ]);
        }
        self.code.extend([
            Instruction::Imm(SCRATCH, 2),
            Instruction::Div(P4, SCRATCH),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(P5, SCRATCH),
            Instruction::Jump(rshift_loop),
            Instruction::Label(rshift_sat),
        ]);
        if signed {
            let neg_fill = self.label();
            self.code.extend([
                Instruction::Imm(SCRATCH, 0),
                Instruction::JumpLess(P4, SCRATCH, neg_fill),
                Instruction::Imm(P4, 0),
                Instruction::Jump(lane_done),
                Instruction::Label(neg_fill),
                Instruction::Imm(P4, u64::MAX),
                Instruction::Jump(lane_done),
            ]);
        } else {
            self.code
                .extend([Instruction::Imm(P4, 0), Instruction::Jump(lane_done)]);
        }
        self.code
            .extend([Instruction::Label(lane_done), Instruction::Mov(SCRATCH, P3)]);
        self.store_le_bytes(P4, 2)?;
        self.code.extend([
            Instruction::Imm(SCRATCH, 2),
            Instruction::Add(P1, SCRATCH),
            Instruction::Add(P2, SCRATCH),
            Instruction::Add(P3, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    // Carryless 64x64 -> 128-bit product of `a_reg` and `b_reg`, XOR-accumulated
    // into `(acc_lo, acc_hi)` (`b_reg` is consumed; `a_reg` is preserved).
    fn emit_clmul64_xor_into(
        &mut self,
        a_reg: Register,
        b_reg: Register,
        acc_lo: Register,
        acc_hi: Register,
    ) {
        // Use P4 = prod_lo, P5 = prod_hi, P0 = remaining bit count (64).
        let loop_head = self.label();
        let no_carry = self.label();
        let do_xor = self.label();
        let after_xor = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P4, 0),
            Instruction::Imm(P5, 0),
            Instruction::Imm(P0, 64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            // Shift (P4, P5) left by 1 bit.
            Instruction::Add(P5, P5),
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(P4, SCRATCH, no_carry),
            Instruction::Jump(after_xor),
        ]);
        // Rewrite carry check cleanly: if P4 < 0 then P5 += 1.
        self.code.truncate(self.code.len() - 2);
        let has_carry = self.label();
        self.code.extend([
            Instruction::JumpLess(P4, SCRATCH, has_carry),
            Instruction::Jump(no_carry),
            Instruction::Label(has_carry),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Add(P5, SCRATCH),
            Instruction::Label(no_carry),
            Instruction::Add(P4, P4),
            // If MSB of b_reg is set (b_reg < 0), P4 ^= a_reg.
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(b_reg, SCRATCH, do_xor),
            Instruction::Jump(after_xor),
            Instruction::Label(do_xor),
        ]);
        self.bitwise_regs(BitwiseOp::Xor, P4, P4, a_reg);
        self.code.extend([
            Instruction::Label(after_xor),
            Instruction::Add(b_reg, b_reg),
            Instruction::Imm(SCRATCH, 1),
            Instruction::Sub(P0, SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        self.bitwise_regs(BitwiseOp::Xor, acc_lo, acc_lo, P4);
        self.bitwise_regs(BitwiseOp::Xor, acc_hi, acc_hi, P5);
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
            UnaryOp::WidenU8x8ToI16x8 => {
                self.emit_packed_widen(result_place, source, 1, 2, 8, 0, false, 0)
            }
            UnaryOp::WidenU8x4ToI16x8 => {
                self.emit_packed_widen(result_place, source, 1, 2, 4, 0, false, 4)
            }
            UnaryOp::LoadI16x4ZeroExtend => {
                self.emit_packed_widen(result_place, source, 2, 2, 4, 0, false, 4)
            }
            UnaryOp::WidenI16x4ToI32x4 | UnaryOp::WidenLowI16x8ToI32x4 => {
                self.emit_packed_widen(result_place, source, 2, 4, 4, 0, true, 0)
            }
            UnaryOp::WidenHighI16x8ToI32x4 => {
                self.emit_packed_widen(result_place, source, 2, 4, 4, 8, true, 0)
            }
            UnaryOp::WidenU8x16ToI16x16 => {
                self.emit_packed_widen(result_place, source, 1, 2, 16, 0, false, 0)
            }
            UnaryOp::WidenI16x8ToI32x8 => {
                self.emit_packed_widen(result_place, source, 2, 4, 8, 0, true, 0)
            }
            UnaryOp::WidenU8x8ToI32x8 => {
                self.emit_packed_widen(result_place, source, 1, 4, 8, 0, false, 0)
            }
            UnaryOp::NarrowI16x8ToU8x8Saturating => {
                self.emit_packed_narrow_saturating(result_place, source, 2, 1, 8, 0, 255)
            }
            UnaryOp::NarrowI16x8ToU8x4Saturating => {
                self.emit_packed_narrow_saturating(result_place, source, 2, 1, 4, 0, 255)
            }
            UnaryOp::NarrowI32x4ToI16x4Saturating => self.emit_packed_narrow_saturating(
                result_place,
                source,
                4,
                2,
                4,
                i64::from(i16::MIN) as u64,
                i16::MAX as u64,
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
                    let src_idx = usize::from((control >> (lane * 2)) & 3);
                    self.code.push(Instruction::Mov(SCRATCH, P0));
                    if src_idx > 0 {
                        self.code.extend([
                            Instruction::Imm(RIGHT_SCRATCH, (src_idx * 4) as u64),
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

    pub(super) fn packed_integer_binary(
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

    fn emit_packed_dot_add(
        &mut self,
        result_place: PlaceId,
        first: &StructuralArgument,
        second: &StructuralArgument,
        third: &StructuralArgument,
        groups: usize,
        first_signed: bool,
        second_signed: bool,
    ) -> Result<(), String> {
        self.resolve_packed_argument(first)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(second)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        self.resolve_packed_argument(third)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P6, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, groups as u64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Mov(SCRATCH, P3),
        ]);
        self.load_le_bytes_to(P7, 4, false)?;
        for _ in 0..4 {
            self.code.push(Instruction::Mov(SCRATCH, P1));
            self.load_le_bytes_to(P4, 1, first_signed)?;
            self.code.push(Instruction::Mov(SCRATCH, P2));
            self.load_le_bytes_to(P5, 1, second_signed)?;
            self.code.extend([
                Instruction::Mul(P4, P5),
                Instruction::Add(P7, P4),
                Instruction::Imm(SCRATCH, 1),
                Instruction::Add(P1, SCRATCH),
                Instruction::Add(P2, SCRATCH),
            ]);
        }
        self.code.push(Instruction::Mov(SCRATCH, P6));
        self.store_le_bytes(P7, 4)?;
        self.code.extend([
            Instruction::Imm(SCRATCH, 4),
            Instruction::Add(P3, SCRATCH),
            Instruction::Add(P6, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    pub(super) fn packed_integer_ternary(
        &mut self,
        result_place: PlaceId,
        operation: TernaryOp,
        first: &StructuralArgument,
        second: &StructuralArgument,
        third: &StructuralArgument,
    ) -> Result<(), String> {
        match operation {
            TernaryOp::TableLookup2U8x16 => {
                // `out[i] = if idx < 16 { first[idx] } else if idx < 32 { second[idx - 16] } else { 0 }`.
                self.resolve_packed_argument(first)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.resolve_packed_argument(second)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                self.resolve_packed_argument(third)?;
                self.code.push(Instruction::Mov(P3, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P6, SCRATCH));
                let loop_head = self.label();
                let from_first = self.label();
                let from_second = self.label();
                let store_label = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, 16),
                    Instruction::Imm(TEMP2, 1),
                    Instruction::Imm(TEMP3, 16),
                    Instruction::Imm(TEMP5, 32),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::LoadByte(P4, P3),
                    Instruction::JumpLess(P4, TEMP3, from_first),
                    Instruction::JumpLess(P4, TEMP5, from_second),
                    Instruction::Imm(P5, 0),
                    Instruction::Jump(store_label),
                    Instruction::Label(from_first),
                    Instruction::Add(P4, P1),
                    Instruction::LoadByte(P5, P4),
                    Instruction::Jump(store_label),
                    Instruction::Label(from_second),
                    Instruction::Sub(P4, TEMP3),
                    Instruction::Add(P4, P2),
                    Instruction::LoadByte(P5, P4),
                    Instruction::Label(store_label),
                    Instruction::StoreByte(P6, P5),
                    Instruction::Add(P3, TEMP2),
                    Instruction::Add(P6, TEMP2),
                    Instruction::Sub(P0, TEMP2),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            TernaryOp::MulAddI16x8 | TernaryOp::MulSubI16x8 => {
                let is_sub = matches!(operation, TernaryOp::MulSubI16x8);
                self.resolve_packed_argument(first)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.resolve_packed_argument(second)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                self.resolve_packed_argument(third)?;
                self.code.push(Instruction::Mov(P3, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P6, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, 8),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::Mov(SCRATCH, P1),
                ]);
                self.load_le_bytes_to(P4, 2, true)?;
                self.code.push(Instruction::Mov(SCRATCH, P2));
                self.load_le_bytes_to(P5, 2, true)?;
                self.code
                    .extend([Instruction::Mul(P4, P5), Instruction::Mov(SCRATCH, P3)]);
                self.load_le_bytes_to(P7, 2, true)?;
                self.code.extend([
                    if is_sub {
                        Instruction::Sub(P7, P4)
                    } else {
                        Instruction::Add(P7, P4)
                    },
                    Instruction::Mov(SCRATCH, P6),
                ]);
                self.store_le_bytes(P7, 2)?;
                self.code.extend([
                    Instruction::Imm(SCRATCH, 2),
                    Instruction::Add(P1, SCRATCH),
                    Instruction::Add(P2, SCRATCH),
                    Instruction::Add(P3, SCRATCH),
                    Instruction::Add(P6, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(P0, RIGHT_SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            TernaryOp::WidenMulAddU8x8ToU16x8 => {
                self.resolve_packed_argument(first)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.resolve_packed_argument(second)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                self.resolve_packed_argument(third)?;
                self.code.push(Instruction::Mov(P3, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P6, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, 8),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::LoadByte(P4, P1),
                    Instruction::LoadByte(P5, P2),
                    Instruction::Mul(P4, P5),
                    Instruction::Mov(SCRATCH, P3),
                ]);
                self.load_le_bytes_to(P7, 2, false)?;
                self.code
                    .extend([Instruction::Add(P7, P4), Instruction::Mov(SCRATCH, P6)]);
                self.store_le_bytes(P7, 2)?;
                self.code.extend([
                    Instruction::Imm(SCRATCH, 1),
                    Instruction::Add(P1, SCRATCH),
                    Instruction::Add(P2, SCRATCH),
                    Instruction::Sub(P0, SCRATCH),
                    Instruction::Imm(SCRATCH, 2),
                    Instruction::Add(P3, SCRATCH),
                    Instruction::Add(P6, SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            TernaryOp::UdotAddU8x16ToU32x4 => {
                self.emit_packed_dot_add(result_place, first, second, third, 4, false, false)
            }
            TernaryOp::SdotAddI8x16ToI32x4 => {
                self.emit_packed_dot_add(result_place, first, second, third, 4, true, true)
            }
            TernaryOp::SdotAddI8x32ToI32x8 => {
                self.emit_packed_dot_add(result_place, first, second, third, 8, true, true)
            }
            TernaryOp::UsdotAddU8I8x16ToI32x4 => {
                self.emit_packed_dot_add(result_place, first, second, third, 4, false, true)
            }
            TernaryOp::UsdotAddU8I8x32ToI32x8 => {
                self.emit_packed_dot_add(result_place, first, second, third, 8, false, true)
            }
            TernaryOp::UsdotAddU8I8x64ToI32x16 => {
                self.emit_packed_dot_add(result_place, first, second, third, 16, false, true)
            }
        }
    }

    fn emit_packed_float_lane_binary(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        format: IeeeFloatFormat,
        lane_count: usize,
        op: FloatBinaryOp,
    ) -> Result<(), String> {
        let lane_bytes: u8 = match format {
            IeeeFloatFormat::Binary32 => 4,
            IeeeFloatFormat::Binary64 => 8,
        };
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, lane_count as u64),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Mov(SCRATCH, P1),
        ]);
        self.load_le_bytes_to(P4, lane_bytes, false)?;
        self.code.push(Instruction::Mov(SCRATCH, P2));
        self.load_le_bytes_to(P5, lane_bytes, false)?;
        match op {
            FloatBinaryOp::AddF32x4
            | FloatBinaryOp::AddF32x8
            | FloatBinaryOp::AddF32x16
            | FloatBinaryOp::AddF64x2 => {
                self.emit_float_add_sub_nearest(P6, format, P4, P5, false);
            }
            FloatBinaryOp::SubF32x4 | FloatBinaryOp::SubF32x8 | FloatBinaryOp::SubF64x2 => {
                self.emit_float_add_sub_nearest(P6, format, P4, P5, true);
            }
            FloatBinaryOp::MulF32x4
            | FloatBinaryOp::MulF32x8
            | FloatBinaryOp::MulF32x16
            | FloatBinaryOp::MulF64x2 => {
                self.emit_float_mul_nearest(P6, format, P4, P5);
            }
            FloatBinaryOp::DivF32x4 | FloatBinaryOp::DivF64x2 => {
                self.emit_float_div_nearest(P6, format, P4, P5);
            }
            FloatBinaryOp::CmpEqF32x4 | FloatBinaryOp::CmpEqF32x8 | FloatBinaryOp::CmpEqF64x2 => {
                self.emit_float_compare_mask(P6, FloatRelation::Equal, format, P4, P5);
            }
            FloatBinaryOp::CmpLtF32x4 | FloatBinaryOp::CmpLtF32x8 | FloatBinaryOp::CmpLtF64x2 => {
                self.emit_float_compare_mask(P6, FloatRelation::Less, format, P4, P5);
            }
            FloatBinaryOp::CmpLeF32x4 | FloatBinaryOp::CmpLeF32x8 | FloatBinaryOp::CmpLeF64x2 => {
                self.emit_float_compare_mask(P6, FloatRelation::LessOrEqual, format, P4, P5);
            }
            FloatBinaryOp::MinF32x4 | FloatBinaryOp::MinF32x8 | FloatBinaryOp::MinF64x2 => {
                self.emit_float_min_max_num(P6, format, P4, P5, false);
            }
            FloatBinaryOp::MaxF32x4 | FloatBinaryOp::MaxF32x8 | FloatBinaryOp::MaxF64x2 => {
                self.emit_float_min_max_num(P6, format, P4, P5, true);
            }
            FloatBinaryOp::ConcatPairF32x4ToF32x8 => unreachable!(),
        }
        self.code.push(Instruction::Mov(SCRATCH, P3));
        self.store_le_bytes(P6, lane_bytes)?;
        let step_reg = if lane_bytes == 8 {
            STRIDE
        } else {
            self.code
                .push(Instruction::Imm(SCRATCH, u64::from(lane_bytes)));
            SCRATCH
        };
        self.code.extend([
            Instruction::Add(P1, step_reg),
            Instruction::Add(P2, step_reg),
            Instruction::Add(P3, step_reg),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    pub(super) fn packed_float_binary(
        &mut self,
        result_place: PlaceId,
        operation: FloatBinaryOp,
        left: &StructuralArgument,
        right: &StructuralArgument,
    ) -> Result<(), String> {
        match operation {
            FloatBinaryOp::ConcatPairF32x4ToF32x8 => {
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
            FloatBinaryOp::AddF32x4
            | FloatBinaryOp::SubF32x4
            | FloatBinaryOp::MulF32x4
            | FloatBinaryOp::DivF32x4
            | FloatBinaryOp::CmpEqF32x4
            | FloatBinaryOp::CmpLtF32x4
            | FloatBinaryOp::CmpLeF32x4
            | FloatBinaryOp::MinF32x4
            | FloatBinaryOp::MaxF32x4 => self.emit_packed_float_lane_binary(
                result_place,
                left,
                right,
                IeeeFloatFormat::Binary32,
                4,
                operation,
            ),
            FloatBinaryOp::AddF32x8
            | FloatBinaryOp::SubF32x8
            | FloatBinaryOp::MulF32x8
            | FloatBinaryOp::CmpEqF32x8
            | FloatBinaryOp::CmpLtF32x8
            | FloatBinaryOp::CmpLeF32x8
            | FloatBinaryOp::MinF32x8
            | FloatBinaryOp::MaxF32x8 => self.emit_packed_float_lane_binary(
                result_place,
                left,
                right,
                IeeeFloatFormat::Binary32,
                8,
                operation,
            ),
            FloatBinaryOp::AddF32x16 | FloatBinaryOp::MulF32x16 => self
                .emit_packed_float_lane_binary(
                    result_place,
                    left,
                    right,
                    IeeeFloatFormat::Binary32,
                    16,
                    operation,
                ),
            FloatBinaryOp::AddF64x2
            | FloatBinaryOp::SubF64x2
            | FloatBinaryOp::MulF64x2
            | FloatBinaryOp::DivF64x2
            | FloatBinaryOp::CmpEqF64x2
            | FloatBinaryOp::CmpLtF64x2
            | FloatBinaryOp::CmpLeF64x2
            | FloatBinaryOp::MinF64x2
            | FloatBinaryOp::MaxF64x2 => self.emit_packed_float_lane_binary(
                result_place,
                left,
                right,
                IeeeFloatFormat::Binary64,
                2,
                operation,
            ),
        }
    }

    pub(super) fn packed_float_ternary(
        &mut self,
        result_place: PlaceId,
        operation: FloatTernaryOp,
        first: &StructuralArgument,
        second: &StructuralArgument,
        third: &StructuralArgument,
    ) -> Result<(), String> {
        match operation {
            FloatTernaryOp::BitSelectF32x4 | FloatTernaryOp::BitSelectF32x8 => {
                // `(second & first) | (third & !first)` word-by-word (2 words for F32x4, 4 for F32x8).
                let word_count: u64 = if matches!(operation, FloatTernaryOp::BitSelectF32x8) {
                    4
                } else {
                    2
                };
                self.resolve_packed_argument(first)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.resolve_packed_argument(second)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                self.resolve_packed_argument(third)?;
                self.code.push(Instruction::Mov(P3, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P6, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, word_count),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::Load(P4, P1), // mask
                    Instruction::Load(P5, P2), // true_bits
                    Instruction::Load(P7, P3), // false_bits
                ]);
                self.bitwise_regs(BitwiseOp::And, P8, P5, P4);
                self.code.extend([
                    Instruction::Imm(SCRATCH, u64::MAX),
                    Instruction::Sub(SCRATCH, P4),
                    Instruction::Mov(P4, SCRATCH),
                ]);
                self.bitwise_regs(BitwiseOp::And, P9, P7, P4);
                self.bitwise_regs(BitwiseOp::Or, P8, P8, P9);
                self.code.extend([
                    Instruction::Store(P6, P8),
                    Instruction::Add(P1, STRIDE),
                    Instruction::Add(P2, STRIDE),
                    Instruction::Add(P3, STRIDE),
                    Instruction::Add(P6, STRIDE),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(P0, RIGHT_SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            FloatTernaryOp::FmaF32x4
            | FloatTernaryOp::FmaF32x8
            | FloatTernaryOp::FmaF32x16
            | FloatTernaryOp::FmaF64x2 => {
                let (format, lane_bytes, lane_count): (IeeeFloatFormat, u8, u64) = match operation {
                    FloatTernaryOp::FmaF32x4 => (IeeeFloatFormat::Binary32, 4, 4),
                    FloatTernaryOp::FmaF32x8 => (IeeeFloatFormat::Binary32, 4, 8),
                    FloatTernaryOp::FmaF32x16 => (IeeeFloatFormat::Binary32, 4, 16),
                    FloatTernaryOp::FmaF64x2 => (IeeeFloatFormat::Binary64, 8, 2),
                    FloatTernaryOp::BitSelectF32x4 | FloatTernaryOp::BitSelectF32x8 => {
                        unreachable!()
                    }
                };
                self.resolve_packed_argument(first)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.resolve_packed_argument(second)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                self.resolve_packed_argument(third)?;
                self.code.push(Instruction::Mov(P3, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P6, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, lane_count),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::Mov(SCRATCH, P1),
                ]);
                self.load_le_bytes_to(P4, lane_bytes, false)?;
                self.code.push(Instruction::Mov(SCRATCH, P2));
                self.load_le_bytes_to(P5, lane_bytes, false)?;
                self.code.push(Instruction::Mov(SCRATCH, P3));
                self.load_le_bytes_to(P7, lane_bytes, false)?;
                // `FmaF32x8` / `FmaF32x16` take `(acc, left, right)` -> `left * right + acc`;
                // `FmaF32x4` / `FmaF64x2` take `(left, right, acc)` -> `left * right + acc`.
                if matches!(
                    operation,
                    FloatTernaryOp::FmaF32x8 | FloatTernaryOp::FmaF32x16
                ) {
                    self.emit_float_fma_nearest(P8, format, P5, P7, P4);
                } else {
                    self.emit_float_fma_nearest(P8, format, P4, P5, P7);
                }
                self.code.push(Instruction::Mov(SCRATCH, P6));
                self.store_le_bytes(P8, lane_bytes)?;
                let step_reg = if lane_bytes == 8 {
                    STRIDE
                } else {
                    self.code
                        .push(Instruction::Imm(SCRATCH, u64::from(lane_bytes)));
                    SCRATCH
                };
                self.code.extend([
                    Instruction::Add(P1, step_reg),
                    Instruction::Add(P2, step_reg),
                    Instruction::Add(P3, step_reg),
                    Instruction::Add(P6, step_reg),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(P0, RIGHT_SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
        }
    }

    fn emit_half_to_single(&mut self, destination: Register, source: Register) {
        let exp_zero = self.label();
        let subnormal = self.label();
        let subnormal_loop = self.label();
        let subnormal_done = self.label();
        let exp_max = self.label();
        let is_nan = self.label();
        let done = self.label();
        self.code.extend([
            // TEMP1 = sign_32 = (src / 32768) * 0x8000_0000
            Instruction::Mov(TEMP1, source),
            Instruction::Imm(SCRATCH, 32768),
            Instruction::Div(TEMP1, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 0x8000_0000u64),
            Instruction::Mul(TEMP1, RIGHT_SCRATCH),
            // TEMP2 = abs16 = src % 32768
            Instruction::Mov(TEMP2, source),
            Instruction::Mod(TEMP2, SCRATCH),
            // TEMP3 = exp = abs16 / 1024; TEMP4 = frac = abs16 % 1024
            Instruction::Imm(SCRATCH, 1024),
            Instruction::Mov(TEMP3, TEMP2),
            Instruction::Div(TEMP3, SCRATCH),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Mod(TEMP4, SCRATCH),
            Instruction::JumpZero(TEMP3, exp_zero),
            Instruction::Imm(RIGHT_SCRATCH, 31),
            Instruction::JumpEqual(TEMP3, RIGHT_SCRATCH, exp_max),
            // Normal: sign32 + (exp + 112) * 2^23 + frac * 8192
            Instruction::Imm(RIGHT_SCRATCH, 112),
            Instruction::Add(TEMP3, RIGHT_SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 23),
            Instruction::Mul(TEMP3, RIGHT_SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 8192),
            Instruction::Mul(TEMP4, RIGHT_SCRATCH),
            Instruction::Mov(destination, TEMP1),
            Instruction::Add(destination, TEMP3),
            Instruction::Add(destination, TEMP4),
            Instruction::Jump(done),
            // exp == 0
            Instruction::Label(exp_zero),
            Instruction::JumpZero(TEMP4, subnormal_done),
            Instruction::Label(subnormal),
            Instruction::Imm(TEMP5, 113),
            Instruction::Label(subnormal_loop),
            Instruction::Imm(SCRATCH, 1024),
            Instruction::JumpLess(TEMP4, SCRATCH, subnormal_done),
        ]);
        // Wait: loop while TEMP4 < 1024! Let's invert the branch cleanly:
        self.code.pop();
        let normalize_step = self.label();
        let normalize_exit = self.label();
        self.code.extend([
            Instruction::JumpLess(TEMP4, SCRATCH, normalize_step),
            Instruction::Jump(normalize_exit),
            Instruction::Label(normalize_step),
            Instruction::Add(TEMP4, TEMP4),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(TEMP5, RIGHT_SCRATCH),
            Instruction::Jump(subnormal_loop),
            Instruction::Label(normalize_exit),
            Instruction::Sub(TEMP4, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 8192),
            Instruction::Mul(TEMP4, RIGHT_SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 23),
            Instruction::Mul(TEMP5, RIGHT_SCRATCH),
            Instruction::Mov(destination, TEMP1),
            Instruction::Add(destination, TEMP5),
            Instruction::Add(destination, TEMP4),
            Instruction::Jump(done),
            // Signed zero (exp == 0 && frac == 0)
            Instruction::Label(subnormal_done),
            Instruction::Mov(destination, TEMP1),
            Instruction::Jump(done),
            // exp == 31 (inf or NaN)
            Instruction::Label(exp_max),
            Instruction::JumpZero(TEMP4, is_nan),
            // NaN: sign32 + 0x7fc0_0000 + frac * 8192
            Instruction::Imm(RIGHT_SCRATCH, 8192),
            Instruction::Mul(TEMP4, RIGHT_SCRATCH),
            Instruction::Imm(destination, 0x7fc0_0000u64),
            Instruction::Add(destination, TEMP1),
            Instruction::Add(destination, TEMP4),
            Instruction::Jump(done),
            // Inf: sign32 + 0x7f80_0000
            Instruction::Label(is_nan),
            Instruction::Imm(destination, 0x7f80_0000u64),
            Instruction::Add(destination, TEMP1),
            Instruction::Label(done),
        ]);
    }

    fn emit_single_to_half(&mut self, destination: Register, source: Register) {
        self.emit_split_ieee_float(source, IeeeFloatFormat::Binary32, TEMP1, TEMP2, None);
        let is_exp_max = self.label();
        let is_inf = self.label();
        let nan_has_q = self.label();
        let not_overflow = self.label();
        let check_subnormal = self.label();
        let underflow = self.label();
        let pow_loop = self.label();
        let pow_done = self.label();
        let done = self.label();
        self.code.extend([
            // TEMP1 = sign16 = sign * 0x8000
            Instruction::Imm(SCRATCH, 0x8000u64),
            Instruction::Mul(TEMP1, SCRATCH),
            // TEMP3 = exp_raw = abs32 / 0x80_0000; TEMP4 = frac = abs32 % 0x80_0000
            Instruction::Imm(SCRATCH, 0x80_0000u64),
            Instruction::Mov(TEMP3, TEMP2),
            Instruction::Div(TEMP3, SCRATCH),
            Instruction::Mov(TEMP4, TEMP2),
            Instruction::Mod(TEMP4, SCRATCH),
            // exp_raw == 255 -> Inf or NaN
            Instruction::Imm(RIGHT_SCRATCH, 255),
            Instruction::JumpEqual(TEMP3, RIGHT_SCRATCH, is_exp_max),
            // exp_raw >= 143 -> overflow to Inf
            Instruction::Imm(RIGHT_SCRATCH, 143),
            Instruction::JumpLess(TEMP3, RIGHT_SCRATCH, not_overflow),
            Instruction::Jump(is_inf),
            // exp_raw < 143: check normal (>= 113) vs subnormal (< 113)
            Instruction::Label(not_overflow),
            Instruction::Imm(RIGHT_SCRATCH, 113),
            Instruction::JumpLess(TEMP3, RIGHT_SCRATCH, check_subnormal),
            // Normal: mag = (exp_raw - 112) * 1024 + (frac + 4095 + ((frac / 8192) % 2)) / 8192
            Instruction::Imm(RIGHT_SCRATCH, 112),
            Instruction::Sub(TEMP3, RIGHT_SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1024),
            Instruction::Mul(TEMP3, RIGHT_SCRATCH),
            Instruction::Mov(TEMP5, TEMP4),
            Instruction::Imm(SCRATCH, 8192),
            Instruction::Div(TEMP5, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(TEMP5, RIGHT_SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 4095),
            Instruction::Add(TEMP4, RIGHT_SCRATCH),
            Instruction::Add(TEMP4, TEMP5),
            Instruction::Div(TEMP4, SCRATCH),
            Instruction::Mov(destination, TEMP1),
            Instruction::Add(destination, TEMP3),
            Instruction::Add(destination, TEMP4),
            Instruction::Jump(done),
            // Subnormal: 102 <= exp_raw < 113
            Instruction::Label(check_subnormal),
            Instruction::Imm(RIGHT_SCRATCH, 102),
            Instruction::JumpLess(TEMP3, RIGHT_SCRATCH, underflow),
            // shift = 126 - exp_raw; TEMP5 = 1 << shift
            Instruction::Imm(TEMP6, 126),
            Instruction::Sub(TEMP6, TEMP3),
            Instruction::Imm(TEMP5, 1),
            Instruction::Label(pow_loop),
            Instruction::JumpZero(TEMP6, pow_done),
            Instruction::Add(TEMP5, TEMP5),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(TEMP6, RIGHT_SCRATCH),
            Instruction::Jump(pow_loop),
            Instruction::Label(pow_done),
            // val = 0x80_0000 + frac
            Instruction::Imm(RIGHT_SCRATCH, 0x80_0000u64),
            Instruction::Add(TEMP4, RIGHT_SCRATCH),
            // retained = val / pow2; lsb = retained % 2
            Instruction::Mov(TEMP6, TEMP4),
            Instruction::Div(TEMP6, TEMP5),
            Instruction::Imm(RIGHT_SCRATCH, 2),
            Instruction::Mod(TEMP6, RIGHT_SCRATCH),
            // half = pow2 / 2; mag = (val + half - 1 + lsb) / pow2
            Instruction::Mov(TEMP7, TEMP5),
            Instruction::Div(TEMP7, RIGHT_SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(TEMP7, RIGHT_SCRATCH),
            Instruction::Add(TEMP4, TEMP7),
            Instruction::Add(TEMP4, TEMP6),
            Instruction::Div(TEMP4, TEMP5),
            Instruction::Mov(destination, TEMP1),
            Instruction::Add(destination, TEMP4),
            Instruction::Jump(done),
            // Underflow to signed zero
            Instruction::Label(underflow),
            Instruction::Mov(destination, TEMP1),
            Instruction::Jump(done),
            // exp_raw == 255
            Instruction::Label(is_exp_max),
            Instruction::JumpZero(TEMP4, is_inf),
            // NaN: q = frac / 8192; if q < 512 { q += 512 }; mag = 0x7c00 + q
            Instruction::Imm(SCRATCH, 8192),
            Instruction::Div(TEMP4, SCRATCH),
            Instruction::Imm(RIGHT_SCRATCH, 512),
            Instruction::JumpLess(TEMP4, RIGHT_SCRATCH, nan_has_q),
            Instruction::Imm(destination, 0x7c00u64),
            Instruction::Add(destination, TEMP4),
            Instruction::Add(destination, TEMP1),
            Instruction::Jump(done),
            Instruction::Label(nan_has_q),
            Instruction::Imm(destination, 0x7e00u64),
            Instruction::Add(destination, TEMP4),
            Instruction::Add(destination, TEMP1),
            Instruction::Jump(done),
            // Inf
            Instruction::Label(is_inf),
            Instruction::Imm(destination, 0x7c00u64),
            Instruction::Add(destination, TEMP1),
            Instruction::Label(done),
        ]);
    }

    fn emit_packed_word_mask(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        word_count: u64,
        bit_op: BitwiseOp,
        mask: u64,
    ) -> Result<(), String> {
        self.resolve_packed_argument(source)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        let loop_head = self.label();
        let done = self.label();
        self.code.extend([
            Instruction::Imm(P0, word_count),
            Instruction::Imm(P3, mask),
            Instruction::Label(loop_head),
            Instruction::JumpZero(P0, done),
            Instruction::Load(P4, P1),
        ]);
        self.bitwise_regs(bit_op, P5, P4, P3);
        self.code.extend([
            Instruction::Store(P2, P5),
            Instruction::Add(P1, STRIDE),
            Instruction::Add(P2, STRIDE),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    pub(super) fn packed_float_unary(
        &mut self,
        result_place: PlaceId,
        operation: FloatUnaryOp,
        source: &StructuralArgument,
    ) -> Result<(), String> {
        match operation {
            FloatUnaryOp::LoadLeF32x4
            | FloatUnaryOp::StoreLeF32x4
            | FloatUnaryOp::LoadLeF64x2
            | FloatUnaryOp::StoreLeF64x2
            | FloatUnaryOp::LowHalfF32x8 => self.emit_packed_copy_words(result_place, source, 0, 2),
            FloatUnaryOp::HighHalfF32x8 => self.emit_packed_copy_words(result_place, source, 2, 2),
            FloatUnaryOp::SplatF32x8 => {
                self.resolve_packed_argument(source)?;
                self.load_le_bytes_to(P4, 4, false)?;
                self.code.extend([
                    Instruction::Mov(P5, P4),
                    Instruction::Imm(SCRATCH, 1u64 << 32),
                    Instruction::Mul(P5, SCRATCH),
                    Instruction::Add(P5, P4),
                ]);
                self.local_address(result_place)?;
                self.code.extend([
                    Instruction::Store(SCRATCH, P5),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P5),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P5),
                    Instruction::Add(SCRATCH, STRIDE),
                    Instruction::Store(SCRATCH, P5),
                ]);
                Ok(())
            }
            FloatUnaryOp::ShuffleF32x4 { control } => {
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                let lane_regs = [P4, P5, P6, P7];
                for (lane_idx, &dst) in lane_regs.iter().enumerate() {
                    self.code.extend([
                        Instruction::Mov(SCRATCH, P1),
                        Instruction::Imm(RIGHT_SCRATCH, (lane_idx * 4) as u64),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                    self.load_le_bytes_to(dst, 4, false)?;
                }
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                for out_idx in 0..4 {
                    let src_lane = usize::from((control >> (out_idx * 2)) & 3);
                    self.code.extend([
                        Instruction::Mov(SCRATCH, P2),
                        Instruction::Imm(RIGHT_SCRATCH, (out_idx * 4) as u64),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                    self.store_le_bytes(lane_regs[src_lane], 4)?;
                }
                Ok(())
            }
            FloatUnaryOp::NegF32x4 => self.emit_packed_word_mask(
                result_place,
                source,
                2,
                BitwiseOp::Xor,
                0x8000_0000_8000_0000u64,
            ),
            FloatUnaryOp::NegF32x8 => self.emit_packed_word_mask(
                result_place,
                source,
                4,
                BitwiseOp::Xor,
                0x8000_0000_8000_0000u64,
            ),
            FloatUnaryOp::AbsF32x4 => self.emit_packed_word_mask(
                result_place,
                source,
                2,
                BitwiseOp::And,
                0x7fff_ffff_7fff_ffffu64,
            ),
            FloatUnaryOp::NegF64x2 => self.emit_packed_word_mask(
                result_place,
                source,
                2,
                BitwiseOp::Xor,
                0x8000_0000_0000_0000u64,
            ),
            FloatUnaryOp::AbsF64x2 => self.emit_packed_word_mask(
                result_place,
                source,
                2,
                BitwiseOp::And,
                0x7fff_ffff_ffff_ffffu64,
            ),
            FloatUnaryOp::SqrtF32x4 | FloatUnaryOp::SqrtF64x2 => {
                let (format, lane_bytes, lane_count): (IeeeFloatFormat, u8, u64) =
                    if matches!(operation, FloatUnaryOp::SqrtF64x2) {
                        (IeeeFloatFormat::Binary64, 8, 2)
                    } else {
                        (IeeeFloatFormat::Binary32, 4, 4)
                    };
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, lane_count),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::Mov(SCRATCH, P1),
                ]);
                self.load_le_bytes_to(P4, lane_bytes, false)?;
                self.emit_float_sqrt_nearest(P5, format, P4);
                self.code.push(Instruction::Mov(SCRATCH, P2));
                self.store_le_bytes(P5, lane_bytes)?;
                let step = if lane_bytes == 8 {
                    STRIDE
                } else {
                    self.code.push(Instruction::Imm(SCRATCH, 4));
                    SCRATCH
                };
                self.code.extend([
                    Instruction::Add(P1, step),
                    Instruction::Add(P2, step),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(P0, RIGHT_SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
            FloatUnaryOp::HsumF32x4 | FloatUnaryOp::HminF32x4 | FloatUnaryOp::HmaxF32x4 => {
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                let lane_regs = [P4, P5, P6, P7];
                for (lane_idx, &dst) in lane_regs.iter().enumerate() {
                    self.code.extend([
                        Instruction::Mov(SCRATCH, P1),
                        Instruction::Imm(RIGHT_SCRATCH, (lane_idx * 4) as u64),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                    self.load_le_bytes_to(dst, 4, false)?;
                }
                if matches!(operation, FloatUnaryOp::HsumF32x4) {
                    self.emit_float_add_sub_nearest(P8, IeeeFloatFormat::Binary32, P4, P5, false);
                    self.emit_float_add_sub_nearest(P9, IeeeFloatFormat::Binary32, P6, P7, false);
                    self.emit_float_add_sub_nearest(P4, IeeeFloatFormat::Binary32, P8, P9, false);
                } else {
                    let is_max = matches!(operation, FloatUnaryOp::HmaxF32x4);
                    self.emit_float_min_max_num(P8, IeeeFloatFormat::Binary32, P4, P5, is_max);
                    self.emit_float_min_max_num(P9, IeeeFloatFormat::Binary32, P6, P7, is_max);
                    self.emit_float_min_max_num(P4, IeeeFloatFormat::Binary32, P8, P9, is_max);
                }
                self.local_address(result_place)?;
                self.store_le_bytes(P4, 4)?;
                Ok(())
            }
            FloatUnaryOp::HsumF32x8 => {
                // Exact interpreter tree order:
                // ((L0 + L4) + (L1 + L5)) + ((L2 + L6) + (L3 + L7))
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                let partial_regs = [P4, P5, P6, P7];
                for (pair_idx, &partial_dst) in partial_regs.iter().enumerate() {
                    self.code.extend([
                        Instruction::Mov(SCRATCH, P1),
                        Instruction::Imm(RIGHT_SCRATCH, (pair_idx * 4) as u64),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                    self.load_le_bytes_to(P8, 4, false)?;
                    self.code.extend([
                        Instruction::Mov(SCRATCH, P1),
                        Instruction::Imm(RIGHT_SCRATCH, ((pair_idx + 4) * 4) as u64),
                        Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                    ]);
                    self.load_le_bytes_to(P9, 4, false)?;
                    self.emit_float_add_sub_nearest(
                        partial_dst,
                        IeeeFloatFormat::Binary32,
                        P8,
                        P9,
                        false,
                    );
                }
                self.emit_float_add_sub_nearest(P8, IeeeFloatFormat::Binary32, P4, P5, false);
                self.emit_float_add_sub_nearest(P9, IeeeFloatFormat::Binary32, P6, P7, false);
                self.emit_float_add_sub_nearest(P4, IeeeFloatFormat::Binary32, P8, P9, false);
                self.local_address(result_place)?;
                self.store_le_bytes(P4, 4)?;
                Ok(())
            }
            FloatUnaryOp::HsumF64x2 | FloatUnaryOp::HminF64x2 | FloatUnaryOp::HmaxF64x2 => {
                self.resolve_packed_argument(source)?;
                self.code.extend([
                    Instruction::Mov(P1, SCRATCH),
                    Instruction::Load(P4, P1),
                    Instruction::Add(P1, STRIDE),
                    Instruction::Load(P5, P1),
                ]);
                if matches!(operation, FloatUnaryOp::HsumF64x2) {
                    self.emit_float_add_sub_nearest(P6, IeeeFloatFormat::Binary64, P4, P5, false);
                } else {
                    let is_max = matches!(operation, FloatUnaryOp::HmaxF64x2);
                    self.emit_float_min_max_num(P6, IeeeFloatFormat::Binary64, P4, P5, is_max);
                }
                self.local_address(result_place)?;
                self.code.push(Instruction::Store(SCRATCH, P6));
                Ok(())
            }
            FloatUnaryOp::ConvertI32x4ToF32x4
            | FloatUnaryOp::ConvertI32x8ToF32x8
            | FloatUnaryOp::ConvertF32x4ToI32x4Saturating
            | FloatUnaryOp::ConvertF32x8ToI32x8Saturating => {
                let lane_count: u64 = if matches!(
                    operation,
                    FloatUnaryOp::ConvertI32x8ToF32x8 | FloatUnaryOp::ConvertF32x8ToI32x8Saturating
                ) {
                    8
                } else {
                    4
                };
                let to_float = matches!(
                    operation,
                    FloatUnaryOp::ConvertI32x4ToF32x4 | FloatUnaryOp::ConvertI32x8ToF32x8
                );
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, lane_count),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::Mov(SCRATCH, P1),
                ]);
                self.load_le_bytes_to(P4, 4, to_float)?;
                if to_float {
                    self.emit_float_from_i32_reg(P5, P4);
                } else {
                    self.emit_float_to_i32_saturating_reg(P5, P4);
                }
                self.code.push(Instruction::Mov(SCRATCH, P2));
                self.store_le_bytes(P5, 4)?;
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
            FloatUnaryOp::ConvertF16x4ToF32x4
            | FloatUnaryOp::ConvertF16x8ToF32x8
            | FloatUnaryOp::ConvertF32x4ToF16x4
            | FloatUnaryOp::ConvertF32x8ToF16x8 => {
                let lane_count: u64 = if matches!(
                    operation,
                    FloatUnaryOp::ConvertF16x8ToF32x8 | FloatUnaryOp::ConvertF32x8ToF16x8
                ) {
                    8
                } else {
                    4
                };
                let widen = matches!(
                    operation,
                    FloatUnaryOp::ConvertF16x4ToF32x4 | FloatUnaryOp::ConvertF16x8ToF32x8
                );
                let (src_bytes, dst_bytes): (u8, u8) = if widen { (2, 4) } else { (4, 2) };
                self.resolve_packed_argument(source)?;
                self.code.push(Instruction::Mov(P1, SCRATCH));
                self.local_address(result_place)?;
                self.code.push(Instruction::Mov(P2, SCRATCH));
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, lane_count),
                    Instruction::Label(loop_head),
                    Instruction::JumpZero(P0, done),
                    Instruction::Mov(SCRATCH, P1),
                ]);
                self.load_le_bytes_to(P4, src_bytes, false)?;
                if widen {
                    self.emit_half_to_single(P5, P4);
                } else {
                    self.emit_single_to_half(P5, P4);
                }
                self.code.push(Instruction::Mov(SCRATCH, P2));
                self.store_le_bytes(P5, dst_bytes)?;
                self.code.extend([
                    Instruction::Imm(SCRATCH, u64::from(src_bytes)),
                    Instruction::Add(P1, SCRATCH),
                    Instruction::Imm(SCRATCH, u64::from(dst_bytes)),
                    Instruction::Add(P2, SCRATCH),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(P0, RIGHT_SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
        }
    }
}
