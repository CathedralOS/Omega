use semantic_vocabulary::{
    IeeeFloatComparisonOperation as FloatRelation, IeeeFloatFormat,
    PackedFloatBinaryOperation as FloatBinaryOp, PackedFloatTernaryOperation as FloatTernaryOp,
    PackedFloatUnaryOperation as FloatUnaryOp, PlaceId,
};
use terminal_psi::StructuralArgument;

use super::super::integer::BitwiseOp;
use super::super::{
    Instruction, RIGHT_SCRATCH, Register, SCRATCH, STRIDE, Selector, TEMP1, TEMP2, TEMP3, TEMP4,
    TEMP5, TEMP6, TEMP7,
};
use super::{P0, P1, P2, P3, P4, P5, P6, P7, P8, P9};

impl Selector<'_> {
    pub(super) fn emit_packed_float_lane_binary(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        format: IeeeFloatFormat,
        lane_count: usize,
        operation: FloatBinaryOp,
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
        match operation {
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
        let step_register = if lane_bytes == 8 {
            STRIDE
        } else {
            self.code
                .push(Instruction::Imm(SCRATCH, u64::from(lane_bytes)));
            SCRATCH
        };
        self.code.extend([
            Instruction::Add(P1, step_register),
            Instruction::Add(P2, step_register),
            Instruction::Add(P3, step_register),
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    pub(in super::super) fn packed_float_binary(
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

    pub(in super::super) fn packed_float_ternary(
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
                let step_register = if lane_bytes == 8 {
                    STRIDE
                } else {
                    self.code
                        .push(Instruction::Imm(SCRATCH, u64::from(lane_bytes)));
                    SCRATCH
                };
                self.code.extend([
                    Instruction::Add(P1, step_register),
                    Instruction::Add(P2, step_register),
                    Instruction::Add(P3, step_register),
                    Instruction::Add(P6, step_register),
                    Instruction::Imm(RIGHT_SCRATCH, 1),
                    Instruction::Sub(P0, RIGHT_SCRATCH),
                    Instruction::Jump(loop_head),
                    Instruction::Label(done),
                ]);
                Ok(())
            }
        }
    }

    pub(super) fn emit_half_to_single(&mut self, destination: Register, source: Register) {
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

    pub(super) fn emit_single_to_half(&mut self, destination: Register, source: Register) {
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

    pub(super) fn emit_packed_word_mask(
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

    pub(in super::super) fn packed_float_unary(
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
                for out_index in 0..4 {
                    let src_lane = usize::from((control >> (out_index * 2)) & 3);
                    self.code.extend([
                        Instruction::Mov(SCRATCH, P2),
                        Instruction::Imm(RIGHT_SCRATCH, (out_index * 4) as u64),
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
