use semantic_vocabulary::PlaceId;
use terminal_psi::StructuralArgument;

use super::super::integer::BitwiseOp;
use super::super::{
    Instruction, RIGHT_SCRATCH, SCRATCH, STRIDE, Selector, TEMP1, TEMP2, TEMP3, TEMP5,
};
use super::{P0, P1, P2, P3, P4, P5, PackedLaneBinOp, PackedLaneReduceOp, PackedLaneUnaryOp};

impl Selector<'_> {
    pub(super) fn resolve_packed_argument(
        &mut self,
        argument: &StructuralArgument,
    ) -> Result<(), String> {
        let leaf_type = if argument.path.is_empty() {
            self.local_address(argument.place)?;
            self.place_type(argument.place).ok()
        } else {
            self.resolve_local_path(argument.place, &argument.path, &[])?
                .leaf_type
        };
        if let Some(ty) = leaf_type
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

    pub(super) fn emit_packed_copy_words(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        source_word_offset: usize,
        word_count: usize,
    ) -> Result<(), String> {
        debug_assert!(word_count == 2 || word_count == 4);
        self.resolve_packed_argument(source)?;
        self.code.push(Instruction::Mov(TEMP1, SCRATCH));
        for _ in 0..source_word_offset {
            self.code.push(Instruction::Add(TEMP1, STRIDE));
        }
        let registers = [P0, P1, P2, P3];
        for (index, &reg) in registers[..word_count].iter().enumerate() {
            self.code.push(Instruction::Load(reg, TEMP1));
            if index + 1 < word_count {
                self.code.push(Instruction::Add(TEMP1, STRIDE));
            }
        }
        self.local_address(result_place)?;
        for (index, &reg) in registers[..word_count].iter().enumerate() {
            self.code.push(Instruction::Store(SCRATCH, reg));
            if index + 1 < word_count {
                self.code.push(Instruction::Add(SCRATCH, STRIDE));
            }
        }
        Ok(())
    }

    pub(super) fn emit_packed_bitwise_words(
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

    pub(super) fn emit_packed_lane_binary(
        &mut self,
        result_place: PlaceId,
        operands: (&StructuralArgument, &StructuralArgument),
        lane_bytes: u8,
        lane_count: usize,
        signed: bool,
        operation: PackedLaneBinOp,
    ) -> Result<(), String> {
        let (left, right) = operands;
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

        match operation {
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
                    .push(if matches!(operation, PackedLaneBinOp::SaturatingAdd) {
                        Instruction::Add(P4, P5)
                    } else {
                        Instruction::Sub(P4, P5)
                    });
                let (minimum_value, maximum_value) = match (lane_bytes, signed) {
                    (1, false) => (0u64, 255u64),
                    (1, true) => (-128i64 as u64, 127u64),
                    (2, false) => (0u64, 65535u64),
                    (2, true) => (-32768i64 as u64, 32767u64),
                    _ => unreachable!(),
                };
                let clamp_to_scratch = self.label();
                let clamped = self.label();
                self.code.extend([
                    Instruction::Imm(SCRATCH, minimum_value),
                    Instruction::JumpLess(P4, SCRATCH, clamp_to_scratch),
                    Instruction::Imm(SCRATCH, maximum_value),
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

    pub(super) fn emit_packed_movemask(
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

    pub(super) fn emit_packed_lane_unary(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        lane_bytes: u8,
        lane_count: usize,
        operation: PackedLaneUnaryOp,
    ) -> Result<(), String> {
        let lane_bits = lane_bytes * 8;
        match operation {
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
            operation,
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

        match operation {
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
            Instruction::Imm(RIGHT_SCRATCH, 1),
            Instruction::Sub(P0, RIGHT_SCRATCH),
            Instruction::Jump(loop_head),
            Instruction::Label(done),
        ]);
        Ok(())
    }

    pub(super) fn emit_packed_lane_reduce(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        lane_bytes: u8,
        lane_count: usize,
        signed: bool,
        operation: PackedLaneReduceOp,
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
        match operation {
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
}
