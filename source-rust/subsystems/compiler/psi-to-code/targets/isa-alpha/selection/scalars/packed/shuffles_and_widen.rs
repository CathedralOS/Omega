use semantic_vocabulary::PlaceId;
use terminal_psi::StructuralArgument;

use super::super::integer::BitwiseOp;
use super::super::{
    Instruction, RIGHT_SCRATCH, Register, SCRATCH, Selector, TEMP1, TEMP2, TEMP5, TEMP6, TEMP7,
};
use super::{P0, P1, P2, P3, P4, P5};

#[derive(Clone, Copy)]
pub(super) struct PackedWidenSpec {
    pub(super) src_bytes: u8,
    pub(super) dst_bytes: u8,
    pub(super) count: usize,
    pub(super) src_offset_bytes: u64,
    pub(super) signed: bool,
    pub(super) zero_pad_lanes: usize,
}

#[derive(Clone, Copy)]
pub(super) struct PackedNarrowSpec {
    pub(super) src_bytes: u8,
    pub(super) dst_bytes: u8,
    pub(super) count: usize,
    pub(super) min_val: u64,
    pub(super) max_val: u64,
}

#[derive(Clone, Copy)]
pub(super) struct PackedPairNarrowSpec {
    pub(super) src_bytes: u8,
    pub(super) dst_bytes: u8,
    pub(super) half_count: usize,
    pub(super) min_val: u64,
    pub(super) max_val: u64,
    pub(super) lanes_128: usize,
}

impl Selector<'_> {
    pub(super) fn emit_packed_widen(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        spec: PackedWidenSpec,
    ) -> Result<(), String> {
        let PackedWidenSpec {
            src_bytes,
            dst_bytes,
            count,
            src_offset_bytes,
            signed,
            zero_pad_lanes,
        } = spec;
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

    pub(super) fn emit_packed_narrow_saturating(
        &mut self,
        result_place: PlaceId,
        source: &StructuralArgument,
        spec: PackedNarrowSpec,
    ) -> Result<(), String> {
        let PackedNarrowSpec {
            src_bytes,
            dst_bytes,
            count,
            min_val,
            max_val,
        } = spec;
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

    pub(super) fn emit_packed_shift_bytes_u8x16(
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

    pub(super) fn emit_packed_unpack(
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
            let (source_start, destination_start) = if high {
                (lane_base + 8, lane_base)
            } else {
                (
                    lane_base + ((pairs - 1) as u64) * elem_u64,
                    lane_base + ((pairs - 1) as u64) * pair_u64,
                )
            };
            self.code.extend([
                Instruction::Imm(P0, pairs as u64),
                Instruction::Imm(SCRATCH, source_start),
                Instruction::Mov(TEMP5, P1),
                Instruction::Add(TEMP5, SCRATCH),
                Instruction::Mov(TEMP6, P2),
                Instruction::Add(TEMP6, SCRATCH),
                Instruction::Imm(SCRATCH, destination_start),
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

    pub(super) fn emit_packed_widen_binary_u8x8(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        source_offset_bytes: u64,
        is_mul: bool,
    ) -> Result<(), String> {
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        if source_offset_bytes > 0 {
            self.code.extend([
                Instruction::Imm(SCRATCH, source_offset_bytes),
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

    pub(super) fn emit_packed_pair_narrow_saturating(
        &mut self,
        result_place: PlaceId,
        left: &StructuralArgument,
        right: &StructuralArgument,
        spec: PackedPairNarrowSpec,
    ) -> Result<(), String> {
        let PackedPairNarrowSpec {
            src_bytes,
            dst_bytes,
            half_count,
            min_val,
            max_val,
            lanes_128,
        } = spec;
        let source_half_bytes = (half_count * usize::from(src_bytes)) as u64;
        let destination_half_bytes = (half_count * usize::from(dst_bytes)) as u64;
        self.resolve_packed_argument(left)?;
        self.code.push(Instruction::Mov(P1, SCRATCH));
        self.resolve_packed_argument(right)?;
        self.code.push(Instruction::Mov(P2, SCRATCH));
        self.local_address(result_place)?;
        self.code.push(Instruction::Mov(P3, SCRATCH));
        for lane in 0..lanes_128 {
            let src_base = (lane as u64) * source_half_bytes;
            let destination_base = (lane as u64) * destination_half_bytes * 2;
            for (source_pointer, destination_byte_offset) in [
                (P1, destination_base),
                (P2, destination_base + destination_half_bytes),
            ] {
                let loop_head = self.label();
                let done = self.label();
                self.code.extend([
                    Instruction::Imm(P0, half_count as u64),
                    Instruction::Mov(TEMP6, source_pointer),
                    Instruction::Imm(SCRATCH, src_base),
                    Instruction::Add(TEMP6, SCRATCH),
                    Instruction::Mov(TEMP7, P3),
                    Instruction::Imm(SCRATCH, destination_byte_offset),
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

    pub(super) fn emit_packed_mul_add_words(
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

    pub(super) fn emit_packed_rounding_shift_right_narrow(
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

    pub(super) fn emit_packed_mul_add_bytes_sat(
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

    pub(super) fn emit_packed_interleave(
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

    pub(super) fn emit_packed_align_right_bytes(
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

    pub(super) fn emit_packed_shift_lanes_16x8(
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
    pub(super) fn emit_clmul64_xor_into(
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
}
