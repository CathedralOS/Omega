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
            _ => Err(format!(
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
                    _ => unreachable!(),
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
            _ => Err(format!(
                "unsupported Alpha PackedIntegerBinary operation {operation:?}"
            )),
        }
    }
}
