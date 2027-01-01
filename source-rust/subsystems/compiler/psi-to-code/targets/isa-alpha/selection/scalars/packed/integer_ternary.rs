use semantic_vocabulary::{PackedIntegerTernaryOperation as TernaryOp, PlaceId};
use terminal_psi::StructuralArgument;

use super::super::{Instruction, RIGHT_SCRATCH, SCRATCH, Selector, TEMP2, TEMP3, TEMP5};
use super::{P0, P1, P2, P3, P4, P5, P6, P7};

impl Selector<'_> {
    pub(super) fn emit_packed_dot_add(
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

    pub(in super::super) fn packed_integer_ternary(
        &mut self,
        result_place: PlaceId,
        operation: TernaryOp,
        first: &StructuralArgument,
        second: &StructuralArgument,
        third: &StructuralArgument,
    ) -> Result<(), String> {
        match operation {
            TernaryOp::Sha256Rounds2
            | TernaryOp::Sha256HashUpper
            | TernaryOp::Sha256HashLower
            | TernaryOp::Sha256Schedule1
            | TernaryOp::ExclusiveOr3
            | TernaryOp::BitClearExclusiveOr => {
                Err("this vector round requires a matching x86-64 or AArch64 target".to_owned())
            }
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
}
