// Out-of-line shared runtime helper subroutines emitted once per Alpha tape
// when referenced by selected instructions.
//
// Helpers execute on the Alpha hardware CALL/RET stack without touching `FRAME`
// (`R1`), `RESULT` (`R0`), `STRIDE` (`R2`), spill temporaries (`R6..R8`), or
// allocatable registers (`R16..R31`), so register allocation treats calls to
// `Label::RuntimeHelper` as non-clobbering intra-instruction operations.

use super::{FIRST_STAGING, Fixed, Instruction, Label, Register, STRIDE};

const SCRATCH: Register = Fixed(3);
const RIGHT_SCRATCH: Register = Fixed(4);
const AUXILIARY: Register = Fixed(5);
const TEMP1: Register = Fixed(9);
const TEMP2: Register = Fixed(10);
const TEMP3: Register = Fixed(11);
const TEMP4: Register = Fixed(12);
const TEMP5: Register = Fixed(13);
const TEMP6: Register = Fixed(14);
const TEMP7: Register = Fixed(15);

const W0: Register = Fixed(FIRST_STAGING);
const W1: Register = Fixed(FIRST_STAGING + 1);
const W2: Register = Fixed(FIRST_STAGING + 2);
const W3: Register = Fixed(FIRST_STAGING + 3);
const W4: Register = Fixed(FIRST_STAGING + 4);
const W5: Register = Fixed(FIRST_STAGING + 5);
const W6: Register = Fixed(FIRST_STAGING + 6);
const W7: Register = Fixed(FIRST_STAGING + 7);
const W8: Register = Fixed(FIRST_STAGING + 8);
const W9: Register = Fixed(FIRST_STAGING + 9);
const W10: Register = Fixed(FIRST_STAGING + 10);
const W11: Register = Fixed(FIRST_STAGING + 11);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub(crate) enum AlphaRuntimeHelper {
    BitwiseAnd = 0,
    BitwiseOr = 1,
    BitwiseXor = 2,
    DivU64 = 3,
    RemU64 = 4,
    ShiftLeft64 = 5,
    ShiftRightU64 = 6,
    ShiftRightI64 = 7,
    LoadLeU16 = 8,
    LoadLeI16 = 9,
    LoadLeU32 = 10,
    LoadLeI32 = 11,
    StoreLe16 = 12,
    StoreLe32 = 13,
    CopyWords = 14,
    CopyBytes = 15,
    Clz64 = 16,
    Ctz64 = 17,
    SwapBytes = 18,
    LoadEncodedScalar = 19,
    StoreEncodedScalar = 20,
    WideMulHiU64 = 21,
    WideDivRemU128 = 22,
    Popcnt64 = 23,
    HeapAllocate = 24,
    ZeroBytes = 25,
}

impl AlphaRuntimeHelper {
    pub(crate) const ALL: [Self; 26] = [
        Self::BitwiseAnd,
        Self::BitwiseOr,
        Self::BitwiseXor,
        Self::DivU64,
        Self::RemU64,
        Self::ShiftLeft64,
        Self::ShiftRightU64,
        Self::ShiftRightI64,
        Self::LoadLeU16,
        Self::LoadLeI16,
        Self::LoadLeU32,
        Self::LoadLeI32,
        Self::StoreLe16,
        Self::StoreLe32,
        Self::CopyWords,
        Self::CopyBytes,
        Self::Clz64,
        Self::Ctz64,
        Self::SwapBytes,
        Self::LoadEncodedScalar,
        Self::StoreEncodedScalar,
        Self::WideMulHiU64,
        Self::WideDivRemU128,
        Self::Popcnt64,
        Self::HeapAllocate,
        Self::ZeroBytes,
    ];

    pub(crate) const fn bit(self) -> u32 {
        1u32 << (self as u32)
    }
}

pub(crate) fn collect_used_helpers(code: &[Instruction]) -> u32 {
    let mut mask = 0u32;
    for instruction in code {
        if let Instruction::Call(Label::RuntimeHelper(helper)) = *instruction {
            mask |= helper.bit();
        }
    }
    mask
}

pub(crate) fn runtime_helpers_code(used_mask: u32) -> Vec<Instruction> {
    if used_mask == 0 {
        return Vec::new();
    }
    let mut out = Vec::new();
    for helper in AlphaRuntimeHelper::ALL {
        if (used_mask & helper.bit()) != 0 {
            emit_helper(helper, &mut out);
        }
    }
    out
}

struct HelperEmitter<'a> {
    helper: AlphaRuntimeHelper,
    next_local: usize,
    out: &'a mut Vec<Instruction>,
}

impl<'a> HelperEmitter<'a> {
    fn new(helper: AlphaRuntimeHelper, out: &'a mut Vec<Instruction>) -> Self {
        out.push(Instruction::Label(Label::RuntimeHelper(helper)));
        Self {
            helper,
            next_local: 0,
            out,
        }
    }

    fn label(&mut self) -> Label {
        let id = self.next_local;
        self.next_local += 1;
        Label::RuntimeHelperLocal(self.helper, id)
    }

    fn sign_extend_scratch(&mut self, bits: u16) {
        let done = self.label();
        let modulus = 1u64 << bits;
        self.out.extend([
            Instruction::Imm(AUXILIARY, modulus / 2),
            Instruction::JumpLess(SCRATCH, AUXILIARY, done),
            Instruction::Imm(RIGHT_SCRATCH, modulus),
            Instruction::Sub(SCRATCH, RIGHT_SCRATCH),
            Instruction::Label(done),
        ]);
    }

    fn emit_high_bit(&mut self, dst: Register, src: Register) {
        let is_neg = self.label();
        let done = self.label();
        self.out.extend([
            Instruction::Imm(SCRATCH, 0),
            Instruction::JumpLess(src, SCRATCH, is_neg),
            Instruction::Imm(dst, 0),
            Instruction::Jump(done),
            Instruction::Label(is_neg),
            Instruction::Imm(dst, 1),
            Instruction::Label(done),
        ]);
    }

    fn emit_jump_u64_less(&mut self, left: Register, right: Register, target: Label) {
        self.out.extend([
            Instruction::Imm(SCRATCH, 1u64 << 63),
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 63),
            Instruction::Add(SCRATCH, left),
            Instruction::Add(RIGHT_SCRATCH, right),
            Instruction::JumpLess(SCRATCH, RIGHT_SCRATCH, target),
        ]);
    }

    fn emit_split_u64_32(&mut self, input: Register, lo32: Register, hi32: Register) {
        let is_neg = self.label();
        let done = self.label();
        self.out.extend([
            Instruction::Mov(SCRATCH, input),
            Instruction::Imm(AUXILIARY, 0),
            Instruction::JumpLess(SCRATCH, AUXILIARY, is_neg),
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 32),
            Instruction::Mov(hi32, SCRATCH),
            Instruction::Div(hi32, RIGHT_SCRATCH),
            Instruction::Mov(lo32, SCRATCH),
            Instruction::Mod(lo32, RIGHT_SCRATCH),
            Instruction::Jump(done),
            Instruction::Label(is_neg),
            Instruction::Imm(AUXILIARY, 1u64 << 63),
            Instruction::Sub(SCRATCH, AUXILIARY),
            Instruction::Imm(RIGHT_SCRATCH, 1u64 << 32),
            Instruction::Mov(hi32, SCRATCH),
            Instruction::Div(hi32, RIGHT_SCRATCH),
            Instruction::Imm(AUXILIARY, 1u64 << 31),
            Instruction::Add(hi32, AUXILIARY),
            Instruction::Mov(lo32, SCRATCH),
            Instruction::Mod(lo32, RIGHT_SCRATCH),
            Instruction::Label(done),
        ]);
    }

    fn emit_nonneg_shr_binary(&mut self) {
        for step in [32u32, 16, 8, 4, 2, 1] {
            let skip = self.label();
            self.out.extend([
                Instruction::Imm(AUXILIARY, u64::from(step)),
                Instruction::JumpLess(RIGHT_SCRATCH, AUXILIARY, skip),
                Instruction::Sub(RIGHT_SCRATCH, AUXILIARY),
                Instruction::Imm(TEMP1, 1u64 << step),
                Instruction::Div(SCRATCH, TEMP1),
                Instruction::Label(skip),
            ]);
        }
    }
}

fn emit_helper(helper: AlphaRuntimeHelper, out: &mut Vec<Instruction>) {
    let mut e = HelperEmitter::new(helper, out);
    match helper {
        AlphaRuntimeHelper::BitwiseAnd
        | AlphaRuntimeHelper::BitwiseOr
        | AlphaRuntimeHelper::BitwiseXor => {
            // IN: SCRATCH = left, RIGHT_SCRATCH = right; OUT: TEMP1 = result.
            // Preserves TEMP6, TEMP7, R128..R255.
            // O(1) short-circuits for zero and equal operands before the 64-bit loop.
            let ret_zero = e.label();
            let ret_left = e.label();
            let ret_right = e.label();
            let done = e.label();
            if helper == AlphaRuntimeHelper::BitwiseAnd {
                e.out.extend([
                    Instruction::JumpZero(SCRATCH, ret_zero),
                    Instruction::JumpZero(RIGHT_SCRATCH, ret_zero),
                    Instruction::JumpEqual(SCRATCH, RIGHT_SCRATCH, ret_left),
                ]);
            } else if helper == AlphaRuntimeHelper::BitwiseOr {
                e.out.extend([
                    Instruction::JumpZero(SCRATCH, ret_right),
                    Instruction::JumpZero(RIGHT_SCRATCH, ret_left),
                    Instruction::JumpEqual(SCRATCH, RIGHT_SCRATCH, ret_left),
                ]);
            } else {
                e.out.extend([
                    Instruction::JumpZero(SCRATCH, ret_right),
                    Instruction::JumpZero(RIGHT_SCRATCH, ret_left),
                    Instruction::JumpEqual(SCRATCH, RIGHT_SCRATCH, ret_zero),
                ]);
            }
            // x + y counts a shared bit twice. Keep the wrapping sum
            // for OR and XOR, then subtract one or two copies of x & y.
            if helper != AlphaRuntimeHelper::BitwiseAnd {
                e.out.extend([
                    Instruction::Mov(TEMP5, SCRATCH),
                    Instruction::Add(TEMP5, RIGHT_SCRATCH),
                ]);
            }
            let loop_head = e.label();
            let skip_set = e.label();
            e.out.extend([
                Instruction::Imm(TEMP1, 0),
                Instruction::Imm(TEMP2, 64),
                Instruction::Imm(TEMP3, 0),
                Instruction::Imm(TEMP4, u64::MAX),
                Instruction::Label(loop_head),
                Instruction::Add(TEMP1, TEMP1),
                // Signed -1 < x exactly when the high bit of x is clear.
                Instruction::JumpLess(TEMP4, SCRATCH, skip_set),
                Instruction::JumpLess(TEMP4, RIGHT_SCRATCH, skip_set),
                Instruction::Sub(TEMP1, TEMP4),
                Instruction::Label(skip_set),
                Instruction::Add(SCRATCH, SCRATCH),
                Instruction::Add(RIGHT_SCRATCH, RIGHT_SCRATCH),
                Instruction::Add(TEMP2, TEMP4),
                Instruction::JumpLess(TEMP3, TEMP2, loop_head),
            ]);
            if helper == AlphaRuntimeHelper::BitwiseXor {
                e.out.push(Instruction::Add(TEMP1, TEMP1));
            }
            if helper != AlphaRuntimeHelper::BitwiseAnd {
                e.out.extend([
                    Instruction::Sub(TEMP5, TEMP1),
                    Instruction::Mov(TEMP1, TEMP5),
                ]);
            }
            e.out.extend([
                Instruction::Jump(done),
                Instruction::Label(ret_zero),
                Instruction::Imm(TEMP1, 0),
                Instruction::Jump(done),
                Instruction::Label(ret_left),
                Instruction::Mov(TEMP1, SCRATCH),
                Instruction::Jump(done),
                Instruction::Label(ret_right),
                Instruction::Mov(TEMP1, RIGHT_SCRATCH),
                Instruction::Label(done),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::DivU64 | AlphaRuntimeHelper::RemU64 => {
            // IN: SCRATCH = n, RIGHT_SCRATCH = d; OUT: SCRATCH = q/r.
            // Preserves TEMP5..TEMP7, R128..R255.
            let is_rem = matches!(helper, AlphaRuntimeHelper::RemU64);
            let big_divisor = e.label();
            let big_dividend = e.label();
            let no_carry = e.label();
            let lt_divisor = e.label();
            let trap = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::Imm(TEMP1, 0),
                Instruction::JumpZero(RIGHT_SCRATCH, trap),
                Instruction::JumpLess(RIGHT_SCRATCH, TEMP1, big_divisor),
                Instruction::JumpLess(SCRATCH, TEMP1, big_dividend),
                if is_rem {
                    Instruction::Mod(SCRATCH, RIGHT_SCRATCH)
                } else {
                    Instruction::Div(SCRATCH, RIGHT_SCRATCH)
                },
                Instruction::Jump(done),
                Instruction::Label(big_dividend),
                Instruction::Imm(AUXILIARY, 1u64 << 63),
                Instruction::Mov(TEMP2, SCRATCH),
                Instruction::Add(TEMP2, AUXILIARY),
                Instruction::Imm(TEMP3, 2),
                Instruction::Mov(TEMP4, TEMP2),
                Instruction::Mod(TEMP4, TEMP3),
                Instruction::Div(TEMP2, TEMP3),
                Instruction::Imm(AUXILIARY, 1u64 << 62),
                Instruction::Add(TEMP2, AUXILIARY),
                Instruction::Mov(SCRATCH, TEMP2),
                Instruction::Div(SCRATCH, RIGHT_SCRATCH),
                Instruction::Add(SCRATCH, SCRATCH),
                Instruction::Mod(TEMP2, RIGHT_SCRATCH),
                Instruction::Mov(TEMP3, RIGHT_SCRATCH),
                Instruction::Sub(TEMP3, TEMP2),
                Instruction::Add(TEMP2, TEMP4),
                Instruction::JumpLess(TEMP2, TEMP3, no_carry),
            ]);
            if is_rem {
                e.out.extend([
                    Instruction::Sub(TEMP2, TEMP3),
                    Instruction::Mov(SCRATCH, TEMP2),
                ]);
            } else {
                e.out.extend([
                    Instruction::Imm(AUXILIARY, 1),
                    Instruction::Add(SCRATCH, AUXILIARY),
                ]);
            }
            e.out
                .extend([Instruction::Jump(done), Instruction::Label(no_carry)]);
            if is_rem {
                e.out.extend([
                    Instruction::Mov(AUXILIARY, RIGHT_SCRATCH),
                    Instruction::Sub(AUXILIARY, TEMP3),
                    Instruction::Add(TEMP2, AUXILIARY),
                    Instruction::Mov(SCRATCH, TEMP2),
                ]);
            }
            e.out.extend([
                Instruction::Jump(done),
                Instruction::Label(big_divisor),
                Instruction::Imm(AUXILIARY, u64::MAX),
                Instruction::JumpLess(AUXILIARY, SCRATCH, lt_divisor),
                Instruction::JumpLess(SCRATCH, RIGHT_SCRATCH, lt_divisor),
                if is_rem {
                    Instruction::Sub(SCRATCH, RIGHT_SCRATCH)
                } else {
                    Instruction::Imm(SCRATCH, 1)
                },
                Instruction::Jump(done),
                Instruction::Label(lt_divisor),
            ]);
            if !is_rem {
                e.out.push(Instruction::Imm(SCRATCH, 0));
            }
            e.out.extend([
                Instruction::Jump(done),
                Instruction::Label(trap),
                Instruction::Trap,
                Instruction::Label(done),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::ShiftLeft64 => {
            // IN: SCRATCH = val, RIGHT_SCRATCH = count; OUT: SCRATCH.
            // O(log n) binary exponentiation (at most 6 steps); preserves TEMP2..TEMP7, R128..R255.
            let in_range = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::JumpZero(RIGHT_SCRATCH, done),
                Instruction::Imm(AUXILIARY, 64),
                Instruction::JumpLess(RIGHT_SCRATCH, AUXILIARY, in_range),
                Instruction::Imm(SCRATCH, 0),
                Instruction::Jump(done),
                Instruction::Label(in_range),
            ]);
            for step in [32u32, 16, 8, 4, 2, 1] {
                let skip = e.label();
                e.out.extend([
                    Instruction::Imm(AUXILIARY, u64::from(step)),
                    Instruction::JumpLess(RIGHT_SCRATCH, AUXILIARY, skip),
                    Instruction::Sub(RIGHT_SCRATCH, AUXILIARY),
                ]);
                if step == 1 {
                    e.out.push(Instruction::Add(SCRATCH, SCRATCH));
                } else {
                    e.out.extend([
                        Instruction::Imm(TEMP1, 1u64 << step),
                        Instruction::Mul(SCRATCH, TEMP1),
                    ]);
                }
                e.out.push(Instruction::Label(skip));
            }
            e.out
                .extend([Instruction::Label(done), Instruction::Return]);
        }
        AlphaRuntimeHelper::ShiftRightU64 => {
            // IN: SCRATCH = val, RIGHT_SCRATCH = count; OUT: SCRATCH.
            // O(log n) binary exponentiation (at most 7 DIVs); preserves TEMP4..TEMP7, R128..R255.
            let in_range = e.label();
            let rest = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::JumpZero(RIGHT_SCRATCH, done),
                Instruction::Imm(AUXILIARY, 64),
                Instruction::JumpLess(RIGHT_SCRATCH, AUXILIARY, in_range),
                Instruction::Imm(SCRATCH, 0),
                Instruction::Jump(done),
                Instruction::Label(in_range),
                Instruction::Imm(TEMP3, u64::MAX),
                Instruction::JumpLess(TEMP3, SCRATCH, rest),
                Instruction::Imm(TEMP1, 1),
                Instruction::Imm(TEMP2, 2),
                Instruction::Imm(AUXILIARY, 1u64 << 63),
                Instruction::Add(SCRATCH, AUXILIARY),
                Instruction::Div(SCRATCH, TEMP2),
                Instruction::Imm(AUXILIARY, 1u64 << 62),
                Instruction::Add(SCRATCH, AUXILIARY),
                Instruction::Sub(RIGHT_SCRATCH, TEMP1),
                Instruction::Label(rest),
            ]);
            e.emit_nonneg_shr_binary();
            e.out
                .extend([Instruction::Label(done), Instruction::Return]);
        }
        AlphaRuntimeHelper::ShiftRightI64 => {
            // IN: SCRATCH = val, RIGHT_SCRATCH = count; OUT: SCRATCH.
            // O(log n) binary exponentiation (at most 6 DIVs); preserves TEMP4..TEMP7, R128..R255.
            let is_neg = e.label();
            let do_shift = e.label();
            let in_range = e.label();
            let after_shift = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::JumpZero(RIGHT_SCRATCH, done),
                Instruction::Imm(TEMP3, 0),
                Instruction::JumpLess(SCRATCH, TEMP3, is_neg),
                Instruction::Jump(do_shift),
                Instruction::Label(is_neg),
                Instruction::Imm(TEMP3, 1),
                Instruction::Imm(AUXILIARY, u64::MAX),
                Instruction::Sub(AUXILIARY, SCRATCH),
                Instruction::Mov(SCRATCH, AUXILIARY),
                Instruction::Label(do_shift),
                Instruction::Imm(AUXILIARY, 64),
                Instruction::JumpLess(RIGHT_SCRATCH, AUXILIARY, in_range),
                Instruction::Imm(SCRATCH, 0),
                Instruction::Jump(after_shift),
                Instruction::Label(in_range),
            ]);
            e.emit_nonneg_shr_binary();
            e.out.extend([
                Instruction::Label(after_shift),
                Instruction::JumpZero(TEMP3, done),
                Instruction::Imm(AUXILIARY, u64::MAX),
                Instruction::Sub(AUXILIARY, SCRATCH),
                Instruction::Mov(SCRATCH, AUXILIARY),
                Instruction::Label(done),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::LoadLeU16
        | AlphaRuntimeHelper::LoadLeI16
        | AlphaRuntimeHelper::LoadLeU32
        | AlphaRuntimeHelper::LoadLeI32 => {
            // IN: SCRATCH = address; OUT: SCRATCH = loaded value.
            // Preserves TEMP3..TEMP7, R128..R255.
            let byte_size = if matches!(
                helper,
                AlphaRuntimeHelper::LoadLeU16 | AlphaRuntimeHelper::LoadLeI16
            ) {
                2u8
            } else {
                4u8
            };
            let signed = matches!(
                helper,
                AlphaRuntimeHelper::LoadLeI16 | AlphaRuntimeHelper::LoadLeI32
            );
            e.out.extend([
                Instruction::Mov(TEMP1, SCRATCH),
                Instruction::Imm(TEMP2, 1),
                Instruction::LoadByte(SCRATCH, TEMP1),
            ]);
            for byte in 1..byte_size {
                e.out.extend([
                    Instruction::Add(TEMP1, TEMP2),
                    Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
                    Instruction::Imm(AUXILIARY, 1u64 << (u32::from(byte) * 8)),
                    Instruction::Mul(RIGHT_SCRATCH, AUXILIARY),
                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                ]);
            }
            if signed {
                e.sign_extend_scratch(u16::from(byte_size) * 8);
            }
            e.out.push(Instruction::Return);
        }
        AlphaRuntimeHelper::StoreLe16 | AlphaRuntimeHelper::StoreLe32 => {
            // IN: SCRATCH = address, TEMP2 = value.
            // Preserves TEMP5..TEMP7, R128..R255.
            let byte_size = if matches!(helper, AlphaRuntimeHelper::StoreLe16) {
                2u8
            } else {
                4u8
            };
            let modulus = 1u64 << (u32::from(byte_size) * 8);
            let nonneg = e.label();
            e.out.extend([
                Instruction::Mov(TEMP1, SCRATCH),
                Instruction::Imm(AUXILIARY, u64::MAX),
                Instruction::JumpLess(AUXILIARY, TEMP2, nonneg),
                Instruction::Imm(RIGHT_SCRATCH, modulus),
                Instruction::Add(TEMP2, RIGHT_SCRATCH),
                Instruction::Label(nonneg),
                Instruction::Imm(TEMP3, 1),
                Instruction::Imm(TEMP4, 256),
            ]);
            for byte in 0..byte_size {
                if byte > 0 {
                    e.out.extend([
                        Instruction::Div(TEMP2, TEMP4),
                        Instruction::Add(TEMP1, TEMP3),
                    ]);
                }
                e.out.push(Instruction::StoreByte(TEMP1, TEMP2));
            }
            e.out.push(Instruction::Return);
        }
        AlphaRuntimeHelper::CopyWords => {
            // TEMP1 = dst, TEMP2 = src, TEMP3 = nonzero whole-word byte span.
            // A successful first store bounds dst to Alpha memory, so the
            // exclusive end (dst + a u32 span) fits the signed comparison.
            // Both cursors reach the first tail byte. Preserve TEMP5..TEMP7,
            // AUXILIARY and R128..R255.
            let loop_label = e.label();
            e.out.extend([
                Instruction::Add(TEMP3, TEMP1),
                Instruction::Label(loop_label),
                Instruction::Load(RIGHT_SCRATCH, TEMP2),
                Instruction::Store(TEMP1, RIGHT_SCRATCH),
                Instruction::Add(TEMP1, STRIDE),
                Instruction::Add(TEMP2, STRIDE),
                Instruction::JumpLess(TEMP1, TEMP3, loop_label),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::CopyBytes => {
            // IN: TEMP1 = dst, TEMP2 = src, TEMP3 = byte_count.
            // Copies 8 bytes per iteration while remaining >= 8, then finishes
            // with a 1-byte tail loop. Advances TEMP1 and TEMP2; preserves
            // TEMP5..TEMP7, AUXILIARY, R128..R255.
            let word_loop = e.label();
            let tail_init = e.label();
            let byte_loop = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::Label(word_loop),
                Instruction::JumpLess(TEMP3, STRIDE, tail_init),
                Instruction::Load(RIGHT_SCRATCH, TEMP2),
                Instruction::Store(TEMP1, RIGHT_SCRATCH),
                Instruction::Add(TEMP1, STRIDE),
                Instruction::Add(TEMP2, STRIDE),
                Instruction::Sub(TEMP3, STRIDE),
                Instruction::Jump(word_loop),
                Instruction::Label(tail_init),
                Instruction::Imm(TEMP4, 1),
                Instruction::Label(byte_loop),
                Instruction::JumpZero(TEMP3, done),
                Instruction::LoadByte(RIGHT_SCRATCH, TEMP2),
                Instruction::StoreByte(TEMP1, RIGHT_SCRATCH),
                Instruction::Add(TEMP1, TEMP4),
                Instruction::Add(TEMP2, TEMP4),
                Instruction::Sub(TEMP3, TEMP4),
                Instruction::Jump(byte_loop),
                Instruction::Label(done),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::Clz64 => {
            // IN: SCRATCH = MSB-aligned value, TEMP2 = bit_width; OUT: SCRATCH.
            // O(log n) 6-step binary search on non-zero SCRATCH.
            let is_zero = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::JumpZero(SCRATCH, is_zero),
                Instruction::Imm(TEMP1, 0),
                Instruction::Imm(TEMP3, 0),
            ]);
            for step in [32u32, 16, 8, 4, 2] {
                let take = e.label();
                let skip = e.label();
                let limit = 1u64 << (64 - step);
                e.out.extend([
                    // Top `step` bits are zero iff 0 <= SCRATCH < 2^(64 - step).
                    Instruction::JumpLess(SCRATCH, TEMP3, skip),
                    Instruction::Imm(AUXILIARY, limit),
                    Instruction::JumpLess(SCRATCH, AUXILIARY, take),
                    Instruction::Jump(skip),
                    Instruction::Label(take),
                    Instruction::Imm(TEMP4, u64::from(step)),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Imm(AUXILIARY, 1u64 << step),
                    Instruction::Mul(SCRATCH, AUXILIARY),
                    Instruction::Label(skip),
                ]);
            }
            // Final 1-bit check: bit 63 is 0 iff SCRATCH >= 0.
            let bit63_set = e.label();
            e.out.extend([
                Instruction::JumpLess(SCRATCH, TEMP3, bit63_set),
                Instruction::Imm(TEMP4, 1),
                Instruction::Add(TEMP1, TEMP4),
                Instruction::Label(bit63_set),
                Instruction::Jump(done),
                Instruction::Label(is_zero),
                Instruction::Mov(TEMP1, TEMP2),
                Instruction::Label(done),
                Instruction::Mov(SCRATCH, TEMP1),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::Popcnt64 => {
            // IN: SCRATCH = value; OUT: SCRATCH = number of set bits.
            // Clear bit 63 (if set) so SCRATCH >= 0, then consume 2 bits per iteration:
            // for r = SCRATCH % 4 in {0, 1, 2, 3}, popcnt(r) == (r + 1) / 2 (branchless).
            let is_neg = e.label();
            let positive = e.label();
            let loop_head = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::Imm(TEMP1, 0),
                Instruction::Imm(TEMP3, 0),
                Instruction::JumpLess(SCRATCH, TEMP3, is_neg),
                Instruction::Jump(positive),
                Instruction::Label(is_neg),
                Instruction::Imm(AUXILIARY, 1u64 << 63),
                Instruction::Add(SCRATCH, AUXILIARY),
                Instruction::Imm(TEMP1, 1),
                Instruction::Label(positive),
                Instruction::Imm(TEMP2, 4),
                Instruction::Imm(TEMP3, 2),
                Instruction::Imm(TEMP4, 1),
                Instruction::Label(loop_head),
                Instruction::JumpZero(SCRATCH, done),
                Instruction::Mov(AUXILIARY, SCRATCH),
                Instruction::Mod(AUXILIARY, TEMP2),
                Instruction::Div(SCRATCH, TEMP2),
                Instruction::Add(AUXILIARY, TEMP4),
                Instruction::Div(AUXILIARY, TEMP3),
                Instruction::Add(TEMP1, AUXILIARY),
                Instruction::Jump(loop_head),
                Instruction::Label(done),
                Instruction::Mov(SCRATCH, TEMP1),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::Ctz64 => {
            // IN: SCRATCH = value, TEMP5 = bit_width (returned when SCRATCH == 0); OUT: SCRATCH.
            // O(log n) 6-step binary search on non-zero SCRATCH.
            let is_zero = e.label();
            let only_msb = e.label();
            let clear_msb = e.label();
            let positive = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::JumpZero(SCRATCH, is_zero),
                Instruction::Imm(AUXILIARY, 1u64 << 63),
                Instruction::JumpEqual(SCRATCH, AUXILIARY, only_msb),
                Instruction::Imm(TEMP3, 0),
                Instruction::JumpLess(SCRATCH, TEMP3, clear_msb),
                Instruction::Jump(positive),
                Instruction::Label(clear_msb),
                // Bit 63 is set alongside at least one lower bit; clearing bit 63
                // preserves ctz and makes SCRATCH positive in [1, 2^63 - 1].
                Instruction::Add(SCRATCH, AUXILIARY),
                Instruction::Label(positive),
                Instruction::Imm(TEMP1, 0),
            ]);
            for step in [32u32, 16, 8, 4, 2, 1] {
                let is_divisible = e.label();
                let next_step = e.label();
                let modulus = 1u64 << step;
                e.out.extend([
                    Instruction::Imm(TEMP2, modulus),
                    Instruction::Mov(AUXILIARY, SCRATCH),
                    Instruction::Mod(AUXILIARY, TEMP2),
                    Instruction::JumpZero(AUXILIARY, is_divisible),
                    Instruction::Jump(next_step),
                    Instruction::Label(is_divisible),
                    Instruction::Imm(TEMP4, u64::from(step)),
                    Instruction::Add(TEMP1, TEMP4),
                    Instruction::Div(SCRATCH, TEMP2),
                    Instruction::Label(next_step),
                ]);
            }
            e.out.extend([
                Instruction::Jump(done),
                Instruction::Label(only_msb),
                Instruction::Imm(TEMP1, 63),
                Instruction::Jump(done),
                Instruction::Label(is_zero),
                Instruction::Mov(TEMP1, TEMP5),
                Instruction::Label(done),
                Instruction::Mov(SCRATCH, TEMP1),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::SwapBytes => {
            // IN: SCRATCH = value, TEMP2 = n_bytes; OUT: SCRATCH.
            let loop_head = e.label();
            let high_bit = e.label();
            let next_byte = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::Imm(TEMP1, 0),
                Instruction::Imm(TEMP3, 256),
                Instruction::Imm(TEMP4, 1),
                Instruction::Imm(TEMP5, 0),
                Instruction::Label(loop_head),
                Instruction::JumpZero(TEMP2, done),
                Instruction::JumpLess(SCRATCH, TEMP5, high_bit),
                Instruction::Mov(AUXILIARY, SCRATCH),
                Instruction::Mod(AUXILIARY, TEMP3),
                Instruction::Div(SCRATCH, TEMP3),
                Instruction::Jump(next_byte),
                Instruction::Label(high_bit),
                Instruction::Imm(AUXILIARY, 1u64 << 63),
                Instruction::Add(SCRATCH, AUXILIARY),
                Instruction::Mov(AUXILIARY, SCRATCH),
                Instruction::Mod(AUXILIARY, TEMP3),
                Instruction::Div(SCRATCH, TEMP3),
                Instruction::Imm(RIGHT_SCRATCH, 1u64 << 55),
                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                Instruction::Label(next_byte),
                Instruction::Mul(TEMP1, TEMP3),
                Instruction::Add(TEMP1, AUXILIARY),
                Instruction::Sub(TEMP2, TEMP4),
                Instruction::Jump(loop_head),
                Instruction::Label(done),
                Instruction::Mov(SCRATCH, TEMP1),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::LoadEncodedScalar => {
            // IN: SCRATCH = descriptor address; OUT: TEMP4 = loaded scalar.
            let loop_label = e.label();
            let after_load = e.label();
            let check_width = e.label();
            let do_sext = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::Load(TEMP1, SCRATCH),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Load(TEMP2, SCRATCH),
                Instruction::Imm(AUXILIARY, 256),
                Instruction::Mov(TEMP3, TEMP2),
                Instruction::Mod(TEMP3, AUXILIARY),
                Instruction::Div(TEMP2, AUXILIARY),
                Instruction::Imm(TEMP4, 0),
                Instruction::Imm(TEMP5, 1),
                Instruction::Mov(TEMP6, TEMP3),
                Instruction::Imm(TEMP7, 1),
                Instruction::Label(loop_label),
                Instruction::JumpZero(TEMP6, after_load),
                Instruction::LoadByte(RIGHT_SCRATCH, TEMP1),
                Instruction::Mul(RIGHT_SCRATCH, TEMP5),
                Instruction::Add(TEMP4, RIGHT_SCRATCH),
                Instruction::Add(TEMP1, TEMP7),
                Instruction::Mul(TEMP5, AUXILIARY),
                Instruction::Sub(TEMP6, TEMP7),
                Instruction::Jump(loop_label),
                Instruction::Label(after_load),
                Instruction::Imm(RIGHT_SCRATCH, 1),
                Instruction::JumpEqual(TEMP2, RIGHT_SCRATCH, check_width),
                Instruction::Jump(done),
                Instruction::Label(check_width),
                Instruction::JumpLess(TEMP3, STRIDE, do_sext),
                Instruction::Jump(done),
                Instruction::Label(do_sext),
                Instruction::Imm(RIGHT_SCRATCH, 2),
                Instruction::Mov(AUXILIARY, TEMP5),
                Instruction::Div(AUXILIARY, RIGHT_SCRATCH),
                Instruction::JumpLess(TEMP4, AUXILIARY, done),
                Instruction::Sub(TEMP4, TEMP5),
                Instruction::Label(done),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::StoreEncodedScalar => {
            // IN: SCRATCH = descriptor address, TEMP4 = scalar value.
            let loop_label = e.label();
            let shift_nonneg = e.label();
            let after_shift = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::Load(TEMP1, SCRATCH),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Load(TEMP2, SCRATCH),
                Instruction::Imm(AUXILIARY, 256),
                Instruction::Mod(TEMP2, AUXILIARY),
                Instruction::Imm(TEMP3, 1),
                Instruction::Imm(TEMP5, 0),
                Instruction::Imm(TEMP6, 1u64 << 63),
                Instruction::Imm(TEMP7, 1u64 << 55),
                Instruction::Label(loop_label),
                Instruction::JumpZero(TEMP2, done),
                Instruction::StoreByte(TEMP1, TEMP4),
                Instruction::JumpLess(TEMP5, TEMP4, shift_nonneg),
                Instruction::JumpEqual(TEMP4, TEMP5, shift_nonneg),
                Instruction::Sub(TEMP4, TEMP6),
                Instruction::Div(TEMP4, AUXILIARY),
                Instruction::Add(TEMP4, TEMP7),
                Instruction::Jump(after_shift),
                Instruction::Label(shift_nonneg),
                Instruction::Div(TEMP4, AUXILIARY),
                Instruction::Label(after_shift),
                Instruction::Add(TEMP1, TEMP3),
                Instruction::Sub(TEMP2, TEMP3),
                Instruction::Jump(loop_label),
                Instruction::Label(done),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::WideMulHiU64 => {
            // IN: W10 = a, W11 = b; OUT: W9 = (a * b) >>u 64.
            // Preserves W0..W3.
            e.emit_split_u64_32(W10, W4, W5);
            e.emit_split_u64_32(W11, W6, W7);
            e.out
                .extend([Instruction::Mov(W8, W4), Instruction::Mul(W8, W6)]);
            e.emit_split_u64_32(W8, TEMP1, W9);
            e.out
                .extend([Instruction::Mov(W8, W4), Instruction::Mul(W8, W7)]);
            e.emit_split_u64_32(W8, TEMP1, W10);
            e.out.push(Instruction::Add(W9, TEMP1));
            e.out
                .extend([Instruction::Mov(W8, W5), Instruction::Mul(W8, W6)]);
            e.emit_split_u64_32(W8, TEMP1, W11);
            e.out.extend([
                Instruction::Add(W9, TEMP1),
                Instruction::Imm(RIGHT_SCRATCH, 1u64 << 32),
                Instruction::Div(W9, RIGHT_SCRATCH),
                Instruction::Mov(W8, W5),
                Instruction::Mul(W8, W7),
                Instruction::Add(W8, W10),
                Instruction::Add(W8, W11),
                Instruction::Add(W9, W8),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::WideDivRemU128 => {
            // IN: dividend (W0=lo, W1=hi), divisor (W2=lo, W3=hi).
            // OUT: quotient (W0=lo, W1=hi), remainder (W4=lo, W5=hi).
            let check_hi = e.label();
            let trap_zero = e.label();
            let nonzero = e.label();
            let fast_hi_zero = e.label();
            let fast_both_u64 = e.label();
            let fast_64_loop = e.label();
            let loop_head = e.label();
            let check_r_ge_d = e.label();
            let hi_eq = e.label();
            let do_sub = e.label();
            let set_borrow = e.label();
            let no_borrow = e.label();
            let skip_sub = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::JumpZero(W2, check_hi),
                Instruction::Jump(nonzero),
                Instruction::Label(check_hi),
                Instruction::JumpZero(W3, trap_zero),
                Instruction::Jump(nonzero),
                Instruction::Label(trap_zero),
                Instruction::Trap,
                Instruction::Label(nonzero),
                Instruction::Imm(W4, 0),
                Instruction::Imm(W5, 0),
                Instruction::JumpZero(W1, fast_hi_zero),
                Instruction::Imm(W6, 128),
                Instruction::Jump(loop_head),
                // Dividend fits in 64 bits (W1 == 0):
                Instruction::Label(fast_hi_zero),
                Instruction::JumpZero(W3, fast_both_u64),
                // Divisor >= 2^64 > dividend: q = (0, 0), r = (W0, 0).
                Instruction::Mov(W4, W0),
                Instruction::Imm(W0, 0),
                Instruction::Jump(done),
                // Both dividend and divisor fit in 64 bits (W1 == 0 && W3 == 0):
                Instruction::Label(fast_both_u64),
                Instruction::Imm(SCRATCH, 0),
                Instruction::JumpLess(W0, SCRATCH, fast_64_loop),
                Instruction::JumpLess(W2, SCRATCH, fast_64_loop),
                // Both < 2^63: single hardware signed DIV/MOD is exact!
                Instruction::Mov(W4, W0),
                Instruction::Mod(W4, W2),
                Instruction::Div(W0, W2),
                Instruction::Jump(done),
                // One operand >= 2^63: skip the 64 leading zero bits of W1.
                Instruction::Label(fast_64_loop),
                Instruction::Mov(W1, W0),
                Instruction::Imm(W0, 0),
                Instruction::Imm(W6, 64),
                Instruction::Label(loop_head),
                Instruction::JumpZero(W6, done),
            ]);
            e.emit_high_bit(W7, W1);
            e.emit_high_bit(W8, W0);
            e.emit_high_bit(W9, W5);
            e.emit_high_bit(W10, W4);
            e.out.extend([
                Instruction::Add(W0, W0),
                Instruction::Add(W1, W1),
                Instruction::Add(W1, W8),
                Instruction::Add(W4, W4),
                Instruction::Add(W4, W7),
                Instruction::Add(W5, W5),
                Instruction::Add(W5, W10),
                Instruction::JumpZero(W9, check_r_ge_d),
                Instruction::Jump(do_sub),
                Instruction::Label(check_r_ge_d),
            ]);
            e.emit_jump_u64_less(W5, W3, skip_sub);
            e.out.extend([
                Instruction::JumpEqual(W5, W3, hi_eq),
                Instruction::Jump(do_sub),
                Instruction::Label(hi_eq),
            ]);
            e.emit_jump_u64_less(W4, W2, skip_sub);
            e.out
                .extend([Instruction::Label(do_sub), Instruction::Imm(W11, 0)]);
            e.emit_jump_u64_less(W4, W2, set_borrow);
            e.out.extend([
                Instruction::Jump(no_borrow),
                Instruction::Label(set_borrow),
                Instruction::Imm(W11, 1),
                Instruction::Label(no_borrow),
                Instruction::Sub(W4, W2),
                Instruction::Sub(W5, W3),
                Instruction::Sub(W5, W11),
                Instruction::Imm(SCRATCH, 1),
                Instruction::Add(W0, SCRATCH),
                Instruction::Label(skip_sub),
                Instruction::Imm(SCRATCH, 1),
                Instruction::Sub(W6, SCRATCH),
                Instruction::Jump(loop_head),
                Instruction::Label(done),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::HeapAllocate => {
            // Input: SCRATCH = byte_count (u64).
            // Output: SCRATCH = 4096-byte-aligned address in [HEAP_ORIGIN + 4096 .. MEMORY_BYTES),
            //         or 0 on zero/overflow/exhaustion.
            // Cursor word lives at M[HEAP_ORIGIN] (zero-initialized by the Alpha loader).
            const ALPHA_HEAP_ORIGIN: u64 = 1u64 << 36;
            const ALPHA_MEMORY_BYTES: u64 = 1u64 << 37;
            const ALPHA_PAGE_BYTES: u64 = 4096;
            const ALPHA_HEAP_FIRST_PAGE: u64 = ALPHA_HEAP_ORIGIN + ALPHA_PAGE_BYTES;
            const ALPHA_MAX_ALLOC: u64 = ALPHA_MEMORY_BYTES - ALPHA_HEAP_FIRST_PAGE;

            let fail = e.label();
            let init_cursor = e.label();
            let have_cursor = e.label();
            e.out.extend([
                // Reject byte_count == 0, >= 2^63 (negative in signed JLT), or > ALPHA_MAX_ALLOC.
                Instruction::JumpZero(SCRATCH, fail),
                Instruction::Imm(TEMP1, 0),
                Instruction::JumpLess(SCRATCH, TEMP1, fail),
                Instruction::Imm(TEMP1, ALPHA_MAX_ALLOC),
                Instruction::JumpLess(TEMP1, SCRATCH, fail),
                // Round byte_count up to 4096-byte page multiple.
                Instruction::Imm(TEMP1, ALPHA_PAGE_BYTES - 1),
                Instruction::Add(SCRATCH, TEMP1),
                Instruction::Imm(TEMP2, ALPHA_PAGE_BYTES),
                Instruction::Div(SCRATCH, TEMP2),
                Instruction::Mul(SCRATCH, TEMP2),
                // Load heap cursor from M[ALPHA_HEAP_ORIGIN]; initialize on first use.
                Instruction::Imm(RIGHT_SCRATCH, ALPHA_HEAP_ORIGIN),
                Instruction::Load(AUXILIARY, RIGHT_SCRATCH),
                Instruction::JumpZero(AUXILIARY, init_cursor),
                // Align any existing cursor up to a 4096-byte boundary.
                Instruction::Add(AUXILIARY, TEMP1),
                Instruction::Div(AUXILIARY, TEMP2),
                Instruction::Mul(AUXILIARY, TEMP2),
                Instruction::Jump(have_cursor),
                Instruction::Label(init_cursor),
                Instruction::Imm(AUXILIARY, ALPHA_HEAP_FIRST_PAGE),
                Instruction::Label(have_cursor),
                // Compute new_end = cursor + aligned_size; fail if new_end > ALPHA_MEMORY_BYTES.
                Instruction::Mov(TEMP3, AUXILIARY),
                Instruction::Add(TEMP3, SCRATCH),
                Instruction::Imm(TEMP1, ALPHA_MEMORY_BYTES),
                Instruction::JumpLess(TEMP1, TEMP3, fail),
                // Commit new cursor and return the 4096-byte-aligned base address.
                Instruction::Store(RIGHT_SCRATCH, TEMP3),
                Instruction::Mov(SCRATCH, AUXILIARY),
                Instruction::Return,
                Instruction::Label(fail),
                Instruction::Imm(SCRATCH, 0),
                Instruction::Return,
            ]);
        }
        AlphaRuntimeHelper::ZeroBytes => {
            // IN: TEMP1 = dst, TEMP3 = byte_count.
            // Zeroes 8 bytes per iteration while remaining >= 8, then finishes
            // with a 1-byte tail loop. Advances TEMP1; preserves TEMP5..TEMP7,
            // AUXILIARY, R128..R255.
            let word_loop = e.label();
            let tail_init = e.label();
            let byte_loop = e.label();
            let done = e.label();
            e.out.extend([
                Instruction::Imm(RIGHT_SCRATCH, 0),
                Instruction::Label(word_loop),
                Instruction::JumpLess(TEMP3, STRIDE, tail_init),
                Instruction::Store(TEMP1, RIGHT_SCRATCH),
                Instruction::Add(TEMP1, STRIDE),
                Instruction::Sub(TEMP3, STRIDE),
                Instruction::Jump(word_loop),
                Instruction::Label(tail_init),
                Instruction::Imm(TEMP4, 1),
                Instruction::Label(byte_loop),
                Instruction::JumpZero(TEMP3, done),
                Instruction::StoreByte(TEMP1, RIGHT_SCRATCH),
                Instruction::Add(TEMP1, TEMP4),
                Instruction::Sub(TEMP3, TEMP4),
                Instruction::Jump(byte_loop),
                Instruction::Label(done),
                Instruction::Return,
            ]);
        }
    }
}
