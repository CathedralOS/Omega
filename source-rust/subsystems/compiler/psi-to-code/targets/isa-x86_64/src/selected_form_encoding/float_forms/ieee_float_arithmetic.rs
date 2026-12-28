// Encodes and validates GPR-carried IEEE 754 float arithmetic, directed rounding, conversions, and classification.

use super::*;
pub(crate) use target_x86_64::form_effects::ieee_float_arithmetic::{conversion_control, effects};

// Fixed scratch XMM registers used to execute scalar VEX ops on GPR-carried float bit patterns.
const LEFT: u8 = 4;
const RIGHT: u8 = 5;
const ADDEND: u8 = 3;
const TWO_TO_31: u64 = 0x41e0_0000_0000_0000;
const TWO_TO_63: u64 = 0x43e0_0000_0000_0000;
const TWO_TO_64: u64 = 0x43f0_0000_0000_0000;
const U32_MAX_F64: u64 = 0x41ef_ffff_ffe0_0000;
const BELOW_CC: u8 = 2;
const ZERO_CC: u8 = 4;
const NZ_CC: u8 = 5;
const NS_CC: u8 = 9;
const CMP_EQ: u8 = 0;
const CMP_LT: u8 = 1;
const CMP_LE: u8 = 2;
const CMP_UNORD: u8 = 3;
const CMP_NE: u8 = 4;
const CMP_ORD: u8 = 7;

pub(crate) fn footprint(
    form: IeeeFloatArithmeticForm,
    operands: &[RegisterViewId],
) -> X86_64SelectedFormFootprint {
    let inputs = form.operand_count();
    X86_64SelectedFormFootprint {
        register_reads: operands[..inputs].to_vec(),
        register_writes: operands[inputs..inputs + 1].to_vec(),
        writes_rflags: conversion_control(form),
        encoded: effects(form),
    }
}

#[derive(Clone, Copy)]
enum Op {
    AdjustRsp(i8),
    Mxcsr {
        load: bool,
        disp: u8,
    },
    StoreMxcsr(u32),
    Xfer {
        to_xmm: bool,
        wide: bool,
        xmm: u8,
        gpr: u8,
    },
    Scalar {
        double: bool,
        opcode: u8,
        dst: u8,
        src: u8,
    },
    /// VEX.128.F3.0F.WIG E6 /r (`vcvtdq2pd xmm, xmm`): 2-operand packed convert requires `vvvv = 1111`.
    CvtDq2Pd {
        dst: u8,
        src: u8,
    },
    AllOnes(u8),
    ShlXmm {
        quad: bool,
        xmm: u8,
        count: u8,
    },
    ShrXmm {
        quad: bool,
        arith: bool,
        xmm: u8,
        count: u8,
    },
    XorXmm {
        double: bool,
        dst: u8,
        src: u8,
    },
    IntToFloat {
        double: bool,
        wide: bool,
        xmm: u8,
        gpr: u8,
    },
    Mov32 {
        dst: u8,
        src: u8,
    },
    Mov64 {
        dst: u8,
        src: u8,
    },
    MovA {
        dst: u8,
        src: u8,
    },
    CmpScalar {
        double: bool,
        pred: u8,
        dst: u8,
        src: u8,
    },
    AndXmm {
        dst: u8,
        src: u8,
    },
    MovImm64 {
        gpr: u8,
        val: u64,
    },
    FloatToInt {
        wide: bool,
        gpr: u8,
        xmm: u8,
    },
    Sext32 {
        dst: u8,
        src: u8,
    },
    OrXmm {
        dst: u8,
        src: u8,
    },
    ShiftGpr32 {
        left: bool,
        gpr: u8,
        count: u8,
    },
    ShiftGpr64 {
        left: bool,
        gpr: u8,
        count: u8,
    },
    RorGpr64 {
        gpr: u8,
        count: u8,
    },
    CmpImm32 {
        gpr: u8,
        val: u32,
    },
    CmpImm64 {
        gpr: u8,
        val: u32,
    },
    SubImm32 {
        gpr: u8,
        val: u8,
    },
    Setcc {
        cc: u8,
        gpr: u8,
    },
    Movzx8(u8),
    Test64(u8),
    JccShort(u8, i8),
    Jcc(u8, i32),
    Jmp(i32),
    Crash,
    Fma {
        double: bool,
        dst: u8,
        mul: u8,
        add: u8,
    },
}

const fn op_len(instruction: Op) -> usize {
    match instruction {
        Op::AdjustRsp(_) => 5,
        Op::Mxcsr { disp, .. } => {
            if disp == 0 {
                4
            } else {
                5
            }
        }
        Op::StoreMxcsr(_) => 8,
        Op::Xfer { wide, gpr, .. } => {
            if !wide && gpr < 8 {
                4
            } else {
                5
            }
        }
        Op::Scalar { .. }
        | Op::CvtDq2Pd { .. }
        | Op::AllOnes(_)
        | Op::XorXmm { .. }
        | Op::MovA { .. }
        | Op::AndXmm { .. }
        | Op::OrXmm { .. }
        | Op::ShiftGpr64 { .. }
        | Op::RorGpr64 { .. }
        | Op::Setcc { .. }
        | Op::Movzx8(_) => 4,
        Op::ShiftGpr32 { gpr, .. } | Op::SubImm32 { gpr, .. } => {
            if gpr >= 8 {
                4
            } else {
                3
            }
        }
        Op::CmpImm32 { gpr, .. } => {
            if gpr >= 8 {
                7
            } else {
                6
            }
        }
        Op::ShlXmm { xmm, .. } | Op::ShrXmm { xmm, .. } => {
            if xmm < 8 {
                5
            } else {
                6
            }
        }
        Op::IntToFloat { wide, gpr, .. } => {
            if !wide && gpr < 8 {
                4
            } else {
                5
            }
        }
        Op::Mov32 {
            dst: destination,
            src: source,
        } => {
            if source >= 8 || destination >= 8 {
                3
            } else {
                2
            }
        }
        Op::CmpScalar { .. } | Op::Jmp(_) | Op::Fma { .. } => 5,
        Op::MovImm64 { .. } => 10,
        Op::FloatToInt { wide, .. } => {
            if !wide {
                4
            } else {
                5
            }
        }
        Op::Mov64 { .. } | Op::Sext32 { .. } | Op::Test64(_) => 3,
        Op::CmpImm64 { .. } => 7,
        Op::JccShort(_, _) | Op::Crash => 2,
        Op::Jcc(_, _) => 6,
    }
}

fn emit_op(bytes: &mut Vec<u8>, instruction: Op) {
    let start = bytes.len();
    let mr = |reg: u8, rm: u8| 0xc0 | ((reg & 7) << 3) | (rm & 7);
    let opt_rex = |bytes: &mut Vec<u8>, rex_byte: u8| {
        if rex_byte != 0x40 {
            bytes.push(rex_byte);
        }
    };
    match instruction {
        Op::AdjustRsp(displacement) => bytes.extend([0x48, 0x8d, 0x64, 0x24, displacement as u8]),
        Op::Mxcsr { load, disp } => {
            let ext = if load { 2 } else { 3 };
            bytes.extend([
                0x0f,
                0xae,
                (ext << 3) | 4 | if disp == 0 { 0 } else { 0x40 },
                0x24,
            ]);
            if disp != 0 {
                bytes.push(disp);
            }
        }
        Op::StoreMxcsr(value) => {
            bytes.extend([0xc7, 0x44, 0x24, 4]);
            bytes.extend(value.to_le_bytes());
        }
        Op::Xfer {
            to_xmm,
            wide,
            xmm,
            gpr,
        } => {
            // VEX.128.66.0F.W0/W1 6E/7E /r: vmovd/vmovq (avoids AVX-SSE transition stall).
            let opcode = if to_xmm { 0x6e } else { 0x7e };
            if !wide && gpr < 8 {
                bytes.extend([0xc5, 0xf9, opcode, mr(xmm, gpr)]);
            } else {
                let b_inv = (!(gpr >> 3) & 1) << 5;
                bytes.extend([
                    0xc4,
                    0xc1 | b_inv,
                    (u8::from(wide) << 7) | 0x79,
                    opcode,
                    mr(xmm, gpr),
                ]);
            }
        }
        Op::Scalar {
            double,
            opcode,
            dst,
            src,
        } => {
            let pp = if double { 3 } else { 2 };
            bytes.extend([0xc5, 0x80 | ((!dst & 0xf) << 3) | pp, opcode, mr(dst, src)]);
        }
        Op::CvtDq2Pd {
            dst: destination,
            src: source,
        } => {
            // VEX.128.F3.0F.WIG E6 /r: vvvv must be 1111 (unused); any other value raises #UD.
            bytes.extend([0xc5, 0xfa, 0xe6, mr(destination, source)]);
        }
        Op::AllOnes(xmm) => {
            bytes.extend([0xc5, 0x80 | ((!xmm & 0xf) << 3) | 1, 0x76, mr(xmm, xmm)]);
        }
        Op::ShlXmm { quad, xmm, count } => {
            if xmm < 8 {
                bytes.extend([0xc5, 0x80 | ((!xmm & 0xf) << 3) | 1]);
            } else {
                bytes.extend([0xc4, 0xc1, ((!xmm & 0xf) << 3) | 1]);
            }
            bytes.extend([if quad { 0x73 } else { 0x72 }, mr(6, xmm), count]);
        }
        Op::ShrXmm {
            quad,
            arith,
            xmm,
            count,
        } => {
            if xmm < 8 {
                bytes.extend([0xc5, 0x80 | ((!xmm & 0xf) << 3) | 1]);
            } else {
                bytes.extend([0xc4, 0xc1, ((!xmm & 0xf) << 3) | 1]);
            }
            bytes.extend([
                if quad { 0x73 } else { 0x72 },
                mr(if arith { 4 } else { 2 }, xmm),
                count,
            ]);
        }
        Op::XorXmm {
            double,
            dst: destination,
            src: source,
        } => {
            let pp = u8::from(double);
            bytes.extend([
                0xc5,
                0x80 | ((!destination & 0xf) << 3) | pp,
                0x57,
                mr(destination, source),
            ]);
        }
        Op::IntToFloat {
            double,
            wide,
            xmm,
            gpr,
        } => {
            let pp = if double { 3 } else { 2 };
            let vvvv = (!xmm & 0xf) << 3;
            if !wide && gpr < 8 {
                bytes.extend([0xc5, 0x80 | vvvv | pp, 0x2a, mr(xmm, gpr)]);
            } else {
                let b_inv = (!(gpr >> 3) & 1) << 5;
                bytes.extend([
                    0xc4,
                    0xc1 | b_inv,
                    (u8::from(wide) << 7) | vvvv | pp,
                    0x2a,
                    mr(xmm, gpr),
                ]);
            }
        }
        Op::Mov32 {
            dst: destination,
            src: source,
        } => {
            opt_rex(bytes, 0x40 | ((source >> 3) << 2) | (destination >> 3));
            bytes.extend([0x89, mr(source, destination)]);
        }
        Op::Mov64 {
            dst: destination,
            src: source,
        } => {
            bytes.extend([
                0x48 | ((source >> 3) << 2) | (destination >> 3),
                0x89,
                mr(source, destination),
            ]);
        }
        Op::MovA {
            dst: destination,
            src: source,
        } => bytes.extend([0xc5, 0xf9, 0x28, mr(destination, source)]),
        Op::CmpScalar {
            double,
            pred,
            dst,
            src,
        } => {
            let pp = if double { 3 } else { 2 };
            bytes.extend([
                0xc5,
                0x80 | ((!dst & 0xf) << 3) | pp,
                0xc2,
                mr(dst, src),
                pred,
            ]);
        }
        Op::AndXmm {
            dst: destination,
            src: source,
        } => {
            bytes.extend([
                0xc5,
                0x80 | ((!destination & 0xf) << 3) | 1,
                0x54,
                mr(destination, source),
            ]);
        }
        Op::MovImm64 { gpr, val: value } => {
            bytes.extend([0x48 | (gpr >> 3), 0xb8 | (gpr & 7)]);
            bytes.extend(value.to_le_bytes());
        }
        Op::FloatToInt { wide, gpr, xmm } => {
            let r_inv = (!(gpr >> 3) & 1) << 7;
            if !wide {
                bytes.extend([0xc5, r_inv | 0x7b, 0x2c, mr(gpr, xmm)]);
            } else {
                bytes.extend([0xc4, r_inv | 0x61, 0xfb, 0x2c, mr(gpr, xmm)]);
            }
        }
        Op::Sext32 {
            dst: destination,
            src: source,
        } => bytes.extend([
            0x48 | ((destination >> 3) << 2) | (source >> 3),
            0x63,
            mr(destination, source),
        ]),
        Op::OrXmm {
            dst: destination,
            src: source,
        } => {
            bytes.extend([
                0xc5,
                0x80 | ((!destination & 0xf) << 3) | 1,
                0xeb,
                mr(destination, source),
            ]);
        }
        Op::ShiftGpr32 { left, gpr, count } => {
            opt_rex(bytes, 0x40 | (gpr >> 3));
            bytes.extend([0xc1, mr(if left { 4 } else { 5 }, gpr), count]);
        }
        Op::ShiftGpr64 { left, gpr, count } => bytes.extend([
            0x48 | (gpr >> 3),
            0xc1,
            mr(if left { 4 } else { 5 }, gpr),
            count,
        ]),
        Op::RorGpr64 { gpr, count } => bytes.extend([0x48 | (gpr >> 3), 0xc1, mr(1, gpr), count]),
        Op::CmpImm32 { gpr, val: value } => {
            opt_rex(bytes, 0x40 | (gpr >> 3));
            bytes.extend([0x81, mr(7, gpr)]);
            bytes.extend(value.to_le_bytes());
        }
        Op::CmpImm64 { gpr, val: value } => {
            bytes.extend([0x48 | (gpr >> 3), 0x81, mr(7, gpr)]);
            bytes.extend(value.to_le_bytes());
        }
        Op::SubImm32 { gpr, val: value } => {
            opt_rex(bytes, 0x40 | (gpr >> 3));
            bytes.extend([0x83, mr(5, gpr), value]);
        }
        Op::Setcc { cc, gpr } => {
            // Always emit REX so `spl`/`bpl`/`sil`/`dil` (regs 4..7) select low-byte
            // registers rather than `ah`/`ch`/`dh`/`bh`.
            bytes.extend([0x40 | (gpr >> 3), 0x0f, 0x90 | cc, mr(0, gpr)]);
        }
        Op::Movzx8(gpr) => {
            let high_bit = gpr >> 3;
            bytes.extend([0x40 | (high_bit << 2) | high_bit, 0x0f, 0xb6, mr(gpr, gpr)]);
        }
        Op::Test64(gpr) => {
            bytes.extend([0x48 | ((gpr >> 3) << 2) | (gpr >> 3), 0x85, mr(gpr, gpr)])
        }
        Op::JccShort(cc, disp) => bytes.extend([0x70 | cc, disp as u8]),
        Op::Jcc(cc, disp) => {
            bytes.extend([0x0f, 0x80 | cc]);
            bytes.extend(disp.to_le_bytes());
        }
        Op::Jmp(disp) => {
            bytes.push(0xe9);
            bytes.extend(disp.to_le_bytes());
        }
        Op::Crash => bytes.extend([0x0f, 0x0b]),
        Op::Fma {
            double,
            dst,
            mul,
            add,
        } => bytes.extend([
            0xc4,
            0xe2,
            (u8::from(double) << 7) | ((!mul & 0xf) << 3) | 1,
            0xa9,
            mr(dst, add),
        ]),
    }
    debug_assert_eq!(bytes.len() - start, op_len(instruction));
}

// Fixed-capacity stack buffer of mini-ops used to compute exact branch displacements before emitting bytes.
struct OpBuf<const N: usize> {
    ops: [Op; N], // Unused tail slots hold `Op::Crash` sentinels and are never emitted.
    len: usize,   // Number of initialized ops in `ops[..len]`.
}

impl<const N: usize> OpBuf<N> {
    fn new() -> Self {
        Self {
            ops: [Op::Crash; N],
            len: 0,
        }
    }

    fn push(&mut self, instruction: Op) {
        self.ops[self.len] = instruction;
        self.len += 1;
    }

    fn extend_from_slice(&mut self, slice: &[Op]) {
        self.ops[self.len..self.len + slice.len()].copy_from_slice(slice);
        self.len += slice.len();
    }

    fn as_slice(&self) -> &[Op] {
        &self.ops[..self.len]
    }
}

fn encoded_len(operations: &[Op]) -> i32 {
    operations
        .iter()
        .map(|&instruction| op_len(instruction) as i32)
        .sum()
}

fn emit_slice(bytes: &mut Vec<u8>, operations: &[Op]) {
    for &instruction in operations {
        emit_op(bytes, instruction);
    }
}

fn emit_choose(bytes: &mut Vec<u8>, cc: u8, taken: &[Op], not_taken: &[Op]) {
    emit_op(bytes, Op::Jcc(cc, encoded_len(not_taken) + 5));
    emit_slice(bytes, not_taken);
    emit_op(bytes, Op::Jmp(encoded_len(taken)));
    emit_slice(bytes, taken);
}

fn load_bound(gpr: u8, value: u64) -> [Op; 2] {
    [
        Op::MovImm64 { gpr, val: value },
        Op::Xfer {
            to_xmm: true,
            wide: true,
            xmm: RIGHT,
            gpr,
        },
    ]
}

fn observe_mask(gpr: u8) -> [Op; 2] {
    [
        Op::Xfer {
            to_xmm: false,
            wide: true,
            xmm: RIGHT,
            gpr,
        },
        Op::Test64(gpr),
    ]
}

fn cmp_bound(pred: u8) -> Op {
    Op::CmpScalar {
        double: true,
        pred,
        dst: RIGHT,
        src: LEFT,
    }
}

// x86-64 only provides signed `vcvtsi2s{s,d}`. When bit 63 is clear (`ns`), we convert directly;
// otherwise we halve with a sticky LSB `(x >> 1) | (x & 1)`, convert as signed, and double
// (`vadd{ss,sd} x, x`) so IEEE round-to-nearest-even matches exact `u64` conversion.
fn emit_from_u64(bytes: &mut Vec<u8>, double: bool, source: u8, result: u8) {
    emit_slice(
        bytes,
        &[
            Op::Xfer {
                to_xmm: true,
                wide: true,
                xmm: LEFT,
                gpr: source,
            },
            Op::Test64(source),
        ],
    );
    let low = [Op::IntToFloat {
        double,
        wide: true,
        xmm: LEFT,
        gpr: source,
    }];
    let high = [
        Op::MovA {
            dst: RIGHT,
            src: LEFT,
        },
        Op::ShlXmm {
            quad: true,
            xmm: RIGHT,
            count: 63,
        },
        Op::ShrXmm {
            quad: true,
            arith: false,
            xmm: RIGHT,
            count: 63,
        },
        Op::ShrXmm {
            quad: true,
            arith: false,
            xmm: LEFT,
            count: 1,
        },
        Op::OrXmm {
            dst: LEFT,
            src: RIGHT,
        },
        Op::Xfer {
            to_xmm: false,
            wide: true,
            xmm: LEFT,
            gpr: result,
        },
        Op::IntToFloat {
            double,
            wide: true,
            xmm: LEFT,
            gpr: result,
        },
        Op::Scalar {
            double,
            opcode: 0x58,
            dst: LEFT,
            src: LEFT,
        },
    ];
    emit_choose(bytes, NS_CC, &low, &high);
    emit_op(
        bytes,
        Op::Xfer {
            to_xmm: false,
            wide: double,
            xmm: LEFT,
            gpr: result,
        },
    );
}

// Saturating float-to-`u64` truncation: zeros NaN via `vcmpsd ORD` + `vandpd`, clamps negative
// inputs to 0, returns `u64::MAX` for values >= `2^64`, and splits `[2^63, 2^64)` by subtracting
// `2^63`, converting via signed `vcvttsd2si`, and ORing bit 63 back in.
fn emit_to_u64(bytes: &mut Vec<u8>, result: u8) {
    emit_slice(
        bytes,
        &[
            Op::MovA {
                dst: RIGHT,
                src: LEFT,
            },
            Op::CmpScalar {
                double: true,
                pred: CMP_ORD,
                dst: RIGHT,
                src: LEFT,
            },
            Op::AndXmm {
                dst: LEFT,
                src: RIGHT,
            },
            Op::XorXmm {
                double: true,
                dst: RIGHT,
                src: RIGHT,
            },
            Op::Scalar {
                double: true,
                opcode: 0x5f,
                dst: LEFT,
                src: RIGHT,
            },
        ],
    );
    emit_slice(bytes, &load_bound(result, TWO_TO_64));
    emit_op(bytes, cmp_bound(CMP_LE));
    emit_slice(bytes, &observe_mask(result));

    let low = [Op::FloatToInt {
        wide: true,
        gpr: result,
        xmm: LEFT,
    }];
    let [hb0, hb1] = load_bound(result, TWO_TO_63);
    let high = [
        hb0,
        hb1,
        Op::Scalar {
            double: true,
            opcode: 0x5c,
            dst: LEFT,
            src: RIGHT,
        },
        Op::FloatToInt {
            wide: true,
            gpr: result,
            xmm: LEFT,
        },
        Op::Xfer {
            to_xmm: true,
            wide: true,
            xmm: LEFT,
            gpr: result,
        },
        Op::AllOnes(RIGHT),
        Op::ShlXmm {
            quad: true,
            xmm: RIGHT,
            count: 63,
        },
        Op::OrXmm {
            dst: LEFT,
            src: RIGHT,
        },
        Op::Xfer {
            to_xmm: false,
            wide: true,
            xmm: LEFT,
            gpr: result,
        },
    ];
    let [ib0, ib1] = load_bound(result, TWO_TO_63);
    let [im0, im1] = observe_mask(result);
    let in_range_prefix = [ib0, ib1, cmp_bound(CMP_LE), im0, im1];
    let in_range_len =
        encoded_len(&in_range_prefix) + 6 + encoded_len(&low) + 5 + encoded_len(&high);
    let max_op = Op::MovImm64 {
        gpr: result,
        val: u64::MAX,
    };

    emit_op(bytes, Op::Jcc(NZ_CC, in_range_len + 5));
    emit_slice(bytes, &in_range_prefix);
    emit_choose(bytes, NZ_CC, &high, &low);
    emit_op(bytes, Op::Jmp(op_len(max_op) as i32));
    emit_op(bytes, max_op);
}

fn emit_trapping_trunc(
    bytes: &mut Vec<u8>,
    double: bool,
    target: IntCarrier,
    source: u8,
    result: u8,
) {
    let (min, pred, max) = match target {
        IntCarrier::I8 => (0xc060_2000_0000_0000, CMP_LT, 0x4060_0000_0000_0000),
        IntCarrier::I16 => (0xc0e0_0020_0000_0000, CMP_LT, 0x40e0_0000_0000_0000),
        IntCarrier::I32 => (0xc1e0_0000_0020_0000, CMP_LT, TWO_TO_31),
        IntCarrier::I64 => (0xc3e0_0000_0000_0000, CMP_LE, TWO_TO_63),
        IntCarrier::U8 => (0xbff0_0000_0000_0000, CMP_LT, 0x4070_0000_0000_0000),
        IntCarrier::U16 => (0xbff0_0000_0000_0000, CMP_LT, 0x40f0_0000_0000_0000),
        IntCarrier::U32 => (0xbff0_0000_0000_0000, CMP_LT, 0x41f0_0000_0000_0000),
        IntCarrier::U64 => (0xbff0_0000_0000_0000, CMP_LT, TWO_TO_64),
    };
    emit_op(
        bytes,
        Op::Xfer {
            to_xmm: true,
            wide: double,
            xmm: LEFT,
            gpr: source,
        },
    );
    if !double {
        emit_op(
            bytes,
            Op::Scalar {
                double: false,
                opcode: 0x5a,
                dst: LEFT,
                src: LEFT,
            },
        );
    }
    emit_slice(bytes, &load_bound(result, min));
    emit_op(bytes, cmp_bound(pred));
    emit_slice(bytes, &observe_mask(result));
    emit_slice(bytes, &[Op::Jcc(NZ_CC, 2), Op::Crash]);
    emit_slice(bytes, &load_bound(result, max));
    emit_op(bytes, cmp_bound(CMP_LE));
    emit_slice(bytes, &observe_mask(result));
    emit_slice(bytes, &[Op::Jcc(ZERO_CC, 2), Op::Crash]);
    emit_trunc_landed(bytes, target, result);
}

fn emit_trunc_landed(bytes: &mut Vec<u8>, target: IntCarrier, result: u8) {
    if target == IntCarrier::U64 {
        emit_to_u64(bytes, result);
        return;
    }
    emit_slice(
        bytes,
        &[
            Op::MovA {
                dst: RIGHT,
                src: LEFT,
            },
            Op::CmpScalar {
                double: true,
                pred: CMP_ORD,
                dst: RIGHT,
                src: LEFT,
            },
            Op::AndXmm {
                dst: LEFT,
                src: RIGHT,
            },
        ],
    );
    if !target.is_signed() || target.bits() < 32 {
        let (min, max) = match target {
            IntCarrier::I8 => (Some(0xc060_0000_0000_0000), 0x405f_c000_0000_0000),
            IntCarrier::I16 => (Some(0xc0e0_0000_0000_0000), 0x40df_ffc0_0000_0000),
            IntCarrier::U8 => (None, 0x406f_e000_0000_0000),
            IntCarrier::U16 => (None, 0x40ef_ffe0_0000_0000),
            IntCarrier::I32 | IntCarrier::I64 | IntCarrier::U32 | IntCarrier::U64 => {
                (None, U32_MAX_F64)
            }
        };
        match min {
            None => emit_op(
                bytes,
                Op::XorXmm {
                    double: true,
                    dst: RIGHT,
                    src: RIGHT,
                },
            ),
            Some(bound_value) => emit_slice(bytes, &load_bound(result, bound_value)),
        }
        emit_op(
            bytes,
            Op::Scalar {
                double: true,
                opcode: 0x5f,
                dst: LEFT,
                src: RIGHT,
            },
        );
        emit_slice(bytes, &load_bound(result, max));
        emit_slice(
            bytes,
            &[
                Op::Scalar {
                    double: true,
                    opcode: 0x5d,
                    dst: LEFT,
                    src: RIGHT,
                },
                Op::FloatToInt {
                    wide: target.bits() == 32,
                    gpr: result,
                    xmm: LEFT,
                },
            ],
        );
        if target.is_signed() {
            emit_op(
                bytes,
                Op::Sext32 {
                    dst: result,
                    src: result,
                },
            );
        }
        return;
    }
    // For signed 32/64-bit saturating truncation, `vcvttsd2si` yields `INT_MIN` (`0x8000...`) on
    // overflow. Comparing `val >= 2^(bits - 1)` produces an all-ones mask on positive overflow, and
    // XORing that mask with `INT_MIN` flips it to `INT_MAX` (`0x7fff...`) while leaving negative
    // overflows and in-range values unchanged.
    let wide = target.bits() == 64;
    emit_slice(
        bytes,
        &load_bound(result, if wide { TWO_TO_63 } else { TWO_TO_31 }),
    );
    emit_slice(
        bytes,
        &[
            cmp_bound(CMP_LE),
            Op::FloatToInt {
                wide,
                gpr: result,
                xmm: LEFT,
            },
            Op::Xfer {
                to_xmm: true,
                wide,
                xmm: LEFT,
                gpr: result,
            },
            Op::XorXmm {
                double: true,
                dst: LEFT,
                src: RIGHT,
            },
            Op::Xfer {
                to_xmm: false,
                wide,
                xmm: LEFT,
                gpr: result,
            },
        ],
    );
    if !wide {
        emit_op(
            bytes,
            Op::Sext32 {
                dst: result,
                src: result,
            },
        );
    }
}

// Classifies a float by inspecting its raw exponent and significand bits via shifts:
// Emits compact x86-64 IEEE-754 predicate sequences directly on the scalar bit
// pattern (or `vcmpunord{ss,sd}` for `IsNan`) instead of running the full 150-byte
// classifier state machine.
fn emit_predicate_program(bytes: &mut Vec<u8>, form: IeeeFloatArithmeticForm, registers: &[u8]) {
    let double = !form.is_binary32();
    let (source, result) = (registers[0], registers[1]);
    let copy_in = if double {
        Op::Mov64 {
            dst: result,
            src: source,
        }
    } else {
        Op::Mov32 {
            dst: result,
            src: source,
        }
    };
    let shl1 = if double {
        Op::ShiftGpr64 {
            left: true,
            gpr: result,
            count: 1,
        }
    } else {
        Op::ShiftGpr32 {
            left: true,
            gpr: result,
            count: 1,
        }
    };
    let shr_exp = if double {
        Op::ShiftGpr64 {
            left: false,
            gpr: result,
            count: 53,
        }
    } else {
        Op::ShiftGpr32 {
            left: false,
            gpr: result,
            count: 24,
        }
    };
    match form.operation {
        FloatOp::IsNan => emit_slice(
            bytes,
            &[
                Op::Xfer {
                    to_xmm: true,
                    wide: double,
                    xmm: LEFT,
                    gpr: source,
                },
                Op::CmpScalar {
                    double,
                    pred: CMP_UNORD,
                    dst: LEFT,
                    src: LEFT,
                },
                Op::ShrXmm {
                    quad: double,
                    arith: false,
                    xmm: LEFT,
                    count: if double { 63 } else { 31 },
                },
                Op::Xfer {
                    to_xmm: false,
                    wide: double,
                    xmm: LEFT,
                    gpr: result,
                },
            ],
        ),
        FloatOp::IsFinite => {
            if double {
                emit_slice(
                    bytes,
                    &[
                        copy_in,
                        shl1,
                        shr_exp,
                        Op::CmpImm32 {
                            gpr: result,
                            val: 2047,
                        },
                        Op::Setcc {
                            cc: NZ_CC,
                            gpr: result,
                        },
                        Op::Movzx8(result),
                    ],
                );
            } else {
                emit_slice(
                    bytes,
                    &[
                        copy_in,
                        shl1,
                        Op::CmpImm32 {
                            gpr: result,
                            val: 0xff00_0000,
                        },
                        Op::Setcc {
                            cc: BELOW_CC,
                            gpr: result,
                        },
                        Op::Movzx8(result),
                    ],
                );
            }
        }
        FloatOp::IsNormal => emit_slice(
            bytes,
            &[
                copy_in,
                shl1,
                shr_exp,
                Op::SubImm32 {
                    gpr: result,
                    val: 1,
                },
                Op::CmpImm32 {
                    gpr: result,
                    val: if double { 2046 } else { 254 },
                },
                Op::Setcc {
                    cc: BELOW_CC,
                    gpr: result,
                },
                Op::Movzx8(result),
            ],
        ),
        FloatOp::IsInfinite => {
            if double {
                emit_slice(
                    bytes,
                    &[
                        copy_in,
                        shl1,
                        Op::RorGpr64 {
                            gpr: result,
                            count: 53,
                        },
                        Op::CmpImm64 {
                            gpr: result,
                            val: 2047,
                        },
                        Op::Setcc {
                            cc: ZERO_CC,
                            gpr: result,
                        },
                        Op::Movzx8(result),
                    ],
                );
            } else {
                emit_slice(
                    bytes,
                    &[
                        copy_in,
                        shl1,
                        Op::CmpImm32 {
                            gpr: result,
                            val: 0xff00_0000,
                        },
                        Op::Setcc {
                            cc: ZERO_CC,
                            gpr: result,
                        },
                        Op::Movzx8(result),
                    ],
                );
            }
        }
        FloatOp::IsSubnormal => {
            let tail = [
                shr_exp,
                Op::Setcc {
                    cc: ZERO_CC,
                    gpr: result,
                },
                Op::Movzx8(result),
            ];
            let skip = encoded_len(&tail) as i8;
            emit_slice(bytes, &[copy_in, shl1, Op::JccShort(ZERO_CC, skip)]);
            emit_slice(bytes, &tail);
        }
        FloatOp::DirectedBinary { .. }
        | FloatOp::DirectedSquareRoot { .. }
        | FloatOp::DirectedFusedMultiplyAdd { .. }
        | FloatOp::Add
        | FloatOp::Subtract
        | FloatOp::Multiply
        | FloatOp::Divide
        | FloatOp::Minimum
        | FloatOp::Maximum
        | FloatOp::Negate
        | FloatOp::SquareRoot
        | FloatOp::ConvertFormat
        | FloatOp::FromInteger(_)
        | FloatOp::TruncateToInteger { .. }
        | FloatOp::MultiplyThenAdd
        | FloatOp::FusedMultiplyAdd
        | FloatOp::Classify
        | FloatOp::Compare(_) => unreachable!("predicate operation"),
    }
}

// 0 = NaN, 1 = Inf, 2 = Normal, 3 = Subnormal, 4 = Zero. Non-NaN results also
// pack the sign bit into bit 32.
fn emit_classify_program(bytes: &mut Vec<u8>, form: IeeeFloatArithmeticForm, registers: &[u8]) {
    let double = !form.is_binary32();
    let result = registers[1];
    let restore = Op::Xfer {
        to_xmm: false,
        wide: true,
        xmm: LEFT,
        gpr: result,
    };
    let out = |class: u64| Op::MovImm64 {
        gpr: result,
        val: class,
    };
    let mut program = OpBuf::<32>::new();
    program.extend_from_slice(&[
        Op::Xfer {
            to_xmm: true,
            wide: double,
            xmm: LEFT,
            gpr: registers[0],
        },
        restore,
        Op::ShiftGpr64 {
            left: true,
            gpr: result,
            count: if double { 1 } else { 33 },
        },
        Op::ShiftGpr64 {
            left: false,
            gpr: result,
            count: if double { 53 } else { 56 },
        },
        Op::CmpImm64 {
            gpr: result,
            val: 0,
        },
        Op::Jcc(ZERO_CC, 0),
        Op::CmpImm64 {
            gpr: result,
            val: if double { 2047 } else { 255 },
        },
        Op::Jcc(ZERO_CC, 0),
        out(2),
        Op::Jmp(0),
    ]);
    let subnormal = program.len;
    program.extend_from_slice(&[
        restore,
        Op::ShiftGpr64 {
            left: true,
            gpr: result,
            count: if double { 1 } else { 33 },
        },
        Op::Test64(result),
        Op::Jcc(ZERO_CC, 0),
        out(3),
        Op::Jmp(0),
    ]);
    let zero = program.len;
    program.extend_from_slice(&[out(4), Op::Jmp(0)]);
    let nonfinite = program.len;
    program.extend_from_slice(&[
        restore,
        Op::ShiftGpr64 {
            left: true,
            gpr: result,
            count: if double { 12 } else { 41 },
        },
        Op::Test64(result),
        Op::Jcc(ZERO_CC, 0),
        out(0),
        Op::Jmp(0),
    ]);
    let inf = program.len;
    program.push(out(1));
    let end = program.len;
    if form.operation == FloatOp::Classify {
        program.extend_from_slice(&[
            Op::CmpImm64 {
                gpr: result,
                val: 0,
            },
            Op::Jcc(ZERO_CC, 0),
            Op::Xfer {
                to_xmm: true,
                wide: true,
                xmm: RIGHT,
                gpr: result,
            },
            Op::ShrXmm {
                quad: double,
                arith: false,
                xmm: LEFT,
                count: if double { 63 } else { 31 },
            },
            Op::ShlXmm {
                quad: true,
                xmm: LEFT,
                count: 32,
            },
            Op::OrXmm {
                dst: LEFT,
                src: RIGHT,
            },
            restore,
        ]);
    }
    let branches = [
        (5, subnormal),
        (7, nonfinite),
        (9, end),
        (subnormal + 3, zero),
        (subnormal + 5, end),
        (zero + 1, end),
        (nonfinite + 3, inf),
        (nonfinite + 5, end),
        (end + 1, program.len),
    ];
    let branch_count = if form.operation == FloatOp::Classify {
        9
    } else {
        8
    };
    let mut offsets = [0usize; 33];
    for (instruction_index, &instruction) in program.as_slice().iter().enumerate() {
        offsets[instruction_index + 1] = offsets[instruction_index] + op_len(instruction);
    }
    for &(br, dst) in &branches[..branch_count] {
        let disp = (offsets[dst] as i64 - offsets[br + 1] as i64) as i32;
        match &mut program.ops[br] {
            Op::Jmp(displacement) | Op::Jcc(_, displacement) => *displacement = disp,
            Op::AdjustRsp(_)
            | Op::Mxcsr { .. }
            | Op::StoreMxcsr(_)
            | Op::Xfer { .. }
            | Op::Scalar { .. }
            | Op::CvtDq2Pd { .. }
            | Op::AllOnes(_)
            | Op::ShlXmm { .. }
            | Op::ShrXmm { .. }
            | Op::XorXmm { .. }
            | Op::IntToFloat { .. }
            | Op::Mov32 { .. }
            | Op::Mov64 { .. }
            | Op::MovA { .. }
            | Op::CmpScalar { .. }
            | Op::AndXmm { .. }
            | Op::MovImm64 { .. }
            | Op::FloatToInt { .. }
            | Op::Sext32 { .. }
            | Op::OrXmm { .. }
            | Op::ShiftGpr32 { .. }
            | Op::ShiftGpr64 { .. }
            | Op::RorGpr64 { .. }
            | Op::CmpImm32 { .. }
            | Op::CmpImm64 { .. }
            | Op::SubImm32 { .. }
            | Op::Setcc { .. }
            | Op::Movzx8(_)
            | Op::Test64(_)
            | Op::JccShort(..)
            | Op::Crash
            | Op::Fma { .. } => unreachable!(),
        }
    }
    bytes.reserve(offsets[program.len]);
    emit_slice(bytes, program.as_slice());
}

// Wraps one scalar arithmetic op in a temporary directed-rounding MXCSR state.
// Uses `lea rsp, [rsp - 16]` instead of `sub` so `rflags` stays untouched, saves the caller's
// MXCSR at `[rsp + 0]`, loads `OMEGA_CANONICAL_MXCSR | (rc << 13)` from `[rsp + 4]`, runs `arith`,
// and restores the saved MXCSR before reclaiming the 16-byte stack frame.
fn mxcsr_envelope(rounding: IeeeFloatRoundingDirection, arith: Op) -> [Op; 7] {
    let rc = match rounding {
        IeeeFloatRoundingDirection::TowardZero => 3u32,
        IeeeFloatRoundingDirection::TowardPositive => 2,
        IeeeFloatRoundingDirection::TowardNegative => 1,
    };
    [
        Op::AdjustRsp(-16),
        Op::Mxcsr {
            load: false,
            disp: 0,
        },
        Op::StoreMxcsr(crate::OMEGA_CANONICAL_MXCSR | (rc << 13)),
        Op::Mxcsr {
            load: true,
            disp: 4,
        },
        arith,
        Op::Mxcsr {
            load: true,
            disp: 0,
        },
        Op::AdjustRsp(16),
    ]
}

fn emit_program(
    bytes: &mut Vec<u8>,
    form: IeeeFloatArithmeticForm,
    registers: &[u8],
) -> Result<(), Error> {
    let double = !form.is_binary32();
    let result = registers[form.operand_count()];
    let mv_in = |gpr, xmm, wide| Op::Xfer {
        to_xmm: true,
        wide,
        xmm,
        gpr,
    };
    let mv_out = Op::Xfer {
        to_xmm: false,
        wide: double,
        xmm: LEFT,
        gpr: result,
    };
    let in_place = |is_double, opcode| Op::Scalar {
        double: is_double,
        opcode,
        dst: LEFT,
        src: LEFT,
    };
    match form.operation {
        FloatOp::DirectedBinary {
            operation,
            rounding,
        } => {
            let opcode = match operation {
                IeeeFloatBinaryOperation::Add => 0x58,
                IeeeFloatBinaryOperation::Subtract => 0x5c,
                IeeeFloatBinaryOperation::Multiply => 0x59,
                IeeeFloatBinaryOperation::Divide => 0x5e,
            };
            emit_slice(
                bytes,
                &[
                    mv_in(registers[0], LEFT, double),
                    mv_in(registers[1], RIGHT, double),
                ],
            );
            emit_slice(
                bytes,
                &mxcsr_envelope(
                    rounding,
                    Op::Scalar {
                        double,
                        opcode,
                        dst: LEFT,
                        src: RIGHT,
                    },
                ),
            );
            emit_op(bytes, mv_out);
        }
        FloatOp::DirectedSquareRoot { rounding } => {
            emit_op(bytes, mv_in(registers[0], LEFT, double));
            emit_slice(bytes, &mxcsr_envelope(rounding, in_place(double, 0x51)));
            emit_op(bytes, mv_out);
        }
        FloatOp::FusedMultiplyAdd | FloatOp::DirectedFusedMultiplyAdd { .. } => {
            emit_slice(
                bytes,
                &[
                    mv_in(registers[0], LEFT, double),
                    mv_in(registers[1], RIGHT, double),
                    mv_in(registers[2], ADDEND, double),
                ],
            );
            let fma = Op::Fma {
                double,
                dst: LEFT,
                mul: RIGHT,
                add: ADDEND,
            };
            if let Some(rounding) = form.operation.rounding_direction() {
                emit_slice(bytes, &mxcsr_envelope(rounding, fma));
            } else {
                emit_op(bytes, fma);
            }
            emit_op(bytes, mv_out);
        }
        FloatOp::IsNan
        | FloatOp::IsInfinite
        | FloatOp::IsFinite
        | FloatOp::IsNormal
        | FloatOp::IsSubnormal => emit_predicate_program(bytes, form, registers),
        FloatOp::Classify => emit_classify_program(bytes, form, registers),
        FloatOp::Compare(cmp) => {
            use semantic_vocabulary::IeeeFloatComparisonOperation as Rel;
            let (left_reg, right_reg, pred) = match cmp {
                Rel::Equal => (registers[0], registers[1], CMP_EQ),
                Rel::NotEqual => (registers[0], registers[1], CMP_NE),
                Rel::Less => (registers[0], registers[1], CMP_LT),
                Rel::LessOrEqual => (registers[0], registers[1], CMP_LE),
                Rel::Greater => (registers[1], registers[0], CMP_LT),
                Rel::GreaterOrEqual => (registers[1], registers[0], CMP_LE),
            };
            emit_slice(
                bytes,
                &[
                    mv_in(left_reg, LEFT, double),
                    mv_in(right_reg, RIGHT, double),
                    Op::CmpScalar {
                        double,
                        pred,
                        dst: LEFT,
                        src: RIGHT,
                    },
                    Op::ShrXmm {
                        quad: double,
                        arith: false,
                        xmm: LEFT,
                        count: if double { 63 } else { 31 },
                    },
                    mv_out,
                ],
            );
        }
        FloatOp::MultiplyThenAdd => emit_slice(
            bytes,
            &[
                mv_in(registers[0], LEFT, double),
                mv_in(registers[1], RIGHT, double),
                Op::Scalar {
                    double,
                    opcode: 0x59,
                    dst: LEFT,
                    src: RIGHT,
                },
                mv_in(registers[2], ADDEND, double),
                Op::Scalar {
                    double,
                    opcode: 0x58,
                    dst: LEFT,
                    src: ADDEND,
                },
                mv_out,
            ],
        ),
        FloatOp::Negate => emit_slice(
            bytes,
            &[
                mv_in(registers[0], LEFT, double),
                Op::AllOnes(RIGHT),
                Op::ShlXmm {
                    quad: double,
                    xmm: RIGHT,
                    count: if double { 63 } else { 31 },
                },
                Op::XorXmm {
                    double,
                    dst: LEFT,
                    src: RIGHT,
                },
                mv_out,
            ],
        ),
        FloatOp::SquareRoot => {
            emit_slice(
                bytes,
                &[
                    mv_in(registers[0], LEFT, double),
                    in_place(double, 0x51),
                    mv_out,
                ],
            );
        }
        FloatOp::ConvertFormat => emit_slice(
            bytes,
            &[
                mv_in(registers[0], LEFT, !double),
                in_place(!double, 0x5a),
                mv_out,
            ],
        ),
        FloatOp::TruncateToInteger {
            target,
            domain: IeeeFloatToIntegerDomain::Trapping,
        } => emit_trapping_trunc(bytes, double, target, registers[0], result),
        FloatOp::TruncateToInteger { target, .. } => {
            emit_op(bytes, mv_in(registers[0], LEFT, double));
            if !double {
                emit_op(bytes, in_place(false, 0x5a));
            }
            emit_trunc_landed(bytes, target, result);
        }
        FloatOp::FromInteger(IntCarrier::U64) => emit_from_u64(bytes, double, registers[0], result),
        FloatOp::FromInteger(source_carrier) if source_carrier.bits() < 32 => {
            let shift = (32 - source_carrier.bits()) as u8;
            emit_slice(
                bytes,
                &[
                    mv_in(registers[0], LEFT, false),
                    Op::ShlXmm {
                        quad: false,
                        xmm: LEFT,
                        count: shift,
                    },
                    Op::ShrXmm {
                        quad: false,
                        arith: source_carrier.is_signed(),
                        xmm: LEFT,
                        count: shift,
                    },
                    Op::CvtDq2Pd {
                        dst: LEFT,
                        src: LEFT,
                    },
                ],
            );
            if !double {
                emit_op(bytes, in_place(true, 0x5a));
            }
            emit_op(bytes, mv_out);
        }
        FloatOp::FromInteger(source_carrier) if !source_carrier.is_signed() => emit_slice(
            bytes,
            &[
                Op::Mov32 {
                    dst: result,
                    src: registers[0],
                },
                Op::IntToFloat {
                    double,
                    wide: true,
                    xmm: LEFT,
                    gpr: result,
                },
                mv_out,
            ],
        ),
        FloatOp::FromInteger(source_carrier) => emit_slice(
            bytes,
            &[
                Op::IntToFloat {
                    double,
                    wide: source_carrier.bits() == 64,
                    xmm: LEFT,
                    gpr: registers[0],
                },
                mv_out,
            ],
        ),
        bin @ FloatOp::Add
        | bin @ FloatOp::Subtract
        | bin @ FloatOp::Multiply
        | bin @ FloatOp::Divide
        | bin @ FloatOp::Minimum
        | bin @ FloatOp::Maximum => {
            let opcode = match bin {
                FloatOp::Add => 0x58,
                FloatOp::Multiply => 0x59,
                FloatOp::Subtract => 0x5c,
                FloatOp::Minimum => 0x5d,
                FloatOp::Divide => 0x5e,
                FloatOp::Maximum => 0x5f,
                FloatOp::DirectedBinary { .. }
                | FloatOp::DirectedSquareRoot { .. }
                | FloatOp::DirectedFusedMultiplyAdd { .. }
                | FloatOp::Negate
                | FloatOp::SquareRoot
                | FloatOp::ConvertFormat
                | FloatOp::FromInteger(_)
                | FloatOp::TruncateToInteger { .. }
                | FloatOp::MultiplyThenAdd
                | FloatOp::FusedMultiplyAdd
                | FloatOp::IsNan
                | FloatOp::IsInfinite
                | FloatOp::IsFinite
                | FloatOp::IsNormal
                | FloatOp::IsSubnormal
                | FloatOp::Classify
                | FloatOp::Compare(_) => return Err(Error::EncodedFormMismatch),
            };
            emit_slice(
                bytes,
                &[
                    mv_in(registers[0], LEFT, double),
                    mv_in(registers[1], RIGHT, double),
                    Op::Scalar {
                        double,
                        opcode,
                        dst: LEFT,
                        src: RIGHT,
                    },
                    mv_out,
                ],
            );
        }
    }
    Ok(())
}

fn canonical(form: IeeeFloatArithmeticForm, registers: &[u8]) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::with_capacity(24);
    emit_program(&mut bytes, form, registers)?;
    Ok(bytes)
}

fn resolve_gpr64_code(
    physical: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Result<u8, Error> {
    let view = physical
        .model()
        .view(id)
        .ok_or(Error::UnknownOrNonGpr64View(id))?;
    if view.bits != 64 || !view.allocatable {
        return Err(Error::UnknownOrNonGpr64View(id));
    }
    match view.name.as_ref() {
        "rax" => Ok(0),
        "rcx" => Ok(1),
        "rdx" => Ok(2),
        "rbx" => Ok(3),
        "rbp" => Ok(5),
        "rsi" => Ok(6),
        "rdi" => Ok(7),
        "r8" => Ok(8),
        "r9" => Ok(9),
        "r10" => Ok(10),
        "r11" => Ok(11),
        "r12" => Ok(12),
        "r13" => Ok(13),
        "r14" => Ok(14),
        "r15" => Ok(15),
        _ => Err(Error::UnknownOrNonGpr64View(id)),
    }
}

fn regs(
    physical: &ValidatedPhysicalRegisterModel,
    form: IeeeFloatArithmeticForm,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<([u8; 4], usize), Error> {
    guard_canonical(physical)?;
    if alternative
        != (MachineAlternativeKey {
            family: Family::NearestIeeeFloatArithmetic(form),
            variant: 0,
        })
    {
        return Err(Error::AlternativeMismatch);
    }
    let count = form.operand_count() + 1;
    if operands.len() != count {
        return Err(Error::OperandCountMismatch);
    }
    let mut resolved = [0u8; 4];
    for (slot, &id) in resolved[..count].iter_mut().zip(operands) {
        *slot = resolve_gpr64_code(physical, id)?;
    }
    Ok((resolved, count))
}

pub(crate) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    form: IeeeFloatArithmeticForm,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (registers, count) = regs(physical, form, alternative, operands)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: canonical(form, &registers[..count])?,
        footprint: footprint(form, operands),
    })
}

pub(crate) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    form: IeeeFloatArithmeticForm,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let (registers, count) = regs(physical, form, alternative, operands)?;
    if bytes != canonical(form, &registers[..count])? {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes: bytes.to_vec(),
        footprint: footprint(form, operands),
    })
}
