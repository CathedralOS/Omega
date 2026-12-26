// Encodes 128-bit register-to-register XMM arithmetic, bitwise, comparison,
// reduction, lane-shift, FMA, and baseline SSE selected forms.

use calling_conventions::MachineRegister;
use selected_instructions::instructions::{SseIntegerOp, SseUnaryOp};

use super::{
    Error, Insn, Kind, MachineAlternativeKey, MemEff, PackedSpec, RegisterViewId,
    ValidatedPhysicalRegisterModel,
};

mod float_and_compare;
mod gpr_and_arithmetic;
mod reductions;
mod sse_and_shifts;
mod widen_and_shuffles;

const BINARY_MEM: MemEff = MemEff::PackedBinary16BytesV1 {
    left_pointer_operand: 0,
    right_pointer_operand: 1,
    destination_pointer_operand: 2,
};
const XMM01: &[MachineRegister] = &[MachineRegister::X86Xmm(0), MachineRegister::X86Xmm(1)];

pub(super) fn spec(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<PackedSpec, Error> {
    widen_and_shuffles::try_spec(physical, kind, alternative, operands)
        .or_else(|| gpr_and_arithmetic::try_spec(physical, kind, alternative, operands))
        .or_else(|| float_and_compare::try_spec(physical, kind, alternative, operands))
        .or_else(|| sse_and_shifts::try_spec(physical, kind, alternative, operands))
        .or_else(|| reductions::try_spec(physical, kind, alternative, operands))
        .unwrap_or(Err(Error::EncodedFormMismatch))
}

fn sse_binary(operation: SseIntegerOp, destination_xmm: u8, source_xmm: u8) -> Insn {
    macro_rules! map_sse_binary {
        (
            same: { $($same:ident),+ $(,)? }
            renamed: { $($source:ident => $target:ident),+ $(,)? }
        ) => {
            match operation {
                $(SseIntegerOp::$same => Insn::$same {
                    destination_xmm,
                    source_xmm,
                },)+
                $(SseIntegerOp::$source => Insn::$target {
                    destination_xmm,
                    source_xmm,
                },)+
            }
        };
    }

    map_sse_binary! {
        same: {
            AddBytesUnsignedSaturating,
            SubBytesUnsignedSaturating,
            AddWordsSignedSaturating,
            SubWordsSignedSaturating,
            AddBytes,
            SubBytes,
            AddWords,
            SubWords,
            MulLowWords,
            AddDoublewords,
            SubDoublewords,
            MulLowDoublewords,
            AddFloat32,
            SubFloat32,
            MulFloat32,
            UnpackLowQuadwords,
            SadUnsignedBytes,
            MinBytesUnsigned,
            MaxBytesUnsigned,
            MinWordsSigned,
            MaxWordsSigned,
            MinWordsUnsigned,
            MaxWordsUnsigned,
            MinDoublewordsSigned,
            MaxDoublewordsSigned,
            MinDoublewordsUnsigned,
            MaxDoublewordsUnsigned,
        }
        renamed: {
            And => BitwiseAndPacked,
            Or => BitwiseOrPacked,
            Xor => XorPacked,
        }
    }
}

fn sse_unary(operation: SseUnaryOp, destination_xmm: u8, source_xmm: u8) -> Insn {
    macro_rules! map_sse_unary {
        (
            same: { $($same:ident),+ $(,)? }
            renamed: { $($source:ident => $target:ident),+ $(,)? }
        ) => {
            match operation {
                SseUnaryOp::SplatFloat32 => Insn::ShuffleDoublewords {
                    destination_xmm,
                    source_xmm,
                    control: 0,
                },
                $(SseUnaryOp::$same => Insn::$same {
                    destination_xmm,
                    source_xmm,
                },)+
                $(SseUnaryOp::$source => Insn::$target {
                    destination_xmm,
                    source_xmm,
                },)+
            }
        };
    }

    map_sse_unary! {
        same: {
            SignExtendWordsToDoublewords,
            ZeroExtendBytesToWords,
            ZeroExtendBytesToDoublewords,
        }
        renamed: {
            AbsWords => AbsWordsSigned,
            AbsDoublewords => AbsDoublewordsSigned,
        }
    }
}

fn pair_to_xmm01_len(left: u8, right: u8) -> usize {
    if left == 1 && right == 0 {
        3
    } else if left == 1 {
        1 + usize::from(right != 1)
    } else if right == 0 {
        1 + usize::from(left != 0)
    } else {
        usize::from(left != 0) + usize::from(right != 1)
    }
}

// Moves `(l, r)` into fixed scratch inputs `(xmm0, xmm1)` in the fewest moves
// without clobbering either input; uses `xmm2` as a swap temp only for `(1, 0)`.
fn push_pair_to_xmm01(insns: &mut Vec<Insn>, left: u8, right: u8) {
    if left == 1 && right == 0 {
        insns.push(Insn::VmovapsReg {
            destination_xmm: 2,
            source_xmm: 0,
        });
        insns.push(Insn::VmovapsReg {
            destination_xmm: 0,
            source_xmm: 1,
        });
        insns.push(Insn::VmovapsReg {
            destination_xmm: 1,
            source_xmm: 2,
        });
    } else if left == 1 {
        insns.push(Insn::VmovapsReg {
            destination_xmm: 0,
            source_xmm: 1,
        });
        if right != 1 {
            insns.push(Insn::VmovapsReg {
                destination_xmm: 1,
                source_xmm: right,
            });
        }
    } else if right == 0 {
        insns.push(Insn::VmovapsReg {
            destination_xmm: 1,
            source_xmm: 0,
        });
        if left != 0 {
            insns.push(Insn::VmovapsReg {
                destination_xmm: 0,
                source_xmm: left,
            });
        }
    } else {
        if left != 0 {
            insns.push(Insn::VmovapsReg {
                destination_xmm: 0,
                source_xmm: left,
            });
        }
        if right != 1 {
            insns.push(Insn::VmovapsReg {
                destination_xmm: 1,
                source_xmm: right,
            });
        }
    }
}
