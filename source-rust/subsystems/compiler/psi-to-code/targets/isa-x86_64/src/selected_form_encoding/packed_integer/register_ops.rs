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
    match operation {
        SseIntegerOp::AddBytesUnsignedSaturating => Insn::AddBytesUnsignedSaturating {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubBytesUnsignedSaturating => Insn::SubBytesUnsignedSaturating {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::AddWordsSignedSaturating => Insn::AddWordsSignedSaturating {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubWordsSignedSaturating => Insn::SubWordsSignedSaturating {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::AddBytes => Insn::AddBytes {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubBytes => Insn::SubBytes {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::AddWords => Insn::AddWords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubWords => Insn::SubWords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MulLowWords => Insn::MulLowWords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::AddDoublewords => Insn::AddDoublewords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubDoublewords => Insn::SubDoublewords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MulLowDoublewords => Insn::MulLowDoublewords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::And => Insn::BitwiseAndPacked {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::Or => Insn::BitwiseOrPacked {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::Xor => Insn::XorPacked {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::AddFloat32 => Insn::AddFloat32 {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SubFloat32 => Insn::SubFloat32 {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MulFloat32 => Insn::MulFloat32 {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::UnpackLowQuadwords => Insn::UnpackLowQuadwords {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::SadUnsignedBytes => Insn::SadUnsignedBytes {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MinBytesUnsigned => Insn::MinBytesUnsigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MaxBytesUnsigned => Insn::MaxBytesUnsigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MinWordsSigned => Insn::MinWordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MaxWordsSigned => Insn::MaxWordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MinWordsUnsigned => Insn::MinWordsUnsigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MaxWordsUnsigned => Insn::MaxWordsUnsigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MinDoublewordsSigned => Insn::MinDoublewordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MaxDoublewordsSigned => Insn::MaxDoublewordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MinDoublewordsUnsigned => Insn::MinDoublewordsUnsigned {
            destination_xmm,
            source_xmm,
        },
        SseIntegerOp::MaxDoublewordsUnsigned => Insn::MaxDoublewordsUnsigned {
            destination_xmm,
            source_xmm,
        },
    }
}

fn sse_unary(operation: SseUnaryOp, destination_xmm: u8, source_xmm: u8) -> Insn {
    match operation {
        SseUnaryOp::SplatFloat32 => Insn::ShuffleDoublewords {
            destination_xmm,
            source_xmm,
            control: 0,
        },
        SseUnaryOp::AbsWords => Insn::AbsWordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseUnaryOp::AbsDoublewords => Insn::AbsDoublewordsSigned {
            destination_xmm,
            source_xmm,
        },
        SseUnaryOp::SignExtendWordsToDoublewords => Insn::SignExtendWordsToDoublewords {
            destination_xmm,
            source_xmm,
        },
        SseUnaryOp::ZeroExtendBytesToWords => Insn::ZeroExtendBytesToWords {
            destination_xmm,
            source_xmm,
        },
        SseUnaryOp::ZeroExtendBytesToDoublewords => Insn::ZeroExtendBytesToDoublewords {
            destination_xmm,
            source_xmm,
        },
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
